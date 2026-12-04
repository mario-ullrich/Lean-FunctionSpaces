/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/
module

public import FunctionSpaces.MeasureSpaces.Spectral.SpectralBlocksLp
public import FunctionSpaces.Torus.FourierSpectralBasis
public import FunctionSpaces.Torus.EuclideanConvolutionIdentities
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# The kernel bound of the Fourier basis on the torus

The Fourier basis `(e_m)_{m ∈ ℤ^d}` of `L_2(𝕋^d)` is a continuous spectral basis with the levels
`deg m = max_i |m_i|` (`Torus.fourierEigenbasis`). Its natural frequencies are the Euclidean norms
`|m|`, since `Δ e_m = -4π² |m|² e_m`. This file proves that the torus satisfies the two hypotheses
of the theory of diffusion polynomials in `L_p` (`FunctionSpaces.MeasureSpaces.Spectral`), so that
the spectral multipliers

`T_{h,k} f = ∑_m h(|m|²/4^k) f̂(m) e_m`

of a smooth compactly supported real `h` are bounded on every `L_p(𝕋^d)`, `1 ≤ p ≤ ∞`, uniformly
in `k`.

* **Frequencies** (`Torus.frequencyBound_fourierEigenbasis`): `deg m ≤ |m| ≤ d deg m`, so the
  norms `|m|` are frequencies comparable to the levels with the constant `max(1, d)`.
* **The kernel is a convolution kernel** (`Torus.multiplierKernel_fourierEigenbasis`):
  `K_{h,k}(x, y) = κ_{h,k}(x - y)` with the trigonometric polynomial
  `κ_{h,k} = ∑_m h(|m|²/4^k) e_m` (`Torus.periodicRadialKernel`), since
  `e_m(x) conj(e_m(y)) = e_m(x - y)` (`Torus.mFourier_sub_apply`).
* **The Euclidean kernel** (`Rd.radialKernel`): the radial symbol `G(ξ) = h(|ξ|²)`
  (`Rd.radialSymbol`) is smooth with compact support, hence a Schwartz function (Mathlib's
  `HasCompactSupport.toSchwartzMap`), so `Φ = 𝓕⁻¹ G` is integrable with `𝓕Φ = G`
  (`Rd.integrable_radialKernel`, `Rd.fourier_radialKernel`). Its dilation
  `Φ_{2^k}(y) = 2^(kd) Φ(2^k y)` (`Rd.dilate`) has `𝓕Φ_{2^k}(ξ) = h(|ξ|²/4^k)`
  (`Rd.fourier_dilate_radialKernel`) and the same `L_1` norm (`Rd.integral_norm_dilate`).
* **The multipliers are convolutions** (`Torus.multiplier_fourierEigenbasis_eq_periodicEconvLp`,
  `Torus.multiplierBCF_fourierEigenbasis_toLp`): `T_{h,k} f = Φ_{2^k} ⋆ f`, since both operators
  multiply `e_m` by `h(|m|²/4^k)` (`Torus.periodicEconvLp_mFourierLp`). Hence
  `∫ K_{h,k}(x, y) φ(y) dy = (Φ_{2^k} ⋆ φ)(x)` for continuous `φ`
  (`Torus.integral_multiplierKernel_fourierEigenbasis_mul`), which is at most
  `‖Φ‖_1 ‖φ‖_∞` in modulus (`Torus.norm_integral_multiplierKernel_fourierEigenbasis_mul_le`).
* **The kernel bound** (`Torus.kernelBound_fourierEigenbasis`): by duality with bounded continuous
  functions (`BoundedContinuousFunction.integral_norm_le_of_norm_integral_mul_le`),
  `∫ |K_{h,k}(x, y)| dy ≤ ‖Φ‖_1` for every `k` and `x`
  (`Torus.integral_norm_multiplierKernel_fourierEigenbasis_le`,
  `Torus.lintegral_enorm_multiplierKernel_fourierEigenbasis_le`).
* **Consequences** (`Torus.norm_multiplier_fourierEigenbasis_le`,
  `Torus.tendsto_multiplier_spectralCutoff_fourierEigenbasis`): `‖T_{h,k}‖_{L_p → L_p} ≤ ‖Φ‖_1`
  for every `k` and every `1 ≤ p ≤ ∞`, and the smooth radial means `T_{η,k} f` of the spectral
  cut-off `η` converge to `f` in `L_p(𝕋^d)`, `1 ≤ p < ∞`.
* **Besov spaces by smooth radial blocks** (`Torus.memBesov_iff_spectralCutoffBlocks`): for
  `1 ≤ p ≤ ∞`, `s > 0` and `1 ≤ q ≤ ∞`, `f ∈ B^s_{p,q}(𝕋^d)` iff
  `‖T_{η,d} f‖_p + ‖(2^(ks) ‖T_{η,k+d+1} f - T_{η,k+d} f‖_p)_k‖_{ℓ_q} < ∞`, with `d` the dimension.
  The blocks multiply `f̂(m)` by `η(|m|²/4^(k+d+1)) - η(|m|²/4^(k+d))`, a smooth function of
  `|m|²`; the case `p = ∞` is included.

Poisson summation would give `κ_{h,k}(z) = ∑_{m ∈ ℤ^d} Φ_{2^k}(z + m)` and the kernel bound at
once, but Mathlib has it only on `ℝ`; the duality argument avoids it.
-/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Topology ComplexConjugate
open scoped ENNReal FourierTransform SchwartzMap TorusHaar BoundedContinuousFunction

/-! ### The `L_1` norm by duality -/

namespace BoundedContinuousFunction

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
  {μ : Measure M} [IsFiniteMeasure μ]

/-- **The `L_1` norm by duality with bounded continuous functions**: for a finite measure `μ`, a
bounded continuous `g` and `A ≥ 0` with `|∫ g φ dμ| ≤ A ‖φ‖_∞` for every bounded continuous `φ`,
`∫ |g| dμ ≤ A`. The test functions `φ_δ = conj(g)/(|g| + δ)`, `δ > 0`, have `‖φ_δ‖_∞ ≤ 1` and
`g φ_δ = |g|²/(|g| + δ) ≥ |g| - δ`, so `∫ |g| dμ ≤ A + δ μ(M)` for every `δ > 0`. -/
theorem integral_norm_le_of_norm_integral_mul_le (g : M →ᵇ ℂ) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ φ : M →ᵇ ℂ, ‖∫ x, g x * φ x ∂μ‖ ≤ A * ‖φ‖) : ∫ x, ‖g x‖ ∂μ ≤ A := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hm : 0 ≤ μ.real Set.univ := measureReal_nonneg
  set δ := ε / (μ.real Set.univ + 1) with hδdef
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hden : ∀ x, 0 < ‖g x‖ + δ := fun x => by positivity
  have hng : Continuous fun x => ‖g x‖ := continuous_norm.comp g.continuous
  have hcont : Continuous fun x => conj (g x) / ((‖g x‖ + δ : ℝ) : ℂ) :=
    (Complex.continuous_conj.comp g.continuous).div
      (Complex.continuous_ofReal.comp (hng.add continuous_const))
      fun x => Complex.ofReal_ne_zero.2 (hden x).ne'
  have hbd : ∀ x, ‖conj (g x) / ((‖g x‖ + δ : ℝ) : ℂ)‖ ≤ 1 := fun x => by
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (hden x).le,
      div_le_one (hden x)]
    linarith
  have hφ := norm_ofNormedAddCommGroup_le hcont zero_le_one hbd
  set r : M → ℝ := fun x => ‖g x‖ ^ 2 / (‖g x‖ + δ) with hrdef
  have hgφ : ∀ x, g x * ofNormedAddCommGroup _ hcont 1 hbd x = (r x : ℂ) := fun x => by
    change g x * (conj (g x) / ((‖g x‖ + δ : ℝ) : ℂ)) = _
    rw [← mul_div_assoc, Complex.mul_conj', hrdef, Complex.ofReal_div, Complex.ofReal_pow]
  have hr : ∀ x, ‖g x‖ ≤ r x + δ := fun x => by
    rw [hrdef, div_add' _ _ _ (hden x).ne', le_div_iff₀ (hden x)]
    nlinarith [norm_nonneg (g x)]
  have hrint : Integrable r μ := by
    refine (g.integrable μ).norm.mono' ((hng.pow 2).div (hng.add continuous_const)
      fun x => (hden x).ne').aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity), hrdef, div_le_iff₀ (hden x)]
    nlinarith [norm_nonneg (g x)]
  have hrA : ∫ x, r x ∂μ ≤ A := by
    have h1 : ∫ x, g x * ofNormedAddCommGroup _ hcont 1 hbd x ∂μ = ((∫ x, r x ∂μ : ℝ) : ℂ) := by
      simp_rw [hgφ]
      exact integral_ofReal
    calc ∫ x, r x ∂μ ≤ ‖((∫ x, r x ∂μ : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real]; exact Real.le_norm_self _
      _ ≤ A * ‖ofNormedAddCommGroup _ hcont 1 hbd‖ := h1 ▸ hA _
      _ ≤ A := mul_le_of_le_one_right hA0 hφ
  have hmδ : μ.real Set.univ * δ ≤ ε := by
    rw [hδdef, mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  calc ∫ x, ‖g x‖ ∂μ ≤ ∫ x, (r x + δ) ∂μ :=
        integral_mono (g.integrable μ).norm (hrint.add (integrable_const δ)) hr
    _ = ∫ x, r x ∂μ + μ.real Set.univ * δ := by
        rw [integral_add hrint (integrable_const δ), integral_const, smul_eq_mul]
    _ ≤ A + ε := by linarith

end BoundedContinuousFunction

/-! ### The radial kernel on `ℝ^d` -/

namespace Rd

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The **radial symbol** `G(ξ) = h(‖ξ‖²)` of a real function `h`, as a complex function on
`V`. -/
noncomputable def radialSymbol (h : ℝ → ℝ) (ξ : V) : ℂ :=
  ((h (‖ξ‖ ^ 2) : ℝ) : ℂ)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The radial symbol of a smooth `h` is smooth, since `ξ ↦ ‖ξ‖²` is smooth (Mathlib's
`contDiff_norm_sq`). -/
theorem contDiff_radialSymbol {h : ℝ → ℝ} (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (radialSymbol (V := V) h) :=
  Complex.ofRealCLM.contDiff.comp (hs.comp (contDiff_norm_sq ℝ))

omit [MeasurableSpace V] [BorelSpace V] in
/-- The radial symbol of a compactly supported `h` has compact support: if `h(u) = 0` for
`|u| ≥ R`, then `h(‖ξ‖²) = 0` outside the closed ball of radius `max(R, 1)`, where
`‖ξ‖² ≥ ‖ξ‖ > R`. -/
theorem hasCompactSupport_radialSymbol {h : ℝ → ℝ} (hh : HasCompactSupport h) :
    HasCompactSupport (radialSymbol (V := V) h) := by
  obtain ⟨R, -, hR⟩ := hh.exists_pos_le_norm
  refine HasCompactSupport.intro (isCompact_closedBall (0 : V) (max R 1)) fun ξ hξ => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hξ
  have h1 : 1 < ‖ξ‖ := (le_max_right R 1).trans_lt hξ
  have hRξ : R ≤ ‖ξ‖ ^ 2 := by nlinarith [le_max_left R 1]
  rw [radialSymbol, hR _ (by rwa [Real.norm_of_nonneg (by positivity)]), Complex.ofReal_zero]

/-- The **radial kernel** `Φ = 𝓕⁻¹ G`, the inverse Fourier transform of the radial symbol
`G(ξ) = h(‖ξ‖²)`. -/
noncomputable def radialKernel (h : ℝ → ℝ) : V → ℂ :=
  𝓕⁻ (radialSymbol (V := V) h)

/-- The radial symbol of a smooth compactly supported `h` as a **Schwartz function** (Mathlib's
`HasCompactSupport.toSchwartzMap`). -/
noncomputable def radialSymbolSchwartz {h : ℝ → ℝ} (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h)
    (hh : HasCompactSupport h) : 𝓢(V, ℂ) :=
  (hasCompactSupport_radialSymbol hh).toSchwartzMap (contDiff_radialSymbol hs)

/-- For smooth compactly supported `h`, the radial kernel is the inverse Fourier transform of the
Schwartz function `G` (Mathlib's `SchwartzMap.fourierInv_coe`). -/
theorem radialKernel_eq_coe {h : ℝ → ℝ} (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h)
    (hh : HasCompactSupport h) :
    radialKernel (V := V) h = ⇑(𝓕⁻ (radialSymbolSchwartz (V := V) hs hh) : 𝓢(V, ℂ)) := by
  rw [SchwartzMap.fourierInv_coe]
  rfl

/-- The radial kernel of a smooth compactly supported `h` is integrable, being a Schwartz
function. -/
theorem integrable_radialKernel {h : ℝ → ℝ} (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h)
    (hh : HasCompactSupport h) : Integrable (radialKernel (V := V) h) := by
  rw [radialKernel_eq_coe hs hh]
  exact SchwartzMap.integrable _

/-- **The Fourier transform of the radial kernel is the radial symbol**: `𝓕Φ = G` for smooth
compactly supported `h`, by Fourier inversion on the Schwartz space (Mathlib's
`FourierInvPair.fourier_fourierInv_eq`). -/
theorem fourier_radialKernel {h : ℝ → ℝ} (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h)
    (hh : HasCompactSupport h) : 𝓕 (radialKernel (V := V) h) = radialSymbol h := by
  rw [radialKernel_eq_coe hs hh, ← SchwartzMap.fourier_coe, FourierInvPair.fourier_fourierInv_eq]
  rfl

/-- **The dilated radial kernel has the rescaled symbol**: for smooth compactly supported `h`,
`𝓕Φ_{2^k}(ξ) = h(‖ξ‖²/4^k)` for the dilation `Φ_{2^k}(y) = 2^(kn) Φ(2^k y)`, `n = dim V`, since
`𝓕Φ_{2^k}(ξ) = 𝓕Φ(2^(-k) ξ)` (`Rd.fourier_dilate`). -/
theorem fourier_dilate_radialKernel {h : ℝ → ℝ} (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h)
    (hh : HasCompactSupport h) (k : ℕ) (ξ : V) :
    𝓕 (dilate ((2 : ℝ) ^ k) (radialKernel (V := V) h)) ξ = ((h (‖ξ‖ ^ 2 / 4 ^ k) : ℝ) : ℂ) := by
  have h24 : ((2 : ℝ) ^ k) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [fourier_dilate _ (by positivity), fourier_radialKernel hs hh, radialSymbol, norm_smul,
    norm_inv, norm_pow, Real.norm_two, mul_pow, inv_pow, h24, inv_mul_eq_div]

/-- **Dilations keep the `L_1` norm**: `∫ |Φ_c| = ∫ |Φ|` for integrable `Φ` and `c > 0`, the
Bochner form of `Rd.lintegral_enorm_dilate`. -/
theorem integral_norm_dilate {Φ : V → ℂ} (hΦ : Integrable Φ) {c : ℝ} (hc : 0 < c) :
    ∫ x, ‖dilate c Φ x‖ = ∫ x, ‖Φ x‖ := by
  rw [integral_norm_eq_lintegral_eNorm (integrable_dilate hΦ hc.ne').aestronglyMeasurable,
    integral_norm_eq_lintegral_eNorm hΦ.aestronglyMeasurable, lintegral_enorm_dilate Φ hc]

end Rd

/-! ### The Fourier basis: frequencies and kernels -/

namespace Torus

variable {d : Type*} [Fintype d]

/-- **The Euclidean norms are frequencies of the Fourier basis**: `ν_m = |m|` satisfies
`deg m ≤ |m| ≤ d deg m` (`Torus.trigDeg_le_norm_latticeVec`, `Torus.norm_latticeVec_le`), so it is
comparable to the levels `deg m` with the constant `max(1, d)`. -/
theorem frequencyBound_fourierEigenbasis :
    (fourierEigenbasis d).FrequencyBound (fun m => ‖latticeVec m‖)
      (max 1 (Fintype.card d : ℝ)) where
  one_le := le_max_left _ _
  nonneg _ := norm_nonneg _
  level_le m := by
    rw [fourierEigenbasis_level]
    calc (trigDeg m : ℝ) ≤ ‖latticeVec m‖ + 1 := by linarith [trigDeg_le_norm_latticeVec m]
      _ ≤ max 1 (Fintype.card d : ℝ) * (‖latticeVec m‖ + 1) :=
          le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  freq_le m := by
    rw [fourierEigenbasis_level]
    calc ‖latticeVec m‖ ≤ Fintype.card d * trigDeg m := norm_latticeVec_le m
      _ ≤ max 1 (Fintype.card d : ℝ) * (trigDeg m + 1) :=
          mul_le_mul (le_max_right _ _) (by linarith) (by positivity) (by positivity)

/-- `e_m(x - y) = e_m(x) conj(e_m(y))`, since `e_m(x - y) e_m(y) = e_m(x)` and
`e_m(y) conj(e_m(y)) = |e_m(y)|² = 1`. -/
theorem mFourier_sub_apply (m : d → ℤ) (x y : UnitAddTorus d) :
    mFourier m (x - y) = mFourier m x * conj (mFourier m y) := by
  have hy : mFourier m y * conj (mFourier m y) = 1 := by
    rw [Complex.mul_conj', ← trigMonomial_apply, norm_trigMonomial_apply, Complex.ofReal_one,
      one_pow]
  calc mFourier m (x - y) = mFourier m (x - y) * (mFourier m y * conj (mFourier m y)) := by
        rw [hy, mul_one]
    _ = mFourier m x * conj (mFourier m y) := by
        rw [← mul_assoc, ← mFourier_add_apply, sub_add_cancel]

/-- The **periodic kernel of the radial multiplier** `κ_{h,k} = ∑_m h(|m|²/4^k) e_m`, a sum over
the finitely many `m ∈ ℤ^d` with `h(|m|²/4^k) ≠ 0` (as a `finsum`; it is `0` if there are
infinitely many). -/
noncomputable def periodicRadialKernel (h : ℝ → ℝ) (k : ℕ) (z : UnitAddTorus d) : ℂ :=
  ∑ᶠ m : d → ℤ, ((h (‖latticeVec m‖ ^ 2 / 4 ^ k) : ℝ) : ℂ) * mFourier m z

/-- **The kernel of the Fourier basis is a convolution kernel**: with the frequencies `|m|`,
`K_{h,k}(x, y) = κ_{h,k}(x - y)` for every real `h`, `k ∈ ℕ` and all points `x`, `y`
(`Torus.mFourier_sub_apply`). -/
theorem multiplierKernel_fourierEigenbasis (h : ℝ → ℝ) (k : ℕ) (x y : UnitAddTorus d) :
    (fourierEigenbasis d).multiplierKernel (fun m => ‖latticeVec m‖) h k x y =
      periodicRadialKernel h k (x - y) := by
  rw [ContinuousSpectralBasis.multiplierKernel, periodicRadialKernel]
  refine finsum_congr fun m => ?_
  rw [fourierEigenbasis_basisFun, trigMonomial_apply, trigMonomial_apply, mFourier_sub_apply]

/-! ### The multipliers are convolutions -/

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The spectral multipliers of the Fourier basis are convolutions**: for smooth compactly
supported real `h`, `k ∈ ℕ` and `1 ≤ p < ∞`, `T_{h,k} f = Φ_{2^k} ⋆ f` on `L_p(𝕋^d)`, with the
dilated radial kernel `Φ_{2^k}`. Both operators multiply `e_m` by `h(|m|²/4^k)`
(`ContinuousSpectralBasis.multiplier_toLp_basisFun`, `Torus.periodicEconvLp_mFourierLp`,
`Rd.fourier_dilate_radialKernel`), so they agree (`Torus.ext_mFourierLp`). -/
theorem multiplier_fourierEigenbasis_eq_periodicEconvLp (hp : p ≠ ∞) {h : ℝ → ℝ}
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (hh : HasCompactSupport h) (k : ℕ) :
    (fourierEigenbasis d).multiplier (p := p) (fun m => ‖latticeVec m‖) h k =
      periodicEconvLp hp (Rd.integrable_dilate (Rd.integrable_radialKernel hs hh)
        (pow_ne_zero k two_ne_zero)) := by
  refine ext_mFourierLp hp fun m => ?_
  have hm := ContinuousSpectralBasis.multiplier_toLp_basisFun (p := p)
    frequencyBound_fourierEigenbasis hh k m
  rw [fourierEigenbasis_basisFun, toLp_trigMonomial] at hm
  rw [hm, periodicEconvLp_mFourierLp, Rd.fourier_dilate_radialKernel hs hh]

/-- **The multipliers of the Fourier basis on continuous functions are convolutions**: for smooth
compactly supported real `h` and every bounded continuous `φ` on `𝕋^d`, the multiplier on `L_1`
maps the class of `φ` to the bounded continuous function `Φ_{2^k} ⋆ φ`. The classes in `L_2` agree
(`Torus.multiplier_fourierEigenbasis_eq_periodicEconvLp`, `Torus.toLp_periodicEconvBCF`), and a
continuous function on `𝕋^d` is determined by its class. -/
theorem multiplierBCF_fourierEigenbasis_toLp {h : ℝ → ℝ}
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (hh : HasCompactSupport h) (k : ℕ)
    (φ : UnitAddTorus d →ᵇ ℂ) :
    (fourierEigenbasis d).multiplierBCF (fun m => ‖latticeVec m‖) h k
        (BoundedContinuousFunction.toLp 1 volume ℂ φ) =
      periodicEconvBCF (Rd.integrable_dilate (Rd.integrable_radialKernel hs hh)
        (pow_ne_zero k two_ne_zero)) φ := by
  refine BoundedContinuousFunction.toLp_injective (E := ℂ) (p := (2 : ℝ≥0∞)) (𝕜 := ℂ) volume ?_
  have h2 := DFunLike.congr_fun
    (multiplier_fourierEigenbasis_eq_periodicEconvLp (d := d) (p := 2) ENNReal.ofNat_ne_top hs hh k)
    (BoundedContinuousFunction.toLp (E := ℂ) 2 volume ℂ φ)
  rwa [ContinuousSpectralBasis.multiplier_apply,
    BoundedContinuousFunction.inclusionOfExponentLe_toLp, ← toLp_periodicEconvBCF] at h2

/-- **Integration against the kernel is convolution**: for smooth compactly supported real `h`,
every bounded continuous `φ` on `𝕋^d` and every point `x`,
`∫ K_{h,k}(x, y) φ(y) dy = (Φ_{2^k} ⋆ φ)(x)`
(`ContinuousSpectralBasis.multiplierBCF_apply`, `Torus.multiplierBCF_fourierEigenbasis_toLp`). -/
theorem integral_multiplierKernel_fourierEigenbasis_mul {h : ℝ → ℝ}
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (hh : HasCompactSupport h) (k : ℕ)
    (φ : UnitAddTorus d →ᵇ ℂ) (x : UnitAddTorus d) :
    ∫ y, (fourierEigenbasis d).multiplierKernel (fun m => ‖latticeVec m‖) h k x y * φ y =
      periodicEconv (Rd.dilate ((2 : ℝ) ^ k) (Rd.radialKernel (V := EuclideanSpace ℝ d) h)) φ
        x := by
  rw [← periodicEconvBCF_apply (Rd.integrable_dilate (Rd.integrable_radialKernel hs hh)
      (pow_ne_zero k two_ne_zero)), ← multiplierBCF_fourierEigenbasis_toLp hs hh,
    ContinuousSpectralBasis.multiplierBCF_apply frequencyBound_fourierEigenbasis hh]
  refine integral_congr_ae ?_
  filter_upwards [BoundedContinuousFunction.coeFn_toLp (E := ℂ) 1 volume ℂ φ] with y hy
  rw [hy]

/-- **Integration against the kernel is bounded in the sup norm**: for smooth compactly supported
real `h`, `|∫ K_{h,k}(x, y) φ(y) dy| ≤ ‖Φ‖_1 ‖φ‖_∞` for every bounded continuous `φ`, every `k` and
every point `x`, since `‖Φ_{2^k} ⋆ φ‖_∞ ≤ ‖Φ_{2^k}‖_1 ‖φ‖_∞` (`Torus.norm_periodicEconv_le`) and
`‖Φ_{2^k}‖_1 = ‖Φ‖_1` (`Rd.integral_norm_dilate`). -/
theorem norm_integral_multiplierKernel_fourierEigenbasis_mul_le {h : ℝ → ℝ}
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (hh : HasCompactSupport h) (k : ℕ)
    (φ : UnitAddTorus d →ᵇ ℂ) (x : UnitAddTorus d) :
    ‖∫ y, (fourierEigenbasis d).multiplierKernel (fun m => ‖latticeVec m‖) h k x y * φ y‖ ≤
      (∫ y : EuclideanSpace ℝ d, ‖Rd.radialKernel h y‖) * ‖φ‖ := by
  rw [integral_multiplierKernel_fourierEigenbasis_mul hs hh,
    ← Rd.integral_norm_dilate (Rd.integrable_radialKernel hs hh) (pow_pos two_pos k)]
  exact norm_periodicEconv_le (Rd.integrable_dilate (Rd.integrable_radialKernel hs hh)
    (pow_ne_zero k two_ne_zero)) φ x

/-! ### The kernel bound -/

/-- The kernel of the Fourier basis at a point `x`, as a bounded continuous function of `y`
(`ContinuousSpectralBasis.continuous_multiplierKernel_right`; the torus is compact). -/
noncomputable def multiplierKernelBCF {h : ℝ → ℝ} (hh : HasCompactSupport h) (k : ℕ)
    (x : UnitAddTorus d) : UnitAddTorus d →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨_, ContinuousSpectralBasis.continuous_multiplierKernel_right frequencyBound_fourierEigenbasis
      hh k x⟩

/-- **The row integrals of the kernel are bounded by `‖Φ‖_1`**: for smooth compactly supported
real `h`, `∫ |K_{h,k}(x, y)| dy ≤ ‖Φ‖_1` for every `k` and every point `x`, by duality
(`BoundedContinuousFunction.integral_norm_le_of_norm_integral_mul_le`) with the bound of
`Torus.norm_integral_multiplierKernel_fourierEigenbasis_mul_le`. -/
theorem integral_norm_multiplierKernel_fourierEigenbasis_le {h : ℝ → ℝ}
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (hh : HasCompactSupport h) (k : ℕ)
    (x : UnitAddTorus d) :
    ∫ y, ‖(fourierEigenbasis d).multiplierKernel (fun m => ‖latticeVec m‖) h k x y‖ ≤
      ∫ y : EuclideanSpace ℝ d, ‖Rd.radialKernel h y‖ :=
  (multiplierKernelBCF hh k x).integral_norm_le_of_norm_integral_mul_le
    (integral_nonneg fun _ => norm_nonneg _)
    fun φ => norm_integral_multiplierKernel_fourierEigenbasis_mul_le hs hh k φ x

/-- The row integrals of the kernel in `[0, ∞]`: `∫ |K_{h,k}(x, y)| dy ≤ ‖Φ‖_1`
(`Torus.integral_norm_multiplierKernel_fourierEigenbasis_le`; the kernel is integrable in `y`,
being bounded and continuous). -/
theorem lintegral_enorm_multiplierKernel_fourierEigenbasis_le {h : ℝ → ℝ}
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (hh : HasCompactSupport h) (k : ℕ)
    (x : UnitAddTorus d) :
    ∫⁻ y, ‖(fourierEigenbasis d).multiplierKernel (fun m => ‖latticeVec m‖) h k x y‖ₑ ≤
      ENNReal.ofReal (∫ y : EuclideanSpace ℝ d, ‖Rd.radialKernel h y‖) := by
  have hint : Integrable ((fourierEigenbasis d).multiplierKernel (fun m => ‖latticeVec m‖) h k x)
      volume :=
    (multiplierKernelBCF hh k x).integrable volume
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hint]
  exact ENNReal.ofReal_le_ofReal (integral_norm_multiplierKernel_fourierEigenbasis_le hs hh k x)

/-- **The kernel bound of the Fourier basis**: with the frequencies `|m|`, for every smooth
compactly supported real `h` the row integrals `∫ |K_{h,k}(x, y)| dy` are bounded by
`‖𝓕⁻¹[h(|·|²)]‖_{L_1(ℝ^d)} < ∞`, uniformly in `k` and `x`
(`Torus.lintegral_enorm_multiplierKernel_fourierEigenbasis_le`). -/
theorem kernelBound_fourierEigenbasis :
    (fourierEigenbasis d).KernelBound (fun m => ‖latticeVec m‖) where
  bound h hs hh := ⟨ENNReal.ofReal (∫ y : EuclideanSpace ℝ d, ‖Rd.radialKernel h y‖),
    ENNReal.ofReal_ne_top,
    fun k x => lintegral_enorm_multiplierKernel_fourierEigenbasis_le hs hh k x⟩

/-! ### Consequences on `L_p(𝕋^d)` -/

/-- **The smooth radial Fourier multipliers are bounded on `L_p(𝕋^d)` uniformly in the scale**:
for smooth compactly supported real `h`, every `k ∈ ℕ` and every `1 ≤ p ≤ ∞`, the multiplier
`T_{h,k}`, which multiplies the Fourier coefficient `f̂(m)` by `h(|m|²/4^k)`, has norm
`‖T_{h,k}‖_{L_p → L_p} ≤ ‖Φ‖_1` with `Φ = 𝓕⁻¹[h(|·|²)]`
(`ContinuousSpectralBasis.norm_multiplier_le`). -/
theorem norm_multiplier_fourierEigenbasis_le {h : ℝ → ℝ}
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (hh : HasCompactSupport h) (k : ℕ) :
    ‖(fourierEigenbasis d).multiplier (p := p) (fun m => ‖latticeVec m‖) h k‖ ≤
      ∫ y : EuclideanSpace ℝ d, ‖Rd.radialKernel h y‖ := by
  have h1 := ContinuousSpectralBasis.norm_multiplier_le (p := p)
    (frequencyBound_fourierEigenbasis (d := d)) hh ENNReal.ofReal_ne_top
    fun x => lintegral_enorm_multiplierKernel_fourierEigenbasis_le hs hh k x
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)] at h1

/-- **The smooth radial means converge in `L_p(𝕋^d)`**, `1 ≤ p < ∞`: `T_{η,k} f → f` for every
`f ∈ L_p(𝕋^d)`, where `T_{η,k}` multiplies `f̂(m)` by `η(|m|²/4^k)` for the spectral cut-off `η`
(`ContinuousSpectralBasis.KernelBound.tendsto_multiplier_spectralCutoff` with
`Torus.kernelBound_fourierEigenbasis`). -/
theorem tendsto_multiplier_spectralCutoff_fourierEigenbasis (hp : p ≠ ∞)
    (f : Lp ℂ p (volume : Measure (UnitAddTorus d))) :
    Tendsto (fun k => (fourierEigenbasis d).multiplier (fun m => ‖latticeVec m‖)
      ContinuousSpectralBasis.spectralCutoff k f) atTop (𝓝 f) :=
  kernelBound_fourierEigenbasis.tendsto_multiplier_spectralCutoff
    frequencyBound_fourierEigenbasis hp f

/-- **Besov spaces on the torus by smooth radial dyadic blocks**: for `1 ≤ p ≤ ∞`, `s > 0` and
`1 ≤ q ≤ ∞`, `f ∈ B^s_{p,q}(𝕋^d)` iff
`‖T_{η,d} f‖_p + ‖(2^(ks) ‖T_{η,k+d+1} f - T_{η,k+d} f‖_p)_k‖_{ℓ_q} < ∞`, where `d` is the
dimension and `T_{η,k}` multiplies `f̂(m)` by `η(|m|²/4^k)` for the spectral cut-off `η`. This is
`ContinuousSpectralBasis.memBesov_iff_dyadicBlocks` for the Fourier basis
(`Torus.basisScheme_fourierEigenbasis`), with the kernel bound
(`Torus.kernelBound_fourierEigenbasis`), the frequencies `|m|` with the constant `max(1, d)`
(`Torus.frequencyBound_fourierEigenbasis`) and `k₀ = d`, since `max(1, d) ≤ 2^d`. -/
theorem memBesov_iff_spectralCutoffBlocks {s : ℝ} (hs : 0 < s) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {f : Lp ℂ p (volume : Measure (UnitAddTorus d))} :
    (trigScheme d).MemBesov p s q f ↔
      ‖(fourierEigenbasis d).multiplier (fun m => ‖latticeVec m‖)
          ContinuousSpectralBasis.spectralCutoff (Fintype.card d) f‖ₑ +
        ENNReal.lqNorm q (fun k => ENNReal.dyadicWeight s k *
          ‖(fourierEigenbasis d).multiplier (fun m => ‖latticeVec m‖)
              ContinuousSpectralBasis.spectralCutoff (k + Fintype.card d + 1) f -
            (fourierEigenbasis d).multiplier (fun m => ‖latticeVec m‖)
              ContinuousSpectralBasis.spectralCutoff (k + Fintype.card d) f‖ₑ) < ∞ := by
  rw [← basisScheme_fourierEigenbasis]
  refine ContinuousSpectralBasis.memBesov_iff_dyadicBlocks kernelBound_fourierEigenbasis
    frequencyBound_fourierEigenbasis (max_le (one_le_pow₀ one_le_two) ?_) hs hq
  exact_mod_cast Nat.lt_two_pow_self.le

end Torus
