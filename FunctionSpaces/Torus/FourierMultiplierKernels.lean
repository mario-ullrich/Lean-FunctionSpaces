/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/
module

public import FunctionSpaces.MeasureSpaces.Spectral.SpectralBlocksLp
public import FunctionSpaces.MeasureSpaces.Spectral.SpectralJacksonBernstein
public import FunctionSpaces.Torus.FourierSpectralBasis
public import FunctionSpaces.Torus.EuclideanConvolutionIdentities
public import FunctionSpaces.Analysis.Fourier.RadialSymbolKernels
public import FunctionSpaces.Analysis.Lp.BoundedContinuous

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
  `κ_{h,k}(x, y) = ψ_{h,k}(x - y)` with the trigonometric polynomial
  `ψ_{h,k} = ∑_m h(|m|²/4^k) e_m` (`Torus.periodicRadialKernel`), since
  `e_m(x) conj(e_m(y)) = e_m(x - y)` (`Torus.mFourier_sub_apply`).
* **The Euclidean kernel** (`FunctionSpaces.Analysis.Fourier.RadialSymbolKernels`): the inverse
  Fourier transform `Φ = 𝓕⁻¹[h(|·|²)]` (`Rd.radialKernel`) is integrable, and its dilation
  `Φ_{2^k}(y) = 2^(kd) Φ(2^k y)` (`Rd.dilate`) has `𝓕Φ_{2^k}(ξ) = h(|ξ|²/4^k)`
  (`Rd.fourier_dilate_radialKernel`) and the same `L_1` norm (`Rd.integral_norm_dilate`).
* **The multipliers are convolutions** (`Torus.multiplier_fourierEigenbasis_eq_periodicEconvLp`,
  `Torus.multiplierBCF_fourierEigenbasis_toLp`): `T_{h,k} f = Φ_{2^k} ⋆ f`, since both operators
  multiply `e_m` by `h(|m|²/4^k)` (`Torus.periodicEconvLp_mFourierLp`). Hence
  `∫ κ_{h,k}(x, y) φ(y) dy = (Φ_{2^k} ⋆ φ)(x)` for continuous `φ`
  (`Torus.integral_multiplierKernel_fourierEigenbasis_mul_eq_periodicEconv`), which is at most
  `‖Φ‖_1 ‖φ‖_∞` in modulus (`Torus.norm_integral_multiplierKernel_fourierEigenbasis_mul_le`).
* **The kernel bound** (`Torus.kernelBound_fourierEigenbasis`): by duality with bounded continuous
  functions (`BoundedContinuousFunction.integral_norm_le_of_norm_integral_mul_le`, applied to the
  kernel as a bounded continuous function, `ContinuousSpectralBasis.multiplierKernelBCF`),
  `∫ |κ_{h,k}(x, y)| dy ≤ ‖Φ‖_1` for every `k` and `x`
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
  `|m|²`; the case `p = ∞` is included. In the form with one multiplier per block, the block is
  the multiplier `T_{φ,k+d+1}` of the dyadic bump `φ(v) = η(v) - η(4v)`
  (`ContinuousSpectralBasis.memBesov_iff_dyadicBumpBlocks`).
* **Besov spaces as interpolation spaces**
  (`Torus.periodic_memBesov_iff_memInclKMethod_spectralBesselPotential`,
  `Torus.periodic_memBesov_iff_memKMethod_spectralBesselPotential`): for `1 ≤ p ≤ ∞` and
  `0 < s < r`, `B^s_{p,q}(𝕋^d) = (L_p, J_r(L_p))_{s/r,q}` for the Bessel potential `J_r` of the
  Fourier basis, which multiplies `f̂(m)` by `w_r(|m|²) ≍ (1 + |m|²)^(-r/2)`: by the continuous
  K-method of `J_r` for `1 ≤ q ≤ ∞`, and by the range couple of `J_r` for `0 < q ≤ ∞`. On `L_2`
  the range of `J_r` is `H^r(𝕋^d)` (`Torus.range_spectralBesselPotential_fourierEigenbasis_two`),
  so for `p = 2` the couple is `(L_2, H^r)` of `Torus.periodic_memBesov_iff_memKMethod_sobolev`
  with an equivalent norm on `H^r`. New are the exponents `p ≠ 2`, including `p = ∞`.

Poisson summation would give `ψ_{h,k}(z) = ∑_{m ∈ ℤ^d} Φ_{2^k}(z + m)` and the kernel bound at
once, but Mathlib has it only on `ℝ`; the duality argument avoids it.
-/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Topology ComplexConjugate
open scoped ENNReal FourierTransform SchwartzMap TorusHaar BoundedContinuousFunction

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

/-- The **periodic kernel of the radial multiplier** `ψ_{h,k} = ∑_m h(|m|²/4^k) e_m`, a sum over
the finitely many `m ∈ ℤ^d` with `h(|m|²/4^k) ≠ 0` (as a `finsum`; it is `0` if there are
infinitely many). -/
noncomputable def periodicRadialKernel (h : ℝ → ℝ) (k : ℕ) (z : UnitAddTorus d) : ℂ :=
  ∑ᶠ m : d → ℤ, ((h (‖latticeVec m‖ ^ 2 / 4 ^ k) : ℝ) : ℂ) * mFourier m z

/-- **The kernel of the Fourier basis is a convolution kernel**: with the frequencies `|m|`,
`κ_{h,k}(x, y) = ψ_{h,k}(x - y)` for every real `h`, `k ∈ ℕ` and all points `x`, `y`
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
`∫ κ_{h,k}(x, y) φ(y) dy = (Φ_{2^k} ⋆ φ)(x)`
(`ContinuousSpectralBasis.multiplierBCF_apply`, `Torus.multiplierBCF_fourierEigenbasis_toLp`). -/
theorem integral_multiplierKernel_fourierEigenbasis_mul_eq_periodicEconv {h : ℝ → ℝ}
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
real `h`, `|∫ κ_{h,k}(x, y) φ(y) dy| ≤ ‖Φ‖_1 ‖φ‖_∞` for every bounded continuous `φ`, every `k` and
every point `x`, since `‖Φ_{2^k} ⋆ φ‖_∞ ≤ ‖Φ_{2^k}‖_1 ‖φ‖_∞` (`Torus.norm_periodicEconv_le`) and
`‖Φ_{2^k}‖_1 = ‖Φ‖_1` (`Rd.integral_norm_dilate`). -/
theorem norm_integral_multiplierKernel_fourierEigenbasis_mul_le {h : ℝ → ℝ}
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (hh : HasCompactSupport h) (k : ℕ)
    (φ : UnitAddTorus d →ᵇ ℂ) (x : UnitAddTorus d) :
    ‖∫ y, (fourierEigenbasis d).multiplierKernel (fun m => ‖latticeVec m‖) h k x y * φ y‖ ≤
      (∫ y : EuclideanSpace ℝ d, ‖Rd.radialKernel h y‖) * ‖φ‖ := by
  rw [integral_multiplierKernel_fourierEigenbasis_mul_eq_periodicEconv hs hh,
    ← Rd.integral_norm_dilate (Rd.integrable_radialKernel hs hh) (pow_pos two_pos k)]
  exact norm_periodicEconv_le (Rd.integrable_dilate (Rd.integrable_radialKernel hs hh)
    (pow_ne_zero k two_ne_zero)) φ x

/-! ### The kernel bound -/

/-- **The row integrals of the kernel are bounded by `‖Φ‖_1`**: for smooth compactly supported
real `h`, `∫ |κ_{h,k}(x, y)| dy ≤ ‖Φ‖_1` for every `k` and every point `x`, by duality
(`BoundedContinuousFunction.integral_norm_le_of_norm_integral_mul_le`) with the bound of
`Torus.norm_integral_multiplierKernel_fourierEigenbasis_mul_le`; the kernel is bounded and
continuous in `y` (`ContinuousSpectralBasis.multiplierKernelBCF_apply`). -/
theorem integral_norm_multiplierKernel_fourierEigenbasis_le {h : ℝ → ℝ}
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (hh : HasCompactSupport h) (k : ℕ)
    (x : UnitAddTorus d) :
    ∫ y, ‖(fourierEigenbasis d).multiplierKernel (fun m => ‖latticeVec m‖) h k x y‖ ≤
      ∫ y : EuclideanSpace ℝ d, ‖Rd.radialKernel h y‖ := by
  have hK := (fourierEigenbasis d).multiplierKernelBCF_apply frequencyBound_fourierEigenbasis hh k x
  simpa only [hK] using ((fourierEigenbasis d).multiplierKernelBCF (fun m => ‖latticeVec m‖) h k
    x).integral_norm_le_of_norm_integral_mul_le (integral_nonneg fun _ => norm_nonneg _)
    fun φ => by
      simpa only [hK] using norm_integral_multiplierKernel_fourierEigenbasis_mul_le hs hh k φ x

/-- The row integrals of the kernel in `[0, ∞]`: `∫ |κ_{h,k}(x, y)| dy ≤ ‖Φ‖_1`
(`Torus.integral_norm_multiplierKernel_fourierEigenbasis_le`; the kernel is integrable in `y`,
being bounded and continuous). -/
theorem lintegral_enorm_multiplierKernel_fourierEigenbasis_le {h : ℝ → ℝ}
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (hh : HasCompactSupport h) (k : ℕ)
    (x : UnitAddTorus d) :
    ∫⁻ y, ‖(fourierEigenbasis d).multiplierKernel (fun m => ‖latticeVec m‖) h k x y‖ₑ ≤
      ENNReal.ofReal (∫ y : EuclideanSpace ℝ d, ‖Rd.radialKernel h y‖) := by
  have hint : Integrable ((fourierEigenbasis d).multiplierKernel (fun m => ‖latticeVec m‖) h k x)
      volume := by
    have hK : ⇑((fourierEigenbasis d).multiplierKernelBCF (fun m => ‖latticeVec m‖) h k x) =
        (fourierEigenbasis d).multiplierKernel (fun m => ‖latticeVec m‖) h k x :=
      funext ((fourierEigenbasis d).multiplierKernelBCF_apply frequencyBound_fourierEigenbasis hh
        k x)
    rw [← hK]
    exact BoundedContinuousFunction.integrable volume _
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hint]
  exact ENNReal.ofReal_le_ofReal (integral_norm_multiplierKernel_fourierEigenbasis_le hs hh k x)

/-- **The kernel bound of the Fourier basis**: with the frequencies `|m|`, for every smooth
compactly supported real `h` the row integrals `∫ |κ_{h,k}(x, y)| dy` are bounded by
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

/-! ### Besov spaces as interpolation spaces of `L_p` and `J_r(L_p)` -/

/-- **On `L_2` the Bessel potential of the Fourier basis has the range `H^r(𝕋^d)`**: for `r > 0`,
the range of the Bessel potential `J_r` of the Fourier basis with the frequencies `|m|` on
`L_2(𝕋^d)`, which multiplies `f̂(m)` by `w_r(|m|²) ≍ (1 + |m|²)^(-r/2)`, is the Sobolev space
`H^r(𝕋^d)` of `Torus.periodicSobolevSpace`, defined with the equivalent weight
`(1 + deg m)^(-r)` (`ContinuousSpectralBasis.range_spectralBesselPotential_two`). -/
theorem range_spectralBesselPotential_fourierEigenbasis_two {r : ℝ} (hr : 0 < r) :
    Set.range ((fourierEigenbasis d).spectralBesselPotential (p := 2)
      (fun m => ‖latticeVec m‖) r) = Set.range (periodicSobolevSpace (d := d) r hr).incl :=
  ContinuousSpectralBasis.range_spectralBesselPotential_two frequencyBound_fourierEigenbasis hr

/-- **Besov spaces on the torus as interpolation spaces of `L_p` and `J_r(L_p)`**: for
`1 ≤ p ≤ ∞`, `0 < s < r` and `1 ≤ q ≤ ∞`, `f ∈ L_p(𝕋^d)` lies in `B^s_{p,q}(𝕋^d)` iff it lies in
the real interpolation space `(L_p, J_r(L_p))_{s/r,q}` of the continuous K-method with
`K(t, f) = inf_g (‖f - J_r g‖_p + t ‖g‖_p)`. Here `J_r` is the Bessel potential of the Fourier
basis with the frequencies `|m|` (`ContinuousSpectralBasis.spectralBesselPotential`), which
multiplies `f̂(m)` by `w_r(|m|²) ≍ (1 + |m|²)^(-r/2)`. This is
`ContinuousSpectralBasis.KernelBound.memBesov_iff_memInclKMethod_spectralBesselPotential` with the
kernel bound of the torus (`Torus.kernelBound_fourierEigenbasis`). -/
theorem periodic_memBesov_iff_memInclKMethod_spectralBesselPotential {r s : ℝ} (hs : 0 < s)
    (hsr : s < r) {q : ℝ≥0∞} (hq : 1 ≤ q) {f : Lp ℂ p (volume : Measure (UnitAddTorus d))} :
    (trigScheme d).MemBesov p s q f ↔
      ApproximationScheme.MemInclKMethod (((fourierEigenbasis d).spectralBesselPotential (p := p)
        (fun m => ‖latticeVec m‖) r).restrictScalars ℝ) (s / r) q f := by
  rw [← basisScheme_fourierEigenbasis]
  exact kernelBound_fourierEigenbasis.memBesov_iff_memInclKMethod_spectralBesselPotential
    frequencyBound_fourierEigenbasis hs hsr hq

/-- **Besov spaces on the torus as interpolation spaces of `L_p` and `J_r(L_p)`, every fine
index**: for `1 ≤ p ≤ ∞`, `0 < s < r` and `0 < q ≤ ∞`, `f ∈ L_p(𝕋^d)` lies in `B^s_{p,q}(𝕋^d)`
iff it lies in the real interpolation space of the quasi-normed couple `(‖f‖_p, ‖f‖_p + Y_r(f))`,
`Y_r(f) = inf {‖g‖_p : J_r g = f}`, the range couple of the Bessel potential `J_r` of the Fourier
basis with the frequencies `|m|` (`InterpCouple.rangeCouple`). This is
`ContinuousSpectralBasis.KernelBound.memBesov_iff_memKMethod_spectralBesselPotential` with the
kernel bound of the torus (`Torus.kernelBound_fourierEigenbasis`). For `p = 2` the range of `J_r`
is `H^r(𝕋^d)` (`Torus.range_spectralBesselPotential_fourierEigenbasis_two`), and the statement
describes the space of `Torus.periodic_memBesov_iff_memKMethod_sobolev` with an equivalent norm
on `H^r(𝕋^d)`. -/
theorem periodic_memBesov_iff_memKMethod_spectralBesselPotential {r s : ℝ} (hs : 0 < s)
    (hsr : s < r) {q : ℝ≥0∞} (hq : q ≠ 0) {f : Lp ℂ p (volume : Measure (UnitAddTorus d))} :
    (trigScheme d).MemBesov p s q f ↔
      (InterpCouple.rangeCouple (((fourierEigenbasis d).spectralBesselPotential (p := p)
        (fun m => ‖latticeVec m‖) r).restrictScalars ℝ)).MemKMethod (s / r) q f := by
  rw [← basisScheme_fourierEigenbasis]
  exact kernelBound_fourierEigenbasis.memBesov_iff_memKMethod_spectralBesselPotential
    frequencyBound_fourierEigenbasis hs hsr hq

end Torus
