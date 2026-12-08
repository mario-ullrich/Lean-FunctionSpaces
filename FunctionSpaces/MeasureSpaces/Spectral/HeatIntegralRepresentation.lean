/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/
module

public import FunctionSpaces.MeasureSpaces.Spectral.DaviesGaffney
public import FunctionSpaces.Analysis.Fourier.DampedFourierInversion

/-!
# The heat integral representation of spectral multipliers and the kernel bound

Let `(e_i)` be a continuous spectral basis of `L_2(μ)` with frequencies `ν` comparable to the
levels, heat semigroup `e^(-zL)` and heat kernel `p_t(x, y)`
(`FunctionSpaces.MeasureSpaces.Spectral.HeatSemigroup`). For a smooth compactly supported real
`h` let `G(τ) = h(τ) e^τ` be its damped symbol (`Rd.expMulSchwartz`), a Schwartz function. At the
scale `k` put `σ = 4^(-k)/2` and `w(ξ) = σ (1 - 4πiξ)`, so that `Re w(ξ) = σ` and
`h(ν²/4^k) = ∫ 𝓕G(ξ) e^(-σν²) e^(-w(ξ) ν²) dξ` (`Rd.ofReal_two_mul_eq_integral_fourier_expMul`).

* **The representation** (`ContinuousSpectralBasis.multiplierBCF_toLp_apply_eq_integral`): for
  a bounded continuous `φ` and a point `x`,

  `T_{h,k} φ(x) = ∫ 𝓕G(ξ) ⟨e^(-w(ξ)L) φ, p_σ(·, x)⟩ dξ`,

  with the heat form (`ContinuousSpectralBasis.heatForm`). The coefficients of `p_σ(·, x)` are
  `e^(-σν_i²) conj(ẽ_i(x))`, and the sum over `i` and the integral over `ξ` are exchanged by
  Mathlib's `MeasureTheory.integral_tsum_of_summable_integral_norm`, the index set being countable
  (`SpectralScheme.countable_index`).
* **The uniform bound** (`ContinuousSpectralBasis.norm_multiplierBCF_toLp_apply_le`): under the
  Davies–Gaffney estimate and the tail bound of order `n`
  (`FunctionSpaces.MeasureSpaces.Spectral.DaviesGaffney`), `|T_{h,k} φ(x)| ≤ C_h ‖φ‖_∞` with
  `C_h = K ∫ |𝓕G(ξ)| |1 - 4πiξ|^n dξ` independent of `k` and `x`. The heat form is the pairing
  of `e^(-conj(w) L) p_σ(·, x)` with `φ` (`ContinuousSpectralBasis.adjoint_heatSemigroup`),
  bounded by `‖φ‖_∞ K (|w|/σ)^n` through the `L_1` bound
  (`ContinuousSpectralBasis.lintegral_enorm_heatSemigroup_heatSection_le`), and
  `|w(ξ)|/σ = |1 - 4πiξ|`.
* **The core theorem** (`ContinuousSpectralBasis.kernelBound_of_daviesGaffney_of_heatTailBound`):
  frequencies comparable to the levels, the local Weyl bound, the Davies–Gaffney estimate and the
  tail bound give the kernel bound (`ContinuousSpectralBasis.KernelBound`), by duality with
  bounded continuous functions
  (`BoundedContinuousFunction.integral_norm_le_of_norm_integral_mul_le`). The local Weyl bound
  enters only through the heat trace bound `∑_i e^(-t ν_i²) ‖ẽ_i‖_∞² < ∞` for `0 < t ≤ 1`
  (`ContinuousSpectralBasis.kernelBound_of_summable_of_daviesGaffney_of_heatTailBound`).

This is the route of Coulhon–Kerkyacharian–Petrushev (J. Fourier Anal. Appl. 18 (2012),
Section 3) in `L_2` form, with the Phragmén–Lindelöf principle of Coulhon–Sikora (Proposition 2.2)
in place of pointwise complex-time bounds of the heat kernel.
-/

@[expose] public section

open MeasureTheory Filter Metric Complex ComplexConjugate
open scoped ENNReal InnerProductSpace FourierTransform Real BoundedContinuousFunction

/-! ### Pairing with bounded continuous functions -/

namespace BoundedContinuousFunction

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ]

/-- **Pairing an `L_2` class with a bounded continuous function**: if `∫ |Ψ| dμ ≤ A`, then
`|⟨Ψ, φ⟩| ≤ ‖φ‖_∞ A` (Mathlib's `MeasureTheory.L2.inner_def` and
`MeasureTheory.eNorm_integral_le_lintegral_eNorm`). -/
theorem norm_inner_toLp_le_of_lintegral_le (Ψ : Lp ℂ 2 μ) (φ : M →ᵇ ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hΨ : ∫⁻ y, ‖Ψ y‖ₑ ∂μ ≤ ENNReal.ofReal A) :
    ‖⟪Ψ, BoundedContinuousFunction.toLp (E := ℂ) 2 μ ℂ φ⟫_ℂ‖ ≤ ‖φ‖ * A := by
  have h1 : ‖⟪Ψ, BoundedContinuousFunction.toLp (E := ℂ) 2 μ ℂ φ⟫_ℂ‖ₑ ≤
      ‖φ‖ₑ * ∫⁻ y, ‖Ψ y‖ₑ ∂μ := by
    rw [L2.inner_def, ← lintegral_const_mul' _ _ eNorm_ne_top]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
    filter_upwards [BoundedContinuousFunction.coeFn_toLp (E := ℂ) 2 μ ℂ φ] with y hy
    rw [hy, RCLike.inner_apply', ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, Complex.norm_conj, mul_comm]
    exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm y) (norm_nonneg _)
  have h2 : ‖⟪Ψ, BoundedContinuousFunction.toLp (E := ℂ) 2 μ ℂ φ⟫_ℂ‖ₑ ≤
      ENNReal.ofReal (‖φ‖ * A) := by
    refine h1.trans ?_
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
    gcongr
  rw [← ofReal_norm] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2

end BoundedContinuousFunction

/-! ### The complex times `w(ξ) = σ (1 - 4πiξ)` -/

namespace Complex

/-- `Re(σ (1 - 4πiξ)) = σ`. -/
theorem re_ofReal_mul_one_sub_four_pi_mul_I (σ ξ : ℝ) :
    ((σ : ℂ) * (1 - 4 * π * ξ * I)).re = σ := by
  simp [Complex.mul_re]

/-- `|σ (1 - 4πiξ)| = σ |1 - 4πiξ|` for `σ ≥ 0`. -/
theorem norm_ofReal_mul_one_sub_four_pi_mul_I {σ : ℝ} (hσ : 0 ≤ σ) (ξ : ℝ) :
    ‖(σ : ℂ) * (1 - 4 * π * ξ * I)‖ = σ * ‖(1 : ℂ) - 4 * π * ξ * I‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ]

end Complex

namespace ContinuousSpectralBasis

/-! ### The representation -/

section Representation

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
variable {ι : Type*} {μ : Measure M} [IsFiniteMeasure μ] (B : ContinuousSpectralBasis ι μ)
variable {ν : ι → ℝ} {c : ℝ} {h : ℝ → ℝ}

/-- The coefficient of the class in `L_2` of a bounded continuous `φ` is the coefficient
functional on `L_1` at its class in `L_1`: both are `∫ conj(ẽ_i) φ dμ`
(`ContinuousSpectralBasis.spectralCoeff_two`, `ContinuousSpectralBasis.spectralCoeff_toLp`). -/
theorem repr_toLp_eq_spectralCoeffL1_toLp (φ : M →ᵇ ℂ) (i : ι) :
    B.basis.repr (BoundedContinuousFunction.toLp (E := ℂ) 2 μ ℂ φ) i =
      B.spectralCoeffL1 i (BoundedContinuousFunction.toLp (E := ℂ) 1 μ ℂ φ) := by
  rw [← B.spectralCoeff_two, B.spectralCoeff_toLp, B.spectralCoeffL1_apply]
  refine integral_congr_ae ?_
  filter_upwards [BoundedContinuousFunction.coeFn_toLp (E := ℂ) 1 μ ℂ φ] with y hy
  rw [hy]

variable {B} in
/-- **The multiplier as a series**: for compactly supported `h` and frequencies comparable to the
levels, `T_{h,k} f(x) = ∑_i h(ν_i²/4^k) ⟨ẽ_i, f⟩ ẽ_i(x)`, a series with finitely many nonzero
terms (`ContinuousSpectralBasis.multiplierBCF_apply_eq_sum`, Mathlib's `tsum_eq_sum`). -/
theorem multiplierBCF_apply_eq_tsum (hν : B.FrequencyBound ν c) (hh : HasCompactSupport h)
    (k : ℕ) (f : Lp ℂ 1 μ) (x : M) :
    B.multiplierBCF ν h k f x =
      ∑' i, ((h (ν i ^ 2 / 4 ^ k) : ℝ) : ℂ) * B.spectralCoeffL1 i f * B.basisFun i x := by
  obtain ⟨n, hn⟩ := (hν.eventually_support_subset hh k).exists
  rw [multiplierBCF_apply_eq_sum hn, tsum_eq_sum (s := B.spectralLevelSet n) fun i hi => ?_]
  · simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      mul_assoc]
  · have h0 : h (ν i ^ 2 / 4 ^ k) = 0 := by
      by_contra h0
      exact hi (hn (Function.mem_support.2 h0))
    rw [h0, Complex.ofReal_zero, zero_mul, zero_mul]

/-- The norm of the integrand of one term of the representation is at most
`|𝓕G(ξ)| |a| |b|` for `σ ≥ 0`, since `|e^(-σ(1 - 4πiξ)s²)| ≤ 1` (`norm_cexp_neg_mul_sq_le_one`). -/
theorem norm_fourier_expMul_mul_cexp_le (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h)
    (hh : HasCompactSupport h) {σ : ℝ} (hσ : 0 ≤ σ) (s : ℝ) (a b : ℂ) (ξ : ℝ) :
    ‖𝓕 (Rd.expMulSchwartz hs hh) ξ * (cexp (-((σ : ℂ) * (1 - 4 * π * ξ * I)) * (s : ℂ) ^ 2) *
      a * b)‖ ≤ ‖𝓕 (Rd.expMulSchwartz hs hh) ξ‖ * (‖a‖ * ‖b‖) := by
  rw [norm_mul, norm_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity)
    (norm_cexp_neg_mul_sq_le_one (by rw [Complex.re_ofReal_mul_one_sub_four_pi_mul_I]; exact hσ)
      s)) (norm_nonneg _)

/-- The integrand of one term of the representation is integrable in `ξ` for `σ ≥ 0`: `𝓕G` is a
Schwartz function (Mathlib's `SchwartzMap.integrable`), and the integrand is at most
`|𝓕G(ξ)| |a| |b|` (`ContinuousSpectralBasis.norm_fourier_expMul_mul_cexp_le`). -/
theorem integrable_fourier_expMul_mul_cexp (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h)
    (hh : HasCompactSupport h) {σ : ℝ} (hσ : 0 ≤ σ) (s : ℝ) (a b : ℂ) :
    Integrable fun ξ : ℝ => 𝓕 (Rd.expMulSchwartz hs hh) ξ *
      (cexp (-((σ : ℂ) * (1 - 4 * π * ξ * I)) * (s : ℂ) ^ 2) * a * b) :=
  (((𝓕 (Rd.expMulSchwartz hs hh)).integrable (μ := volume)).norm.mul_const
    (‖a‖ * ‖b‖)).mono' ((𝓕 (Rd.expMulSchwartz hs hh)).continuous.mul
      (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ (norm_fourier_expMul_mul_cexp_le hs hh hσ s a b))

/-- **One term of the representation**: `∫ 𝓕G(ξ) e^(-σ(1 - 4πiξ)s²) a e^(-σs²) b dξ = h(2σs²) a b`
(`Rd.ofReal_two_mul_eq_integral_fourier_expMul` at `s²`). -/
theorem integral_fourier_expMul_mul_cexp (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h)
    (hh : HasCompactSupport h) (σ s : ℝ) (a b : ℂ) :
    ∫ ξ : ℝ, 𝓕 (Rd.expMulSchwartz hs hh) ξ *
      (cexp (-((σ : ℂ) * (1 - 4 * π * ξ * I)) * (s : ℂ) ^ 2) * a *
        (((Real.exp (-σ * s ^ 2) : ℝ) : ℂ) * b)) = (h (2 * σ * s ^ 2) : ℂ) * a * b := by
  rw [Rd.ofReal_two_mul_eq_integral_fourier_expMul hs hh σ (s ^ 2), mul_assoc,
    ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [Complex.ofReal_pow]
  ring

/-- The conjugated coefficients of the section: `conj(⟨e_i, p_σ(·, x)⟩) = e^(-σν_i²) ẽ_i(x)`
(`ContinuousSpectralBasis.repr_heatSection`). -/
theorem conj_repr_heatSection {σ : ℝ}
    (hsum : Summable fun i => Real.exp (-σ * ν i ^ 2) * ‖B.basisFun i‖ ^ 2) (x : M) (i : ι) :
    conj (B.basis.repr (B.heatSection ν σ x) i) =
      ((Real.exp (-σ * ν i ^ 2) : ℝ) : ℂ) * B.basisFun i x := by
  rw [B.repr_heatSection hsum x i, map_mul, Complex.conj_ofReal, Complex.conj_conj]

variable {B} in
/-- **The heat integral representation of a spectral multiplier**: for compactly supported smooth
real `h` with damped symbol `G` (`Rd.expMulSchwartz`), frequencies comparable to the levels, the
scale `k`, `σ = 4^(-k)/2` with the heat trace bound at `σ`, a bounded continuous `φ` and a point
`x`,

`T_{h,k} φ(x) = ∫ 𝓕G(ξ) ⟨e^(-σ(1 - 4πiξ) L) φ, p_σ(·, x)⟩ dξ`.

Both sides are `∑_i h(ν_i²/4^k) ⟨ẽ_i, φ⟩ ẽ_i(x)`: term by term by
`ContinuousSpectralBasis.integral_fourier_expMul_mul_cexp`, and the sum and the integral are
exchanged by Mathlib's `MeasureTheory.integral_tsum_of_summable_integral_norm`, with the summable
majorant `‖𝓕G‖_1 |⟨e_i, φ⟩| |⟨e_i, p_σ(·, x)⟩|` (`SpectralScheme.summable_norm_repr_mul`). -/
theorem multiplierBCF_toLp_apply_eq_integral (hν : B.FrequencyBound ν c)
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (hh : HasCompactSupport h) (k : ℕ) {σ : ℝ}
    (hσ : σ = ((4 : ℝ) ^ k)⁻¹ / 2)
    (hsum : Summable fun i => Real.exp (-σ * ν i ^ 2) * ‖B.basisFun i‖ ^ 2) (φ : M →ᵇ ℂ)
    (x : M) :
    B.multiplierBCF ν h k (BoundedContinuousFunction.toLp (E := ℂ) 1 μ ℂ φ) x =
      ∫ ξ : ℝ, 𝓕 (Rd.expMulSchwartz hs hh) ξ *
        B.heatForm ν ((σ : ℂ) * (1 - 4 * π * ξ * I))
          (BoundedContinuousFunction.toLp (E := ℂ) 2 μ ℂ φ) (B.heatSection ν σ x) := by
  have := B.countable_index
  have hσ0 : 0 ≤ σ := by rw [hσ]; positivity
  set f := BoundedContinuousFunction.toLp (E := ℂ) 2 μ ℂ φ
  set g := B.heatSection ν σ x
  have hint : ∀ i, Integrable fun ξ : ℝ => 𝓕 (Rd.expMulSchwartz hs hh) ξ *
      (cexp (-((σ : ℂ) * (1 - 4 * π * ξ * I)) * (ν i : ℂ) ^ 2) * B.basis.repr f i *
        conj (B.basis.repr g i)) := fun i =>
    integrable_fourier_expMul_mul_cexp hs hh hσ0 _ _ _
  have hI := ((𝓕 (Rd.expMulSchwartz hs hh)).integrable (μ := volume)).norm
  have hnorm : Summable fun i => ∫ ξ : ℝ, ‖𝓕 (Rd.expMulSchwartz hs hh) ξ *
      (cexp (-((σ : ℂ) * (1 - 4 * π * ξ * I)) * (ν i : ℂ) ^ 2) * B.basis.repr f i *
        conj (B.basis.repr g i))‖ := by
    refine ((B.summable_norm_repr_mul f g).mul_left (∫ ξ : ℝ,
      ‖𝓕 (Rd.expMulSchwartz hs hh) ξ‖)).of_nonneg_of_le (fun i => integral_nonneg fun _ =>
        norm_nonneg _) fun i => ?_
    rw [← integral_mul_const]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hI.mul_const _)
      (ae_of_all _ fun ξ => ?_)
    simpa only [Complex.norm_conj] using norm_fourier_expMul_mul_cexp_le hs hh hσ0 (ν i)
      (B.basis.repr f i) (conj (B.basis.repr g i)) ξ
  rw [multiplierBCF_apply_eq_tsum hν hh k]
  unfold heatForm
  simp_rw [← tsum_mul_left]
  rw [← integral_tsum_of_summable_integral_norm hint hnorm]
  refine tsum_congr fun i => ?_
  rw [B.conj_repr_heatSection hsum x i, integral_fourier_expMul_mul_cexp hs hh σ (ν i),
    B.repr_toLp_eq_spectralCoeffL1_toLp φ i, hσ]
  congr 4
  ring

end Representation

/-! ### The uniform bound and the kernel bound -/

section KernelBound

variable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [BorelSpace M]
variable {ι : Type*} {μ : Measure M} [IsFiniteMeasure μ] {B : ContinuousSpectralBasis ι μ}
variable {ν : ι → ℝ} {c : ℝ} {h : ℝ → ℝ} {n : ℕ} {C₁ c₁ C₂ c₂ : ℝ}

/-- **The heat form against a bounded continuous function**: if `Re z ≥ 0` and
`∫ |e^(-conj(z) L) g| dμ ≤ A`, then `|⟨e^(-zL) φ, g⟩| ≤ ‖φ‖_∞ A`. The heat form is
`⟨g, e^(-zL) φ⟩ = ⟨e^(-conj(z) L) g, φ⟩` (`ContinuousSpectralBasis.inner_heatSemigroup`,
`ContinuousSpectralBasis.adjoint_heatSemigroup`), and
`BoundedContinuousFunction.norm_inner_toLp_le_of_lintegral_le` applies. -/
theorem norm_heatForm_toLp_le {z : ℂ} (hz : 0 ≤ z.re) (hz' : 0 ≤ (conj z).re) (φ : M →ᵇ ℂ)
    (g : Lp ℂ 2 μ) {A : ℝ} (hA : 0 ≤ A)
    (hL1 : ∫⁻ y, ‖B.heatSemigroup ν (conj z) hz' g y‖ₑ ∂μ ≤ ENNReal.ofReal A) :
    ‖B.heatForm ν z (BoundedContinuousFunction.toLp (E := ℂ) 2 μ ℂ φ) g‖ ≤ ‖φ‖ * A := by
  rw [← B.inner_heatSemigroup ν hz, ← ContinuousLinearMap.adjoint_inner_left,
    B.adjoint_heatSemigroup ν hz hz']
  exact BoundedContinuousFunction.norm_inner_toLp_le_of_lintegral_le _ φ hA hL1

/-- **The uniform bound of the multipliers on bounded continuous functions**: under frequencies
comparable to the levels, the heat trace bound at every time `0 < t ≤ 1`, the Davies–Gaffney
estimate and the tail bound of order `n`, for every smooth compactly supported real `h` there is
`C_h ≥ 0` with `|T_{h,k} φ(x)| ≤ C_h ‖φ‖_∞` for every scale `k`, bounded continuous `φ` and
point `x`. In the representation (`ContinuousSpectralBasis.multiplierBCF_toLp_apply_eq_integral`)
the heat form at `w(ξ) = σ(1 - 4πiξ)` is at most `‖φ‖_∞ K |1 - 4πiξ|^n`
(`ContinuousSpectralBasis.norm_heatForm_toLp_le`,
`ContinuousSpectralBasis.lintegral_enorm_heatSemigroup_heatSection_le`), so
`C_h = K ∫ |𝓕G(ξ)| |1 - 4πiξ|^n dξ` (`Rd.integrable_norm_fourier_expMul_mul_norm_pow`). -/
theorem norm_multiplierBCF_toLp_apply_le (hν : B.FrequencyBound ν c)
    (hsum : ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable fun i => Real.exp (-t * ν i ^ 2) * ‖B.basisFun i‖ ^ 2)
    (hDG : B.DaviesGaffney ν C₁ c₁) (hT : B.HeatTailBound ν n C₂ c₂)
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (hh : HasCompactSupport h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (φ : M →ᵇ ℂ) (x : M),
      ‖B.multiplierBCF ν h k (BoundedContinuousFunction.toLp (E := ℂ) 1 μ ℂ φ) x‖ ≤ C * ‖φ‖ := by
  obtain ⟨K, hK0, hK⟩ := B.lintegral_enorm_heatSemigroup_heatSection_le hDG hT
  have hI := Rd.integrable_norm_fourier_expMul_mul_norm_pow hs hh n
  refine ⟨K * ∫ ξ : ℝ, ‖𝓕 (Rd.expMulSchwartz hs hh) ξ‖ * ‖(1 : ℂ) - 4 * π * ξ * I‖ ^ n,
    mul_nonneg hK0 (integral_nonneg fun _ => by positivity), fun k φ x => ?_⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = ((4 : ℝ) ^ k)⁻¹ / 2 := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hσ1 : σ ≤ 1 := by
    have : ((4 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    linarith
  rw [B.multiplierBCF_toLp_apply_eq_integral hν hs hh k hσ (hsum σ hσ0 hσ1) φ x]
  refine (norm_integral_le_of_norm_le (hI.mul_const (K * ‖φ‖)) (ae_of_all _ fun ξ => ?_)).trans
    (le_of_eq (by rw [integral_mul_const]; ring))
  have hre : ((σ : ℂ) * (1 - 4 * π * ξ * I)).re = σ :=
    Complex.re_ofReal_mul_one_sub_four_pi_mul_I σ ξ
  have hre' : (conj ((σ : ℂ) * (1 - 4 * π * ξ * I))).re = σ := by rw [Complex.conj_re, hre]
  have hq : ‖(σ : ℂ) * (1 - 4 * π * ξ * I)‖ / σ = ‖(1 : ℂ) - 4 * π * ξ * I‖ := by
    rw [Complex.norm_ofReal_mul_one_sub_four_pi_mul_I hσ0.le, mul_div_cancel_left₀ _ hσ0.ne']
  have hL1 := hK σ hσ0 hσ1 _ (hre'.symm ▸ hσ0.le) hre' x
  rw [Complex.norm_conj, hq] at hL1
  have hb := norm_heatForm_toLp_le (B := B) (hre.symm ▸ hσ0.le) (hre'.symm ▸ hσ0.le) φ
    (B.heatSection ν σ x) (by positivity) hL1
  rw [norm_mul]
  calc ‖𝓕 (Rd.expMulSchwartz hs hh) ξ‖ * ‖B.heatForm ν ((σ : ℂ) * (1 - 4 * π * ξ * I))
        (BoundedContinuousFunction.toLp (E := ℂ) 2 μ ℂ φ) (B.heatSection ν σ x)‖
      ≤ ‖𝓕 (Rd.expMulSchwartz hs hh) ξ‖ * (‖φ‖ * (K * ‖(1 : ℂ) - 4 * π * ξ * I‖ ^ n)) :=
        mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = ‖𝓕 (Rd.expMulSchwartz hs hh) ξ‖ * ‖(1 : ℂ) - 4 * π * ξ * I‖ ^ n * (K * ‖φ‖) := by ring

/-- **The core theorem with the heat trace bound**: frequencies comparable to the levels, the heat
trace bound `∑_i e^(-t ν_i²) ‖ẽ_i‖_∞² < ∞` for every `0 < t ≤ 1`, the Davies–Gaffney estimate and
the tail bound give the kernel bound. For a smooth compactly supported real `h`, the row integral of
the kernel is bounded by duality with bounded continuous functions
(`BoundedContinuousFunction.integral_norm_le_of_norm_integral_mul_le`), since
`∫ κ_{h,k}(x, y) φ(y) dμ(y) = T_{h,k} φ(x)` (`ContinuousSpectralBasis.multiplierBCF_apply`) and
`|T_{h,k} φ(x)| ≤ C_h ‖φ‖_∞` (`ContinuousSpectralBasis.norm_multiplierBCF_toLp_apply_le`). -/
theorem kernelBound_of_summable_of_daviesGaffney_of_heatTailBound (hν : B.FrequencyBound ν c)
    (hsum : ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable fun i => Real.exp (-t * ν i ^ 2) * ‖B.basisFun i‖ ^ 2)
    (hDG : B.DaviesGaffney ν C₁ c₁) (hT : B.HeatTailBound ν n C₂ c₂) : B.KernelBound ν where
  bound h hs hh := by
    obtain ⟨C, hC0, hC⟩ := norm_multiplierBCF_toLp_apply_le hν hsum hDG hT hs hh
    refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun k x => ?_⟩
    have hK : ⇑(B.multiplierKernelBCF ν h k x) = B.multiplierKernel ν h k x :=
      funext (B.multiplierKernelBCF_apply hν hh k x)
    have hint : Integrable (B.multiplierKernel ν h k x) μ := by
      rw [← hK]
      exact BoundedContinuousFunction.integrable μ _
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hint]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdual := (B.multiplierKernelBCF ν h k x).integral_norm_le_of_norm_integral_mul_le hC0
      fun φ => by
        have h1 : ∫ y, B.multiplierKernelBCF ν h k x y * φ y ∂μ =
            B.multiplierBCF ν h k (BoundedContinuousFunction.toLp (E := ℂ) 1 μ ℂ φ) x := by
          rw [B.multiplierBCF_apply hν hh]
          refine integral_congr_ae ?_
          filter_upwards [BoundedContinuousFunction.coeFn_toLp (E := ℂ) 1 μ ℂ φ] with y hy
          rw [hy, B.multiplierKernelBCF_apply hν hh]
        rw [h1]
        exact hC k φ x
    simpa only [hK] using hdual

/-- **Davies–Gaffney estimates and the tail bound give the kernel bound** (the core theorem):
frequencies comparable to the levels, the local Weyl bound of dimension `D`, the Davies–Gaffney
estimate and the tail bound of the heat kernel of order `n` give the kernel bound
(`ContinuousSpectralBasis.KernelBound`): for every smooth compactly supported real `h` the row
integrals `∫ |κ_{h,k}(x, y)| dμ(y)` are bounded uniformly in `k` and `x`. The local Weyl bound
gives the heat trace bound (`ContinuousSpectralBasis.summable_exp_neg_mul_norm_basisFun_sq`), and
`ContinuousSpectralBasis.kernelBound_of_summable_of_daviesGaffney_of_heatTailBound` applies. -/
theorem kernelBound_of_daviesGaffney_of_heatTailBound {D C_W : ℝ} (hν : B.FrequencyBound ν c)
    (hW : B.LocalWeylBound D C_W) (hDG : B.DaviesGaffney ν C₁ c₁)
    (hT : B.HeatTailBound ν n C₂ c₂) : B.KernelBound ν :=
  kernelBound_of_summable_of_daviesGaffney_of_heatTailBound hν
    (fun _ ht _ => summable_exp_neg_mul_norm_basisFun_sq hν hW ht) hDG hT

end KernelBound

end ContinuousSpectralBasis
