/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/
module

public import FunctionSpaces.MeasureSpaces.Spectral.HeatIntegralRepresentation
public import FunctionSpaces.MeasureSpaces.Spectral.SpectralBlocksLp
public import FunctionSpaces.MeasureSpaces.Spectral.SpectralJacksonBernstein
public import FunctionSpaces.MeasureSpaces.Spectral.SpectralNikolskii
public import FunctionSpaces.MeasureSpaces.Metric.BallDoubling

/-!
# Gaussian bounds of the heat kernel give the kernel bound

Let `(e_i)` be a continuous spectral basis of `L_2(μ)` on a pseudo-metric space `M` with a finite
Borel measure `μ`, with bounded continuous representatives `ẽ_i`, levels `λ(i)`, frequencies `ν_i`
comparable to the levels (`ContinuousSpectralBasis.FrequencyBound`), and heat kernel
`p_t(x, y) = ∑_i e^(-t ν_i²) ẽ_i(x) conj(ẽ_i(y))` (`ContinuousSpectralBasis.heatKernel`).

* **The Gaussian upper bound** (`ContinuousSpectralBasis.GaussianBound`): for `0 < t ≤ 1` the
  diagonal series `∑_i e^(-t ν_i²) |ẽ_i(x)|²` converges and
  `|p_t(x, y)| (μ(B(x, √t)) μ(B(y, √t)))^(1/2) ≤ C e^(-c ρ(x, y)²/t)`.
* **The local Weyl bound** follows from the diagonal alone: if `μ(B(x, r)) ≥ c₁ r^D` for
  `0 < r ≤ 1`, then `∑_{λ(i) < n} |ẽ_i(x)|² ≤ C_W n^D`
  (`ContinuousSpectralBasis.GaussianBound.localWeylBound_of_le_measureReal_ball`), at the time
  `t = (c₀ n)^(-2)`, where `e^(-t ν_i²) ≥ e^(-1)` on the levels `< n`
  (`ContinuousSpectralBasis.sum_norm_basisFun_sq_le_exp_mul_tsum`). On a doubling space the
  volume lower bound holds with `D = log₂ A`
  (`ContinuousSpectralBasis.GaussianBound.exists_localWeylBound`).
* **The one-sided form** `|p_t(x, y)| μ(B(x, √t)) ≤ C₁ e^(-c ρ(x, y)²/(2t))`
  (`ContinuousSpectralBasis.GaussianBound.norm_heatKernel_mul_measureReal_ball_le`): the ratio of
  the volumes of balls with different centres is at most `(2(1 + ρ/√t))^n`, absorbed by half of
  the Gaussian.
* **The tail bound** with rate `c/2`
  (`ContinuousSpectralBasis.GaussianBound.heatTailBound`) and **the Davies–Gaffney estimate**
  with rate `c/4` (`ContinuousSpectralBasis.GaussianBound.daviesGaffney`): the Gaussian
  integrals over the complements of balls (`MeasureTheory.setLIntegral_compl_ball_le_of_mul_le_exp`)
  bound `∫_{ρ(x, y) ≥ r} |p_t(x, y)| dμ(y)` and `∫_{ρ(x, a) ≥ r} |p_t(a, x)|² dμ(a)`, and Schur's
  test (`MeasureTheory.eLpNorm_integral_mul_le_of_schur`) for the kernel
  `1_V(x) p_t(x, y) 1_U(y)` gives the Davies–Gaffney estimate
  (`ContinuousSpectralBasis.daviesGaffney_of_setLIntegral_compl_ball_le`).
* **Power volumes without doubling** (`ContinuousSpectralBasis.PowerGaussianBound`, the
  hypotheses of Mhaskar, arXiv:1612.02368, Definition 1, for a real dimension `q`):
  `|p_t(x, y)| t^(q/2) ≤ C e^(-c ρ²/t)` for `0 < t ≤ 1` gives the local Weyl bound of dimension
  `q` (`ContinuousSpectralBasis.PowerGaussianBound.localWeylBound`), and with
  `μ(B(x, r)) ≤ κ r^q` the tail bound of order `⌈q⌉` with rate `c`
  (`ContinuousSpectralBasis.PowerGaussianBound.heatTailBound_of_measureReal_ball_le`) and the
  Davies–Gaffney estimate with rate `c/2`
  (`ContinuousSpectralBasis.PowerGaussianBound.daviesGaffney_of_measureReal_ball_le`).
* **The kernel bound** (`ContinuousSpectralBasis.GaussianBound.kernelBound`): doubling, the
  Gaussian bound and the frequency bound give `ContinuousSpectralBasis.KernelBound`, through the
  core theorem `ContinuousSpectralBasis.kernelBound_of_daviesGaffney_of_heatTailBound`; for power
  volumes `ContinuousSpectralBasis.PowerGaussianBound.kernelBound_of_measureReal_ball_le`. Hence
  the theorems of the diffusion polynomials in `L_p` hold under these hypotheses, for instance
  the uniform bounds of the multipliers
  (`ContinuousSpectralBasis.GaussianBound.exists_norm_multiplier_le_of_ballDoubling`), the
  Nikolskii property of dimension `log₂ A`
  (`ContinuousSpectralBasis.GaussianBound.hasNikolskii_basisScheme_of_ballDoubling`), the Besov
  spaces as interpolation spaces
  (`ContinuousSpectralBasis.GaussianBound.memBesov_iff_memInclKMethod_of_ballDoubling`) and by
  smooth dyadic blocks
  (`ContinuousSpectralBasis.GaussianBound.memBesov_iff_dyadicBumpBlocks_of_ballDoubling`).

## References

* T. Coulhon, G. Kerkyacharian, P. Petrushev, *Heat kernel generated frames in the setting of
  Dirichlet spaces*, J. Fourier Anal. Appl. 18 (2012), (1.4), (2.2), Proposition 2.1,
  Theorem 3.4 with (2.10), Definition 6.1.
* T. Coulhon, A. Sikora, *Gaussian heat kernel upper bounds via the Phragmén–Lindelöf theorem*,
  Proc. Lond. Math. Soc. 96 (2008), Section 3.
* H. N. Mhaskar, *Approximate quadrature measures on data-defined spaces*, arXiv:1612.02368,
  Definition 1.
-/

@[expose] public section

open MeasureTheory Metric Set ComplexConjugate
open scoped ENNReal NNReal InnerProductSpace

/-- `-c ρ²/t = -c (ρ/√t)²` for `t ≥ 0` (`Real.sq_sqrt`). -/
theorem neg_mul_sq_div_eq_neg_mul_div_sqrt_sq (c ρ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    -c * ρ ^ 2 / t = -c * (ρ / √t) ^ 2 := by
  rw [div_pow, Real.sq_sqrt ht]
  ring

/-- The time `t = (c₀ n)^(-2)` of the local Weyl bound lies in `(0, 1]` for `c₀ ≥ 1`, `n ≥ 1`. -/
theorem inv_mul_natCast_sq_mem_Ioc {c₀ : ℝ} (hc₀ : 1 ≤ c₀) {n : ℕ} (hn : 1 ≤ n) :
    0 < (c₀ * n)⁻¹ ^ 2 ∧ (c₀ * n)⁻¹ ^ 2 ≤ 1 := by
  have h1 : 1 ≤ c₀ * n := one_le_mul_of_one_le_of_one_le hc₀ (by exact_mod_cast hn)
  exact ⟨by positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h1)⟩

/-- `x^q ≤ x^⌈q⌉₊` for `x ≥ 1` and real `q`, since `q ≤ ⌈q⌉₊` (Mathlib's
`Real.rpow_le_rpow_of_exponent_le`, `Nat.le_ceil`). -/
theorem rpow_le_pow_ceil {x : ℝ} (hx : 1 ≤ x) (q : ℝ) : x ^ q ≤ x ^ ⌈q⌉₊ := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hx (Nat.le_ceil q)

/-- **Power volumes at the radii `(j + 1) √t`**:
`κ ((j + 1) √t)^q ≤ max(κ, 0) (√t)^q (j + 1)^⌈q⌉₊` for real `κ`, `q`, `t` and `j ∈ ℕ` (Mathlib's
`Real.mul_rpow`, `rpow_le_pow_ceil`). -/
theorem mul_natCast_add_one_mul_sqrt_rpow_le (κ q t : ℝ) (j : ℕ) :
    κ * (((j : ℝ) + 1) * √t) ^ q ≤ max κ 0 * √t ^ q * ((j : ℝ) + 1) ^ ⌈q⌉₊ := by
  rw [Real.mul_rpow (by positivity) (Real.sqrt_nonneg t)]
  calc κ * (((j : ℝ) + 1) ^ q * √t ^ q) ≤ max κ 0 * (((j : ℝ) + 1) ^ ⌈q⌉₊ * √t ^ q) :=
        mul_le_mul (le_max_left _ _) (mul_le_mul_of_nonneg_right
          (rpow_le_pow_ceil (by linarith [j.cast_nonneg (α := ℝ)]) q) (by positivity))
          (by positivity) (le_max_right _ _)
    _ = max κ 0 * √t ^ q * ((j : ℝ) + 1) ^ ⌈q⌉₊ := by ring

namespace ContinuousSpectralBasis

variable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [BorelSpace M]
variable {ι : Type*} {μ : Measure M} [IsFiniteMeasure μ] (B : ContinuousSpectralBasis ι μ)
variable {ν : ι → ℝ}

/-! ### The local Weyl bound from the diagonal of the heat kernel -/

include B in
/-- The zero measure has no spectral basis functions: `∫ |ẽ_i|² dμ = 1` is impossible for
`μ = 0` (`ContinuousSpectralBasis.integral_norm_basisFun_sq`). -/
theorem isEmpty_of_measure_eq_zero (hμ : μ = 0) : IsEmpty ι := by
  refine ⟨fun i => ?_⟩
  have h := B.integral_norm_basisFun_sq i
  subst hμ
  simp at h

/-- With no basis functions the local Weyl bound holds with constant `0`. -/
theorem localWeylBound_of_isEmpty [IsEmpty ι] (D : ℝ) : B.LocalWeylBound D 0 :=
  ⟨le_rfl, fun n _ x => by simp [Finset.eq_empty_of_isEmpty (B.spectralLevelSet n)]⟩

variable {B} in
/-- **Low levels against the heat trace**: for frequencies comparable to the levels with constant
`c₀`, `n ≥ 1` and `t = (c₀ n)^(-2)`, `∑_{λ(i) < n} |ẽ_i(x)|² ≤ e ∑_i e^(-t ν_i²) |ẽ_i(x)|²`,
since `ν_i ≤ c₀ (λ(i) + 1) ≤ c₀ n` gives `t ν_i² ≤ 1` on the levels `< n`
(Mathlib's `Summable.sum_le_tsum`). -/
theorem sum_norm_basisFun_sq_le_exp_mul_tsum {c₀ : ℝ} (hν : B.FrequencyBound ν c₀) {n : ℕ}
    (hn : 1 ≤ n) (x : M)
    (hs : Summable fun i => Real.exp (-((c₀ * n)⁻¹ ^ 2) * ν i ^ 2) * ‖B.basisFun i x‖ ^ 2) :
    ∑ i ∈ B.spectralLevelSet n, ‖B.basisFun i x‖ ^ 2 ≤
      Real.exp 1 * ∑' i, Real.exp (-((c₀ * n)⁻¹ ^ 2) * ν i ^ 2) * ‖B.basisFun i x‖ ^ 2 := by
  have hc₀ : 0 < c₀ := zero_lt_one.trans_le hν.one_le
  have hcn : 0 < c₀ * n := mul_pos hc₀ (by exact_mod_cast hn)
  have hpt : ∀ i ∈ B.spectralLevelSet n, ‖B.basisFun i x‖ ^ 2 ≤
      Real.exp 1 * (Real.exp (-((c₀ * n)⁻¹ ^ 2) * ν i ^ 2) * ‖B.basisFun i x‖ ^ 2) := by
    intro i hi
    have hlev : (B.level i : ℝ) + 1 ≤ n := by exact_mod_cast B.mem_spectralLevelSet.1 hi
    have hνi : ν i ≤ c₀ * n := (hν.freq_le i).trans (mul_le_mul_of_nonneg_left hlev hc₀.le)
    have h1 : (c₀ * n)⁻¹ * ν i ≤ 1 := by
      rw [inv_mul_le_iff₀ hcn, mul_one]
      exact hνi
    have h2 : (c₀ * n)⁻¹ ^ 2 * ν i ^ 2 ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (inv_nonneg.2 hcn.le) (hν.nonneg i)) h1
    have h3 : 1 ≤ Real.exp 1 * Real.exp (-((c₀ * n)⁻¹ ^ 2) * ν i ^ 2) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc ‖B.basisFun i x‖ ^ 2 = 1 * ‖B.basisFun i x‖ ^ 2 := (one_mul _).symm
      _ ≤ Real.exp 1 * Real.exp (-((c₀ * n)⁻¹ ^ 2) * ν i ^ 2) * ‖B.basisFun i x‖ ^ 2 := by
          gcongr
      _ = _ := by ring
  calc ∑ i ∈ B.spectralLevelSet n, ‖B.basisFun i x‖ ^ 2
      ≤ ∑ i ∈ B.spectralLevelSet n,
          Real.exp 1 * (Real.exp (-((c₀ * n)⁻¹ ^ 2) * ν i ^ 2) * ‖B.basisFun i x‖ ^ 2) :=
        Finset.sum_le_sum hpt
    _ = Real.exp 1 * ∑ i ∈ B.spectralLevelSet n,
          Real.exp (-((c₀ * n)⁻¹ ^ 2) * ν i ^ 2) * ‖B.basisFun i x‖ ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
        gcongr
        exact hs.sum_le_tsum _ fun i _ => by positivity

variable {B} in
/-- **The local Weyl bound from the heat trace on the diagonal**: if, for every `n ≥ 1` and
`t = (c₀ n)^(-2)`, the series `∑_i e^(-t ν_i²) |ẽ_i(x)|²` converges with sum at most `K n^D`,
then `B` satisfies the local Weyl bound of dimension `D` with constant `e K`
(`ContinuousSpectralBasis.sum_norm_basisFun_sq_le_exp_mul_tsum`). -/
theorem localWeylBound_of_tsum_le {c₀ : ℝ} (hν : B.FrequencyBound ν c₀) {D K : ℝ} (hK : 0 ≤ K)
    (hs : ∀ n : ℕ, 1 ≤ n → ∀ x : M,
      Summable fun i => Real.exp (-((c₀ * n)⁻¹ ^ 2) * ν i ^ 2) * ‖B.basisFun i x‖ ^ 2)
    (hle : ∀ n : ℕ, 1 ≤ n → ∀ x : M,
      ∑' i, Real.exp (-((c₀ * n)⁻¹ ^ 2) * ν i ^ 2) * ‖B.basisFun i x‖ ^ 2 ≤ K * (n : ℝ) ^ D) :
    B.LocalWeylBound D (Real.exp 1 * K) :=
  ⟨by positivity, fun n hn x => (sum_norm_basisFun_sq_le_exp_mul_tsum hν hn x (hs n hn x)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hle n hn x) (Real.exp_pos 1).le)⟩

/-! ### Davies–Gaffney and tail bounds from integrals of the kernel -/

/-- **The tail of the section as an integral**: `‖1_S p_t(·, x)‖_2² = ∫_S |p_t(a, x)|² dμ(a)` for
a measurable set `S`, under the heat trace bound at `t`
(`ContinuousSpectralBasis.coeFn_heatSection`, Mathlib's
`MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict` and
`MeasureTheory.eLpNorm_nnreal_pow_eq_lintegral`). -/
theorem enorm_indicatorLp_heatSection_sq {t : ℝ}
    (hs : Summable fun i => Real.exp (-t * ν i ^ 2) * ‖B.basisFun i‖ ^ 2) {S : Set M}
    (hS : MeasurableSet S) (x : M) :
    ‖Rd.indicatorLp hS (B.heatSection ν t x)‖ₑ ^ 2 =
      ∫⁻ a in S, ‖B.heatKernel ν t a x‖ₑ ^ 2 ∂μ := by
  have hae : (Rd.indicatorLp hS (B.heatSection ν t x) : M → ℂ) =ᵐ[μ]
      S.indicator fun a => B.heatKernel ν t a x := by
    filter_upwards [Rd.indicatorLp_apply_ae hS (B.heatSection ν t x),
      B.coeFn_heatSection hs x] with a h1 h2
    rw [h1]
    by_cases ha : a ∈ S
    · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha, h2]
    · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem ha]
  have hmeas : AEStronglyMeasurable (fun a => B.heatKernel ν t a x) (μ.restrict S) :=
    ((B.measurable_heatKernel hs).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hmeas
  rw [Lp.eNorm_def, eLpNorm_congr_ae hae,
    eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet]
  simpa using h

/-- **Schur's test for the cut-off heat semigroup**: let the sets `U`, `V` be at distance at least
`r ≥ 0` and let `∫_{ρ(x, y) ≥ r} |p_t(x, y)| dμ(y) ≤ E < ∞` for every `x`. Then
`‖1_V e^(-tL) (1_U f)‖_2 ≤ E ‖f‖_2`. The operator is the integral operator of the kernel
`1_V(x) p_t(x, y) 1_U(y)` (`ContinuousSpectralBasis.heatSemigroup_apply_ae`), whose row and
column integrals are at most `E` by the separation of `U` and `V` and `|p_t(x, y)| = |p_t(y, x)|`;
Schur's test at `p = 2` (`MeasureTheory.eLpNorm_integral_mul_le_of_schur`) gives `E^(1/2) E^(1/2)`.
-/
theorem norm_indicatorLp_heatSemigroup_indicatorLp_le {t : ℝ}
    (hs : Summable fun i => Real.exp (-t * ν i ^ 2) * ‖B.basisFun i‖ ^ 2) (hz : 0 ≤ (t : ℂ).re)
    {U V : Set M} (hU : MeasurableSet U) (hV : MeasurableSet V) {r : ℝ}
    (hUV : ∀ a ∈ U, ∀ b ∈ V, r ≤ dist a b) {E : ℝ≥0∞} (hE : E ≠ ∞)
    (hrow : ∀ x : M, ∫⁻ y in (ball x r)ᶜ, ‖B.heatKernel ν t x y‖ₑ ∂μ ≤ E) (f : Lp ℂ 2 μ) :
    ‖Rd.indicatorLp hV (B.heatSemigroup ν t hz (Rd.indicatorLp hU f))‖ ≤ E.toReal * ‖f‖ := by
  set K : M → M → ℂ := fun x y => (V ×ˢ U).indicator (Function.uncurry (B.heatKernel ν t)) (x, y)
  have hK1 : ∀ x y, x ∈ V → y ∈ U → K x y = B.heatKernel ν t x y := fun x y hx hy =>
    Set.indicator_of_mem (Set.mk_mem_prod hx hy) _
  have hK0 : ∀ x y, ¬(x ∈ V ∧ y ∈ U) → K x y = 0 := fun x y h =>
    Set.indicator_of_notMem (by rwa [Set.mem_prod]) _
  have hae : (Rd.indicatorLp hV (B.heatSemigroup ν t hz (Rd.indicatorLp hU f)) : M → ℂ) =ᵐ[μ]
      fun x => ∫ y, K x y * f y ∂μ := by
    filter_upwards [Rd.indicatorLp_apply_ae hV (B.heatSemigroup ν t hz (Rd.indicatorLp hU f)),
      B.heatSemigroup_apply_ae hs hz (Rd.indicatorLp hU f)] with x h1 h2
    rw [h1]
    by_cases hx : x ∈ V
    · rw [Set.indicator_of_mem hx, h2]
      refine integral_congr_ae ?_
      filter_upwards [Rd.indicatorLp_apply_ae hU f] with y hy
      rw [hy]
      by_cases hy' : y ∈ U
      · rw [Set.indicator_of_mem hy', hK1 x y hx hy']
      · rw [Set.indicator_of_notMem hy', hK0 x y fun h => hy' h.2, mul_zero, zero_mul]
    · rw [Set.indicator_of_notMem hx]
      simp [hK0 x _ fun h => hx h.1]
  have hKmeas : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) :=
    ((B.measurable_heatKernel hs).indicator (hV.prod hU)).aestronglyMeasurable
  have hrowK : ∀ x, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ E := by
    intro x
    refine le_trans (lintegral_mono fun y => ?_) ((lintegral_indicator
      measurableSet_ball.compl _).trans_le (hrow x))
    by_cases h : x ∈ V ∧ y ∈ U
    · rw [hK1 x y h.1 h.2,
        Set.indicator_of_mem (fun hy => (mem_ball.1 hy).not_ge (hUV y h.2 x h.1))]
    · rw [hK0 x y h, eNorm_zero]
      exact zero_le
  have hcolK : ∀ y, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ E := by
    intro y
    refine le_trans (lintegral_mono fun x => ?_) ((lintegral_indicator
      measurableSet_ball.compl _).trans_le (hrow y))
    by_cases h : x ∈ V ∧ y ∈ U
    · rw [hK1 x y h.1 h.2, Set.indicator_of_mem (fun hx => (mem_ball.1 hx).not_ge
        ((hUV y h.2 x h.1).trans_eq (dist_comm y x))), eNorm_eq_iff_norm_eq.2
        (B.norm_heatKernel_symm t x y)]
    · rw [hK0 x y h, eNorm_zero]
      exact zero_le
  have hschur := eLpNorm_integral_mul_le_of_schur (p := 2) one_le_two hKmeas
    (Lp.aestronglyMeasurable f) (ae_of_all _ hrowK) (ae_of_all _ hcolK)
  rw [ENNReal.toReal_ofNat, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    at hschur
  norm_num at hschur
  rw [Lp.norm_def, eLpNorm_congr_ae hae, Lp.norm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hE (Lp.eLpNorm_ne_top f)) hschur

/-- **The Davies–Gaffney estimate from row integrals**: if the heat trace bound holds for
`0 < t ≤ 1` and `∫_{ρ(x, y) ≥ r} |p_t(x, y)| dμ(y) ≤ C e^(-c r²/t)` for all `x`, `r ≥ 0` and
`0 < t ≤ 1`, then `B` satisfies the Davies–Gaffney estimate with constants `C` and `c`. The heat
form is `⟨1_V g, e^(-tL) 1_U f⟩ = ⟨1_V g, 1_V e^(-tL) 1_U f⟩`
(`ContinuousSpectralBasis.inner_heatSemigroup`, `Rd.inner_indicatorLp_indicatorLp_right`), and
`ContinuousSpectralBasis.norm_indicatorLp_heatSemigroup_indicatorLp_le` bounds the second factor.
-/
theorem daviesGaffney_of_setLIntegral_compl_ball_le
    (hs : ∀ t : ℝ, 0 < t → t ≤ 1 → Summable fun i => Real.exp (-t * ν i ^ 2) * ‖B.basisFun i‖ ^ 2)
    {C c : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hrow : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ (x : M) (r : ℝ), 0 ≤ r →
      ∫⁻ y in (ball x r)ᶜ, ‖B.heatKernel ν t x y‖ₑ ∂μ ≤
        ENNReal.ofReal (C * Real.exp (-c * r ^ 2 / t))) :
    B.DaviesGaffney ν C c := by
  refine ⟨hc, fun t ht ht1 U V hU hV r hr hUV f g => ?_⟩
  have hz : 0 ≤ ((t : ℂ)).re := by simpa using ht.le
  have hE := B.norm_indicatorLp_heatSemigroup_indicatorLp_le (hs t ht ht1) hz hU hV hUV
    ENNReal.ofReal_ne_top (fun x => hrow t ht ht1 x r hr) f
  rw [ENNReal.toReal_ofReal (by positivity)] at hE
  rw [← B.inner_heatSemigroup ν hz, ← Rd.inner_indicatorLp_indicatorLp_right hV]
  calc ‖⟪Rd.indicatorLp hV g, Rd.indicatorLp hV (B.heatSemigroup ν t hz (Rd.indicatorLp hU f))⟫_ℂ‖
      ≤ ‖Rd.indicatorLp hV g‖ *
          ‖Rd.indicatorLp hV (B.heatSemigroup ν t hz (Rd.indicatorLp hU f))‖ :=
        norm_inner_le_norm _ _
    _ ≤ ‖g‖ * (C * Real.exp (-c * r ^ 2 / t) * ‖f‖) :=
        mul_le_mul (Rd.norm_indicatorLp_le hV g) hE (norm_nonneg _) (norm_nonneg _)
    _ = C * Real.exp (-c * r ^ 2 / t) * (‖f‖ * ‖g‖) := by ring

/-- **The tail bound from integrals of the squared kernel**: if the heat trace bound holds for
`0 < t ≤ 1` and `μ(B(x, γ√t)) ∫_{ρ(x, a) ≥ r} |p_t(a, x)|² dμ(a) ≤ C γ^n e^(-c r²/t)` for all
`x`, `r ≥ 0`, `γ ≥ 1` and `0 < t ≤ 1`, then `B` satisfies the tail bound of order `n` with
constants `C` and `c` (`ContinuousSpectralBasis.enorm_indicatorLp_heatSection_sq`). -/
theorem heatTailBound_of_setLIntegral_compl_ball_le
    (hs : ∀ t : ℝ, 0 < t → t ≤ 1 → Summable fun i => Real.exp (-t * ν i ^ 2) * ‖B.basisFun i‖ ^ 2)
    {n : ℕ} {C c : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ (x : M) (r γ : ℝ), 0 ≤ r → 1 ≤ γ →
      μ (ball x (γ * √t)) * ∫⁻ a in (ball x r)ᶜ, ‖B.heatKernel ν t a x‖ₑ ^ 2 ∂μ ≤
        ENNReal.ofReal (C * γ ^ n * Real.exp (-c * r ^ 2 / t))) :
    B.HeatTailBound ν n C c := by
  refine ⟨hc, fun t ht ht1 x r γ hr hγ => ?_⟩
  have key := h t ht ht1 x r γ hr hγ
  rw [← B.enorm_indicatorLp_heatSection_sq (hs t ht ht1) measurableSet_ball.compl x] at key
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top key
  rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_eNorm, ← measureReal_def,
    ENNReal.toReal_ofReal (by have := zero_le_one.trans hγ; positivity)] at this

/-! ### Gaussian upper bounds -/

variable (ν) in
/-- The **Gaussian upper bound** of the heat kernel with constants `C` and `c > 0`: for every time
`0 < t ≤ 1` the diagonal series `∑_i e^(-t ν_i²) |ẽ_i(x)|²` converges, and

`|p_t(x, y)| (μ(B(x, √t)) μ(B(y, √t)))^(1/2) ≤ C e^(-c ρ(x, y)²/t)`

for all `x`, `y` (Coulhon–Kerkyacharian–Petrushev, (1.4), in multiplicative form). The times
`t > 1` are not needed. The convergence on the diagonal makes the series of `p_t(x, y)` converge
absolutely for all `x`, `y`, since `|ẽ_i(x) ẽ_i(y)| ≤ (|ẽ_i(x)|² + |ẽ_i(y)|²)/2`, so the bound
concerns the sum of the series. A hypothesis on the basis and the frequencies. -/
structure GaussianBound (C c : ℝ) : Prop where
  /-- The Gaussian rate is positive. -/
  pos : 0 < c
  /-- The heat trace on the diagonal converges for `0 < t ≤ 1`. -/
  summable : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : M,
    Summable fun i => Real.exp (-t * ν i ^ 2) * ‖B.basisFun i x‖ ^ 2
  /-- `|p_t(x, y)| (μ(B(x, √t)) μ(B(y, √t)))^(1/2) ≤ C e^(-c ρ(x, y)²/t)` for `0 < t ≤ 1`. -/
  le : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x y : M,
    ‖B.heatKernel ν t x y‖ * √(μ.real (ball x √t) * μ.real (ball y √t)) ≤
      C * Real.exp (-c * dist x y ^ 2 / t)

namespace GaussianBound

variable {B} {C c : ℝ}

/-- **The diagonal**: `p_t(x, x) μ(B(x, √t)) ≤ C` for `0 < t ≤ 1`, the Gaussian bound at
`y = x` with `p_t(x, x) = ∑_i e^(-t ν_i²) |ẽ_i(x)|² ≥ 0`
(`ContinuousSpectralBasis.heatKernel_self`). -/
theorem heatKernel_self_mul_le (hG : B.GaussianBound ν C c) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (x : M) :
    (∑' i, Real.exp (-t * ν i ^ 2) * ‖B.basisFun i x‖ ^ 2) * μ.real (ball x √t) ≤ C := by
  have h := hG.le t ht ht1 x x
  rw [B.heatKernel_self, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun i => by
    positivity), Real.sqrt_mul_self measureReal_nonneg, dist_self] at h
  simpa using h

/-- **The local Weyl bound from a volume lower bound**: if `c₁ r^D ≤ μ(B(x, r))` for all `x` and
`0 < r ≤ 1`, then `∑_{λ(i) < n} |ẽ_i(x)|² ≤ C_W n^D` with `C_W = e max(C, 0) c₀^D / c₁`. At
`t = (c₀ n)^(-2)`, `√t = (c₀ n)^(-1)`, the diagonal bound
(`ContinuousSpectralBasis.GaussianBound.heatKernel_self_mul_le`) and the volume bound give
`∑_i e^(-t ν_i²) |ẽ_i(x)|² ≤ max(C, 0) (c₀ n)^D / c₁`
(`ContinuousSpectralBasis.localWeylBound_of_tsum_le`). -/
theorem localWeylBound_of_le_measureReal_ball (hG : B.GaussianBound ν C c) {c₀ : ℝ}
    (hν : B.FrequencyBound ν c₀) {D c₁ : ℝ} (hc₁ : 0 < c₁)
    (hvol : ∀ (x : M) (r : ℝ), 0 < r → r ≤ 1 → c₁ * r ^ D ≤ μ.real (ball x r)) :
    B.LocalWeylBound D (Real.exp 1 * (max C 0 * c₀ ^ D / c₁)) := by
  have hc₀ : 0 < c₀ := zero_lt_one.trans_le hν.one_le
  refine localWeylBound_of_tsum_le hν (by positivity)
    (fun n hn x => hG.summable _ (inv_mul_natCast_sq_mem_Ioc hν.one_le hn).1
      (inv_mul_natCast_sq_mem_Ioc hν.one_le hn).2 x) fun n hn x => ?_
  obtain ⟨ht0, ht1⟩ := inv_mul_natCast_sq_mem_Ioc hν.one_le hn
  have hcn : 0 < c₀ * n := mul_pos hc₀ (by exact_mod_cast hn)
  have hsq : √((c₀ * n)⁻¹ ^ 2) = (c₀ * n)⁻¹ := Real.sqrt_sq (inv_nonneg.2 hcn.le)
  have hdiag := hG.heatKernel_self_mul_le ht0 ht1 x
  rw [hsq] at hdiag
  have hvx := hvol x (c₀ * n)⁻¹ (inv_pos.2 hcn)
    (inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le hν.one_le (by exact_mod_cast hn)))
  set T := ∑' i, Real.exp (-((c₀ * n)⁻¹ ^ 2) * ν i ^ 2) * ‖B.basisFun i x‖ ^ 2
  have hT : 0 ≤ T := tsum_nonneg fun i => by positivity
  have hpos : 0 < c₁ * ((c₀ * n)⁻¹) ^ D := by positivity
  have hkey : max C 0 * c₀ ^ D / c₁ * (n : ℝ) ^ D * (c₁ * ((c₀ * n)⁻¹) ^ D) = max C 0 := by
    rw [Real.inv_rpow hcn.le, Real.mul_rpow hc₀.le (Nat.cast_nonneg n)]
    have : 0 < c₀ ^ D := Real.rpow_pos_of_pos hc₀ D
    have : 0 < (n : ℝ) ^ D := Real.rpow_pos_of_pos (by exact_mod_cast hn) D
    field_simp
  refine le_of_mul_le_mul_right ?_ hpos
  rw [hkey]
  calc T * (c₁ * ((c₀ * n)⁻¹) ^ D) ≤ T * μ.real (ball x (c₀ * n)⁻¹) := by gcongr
    _ ≤ C := hdiag
    _ ≤ max C 0 := le_max_left _ _

variable {A : ℝ≥0}

/-- **The local Weyl bound on a doubling space**: the Gaussian bound, frequencies comparable to
the levels, and doubling with constant `A` give the local Weyl bound of dimension `log₂ A`. For
`μ ≠ 0` the volume lower bound
(`MeasureTheory.Measure.BallDoubling.exists_mul_rpow_le_measureReal_ball`) feeds
`ContinuousSpectralBasis.GaussianBound.localWeylBound_of_le_measureReal_ball`; for `μ = 0` there
are no basis functions (`ContinuousSpectralBasis.isEmpty_of_measure_eq_zero`). -/
theorem exists_localWeylBound (hG : B.GaussianBound ν C c) (hμ : μ.BallDoubling A) {c₀ : ℝ}
    (hν : B.FrequencyBound ν c₀) : ∃ C_W : ℝ, B.LocalWeylBound (Real.logb 2 A) C_W := by
  by_cases hμ0 : μ = 0
  · have := B.isEmpty_of_measure_eq_zero hμ0
    exact ⟨0, B.localWeylBound_of_isEmpty _⟩
  obtain ⟨c₁, hc₁, hvol⟩ := hμ.exists_mul_rpow_le_measureReal_ball hμ0
  exact ⟨_, hG.localWeylBound_of_le_measureReal_ball hν hc₁ hvol⟩

/-- **The heat trace bound under the Gaussian bound on a doubling space**:
`∑_i e^(-t ν_i²) ‖ẽ_i‖_∞² < ∞` for every `t > 0`, from the local Weyl bound
(`ContinuousSpectralBasis.GaussianBound.exists_localWeylBound`,
`ContinuousSpectralBasis.summable_exp_neg_mul_norm_basisFun_sq`). -/
theorem summable_exp_neg_mul_norm_basisFun_sq_of_ballDoubling (hG : B.GaussianBound ν C c)
    (hμ : μ.BallDoubling A) {c₀ : ℝ} (hν : B.FrequencyBound ν c₀) {t : ℝ} (ht : 0 < t) :
    Summable fun i => Real.exp (-t * ν i ^ 2) * ‖B.basisFun i‖ ^ 2 := by
  obtain ⟨C_W, hW⟩ := hG.exists_localWeylBound hμ hν
  exact ContinuousSpectralBasis.summable_exp_neg_mul_norm_basisFun_sq hν hW ht

/-- **The one-sided Gaussian bound**: on a doubling space with `A ≤ 2^n` there is `C₁ ≥ 0` with
`|p_t(x, y)| μ(B(x, √t)) ≤ C₁ e^(-c ρ(x, y)²/(2t))` for `0 < t ≤ 1`. With `u = ρ(x, y)/√t` and
`P = (2(1 + u))^n`, `μ(B(x, √t)) ≤ P μ(B(y, √t))`
(`MeasureTheory.Measure.BallDoubling.measureReal_ball_le_of_dist`, Coulhon–Kerkyacharian–Petrushev,
(2.2)) gives `μ(B(x, √t)) ≤ P (μ(B(x, √t)) μ(B(y, √t)))^(1/2)`, and `P e^(-c u²/2) ≤ K`
(`exists_pow_mul_exp_neg_sq_le`). -/
theorem norm_heatKernel_mul_measureReal_ball_le (hG : B.GaussianBound ν C c)
    (hμ : μ.BallDoubling A) {n : ℕ} (hA : A ≤ 2 ^ n) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x y : M,
      ‖B.heatKernel ν t x y‖ * μ.real (ball x √t) ≤
        C₁ * Real.exp (-(c / 2) * dist x y ^ 2 / t) := by
  obtain ⟨K, hK0, hK⟩ := exists_pow_mul_exp_neg_sq_le n (half_pos hG.pos)
  refine ⟨max C 0 * K, by positivity, fun t ht ht1 x y => ?_⟩
  have hs : 0 < √t := Real.sqrt_pos.2 ht
  have hu0 : 0 ≤ dist x y / √t := div_nonneg dist_nonneg hs.le
  have hP1 : 1 ≤ (2 * (1 + dist x y / √t)) ^ n := one_le_pow₀ (by linarith)
  have hmx : 0 ≤ μ.real (ball x √t) := measureReal_nonneg
  have hmy : 0 ≤ μ.real (ball y √t) := measureReal_nonneg
  have hxy := hμ.measureReal_ball_le_of_dist hA x y √t
  have hm : μ.real (ball x √t) ≤
      (2 * (1 + dist x y / √t)) ^ n * √(μ.real (ball x √t) * μ.real (ball y √t)) := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hmx hmy)]
    calc μ.real (ball x √t) ^ 2
        ≤ μ.real (ball x √t) * ((2 * (1 + dist x y / √t)) ^ n * μ.real (ball y √t)) := by
          rw [sq]; exact mul_le_mul_of_nonneg_left hxy hmx
      _ = (2 * (1 + dist x y / √t)) ^ n * (μ.real (ball x √t) * μ.real (ball y √t)) := by ring
      _ ≤ ((2 * (1 + dist x y / √t)) ^ n) ^ 2 * (μ.real (ball x √t) * μ.real (ball y √t)) :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ hP1 two_ne_zero) (mul_nonneg hmx hmy)
  have hexp : Real.exp (-c * dist x y ^ 2 / t) = Real.exp (-(c / 2) * (dist x y / √t) ^ 2) *
      Real.exp (-(c / 2) * (dist x y / √t) ^ 2) := by
    rw [← Real.exp_add, neg_mul_sq_div_eq_neg_mul_div_sqrt_sq c _ ht.le]
    ring_nf
  calc ‖B.heatKernel ν t x y‖ * μ.real (ball x √t)
      ≤ ‖B.heatKernel ν t x y‖ *
          ((2 * (1 + dist x y / √t)) ^ n * √(μ.real (ball x √t) * μ.real (ball y √t))) := by
        gcongr
    _ = (2 * (1 + dist x y / √t)) ^ n *
          (‖B.heatKernel ν t x y‖ * √(μ.real (ball x √t) * μ.real (ball y √t))) := by ring
    _ ≤ (2 * (1 + dist x y / √t)) ^ n * (max C 0 * Real.exp (-c * dist x y ^ 2 / t)) :=
        mul_le_mul_of_nonneg_left ((hG.le t ht ht1 x y).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)) (by positivity)
    _ = max C 0 * ((2 * (1 + dist x y / √t)) ^ n *
          Real.exp (-(c / 2) * (dist x y / √t) ^ 2)) *
          Real.exp (-(c / 2) * (dist x y / √t) ^ 2) := by
        rw [hexp]; ring
    _ ≤ max C 0 * K * Real.exp (-(c / 2) * (dist x y / √t) ^ 2) := by
        gcongr
        exact hK _ hu0
    _ = max C 0 * K * Real.exp (-(c / 2) * dist x y ^ 2 / t) := by
        rw [neg_mul_sq_div_eq_neg_mul_div_sqrt_sq (c / 2) _ ht.le]

/-- **Row integrals of the kernel off a ball**: on a doubling space there is `C' ≥ 0` with
`∫_{ρ(x, y) ≥ r} |p_t(x, y)| dμ(y) ≤ C' e^(-c r²/(4t))` for `0 < t ≤ 1`, `r ≥ 0`. The one-sided
bound (`ContinuousSpectralBasis.GaussianBound.norm_heatKernel_mul_measureReal_ball_le`) and the
Gaussian integral off a ball (`MeasureTheory.setLIntegral_compl_ball_le_of_mul_le_exp` with
`V = μ(B(x, √t))`, `W = 2^n V`, rates `c/2` and `c/4`). For `μ = 0` the integral vanishes. -/
theorem exists_setLIntegral_compl_ball_enorm_heatKernel_le (hG : B.GaussianBound ν C c)
    (hμ : μ.BallDoubling A) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ (x : M) (r : ℝ), 0 ≤ r →
      ∫⁻ y in (ball x r)ᶜ, ‖B.heatKernel ν t x y‖ₑ ∂μ ≤
        ENNReal.ofReal (C' * Real.exp (-(c / 4) * r ^ 2 / t)) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (A : ℝ≥0) one_lt_two
  obtain ⟨C₁, hC₁, h1⟩ := hG.norm_heatKernel_mul_measureReal_ball_le hμ hn.le
  have hc := hG.pos
  refine ⟨C₁ * (∑' j : ℕ, ((j : ℝ) + 1) ^ n * Real.exp (-(c / 2 - c / 4) * (j : ℝ) ^ 2)) * 2 ^ n,
    by positivity, fun t ht ht1 x r hr => ?_⟩
  by_cases hμ0 : μ = 0
  · simp [hμ0]
  have hs : 0 < √t := Real.sqrt_pos.2 ht
  have hV0 := (hμ.measure_ball_pos_of_ne_zero hμ0 x hs).ne'
  have h := setLIntegral_compl_ball_le_of_mul_le_exp μ x (F := fun y => ‖B.heatKernel ν t x y‖ₑ)
    (m := n) (K := 2 ^ n) hV0 (measure_ne_top μ _) hC₁ hs (by positivity)
    (by linarith : c / 4 < c / 2) hr (fun y => ?_) (fun j => ?_)
  · refine h.trans_eq ?_
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow zero_le_two,
      ← ENNReal.ofReal_mul (by positivity), neg_mul_sq_div_eq_neg_mul_div_sqrt_sq _ _ ht.le]
    congr 1
    ring
  · rw [← ofReal_norm, ← ofReal_measureReal, ← ENNReal.ofReal_mul (norm_nonneg _),
      ← neg_mul_sq_div_eq_neg_mul_div_sqrt_sq _ _ ht.le]
    exact ENNReal.ofReal_le_ofReal (h1 t ht ht1 x y)
  · exact hμ.measure_ball_nat_succ_mul_le hn.le x √t j

/-- **The squared kernel off a ball, weighted by a large ball**: on a doubling space with
`A ≤ 2^n` there is `C₂ ≥ 0` with
`μ(B(x, γ√t)) ∫_{ρ(x, a) ≥ r} |p_t(a, x)|² dμ(a) ≤ C₂ γ^n e^(-c r²/(2t))` for `0 < t ≤ 1`,
`r ≥ 0`, `γ ≥ 1`. The one-sided bound squared gives `|p_t(a, x)|² μ(B(x, √t))² ≤ C₁² e^(-c ρ²/t)`;
the Gaussian integral off a ball (`MeasureTheory.setLIntegral_compl_ball_le_of_mul_le_exp`, rates
`c` and `c/2`) and `μ(B(x, γ√t)) ≤ (2γ)^n μ(B(x, √t))`
(`MeasureTheory.Measure.BallDoubling.measure_ball_mul_le`) finish. -/
theorem exists_measure_ball_mul_setLIntegral_compl_ball_le (hG : B.GaussianBound ν C c)
    (hμ : μ.BallDoubling A) {n : ℕ} (hA : A ≤ 2 ^ n) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ (x : M) (r γ : ℝ), 0 ≤ r → 1 ≤ γ →
      μ (ball x (γ * √t)) * ∫⁻ a in (ball x r)ᶜ, ‖B.heatKernel ν t a x‖ₑ ^ 2 ∂μ ≤
        ENNReal.ofReal (C₂ * γ ^ n * Real.exp (-(c / 2) * r ^ 2 / t)) := by
  obtain ⟨C₁, hC₁, h1⟩ := hG.norm_heatKernel_mul_measureReal_ball_le hμ hA
  have hc := hG.pos
  set S := ∑' j : ℕ, ((j : ℝ) + 1) ^ n * Real.exp (-(c - c / 2) * (j : ℝ) ^ 2)
  have hS : 0 ≤ S := tsum_nonneg fun j => by positivity
  refine ⟨4 ^ n * C₁ ^ 2 * S, by positivity, fun t ht ht1 x r γ hr hγ => ?_⟩
  by_cases hμ0 : μ = 0
  · simp [hμ0]
  have hs : 0 < √t := Real.sqrt_pos.2 ht
  have hV0 := (hμ.measure_ball_pos_of_ne_zero hμ0 x hs).ne'
  have hVt : μ (ball x √t) ≠ ∞ := measure_ne_top μ _
  have h := setLIntegral_compl_ball_le_of_mul_le_exp μ x
    (F := fun a => ‖B.heatKernel ν t a x‖ₑ ^ 2 * μ (ball x √t)) (m := n) (K := 2 ^ n) hV0 hVt
    (sq_nonneg C₁) hs (by positivity) (by linarith : c / 2 < c) hr (fun a => ?_) (fun j => ?_)
  · rw [lintegral_mul_const' _ _ hVt] at h
    calc μ (ball x (γ * √t)) * ∫⁻ a in (ball x r)ᶜ, ‖B.heatKernel ν t a x‖ₑ ^ 2 ∂μ
        ≤ ENNReal.ofReal ((2 * γ) ^ n) * μ (ball x √t) *
            ∫⁻ a in (ball x r)ᶜ, ‖B.heatKernel ν t a x‖ₑ ^ 2 ∂μ := by
          gcongr
          exact hμ.measure_ball_mul_le hA hγ x √t
      _ = ENNReal.ofReal ((2 * γ) ^ n) *
            ((∫⁻ a in (ball x r)ᶜ, ‖B.heatKernel ν t a x‖ₑ ^ 2 ∂μ) * μ (ball x √t)) := by ring
      _ ≤ ENNReal.ofReal ((2 * γ) ^ n) * (ENNReal.ofReal (C₁ ^ 2 *
            (Real.exp (-(c / 2) * (r / √t) ^ 2) * S)) * 2 ^ n) := by gcongr
      _ = ENNReal.ofReal (4 ^ n * C₁ ^ 2 * S * γ ^ n * Real.exp (-(c / 2) * r ^ 2 / t)) := by
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow zero_le_two,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            neg_mul_sq_div_eq_neg_mul_div_sqrt_sq _ _ ht.le]
          congr 1
          rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_pow]
          ring
  · have h1' := h1 t ht ht1 x a
    rw [eNorm_eq_iff_norm_eq.2 (B.norm_heatKernel_symm t a x), ← ofReal_norm,
      ← ofReal_measureReal, mul_assoc, ← sq,
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow measureReal_nonneg,
      ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
      ← neg_mul_sq_div_eq_neg_mul_div_sqrt_sq _ _ ht.le]
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by positivity) h1' 2).trans_eq ?_)
    rw [mul_pow, ← Real.exp_nat_mul]
    ring_nf
  · exact hμ.measure_ball_nat_succ_mul_le hA x √t j

/-- **The tail bound from the Gaussian bound**: on a doubling space with `A ≤ 2^n`, frequencies
comparable to the levels and the Gaussian bound give the tail bound of order `n` with rate `c/2`
(`ContinuousSpectralBasis.heatTailBound_of_setLIntegral_compl_ball_le`,
`ContinuousSpectralBasis.GaussianBound.exists_measure_ball_mul_setLIntegral_compl_ball_le`). -/
theorem heatTailBound (hG : B.GaussianBound ν C c) (hμ : μ.BallDoubling A) {n : ℕ}
    (hA : A ≤ 2 ^ n) {c₀ : ℝ} (hν : B.FrequencyBound ν c₀) :
    ∃ C₂ : ℝ, B.HeatTailBound ν n C₂ (c / 2) := by
  obtain ⟨C₂, hC₂, h⟩ := hG.exists_measure_ball_mul_setLIntegral_compl_ball_le hμ hA
  exact ⟨C₂, B.heatTailBound_of_setLIntegral_compl_ball_le
    (fun t ht _ => hG.summable_exp_neg_mul_norm_basisFun_sq_of_ballDoubling hμ hν ht)
    (half_pos hG.pos) hC₂ h⟩

/-- **The Davies–Gaffney estimate from the Gaussian bound**: on a doubling space, frequencies
comparable to the levels and the Gaussian bound give the Davies–Gaffney estimate with rate `c/4`
(`ContinuousSpectralBasis.daviesGaffney_of_setLIntegral_compl_ball_le`,
`ContinuousSpectralBasis.GaussianBound.exists_setLIntegral_compl_ball_enorm_heatKernel_le`). -/
theorem daviesGaffney (hG : B.GaussianBound ν C c) (hμ : μ.BallDoubling A) {c₀ : ℝ}
    (hν : B.FrequencyBound ν c₀) : ∃ C₃ : ℝ, B.DaviesGaffney ν C₃ (c / 4) := by
  obtain ⟨C₃, hC₃, h⟩ := hG.exists_setLIntegral_compl_ball_enorm_heatKernel_le hμ
  exact ⟨C₃, B.daviesGaffney_of_setLIntegral_compl_ball_le
    (fun t ht _ => hG.summable_exp_neg_mul_norm_basisFun_sq_of_ballDoubling hμ hν ht)
    (by linarith [hG.pos]) hC₃ h⟩

end GaussianBound

/-! ### Power volumes without doubling -/

variable (ν) in
/-- The **Gaussian upper bound for power volumes** of dimension `q ∈ ℝ` with constants `C` and
`c > 0`: for every time `0 < t ≤ 1` the diagonal series `∑_i e^(-t ν_i²) |ẽ_i(x)|²` converges, and

`|p_t(x, y)| t^(q/2) ≤ C e^(-c ρ(x, y)²/t)`

for all `x`, `y`, with `t^(q/2)` written as `(√t)^q`. As for
`ContinuousSpectralBasis.GaussianBound`, the convergence on the diagonal makes the series of
`p_t(x, y)` converge absolutely. With the
volume bound `μ(B(x, r)) ≤ κ r^q` these are the hypotheses of Mhaskar, arXiv:1612.02368,
Definition 1, (8) and (9), stated there for `q > 0`; no doubling is assumed. -/
structure PowerGaussianBound (q C c : ℝ) : Prop where
  /-- The Gaussian rate is positive. -/
  pos : 0 < c
  /-- The heat trace on the diagonal converges for `0 < t ≤ 1`. -/
  summable : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : M,
    Summable fun i => Real.exp (-t * ν i ^ 2) * ‖B.basisFun i x‖ ^ 2
  /-- `|p_t(x, y)| t^(q/2) ≤ C e^(-c ρ(x, y)²/t)` for `0 < t ≤ 1`. -/
  le : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x y : M,
    ‖B.heatKernel ν t x y‖ * √t ^ q ≤ C * Real.exp (-c * dist x y ^ 2 / t)

namespace PowerGaussianBound

variable {B} {q C c : ℝ}

/-- **The diagonal**: `p_t(x, x) t^(q/2) ≤ C` for `0 < t ≤ 1`
(`ContinuousSpectralBasis.heatKernel_self`). -/
theorem heatKernel_self_mul_sqrt_rpow_le (hP : B.PowerGaussianBound ν q C c) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (x : M) :
    (∑' i, Real.exp (-t * ν i ^ 2) * ‖B.basisFun i x‖ ^ 2) * √t ^ q ≤ C := by
  have h := hP.le t ht ht1 x x
  rw [B.heatKernel_self, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun i => by
    positivity), dist_self] at h
  simpa using h

/-- **The local Weyl bound of dimension `q`**: `∑_{λ(i) < n} |ẽ_i(x)|² ≤ e max(C, 0) c₀^q n^q`,
without any volume hypothesis. At `t = (c₀ n)^(-2)` the diagonal bound gives
`∑_i e^(-t ν_i²) |ẽ_i(x)|² ≤ max(C, 0) (c₀ n)^q`
(`ContinuousSpectralBasis.localWeylBound_of_tsum_le`, Mathlib's `Real.mul_rpow`). -/
theorem localWeylBound (hP : B.PowerGaussianBound ν q C c) {c₀ : ℝ}
    (hν : B.FrequencyBound ν c₀) : B.LocalWeylBound q (Real.exp 1 * (max C 0 * c₀ ^ q)) := by
  have hc₀ : 0 < c₀ := zero_lt_one.trans_le hν.one_le
  refine localWeylBound_of_tsum_le hν (by positivity)
    (fun n hn x => hP.summable _ (inv_mul_natCast_sq_mem_Ioc hν.one_le hn).1
      (inv_mul_natCast_sq_mem_Ioc hν.one_le hn).2 x) fun n hn x => ?_
  obtain ⟨ht0, ht1⟩ := inv_mul_natCast_sq_mem_Ioc hν.one_le hn
  have hcn : 0 < c₀ * n := mul_pos hc₀ (by exact_mod_cast hn)
  have hdiag := hP.heatKernel_self_mul_sqrt_rpow_le ht0 ht1 x
  rw [Real.sqrt_sq (inv_nonneg.2 hcn.le)] at hdiag
  have hpos : 0 < (c₀ * n)⁻¹ ^ q := Real.rpow_pos_of_pos (inv_pos.2 hcn) q
  have hkey : max C 0 * c₀ ^ q * (n : ℝ) ^ q * (c₀ * n)⁻¹ ^ q = max C 0 := by
    rw [Real.inv_rpow hcn.le, Real.mul_rpow hc₀.le (Nat.cast_nonneg n)]
    have : 0 < c₀ ^ q := Real.rpow_pos_of_pos hc₀ q
    have : 0 < (n : ℝ) ^ q := Real.rpow_pos_of_pos (by exact_mod_cast hn) q
    field_simp
  refine le_of_mul_le_mul_right ?_ hpos
  rw [hkey]
  exact hdiag.trans (le_max_left _ _)

/-- **Row integrals of the kernel off a ball for power volumes**: if `μ(B(x, r)) ≤ κ r^q` for all
`r > 0`, then `∫_{ρ(x, y) ≥ r} |p_t(x, y)| dμ(y) ≤ C' e^(-c r²/(2t))` for `0 < t ≤ 1`, `r ≥ 0`,
with `C' = max(C, 0) max(κ, 0) ∑_j (j + 1)^⌈q⌉ e^(-c j²/2)`
(`MeasureTheory.setLIntegral_compl_ball_le_of_mul_le_exp` with `V = t^(q/2)`, `K = κ`, and the
volumes of `mul_natCast_add_one_mul_sqrt_rpow_le`). -/
theorem setLIntegral_compl_ball_enorm_heatKernel_le (hP : B.PowerGaussianBound ν q C c)
    {κ : ℝ} (hV : ∀ (x : M) (r : ℝ), 0 < r → μ.real (ball x r) ≤ κ * r ^ q) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) (x : M) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ y in (ball x r)ᶜ, ‖B.heatKernel ν t x y‖ₑ ∂μ ≤
      ENNReal.ofReal (max C 0 * max κ 0 *
        (∑' j : ℕ, ((j : ℝ) + 1) ^ ⌈q⌉₊ * Real.exp (-(c - c / 2) * (j : ℝ) ^ 2)) *
        Real.exp (-(c / 2) * r ^ 2 / t)) := by
  have hc := hP.pos
  have hs : 0 < √t := Real.sqrt_pos.2 ht
  have h := setLIntegral_compl_ball_le_of_mul_le_exp μ x (F := fun y => ‖B.heatKernel ν t x y‖ₑ)
    (m := ⌈q⌉₊) (K := ENNReal.ofReal (max κ 0)) (V := ENNReal.ofReal (√t ^ q))
    (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hs q)).ne' ENNReal.ofReal_ne_top
    (le_max_right C 0) hs (by positivity) (by linarith : c / 2 < c) hr (fun y => ?_) (fun j => ?_)
  · refine h.trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), neg_mul_sq_div_eq_neg_mul_div_sqrt_sq _ _ ht.le]
    congr 1
    ring
  · rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      ← neg_mul_sq_div_eq_neg_mul_div_sqrt_sq _ _ ht.le]
    exact ENNReal.ofReal_le_ofReal ((hP.le t ht ht1 x y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  · have hj : (0 : ℝ) < (j + 1) * √t := by positivity
    rw [← ofReal_measureReal, ← ENNReal.ofReal_mul (le_max_right κ 0),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (Nat.cast_nonneg _)
      zero_le_one, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      ((hV x _ hj).trans (mul_natCast_add_one_mul_sqrt_rpow_le κ q t j))

/-- **The squared kernel off a ball for power volumes**: if `μ(B(x, r)) ≤ κ r^q` for all `r > 0`,
then `μ(B(x, γ√t)) ∫_{ρ(x, a) ≥ r} |p_t(a, x)|² dμ(a) ≤ C₂ γ^⌈q⌉ e^(-c r²/t)` for `0 < t ≤ 1`,
`r ≥ 0`, `γ ≥ 1`, with `C₂ = max(C, 0)² max(κ, 0)² ∑_j (j + 1)^⌈q⌉ e^(-c j²)`: the squared bound
`|p_t(a, x)|² t^q ≤ C² e^(-2c ρ²/t)`, `MeasureTheory.setLIntegral_compl_ball_le_of_mul_le_exp`
with rates `2c` and `c`, and `γ^q ≤ γ^⌈q⌉` (`rpow_le_pow_ceil`). -/
theorem measure_ball_mul_setLIntegral_compl_ball_le (hP : B.PowerGaussianBound ν q C c)
    {κ : ℝ} (hV : ∀ (x : M) (r : ℝ), 0 < r → μ.real (ball x r) ≤ κ * r ^ q) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) (x : M) {r γ : ℝ} (hr : 0 ≤ r) (hγ : 1 ≤ γ) :
    μ (ball x (γ * √t)) * ∫⁻ a in (ball x r)ᶜ, ‖B.heatKernel ν t a x‖ₑ ^ 2 ∂μ ≤
      ENNReal.ofReal (max C 0 ^ 2 * max κ 0 ^ 2 *
        (∑' j : ℕ, ((j : ℝ) + 1) ^ ⌈q⌉₊ * Real.exp (-(2 * c - c) * (j : ℝ) ^ 2)) *
        γ ^ ⌈q⌉₊ * Real.exp (-c * r ^ 2 / t)) := by
  have hc := hP.pos
  have hs : 0 < √t := Real.sqrt_pos.2 ht
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hvol : μ (ball x (γ * √t)) ≤
      ENNReal.ofReal (max κ 0 * γ ^ ⌈q⌉₊) * ENNReal.ofReal (√t ^ q) := by
    rw [← ofReal_measureReal, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((hV x _ (mul_pos hγ0 hs)).trans ?_)
    rw [Real.mul_rpow hγ0.le hs.le, ← mul_assoc]
    exact mul_le_mul (mul_le_mul (le_max_left κ 0) (rpow_le_pow_ceil hγ q) (by positivity)
      (le_max_right κ 0)) le_rfl (by positivity) (by positivity)
  set V := ENNReal.ofReal (√t ^ q)
  have hVt : V ≠ ∞ := ENNReal.ofReal_ne_top
  have h := setLIntegral_compl_ball_le_of_mul_le_exp μ x
    (F := fun a => ‖B.heatKernel ν t a x‖ₑ ^ 2 * V) (m := ⌈q⌉₊) (K := ENNReal.ofReal (max κ 0))
    (V := V) (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hs q)).ne' hVt (sq_nonneg (max C 0)) hs
    (by positivity) (by linarith : c < 2 * c) hr (fun a => ?_) (fun j => ?_)
  · rw [lintegral_mul_const' _ _ hVt] at h
    calc μ (ball x (γ * √t)) * ∫⁻ a in (ball x r)ᶜ, ‖B.heatKernel ν t a x‖ₑ ^ 2 ∂μ
        ≤ ENNReal.ofReal (max κ 0 * γ ^ ⌈q⌉₊) * V *
            ∫⁻ a in (ball x r)ᶜ, ‖B.heatKernel ν t a x‖ₑ ^ 2 ∂μ := by
          gcongr
      _ = ENNReal.ofReal (max κ 0 * γ ^ ⌈q⌉₊) *
            ((∫⁻ a in (ball x r)ᶜ, ‖B.heatKernel ν t a x‖ₑ ^ 2 ∂μ) * V) := by ring
      _ ≤ ENNReal.ofReal (max κ 0 * γ ^ ⌈q⌉₊) * (ENNReal.ofReal (max C 0 ^ 2 *
            (Real.exp (-c * (r / √t) ^ 2) * ∑' j : ℕ, ((j : ℝ) + 1) ^ ⌈q⌉₊ *
              Real.exp (-(2 * c - c) * (j : ℝ) ^ 2))) * ENNReal.ofReal (max κ 0)) := by
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            neg_mul_sq_div_eq_neg_mul_div_sqrt_sq _ _ ht.le]
          congr 1
          ring
  · have h1 := (hP.le t ht ht1 x a).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le)
    rw [eNorm_eq_iff_norm_eq.2 (B.norm_heatKernel_symm t a x), ← ofReal_norm, mul_assoc, ← sq,
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
      ← neg_mul_sq_div_eq_neg_mul_div_sqrt_sq _ _ ht.le]
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by positivity) h1 2).trans_eq ?_)
    rw [mul_pow, ← Real.exp_nat_mul]
    ring_nf
  · have hj : (0 : ℝ) < (j + 1) * √t := by positivity
    rw [← ofReal_measureReal, ← ENNReal.ofReal_mul (le_max_right κ 0),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (Nat.cast_nonneg _)
      zero_le_one, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      ((hV x _ hj).trans (mul_natCast_add_one_mul_sqrt_rpow_le κ q t j))

/-- **The tail bound for power volumes**: if `μ(B(x, r)) ≤ κ r^q` for all `r > 0`, frequencies
comparable to the levels and the power Gaussian bound give the tail bound of order `⌈q⌉` with
rate `c` (`ContinuousSpectralBasis.heatTailBound_of_setLIntegral_compl_ball_le`,
`ContinuousSpectralBasis.PowerGaussianBound.measure_ball_mul_setLIntegral_compl_ball_le`). -/
theorem heatTailBound_of_measureReal_ball_le (hP : B.PowerGaussianBound ν q C c) {κ : ℝ}
    (hV : ∀ (x : M) (r : ℝ), 0 < r → μ.real (ball x r) ≤ κ * r ^ q) {c₀ : ℝ}
    (hν : B.FrequencyBound ν c₀) : ∃ C₂ : ℝ, B.HeatTailBound ν ⌈q⌉₊ C₂ c := by
  refine ⟨max C 0 ^ 2 * max κ 0 ^ 2 *
    ∑' j : ℕ, ((j : ℝ) + 1) ^ ⌈q⌉₊ * Real.exp (-(2 * c - c) * (j : ℝ) ^ 2),
    B.heatTailBound_of_setLIntegral_compl_ball_le
      (fun t ht _ => summable_exp_neg_mul_norm_basisFun_sq hν (hP.localWeylBound hν) ht) hP.pos
      (by have := hP.pos; positivity) fun t ht ht1 x r γ hr hγ => ?_⟩
  exact hP.measure_ball_mul_setLIntegral_compl_ball_le hV ht ht1 x hr hγ

/-- **The Davies–Gaffney estimate for power volumes**: if `μ(B(x, r)) ≤ κ r^q` for all `r > 0`,
frequencies comparable to the levels and the power Gaussian bound give the Davies–Gaffney estimate
with rate `c/2` (`ContinuousSpectralBasis.daviesGaffney_of_setLIntegral_compl_ball_le`,
`ContinuousSpectralBasis.PowerGaussianBound.setLIntegral_compl_ball_enorm_heatKernel_le`). -/
theorem daviesGaffney_of_measureReal_ball_le (hP : B.PowerGaussianBound ν q C c) {κ : ℝ}
    (hV : ∀ (x : M) (r : ℝ), 0 < r → μ.real (ball x r) ≤ κ * r ^ q) {c₀ : ℝ}
    (hν : B.FrequencyBound ν c₀) : ∃ C₃ : ℝ, B.DaviesGaffney ν C₃ (c / 2) :=
  ⟨_, B.daviesGaffney_of_setLIntegral_compl_ball_le
    (fun t ht _ => summable_exp_neg_mul_norm_basisFun_sq hν (hP.localWeylBound hν) ht)
    (half_pos hP.pos) (by have := hP.pos; positivity)
    fun t ht ht1 x r hr => hP.setLIntegral_compl_ball_enorm_heatKernel_le hV ht ht1 x hr⟩

/-- **Power Gaussian bounds give the kernel bound**: if `μ(B(x, r)) ≤ κ r^q` for all `r > 0`,
frequencies comparable to the levels and the power Gaussian bound of dimension `q` give the kernel
bound, with no doubling hypothesis: the local Weyl bound of dimension `q`
(`ContinuousSpectralBasis.PowerGaussianBound.localWeylBound`), the tail bound and the
Davies–Gaffney estimate feed the core theorem
(`ContinuousSpectralBasis.kernelBound_of_daviesGaffney_of_heatTailBound`). -/
theorem kernelBound_of_measureReal_ball_le (hP : B.PowerGaussianBound ν q C c) {κ : ℝ}
    (hV : ∀ (x : M) (r : ℝ), 0 < r → μ.real (ball x r) ≤ κ * r ^ q) {c₀ : ℝ}
    (hν : B.FrequencyBound ν c₀) : B.KernelBound ν := by
  obtain ⟨C₂, hT⟩ := hP.heatTailBound_of_measureReal_ball_le hV hν
  obtain ⟨C₃, hDG⟩ := hP.daviesGaffney_of_measureReal_ball_le hV hν
  exact kernelBound_of_daviesGaffney_of_heatTailBound hν (hP.localWeylBound hν) hDG hT

end PowerGaussianBound

/-! ### The kernel bound under doubling and Gaussian bounds -/

namespace GaussianBound

variable {B} {C c : ℝ} {A : ℝ≥0} {c₀ : ℝ}

/-- **Gaussian heat-kernel bounds give the kernel bound**: on a doubling space, frequencies
comparable to the levels and the Gaussian upper bound of the heat kernel give the kernel bound
(`ContinuousSpectralBasis.KernelBound`): for every smooth compactly supported real `h` the row
integrals `∫ |κ_{h,k}(x, y)| dμ(y)` are bounded uniformly in `k` and `x`. The local Weyl bound
(`ContinuousSpectralBasis.GaussianBound.exists_localWeylBound`), the tail bound
(`ContinuousSpectralBasis.GaussianBound.heatTailBound`) and the Davies–Gaffney estimate
(`ContinuousSpectralBasis.GaussianBound.daviesGaffney`) feed the core theorem
(`ContinuousSpectralBasis.kernelBound_of_daviesGaffney_of_heatTailBound`).
Coulhon–Kerkyacharian–Petrushev, Theorem 3.4 with the estimate (2.10), here by the
Davies–Gaffney estimate in complex time (Coulhon–Sikora, Proposition 2.2). -/
theorem kernelBound (hG : B.GaussianBound ν C c) (hμ : μ.BallDoubling A)
    (hν : B.FrequencyBound ν c₀) : B.KernelBound ν := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (A : ℝ≥0) one_lt_two
  obtain ⟨C_W, hW⟩ := hG.exists_localWeylBound hμ hν
  obtain ⟨C₂, hT⟩ := hG.heatTailBound hμ hn.le hν
  obtain ⟨C₃, hDG⟩ := hG.daviesGaffney hμ hν
  exact kernelBound_of_daviesGaffney_of_heatTailBound hν hW hDG hT

/-- **Uniform bounds of the multipliers on `L_p`** under doubling and Gaussian bounds: for every
smooth compactly supported real `h` one constant bounds `‖T_{h,k}‖_{L_p → L_p}` for every
`1 ≤ p ≤ ∞` and every `k`
(`ContinuousSpectralBasis.KernelBound.exists_norm_multiplier_le`,
`ContinuousSpectralBasis.GaussianBound.kernelBound`). -/
theorem exists_norm_multiplier_le_of_ballDoubling (hG : B.GaussianBound ν C c)
    (hμ : μ.BallDoubling A) (hν : B.FrequencyBound ν c₀) {h : ℝ → ℝ}
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (hh : HasCompactSupport h) :
    ∃ C' : ℝ, ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ), ‖B.multiplier (p := p) ν h k‖ ≤ C' :=
  (hG.kernelBound hμ hν).exists_norm_multiplier_le hν hs hh

/-- **The Nikolskii property of diffusion polynomials** under doubling and Gaussian bounds: the
scheme of the basis has the Nikolskii property of dimension `log₂ A`
(`ContinuousSpectralBasis.hasNikolskii_basisScheme_of_kernelBound` with the local Weyl bound of
`ContinuousSpectralBasis.GaussianBound.exists_localWeylBound`; `A ≥ 1` for `μ ≠ 0` by
`MeasureTheory.Measure.BallDoubling.one_le_of_isFiniteMeasure`). For `μ = 0` every sup norm
vanishes. -/
theorem hasNikolskii_basisScheme_of_ballDoubling (hG : B.GaussianBound ν C c)
    (hμ : μ.BallDoubling A) (hν : B.FrequencyBound ν c₀) :
    B.basisScheme.HasNikolskii (Real.logb 2 A) := by
  rcases eq_or_ne μ 0 with hμ0 | hμ0
  · subst hμ0
    exact ⟨fun p _ => ⟨0, le_rfl, fun n _ a _ => by simp⟩⟩
  obtain ⟨C_W, hW⟩ := hG.exists_localWeylBound hμ hν
  exact hasNikolskii_basisScheme_of_kernelBound (hG.kernelBound hμ hν) hν hW
    (Real.logb_nonneg one_lt_two (by exact_mod_cast hμ.one_le_of_isFiniteMeasure hμ0))

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Besov spaces of diffusion polynomials as interpolation spaces** under doubling and Gaussian
bounds: for `0 < s < r` and `1 ≤ q ≤ ∞`, `f ∈ B^s_{p,q}` iff `f` lies in the real interpolation
space `(L_p, J_r(L_p))_{s/r,q}`
(`ContinuousSpectralBasis.KernelBound.memBesov_iff_memInclKMethod_spectralBesselPotential`,
`ContinuousSpectralBasis.GaussianBound.kernelBound`). -/
theorem memBesov_iff_memInclKMethod_of_ballDoubling (hG : B.GaussianBound ν C c)
    (hμ : μ.BallDoubling A) (hν : B.FrequencyBound ν c₀) {r s : ℝ} (hs : 0 < s) (hsr : s < r)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {f : Lp ℂ p μ} :
    B.basisScheme.MemBesov p s q f ↔
      ApproximationScheme.MemInclKMethod
        ((B.spectralBesselPotential (p := p) ν r).restrictScalars ℝ) (s / r) q f :=
  (hG.kernelBound hμ hν).memBesov_iff_memInclKMethod_spectralBesselPotential hν hs hsr hq

/-- **Besov spaces of diffusion polynomials by smooth dyadic blocks** under doubling and Gaussian
bounds: for `c₀ ≤ 2^k₀`, `s > 0` and `1 ≤ q ≤ ∞`, `f ∈ B^s_{p,q}` iff
`‖T_{η,k₀} f‖_p + ‖(2^(ks) ‖T_{φ,k+k₀+1} f‖_p)_k‖_{ℓ_q} < ∞`
(`ContinuousSpectralBasis.memBesov_iff_dyadicBumpBlocks`,
`ContinuousSpectralBasis.GaussianBound.kernelBound`); Coulhon–Kerkyacharian–Petrushev,
Definition 6.1. -/
theorem memBesov_iff_dyadicBumpBlocks_of_ballDoubling (hG : B.GaussianBound ν C c)
    (hμ : μ.BallDoubling A) (hν : B.FrequencyBound ν c₀) {k₀ : ℕ} (hk₀ : c₀ ≤ 2 ^ k₀) {s : ℝ}
    (hs : 0 < s) {q : ℝ≥0∞} (hq : 1 ≤ q) {f : Lp ℂ p μ} :
    B.basisScheme.MemBesov p s q f ↔
      ‖B.multiplier ν spectralCutoff k₀ f‖ₑ + ENNReal.lqNorm q (fun k => ENNReal.dyadicWeight s k *
        ‖B.multiplier ν dyadicBump (k + k₀ + 1) f‖ₑ) < ∞ :=
  memBesov_iff_dyadicBumpBlocks (hG.kernelBound hμ hν) hν hk₀ hs hq

end GaussianBound

end ContinuousSpectralBasis
