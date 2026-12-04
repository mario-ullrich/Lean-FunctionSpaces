/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/
module

public import FunctionSpaces.MeasureSpaces.Spectral.SpectralMultipliers

/-!
# The Nikolskii inequality of diffusion polynomials for every `p`

Let `(e_i)` be a continuous spectral basis of `L_2(μ)` (`ContinuousSpectralBasis`) with bounded
continuous representatives `ẽ_i` and levels `λ(i)`, satisfying the local Weyl bound
`∑_{λ(i) < n} |ẽ_i(x)|² ≤ C n^D` of dimension `D ≥ 0` (`ContinuousSpectralBasis.LocalWeylBound`),
and let `ν_i` be frequencies comparable to the levels (`ContinuousSpectralBasis.FrequencyBound`)
for which the kernels of the spectral multipliers satisfy the kernel bound
(`ContinuousSpectralBasis.KernelBound`). The local Weyl bound alone gives the Nikolskii inequality
for `0 < p ≤ 2` (`ContinuousSpectralBasis.hasNikolskiiAt_basisScheme`); together with the kernel
bound it holds for every `0 < p ≤ ∞`.

* **The kernel is bounded by the local Weyl bound**
  (`ContinuousSpectralBasis.norm_multiplierKernel_le_of_localWeyl`): if `|h| ≤ H`, `h(u) = 0` for
  `u > R` and `c (√R 2^k + 1) < n`, then `|K_{h,k}(x, y)| ≤ H C n^D`, by the Cauchy–Schwarz
  inequality over the finitely many indices of level `< n`. For compactly supported `h` the kernel
  is continuous in `y` (`ContinuousSpectralBasis.continuous_multiplierKernel_right`).
* **Diffusion polynomials reproduce themselves**
  (`ContinuousSpectralBasis.multiplierBCF_spectralCutoff_toLp`,
  `ContinuousSpectralBasis.apply_eq_integral_multiplierKernel`): a multiplier maps `ẽ_j` to
  `h(ν_j²/4^k) ẽ_j` (`ContinuousSpectralBasis.multiplierBCF_toLp_basisFun`,
  `ContinuousSpectralBasis.multiplier_toLp_basisFun`). For `a` in the span of level
  `< n` and `c n ≤ 2^k`, the cut-off multiplier gives `T_{η,k} a = a`, hence
  `a(x) = ∫ K_{η,k}(x, y) a(y) dμ(y)` at every point `x`. Every index of level `< n` has frequency
  `ν_i ≤ c n ≤ 2^k`, where `η(ν_i²/4^k) = 1`.
* **The Nikolskii inequality for `1 ≤ p ≤ ∞`**
  (`ContinuousSpectralBasis.enorm_apply_le_of_kernelBound`): if `∫ |K_{η,k}(x, y)| dμ(y) ≤ A` for
  all `k` and `x`, then `|a(x)| ≤ A^(1 - 1/p) (C (6c²)^D)^(1/p) n^(D/p) ‖a‖_p` for every `a` in the
  span of level `< n`, `n ≥ 1`. For `k` with `c n ≤ 2^k ≤ 2 c n`, the kernel `K_{η,k}` is a sum over
  the levels `< N = ⌊5 c² n⌋ + 1 ≤ 6 c² n`, so `|K_{η,k}| ≤ C (6 c² n)^D`, and Schur's test at one
  point (`MeasureTheory.enorm_integral_mul_le_of_ae_le`) gives the bound.
* **The Nikolskii property and the Besov embeddings for every `p`**
  (`ContinuousSpectralBasis.hasNikolskii_basisScheme_of_kernelBound`,
  `ContinuousSpectralBasis.hasNikolskiiAt_basisScheme_of_kernelBound`,
  `ContinuousSpectralBasis.memBesov_exists_inclusion_eq_of_kernelBound`,
  `ContinuousSpectralBasis.memBesov_exists_boundedContinuous_of_kernelBound`): the scheme of the
  basis has the Nikolskii property of dimension `D`, so it satisfies the Nikolskii bound at every
  `0 < p ≤ ∞`, for `p < 1` by the bootstrap of Ditzian and Prymak. Hence for every `0 < p ≤ ∞` the
  Besov embeddings `B^s_{p,q} ⊆ B^{s - D(1/p - 1/r)}_{r,q}`, `p ≤ r ≤ ∞`, hold, and for `s > D/p`
  the elements of `B^s_{p,q}` are continuous.
-/

@[expose] public section

open MeasureTheory Filter Function ComplexConjugate FunctionScheme
open scoped ENNReal BoundedContinuousFunction

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]

namespace ContinuousSpectralBasis

variable {ι : Type*} {μ : Measure M} [IsFiniteMeasure μ] {B : ContinuousSpectralBasis ι μ}
  {ν : ι → ℝ} {c : ℝ}

/-! ### The pointwise bound of the kernel -/

/-- **The kernel is continuous in the second variable** for compactly supported `h`: for every
point `x`, `y ↦ K_{h,k}(x, y)` is a finite sum of continuous functions of `y`
(`ContinuousSpectralBasis.multiplierKernel_eq_sum_of_support_subset`). -/
theorem continuous_multiplierKernel_right (hν : B.FrequencyBound ν c) {h : ℝ → ℝ}
    (hh : HasCompactSupport h) (k : ℕ) (x : M) : Continuous (B.multiplierKernel ν h k x) := by
  obtain ⟨n, hn⟩ := (hν.eventually_support_subset hh k).exists
  have heq : B.multiplierKernel ν h k x = fun y => ∑ i ∈ B.spectralLevelSet n,
      ((h (ν i ^ 2 / 4 ^ k) : ℝ) : ℂ) * (B.basisFun i x * conj (B.basisFun i y)) :=
    funext fun y => multiplierKernel_eq_sum_of_support_subset hn x y
  rw [heq]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_const.mul
    (Complex.continuous_conj.comp (B.basisFun i).continuous))

/-- **The kernel is bounded by the local Weyl bound**: under the local Weyl bound of dimension `D`
with constant `C`, if `|h(u)| ≤ H` for every `u`, `h(u) = 0` for `u > R`, `n ≥ 1` and
`c (√R 2^k + 1) < n`, then `|K_{h,k}(x, y)| ≤ H C n^D` for all points `x`, `y`. The kernel is the
sum over the levels `< n` (`ContinuousSpectralBasis.multiplierKernel_eq_sum`), and by the
Cauchy–Schwarz inequality (Mathlib's `Real.sum_mul_le_sqrt_mul_sqrt`)
`∑_{λ(i) < n} |ẽ_i(x)| |ẽ_i(y)| ≤ (C n^D)^(1/2) (C n^D)^(1/2)`. -/
theorem norm_multiplierKernel_le_of_localWeyl {D C : ℝ} (hW : B.LocalWeylBound D C)
    (hν : B.FrequencyBound ν c) {h : ℝ → ℝ} {R H : ℝ} (hR : ∀ u, R < u → h u = 0)
    (hH : ∀ u, |h u| ≤ H) {k n : ℕ} (hn1 : 1 ≤ n) (hn : c * (√R * 2 ^ k + 1) < n) (x y : M) :
    ‖B.multiplierKernel ν h k x y‖ ≤ H * (C * (n : ℝ) ^ D) := by
  rw [multiplierKernel_eq_sum hν hR hn]
  set t := B.spectralLevelSet n
  have hCn : 0 ≤ C * (n : ℝ) ^ D := mul_nonneg hW.nonneg (by positivity)
  have hCS : ∑ i ∈ t, ‖B.basisFun i x‖ * ‖B.basisFun i y‖ ≤ C * (n : ℝ) ^ D :=
    calc ∑ i ∈ t, ‖B.basisFun i x‖ * ‖B.basisFun i y‖
        ≤ √(∑ i ∈ t, ‖B.basisFun i x‖ ^ 2) * √(∑ i ∈ t, ‖B.basisFun i y‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt t _ _
      _ ≤ √(C * (n : ℝ) ^ D) * √(C * (n : ℝ) ^ D) := by
          gcongr
          · exact hW.le n hn1 x
          · exact hW.le n hn1 y
      _ = C * (n : ℝ) ^ D := Real.mul_self_sqrt hCn
  calc ‖∑ i ∈ t, ((h (ν i ^ 2 / 4 ^ k) : ℝ) : ℂ) * (B.basisFun i x * conj (B.basisFun i y))‖
      ≤ ∑ i ∈ t, H * (‖B.basisFun i x‖ * ‖B.basisFun i y‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hH _) (by positivity)
    _ = H * ∑ i ∈ t, ‖B.basisFun i x‖ * ‖B.basisFun i y‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ H * (C * (n : ℝ) ^ D) := mul_le_mul_of_nonneg_left hCS ((abs_nonneg _).trans (hH 0))

/-! ### Diffusion polynomials reproduce themselves -/

variable (B) in
/-- **Orthonormality in `L_1`**: the coefficient functional on `L_1` at the class of `ẽ_j` is `1`
for `i = j` and `0` otherwise (`ContinuousSpectralBasis.spectralCoeff_toLp_basisFun` at
`p = 1`). -/
theorem spectralCoeffL1_toLp_basisFun [DecidableEq ι] (i j : ι) :
    B.spectralCoeffL1 i (BoundedContinuousFunction.toLp 1 μ ℂ (B.basisFun j)) =
      if i = j then 1 else 0 := by
  rw [← B.spectralCoeff_toLp_basisFun (p := 1), B.spectralCoeff_toLp, B.spectralCoeffL1_apply]
  refine integral_congr_ae ?_
  filter_upwards [BoundedContinuousFunction.coeFn_toLp (E := ℂ) 1 μ ℂ (B.basisFun j)] with x hx
  rw [hx]

/-- **The multiplier on a basis function**: for compactly supported `h`, the multiplier on `L_1`
maps the class of `ẽ_j` to `h(ν_j²/4^k) ẽ_j`. In the finite sum defining the multiplier only the
term `i = j` survives, by orthonormality
(`ContinuousSpectralBasis.spectralCoeffL1_toLp_basisFun`); if `j` is not in the range of
summation, then `h(ν_j²/4^k) = 0`. -/
theorem multiplierBCF_toLp_basisFun (hν : B.FrequencyBound ν c) {h : ℝ → ℝ}
    (hh : HasCompactSupport h) (k : ℕ) (j : ι) :
    B.multiplierBCF ν h k (BoundedContinuousFunction.toLp 1 μ ℂ (B.basisFun j)) =
      ((h (ν j ^ 2 / 4 ^ k) : ℝ) : ℂ) • B.basisFun j := by
  classical
  obtain ⟨N, hN⟩ := (hν.eventually_support_subset hh k).exists
  rw [multiplierBCF_apply_eq_sum hN, Finset.sum_eq_single j]
  · simp [B.spectralCoeffL1_toLp_basisFun]
  · intro i _ hij
    simp [B.spectralCoeffL1_toLp_basisFun, hij]
  · intro hj
    have h0 : h (ν j ^ 2 / 4 ^ k) = 0 := by
      by_contra h0
      exact hj (hN (mem_support.2 h0))
    simp [h0]

/-- **The multiplier on a basis function in `L_p`**: for compactly supported `h` and
`1 ≤ p ≤ ∞`, `T_{h,k}` maps the class of `ẽ_j` in `L_p` to `h(ν_j²/4^k)` times it
(`ContinuousSpectralBasis.multiplierBCF_toLp_basisFun`). -/
theorem multiplier_toLp_basisFun {p : ℝ≥0∞} [Fact (1 ≤ p)] (hν : B.FrequencyBound ν c)
    {h : ℝ → ℝ} (hh : HasCompactSupport h) (k : ℕ) (j : ι) :
    B.multiplier ν h k (BoundedContinuousFunction.toLp p μ ℂ (B.basisFun j)) =
      ((h (ν j ^ 2 / 4 ^ k) : ℝ) : ℂ) • BoundedContinuousFunction.toLp p μ ℂ (B.basisFun j) := by
  rw [multiplier_apply, BoundedContinuousFunction.inclusionOfExponentLe_toLp,
    multiplierBCF_toLp_basisFun hν hh, map_smul]

/-- **The cut-off is `1` on the low levels**: if `c n ≤ 2^k`, every index of level `< n` has
`η(ν_i²/4^k) = 1`, since `ν_i ≤ c n ≤ 2^k`. -/
theorem FrequencyBound.spectralCutoff_eq_one_of_level_lt (hν : B.FrequencyBound ν c) {n k : ℕ}
    (hnk : c * n ≤ 2 ^ k) {i : ι} (hi : B.level i < n) : spectralCutoff (ν i ^ 2 / 4 ^ k) = 1 := by
  have h4 : (0 : ℝ) < 4 ^ k := by positivity
  have h24 : ((2 : ℝ) ^ k) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hle : ν i ^ 2 / 4 ^ k ≤ 1 := by
    rw [div_le_one h4, ← h24]
    exact pow_le_pow_left₀ (hν.nonneg i) ((hν.freq_le_of_level_lt hi).trans hnk) 2
  exact spectralCutoff_eq_one (by rwa [abs_of_nonneg (by positivity)])

/-- **Diffusion polynomials reproduce themselves**: for `a` in the span of level `< n` and
`c n ≤ 2^k`, the cut-off multiplier `T_{η,k}` maps the class of `a` in `L_1` to `a`. Both sides
are linear in `a`, so it suffices to check the basis functions `ẽ_i` of level `< n`, which span;
`T_{η,k} ẽ_i = η(ν_i²/4^k) ẽ_i` (`ContinuousSpectralBasis.multiplierBCF_toLp_basisFun`), and
`η(ν_i²/4^k) = 1` (`ContinuousSpectralBasis.FrequencyBound.spectralCutoff_eq_one_of_level_lt`). -/
theorem multiplierBCF_spectralCutoff_toLp (hν : B.FrequencyBound ν c) {n k : ℕ}
    (hnk : c * n ≤ 2 ^ k) {a : M →ᵇ ℂ} (ha : a ∈ B.basisSpan n) :
    B.multiplierBCF ν spectralCutoff k (BoundedContinuousFunction.toLp 1 μ ℂ a) = a := by
  suffices hle : B.basisSpan n ≤ LinearMap.ker (((B.multiplierBCF ν spectralCutoff k).comp
      (BoundedContinuousFunction.toLp 1 μ ℂ) - ContinuousLinearMap.id ℂ (M →ᵇ ℂ) :
        (M →ᵇ ℂ) →L[ℂ] (M →ᵇ ℂ)) : (M →ᵇ ℂ) →ₗ[ℂ] (M →ᵇ ℂ)) by
    have h0 := LinearMap.mem_ker.1 (hle ha)
    rwa [ContinuousLinearMap.coe_coe, sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, sub_eq_zero] at h0
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, hi, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    sub_eq_zero, multiplierBCF_toLp_basisFun hν hasCompactSupport_spectralCutoff,
    hν.spectralCutoff_eq_one_of_level_lt hnk hi, Complex.ofReal_one, one_smul]

/-- **The reproducing formula**: for `a` in the span of level `< n` and `c n ≤ 2^k`,
`a(x) = ∫ K_{η,k}(x, y) a(y) dμ(y)` at every point `x`, by
`ContinuousSpectralBasis.multiplierBCF_spectralCutoff_toLp` and the integral representation of the
multiplier (`ContinuousSpectralBasis.multiplierBCF_apply`). -/
theorem apply_eq_integral_multiplierKernel (hν : B.FrequencyBound ν c) {n k : ℕ}
    (hnk : c * n ≤ 2 ^ k) {a : M →ᵇ ℂ} (ha : a ∈ B.basisSpan n) (x : M) :
    a x = ∫ y, B.multiplierKernel ν spectralCutoff k x y * a y ∂μ := by
  calc a x = B.multiplierBCF ν spectralCutoff k (BoundedContinuousFunction.toLp 1 μ ℂ a) x := by
        rw [multiplierBCF_spectralCutoff_toLp hν hnk ha]
    _ = ∫ y, B.multiplierKernel ν spectralCutoff k x y * a y ∂μ := by
        rw [multiplierBCF_apply hν hasCompactSupport_spectralCutoff]
        refine integral_congr_ae ?_
        filter_upwards [BoundedContinuousFunction.coeFn_toLp (E := ℂ) 1 μ ℂ a] with y hy
        rw [hy]

/-! ### The Nikolskii inequality for `1 ≤ p ≤ ∞` -/

/-- **The cut-off kernel at the scale of the level `n`**: under the local Weyl bound of dimension
`D ≥ 0` with constant `C`, for `n ≥ 1` and `2^k ≤ 2 c n`,
`|K_{η,k}(x, y)| ≤ C (6 c²)^D n^D` for all points `x`, `y`. Since `η(u) = 0` for `u > 4`, the
kernel is a sum over the levels `< N = ⌊5 c² n⌋ + 1`
(`c (2 · 2^k + 1) ≤ c (4 c n + 1) ≤ 5 c² n < N`), and `N ≤ 6 c² n`; so
`ContinuousSpectralBasis.norm_multiplierKernel_le_of_localWeyl` with `|η| ≤ 1` gives
`|K_{η,k}| ≤ C N^D ≤ C (6 c² n)^D`. -/
theorem norm_multiplierKernel_spectralCutoff_le (hν : B.FrequencyBound ν c) {D C : ℝ}
    (hW : B.LocalWeylBound D C) (hD : 0 ≤ D) {n k : ℕ} (hn : 1 ≤ n) (hk : (2 : ℝ) ^ k ≤ 2 * (c * n))
    (x y : M) :
    ‖B.multiplierKernel ν spectralCutoff k x y‖ ≤ C * (6 * c ^ 2) ^ D * (n : ℝ) ^ D := by
  have hc := hν.one_le
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcn : 1 ≤ c * n := one_le_mul_of_one_le_of_one_le hc hn'
  have hc2n : 1 ≤ c ^ 2 * n := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc) hn'
  have hcc : c ≤ c ^ 2 * n := by nlinarith
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hR : ∀ u, 4 < u → spectralCutoff u = 0 := fun u hu =>
    spectralCutoff_eq_zero (by rw [abs_of_pos (by linarith)]; exact hu.le)
  have hH : ∀ u, |spectralCutoff u| ≤ 1 := fun u => by
    rw [abs_of_nonneg (spectralCutoff_nonneg u)]; exact spectralCutoff_le_one u
  have hN : c * (√4 * 2 ^ k + 1) < ((⌊5 * c ^ 2 * n⌋₊ + 1 : ℕ) : ℝ) :=
    calc c * (√4 * 2 ^ k + 1) = c * (2 * 2 ^ k) + c := by rw [h4]; ring
      _ ≤ c * (2 * (2 * (c * n))) + c ^ 2 * n :=
          add_le_add (mul_le_mul_of_nonneg_left (by linarith) hc0) hcc
      _ = 5 * c ^ 2 * n := by ring
      _ < ((⌊5 * c ^ 2 * n⌋₊ + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
  have hNle : ((⌊5 * c ^ 2 * n⌋₊ + 1 : ℕ) : ℝ) ≤ 6 * c ^ 2 * n := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ 5 * c ^ 2 * n)]
  calc ‖B.multiplierKernel ν spectralCutoff k x y‖
      ≤ 1 * (C * ((⌊5 * c ^ 2 * n⌋₊ + 1 : ℕ) : ℝ) ^ D) :=
        norm_multiplierKernel_le_of_localWeyl hW hν hR hH (Nat.le_add_left 1 _) hN x y
    _ ≤ C * (6 * c ^ 2 * n) ^ D := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hNle hD) hW.nonneg
    _ = C * (6 * c ^ 2) ^ D * (n : ℝ) ^ D := by
        rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _), mul_assoc]

/-- **The Nikolskii inequality for `1 ≤ p ≤ ∞`** under the local Weyl bound of dimension
`D ≥ 0` with constant `C`: if `∫ |K_{η,k}(x, y)| dμ(y) ≤ A` for every scale `k` and every point
`x`, then for every `a` in the span of level `< n`, `n ≥ 1`, and every point `x`,
`|a(x)| ≤ A^(1 - 1/p) (C (6 c²)^D)^(1/p) n^(D/p) ‖a‖_p`, with `1/∞ = 0`. For `k` with
`c n ≤ 2^k ≤ 2 c n` (Mathlib's `exists_nat_pow_near`), `a(x) = ∫ K_{η,k}(x, y) a(y) dμ(y)`
(`ContinuousSpectralBasis.apply_eq_integral_multiplierKernel`) and
`|K_{η,k}| ≤ C (6 c²)^D n^D` (`ContinuousSpectralBasis.norm_multiplierKernel_spectralCutoff_le`);
Schur's test at one point (`MeasureTheory.enorm_integral_mul_le_of_ae_le`) gives the bound. -/
theorem enorm_apply_le_of_kernelBound (hν : B.FrequencyBound ν c) {D C : ℝ}
    (hW : B.LocalWeylBound D C) (hD : 0 ≤ D) {A : ℝ≥0∞}
    (hA : ∀ k x, ∫⁻ y, ‖B.multiplierKernel ν spectralCutoff k x y‖ₑ ∂μ ≤ A) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) {a : M →ᵇ ℂ} (ha : a ∈ B.basisSpan n) (x : M) :
    ‖a x‖ₑ ≤ A ^ (1 - p.toReal⁻¹) * ENNReal.ofReal (C * (6 * c ^ 2) ^ D) ^ p.toReal⁻¹ *
      (n : ℝ≥0∞) ^ (D * p.toReal⁻¹) * eLpNorm a p μ := by
  have hcn : 1 ≤ c * n := one_le_mul_of_one_le_of_one_le hν.one_le (by exact_mod_cast hn)
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near hcn one_lt_two
  have hk : (2 : ℝ) ^ (m + 1) ≤ 2 * (c * n) := by rw [pow_succ']; linarith
  have hX : 0 ≤ C * (6 * c ^ 2) ^ D := mul_nonneg hW.nonneg (by positivity)
  have hsup : ∀ y, ‖B.multiplierKernel ν spectralCutoff (m + 1) x y‖ₑ ≤
      ENNReal.ofReal (C * (6 * c ^ 2) ^ D * (n : ℝ) ^ D) := fun y => by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_multiplierKernel_spectralCutoff_le hν hW hD hn hk x y)
  have hsplit : ENNReal.ofReal (C * (6 * c ^ 2) ^ D * (n : ℝ) ^ D) ^ p.toReal⁻¹ =
      ENNReal.ofReal (C * (6 * c ^ 2) ^ D) ^ p.toReal⁻¹ * (n : ℝ≥0∞) ^ (D * p.toReal⁻¹) := by
    rw [ENNReal.ofReal_mul hX, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 ENNReal.toReal_nonneg),
      ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg n) hD, ENNReal.ofReal_natCast,
      ← ENNReal.rpow_mul]
  rw [apply_eq_integral_multiplierKernel hν hm2.le ha x]
  refine (enorm_integral_mul_le_of_ae_le hp
    (g := fun y => B.multiplierKernel ν spectralCutoff (m + 1) x y)
    ((measurable_multiplierKernel hν hasCompactSupport_spectralCutoff (m + 1)).comp
      (measurable_prodMk_left (x := x))).aestronglyMeasurable
    a.continuous.aestronglyMeasurable (hA (m + 1) x) (ae_of_all _ hsup)).trans_eq ?_
  rw [hsplit]
  ring

/-! ### The Nikolskii property and the Besov embeddings for every `p` -/

/-- **The Nikolskii property of diffusion polynomials** under the local Weyl bound of dimension
`D ≥ 0` and the kernel bound: the scheme of the basis has the Nikolskii property of dimension `D`
(`FunctionScheme.HasNikolskii`), that is, for every `1 ≤ p ≤ ∞` there is `C'` with
`‖a‖_∞ ≤ C' n^(D/p) ‖a‖_p` for every approximant `a` of complexity `n ≥ 1`. The kernel bound for
the cut-off `η` gives `A < ∞` with `∫ |K_{η,k}(x, y)| dμ(y) ≤ A` for all `k` and `x`;
`ContinuousSpectralBasis.enorm_apply_le_of_kernelBound` bounds the approximant at every point, and
`FunctionScheme.HasNikolskii.of_eLpNorm_top_le` turns these bounds in `[0, ∞]` into the
property. -/
theorem hasNikolskii_basisScheme_of_kernelBound (hK : B.KernelBound ν)
    (hν : B.FrequencyBound ν c) {D C : ℝ} (hW : B.LocalWeylBound D C) (hD : 0 ≤ D) :
    B.basisScheme.HasNikolskii D := by
  obtain ⟨A, hAt, hA⟩ := hK.bound spectralCutoff contDiff_spectralCutoff
    hasCompactSupport_spectralCutoff
  refine HasNikolskii.of_eLpNorm_top_le fun p hp hpt => ⟨A ^ (1 - p.toReal⁻¹) *
    ENNReal.ofReal (C * (6 * c ^ 2) ^ D) ^ p.toReal⁻¹, ?_, fun n hn _ hb => ?_⟩
  · have hq : p.toReal⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hpt hp)
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hq) hAt)
      (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) ENNReal.ofReal_ne_top)
  obtain ⟨a, ha, rfl⟩ := B.mem_basisScheme.1 hb
  have hae := BoundedContinuousFunction.coeFn_toLp (E := ℂ) ∞ μ ℝ a
  rw [eLpNorm_congr_ae hae, eLpNorm_congr_ae hae,
    eLpNorm_exponent_top a.continuous.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_eNorm_bound
    (ae_of_all _ fun x => enorm_apply_le_of_kernelBound hν hW hD hA hp hn ha x)

/-- **The Nikolskii bound at every exponent** under the local Weyl bound of dimension `D ≥ 0` and
the kernel bound: the scheme of the basis satisfies the Nikolskii bound of dimension `D` at every
`0 < p ≤ ∞` (`FunctionScheme.HasNikolskiiAt`), by its Nikolskii property
(`ContinuousSpectralBasis.hasNikolskii_basisScheme_of_kernelBound`), for `p < 1` through the
bootstrap of Ditzian and Prymak (`FunctionScheme.HasNikolskii.hasNikolskiiAt`). The local Weyl
bound alone gives it for `0 < p ≤ 2` (`ContinuousSpectralBasis.hasNikolskiiAt_basisScheme`). -/
theorem hasNikolskiiAt_basisScheme_of_kernelBound (hK : B.KernelBound ν)
    (hν : B.FrequencyBound ν c) {D C : ℝ} (hW : B.LocalWeylBound D C) (hD : 0 ≤ D) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) : B.basisScheme.HasNikolskiiAt D p :=
  (hasNikolskii_basisScheme_of_kernelBound hK hν hW hD).hasNikolskiiAt hp0

/-- **The Besov embedding of a continuous spectral basis for every `p`**: under the local Weyl
bound of dimension `D ≥ 0` and the kernel bound, for `0 < p ≤ r ≤ ∞`, `0 < q ≤ ∞` and
`s > α = D(1/p - 1/r)`, every `f ∈ B^s_{p,q}` of the scheme of the basis is the inclusion of some
`g ∈ L_r` lying in `B^{s - α}_{r,q}`. This is
`FunctionScheme.MemBesov.exists_inclusion_eq_of_nikolskii` with the Nikolskii bound at `p` of
`ContinuousSpectralBasis.hasNikolskiiAt_basisScheme_of_kernelBound`; for `p ≤ 2` the local Weyl
bound alone suffices (`ContinuousSpectralBasis.memBesov_exists_inclusion_eq_of_localWeyl`). -/
theorem memBesov_exists_inclusion_eq_of_kernelBound (hK : B.KernelBound ν)
    (hν : B.FrequencyBound ν c) {D C : ℝ} (hW : B.LocalWeylBound D C) (hD : 0 ≤ D)
    {p r : ℝ≥0∞} (hp0 : p ≠ 0) (hpr : p ≤ r) {s : ℝ} (hs : nikolskiiExponent D p r < s)
    {q : ℝ≥0∞} (hq0 : q ≠ 0) {f : Lp ℂ p μ} (hf : B.basisScheme.MemBesov p s q f) :
    ∃ g : Lp ℂ r μ, Lp.inclusionOfExponentLeLinear (𝕜 := ℝ) μ hpr g = f ∧
      B.basisScheme.MemBesov r (s - nikolskiiExponent D p r) q g :=
  hf.exists_inclusion_eq_of_nikolskii (hasNikolskiiAt_basisScheme_of_kernelBound hK hν hW hD hp0)
    hD hp0 hpr hs hq0

/-- **Besov functions of a continuous spectral basis are continuous, for every `p`**: if `μ`
charges every nonempty open set and the basis satisfies the local Weyl bound of dimension `D ≥ 0`
and the kernel bound, then for `0 < p ≤ ∞`, `0 < q ≤ ∞` and `s > D/p` every `f ∈ B^s_{p,q}` of the
scheme of the basis has a bounded continuous representative. The scheme of the basis has
continuous approximants (`FunctionScheme.hasContinuousApproximants_ofContinuous`) and the
Nikolskii bound at `p` (`ContinuousSpectralBasis.hasNikolskiiAt_basisScheme_of_kernelBound`), so
`FunctionScheme.MemBesov.exists_boundedContinuous_of_nikolskii` applies. -/
theorem memBesov_exists_boundedContinuous_of_kernelBound [μ.IsOpenPosMeasure]
    (hK : B.KernelBound ν) (hν : B.FrequencyBound ν c) {D C : ℝ} (hW : B.LocalWeylBound D C)
    (hD : 0 ≤ D) {p : ℝ≥0∞} (hp0 : p ≠ 0) {s : ℝ} (hs : D * p.toReal⁻¹ < s) {q : ℝ≥0∞}
    (hq0 : q ≠ 0) {f : Lp ℂ p μ} (hf : B.basisScheme.MemBesov p s q f) :
    ∃ a : M →ᵇ ℂ,
      Lp.topInclusion (𝕜 := ℝ) μ p (BoundedContinuousFunction.toLp (E := ℂ) ∞ μ ℝ a) = f :=
  hf.exists_boundedContinuous_of_nikolskii
    (FunctionScheme.hasContinuousApproximants_ofContinuous _)
    (hasNikolskiiAt_basisScheme_of_kernelBound hK hν hW hD hp0) hD hp0 hs hq0

end ContinuousSpectralBasis
