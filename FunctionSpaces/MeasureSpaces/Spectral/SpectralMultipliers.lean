/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/
module

public import FunctionSpaces.MeasureSpaces.Spectral.LocalWeyl
public import FunctionSpaces.Analysis.Lp.SchurTest
public import FunctionSpaces.Analysis.PowerWeights
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Spectral multipliers of a continuous spectral basis on `L_p`

Let `(e_i)` be a continuous spectral basis of `L_2(μ)` (`ContinuousSpectralBasis`), with bounded
continuous representatives `ẽ_i` and levels `λ(i)`, and let `ν : I → ℝ` be **frequencies**
comparable to the levels: `λ(i) ≤ c (ν_i + 1)` and `ν_i ≤ c (λ(i) + 1)` with `c ≥ 1`
(`ContinuousSpectralBasis.FrequencyBound`). For the eigenbasis of a Laplacian, `ν_i = √λ_i` is
the square root of the eigenvalue. For a real function `h` and `k ∈ ℕ` the **spectral multiplier**

`T_{h,k} f = ∑_i h(ν_i²/4^k) ⟨ẽ_i, f⟩ ẽ_i`

is the operator `h(L/4^k)` of the functional calculus of the operator `L` with `L e_i = ν_i² e_i`.
For `h` with compact support and frequencies comparable to the levels the sum is finite, so
`T_{h,k} f` is a bounded continuous function.

* **Coefficients** (`ContinuousSpectralBasis.spectralCoeff`): `⟨ẽ_i, f⟩ = ∫ conj(ẽ_i) f dμ` is a
  bounded linear functional on every `L_p`, `1 ≤ p ≤ ∞`, the functional on `L_1`
  (`ContinuousSpectralBasis.spectralCoeffL1`) after the inclusion `L_p ↪ L_1`; on `L_2` it is the
  coefficient of the Hilbert basis (`ContinuousSpectralBasis.spectralCoeff_two`). The classes of
  the `ẽ_j` are orthonormal in every `L_p` (`ContinuousSpectralBasis.spectralCoeff_toLp_basisFun`,
  `ContinuousSpectralBasis.spectralCoeffL1_toLp_basisFun`), and diffusion polynomials of level
  `< n` have no coefficients of level `≥ n`
  (`ContinuousSpectralBasis.spectralCoeff_eq_zero_of_mem_basisScheme`).
* **The multipliers** are defined once on `L_1` with values in the bounded continuous functions
  (`ContinuousSpectralBasis.multiplierBCF`); on `L_p` the multiplier
  (`ContinuousSpectralBasis.multiplier`) is the composition with the inclusion `L_p ↪ L_1` and
  the map `C_b → L_p` that sends a function to its class, so the multipliers at different
  exponents agree on common elements (`ContinuousSpectralBasis.multiplier_inclusion`). They
  multiply the coefficients by `h(ν_i²/4^k)` (`ContinuousSpectralBasis.spectralCoeff_multiplier`),
  map `ẽ_j` to `h(ν_j²/4^k) ẽ_j` (`ContinuousSpectralBasis.multiplier_toLp_basisFun`) and take
  values in the span of the basis functions of low level
  (`ContinuousSpectralBasis.multiplier_mem_basisScheme`).
* **The kernel** `κ_{h,k}(x, y) = ∑_i h(ν_i²/4^k) ẽ_i(x) conj(ẽ_i(y))`
  (`ContinuousSpectralBasis.multiplierKernel`) represents the multiplier,
  `T_{h,k} f(x) = ∫ κ_{h,k}(x, y) f(y) dμ(y)` (`ContinuousSpectralBasis.multiplierBCF_apply`),
  satisfies `|κ(x, y)| = |κ(y, x)|` (`ContinuousSpectralBasis.norm_multiplierKernel_symm`), and is
  bounded and continuous in `y` (`ContinuousSpectralBasis.multiplierKernelBCF`,
  `ContinuousSpectralBasis.multiplierKernelBCF_apply`).
* **The kernel bound** (`ContinuousSpectralBasis.KernelBound`) is the analytic hypothesis: for every
  smooth compactly supported real `h` there is `C_h < ∞` with `∫ |κ_{h,k}(x, y)| dμ(y) ≤ C_h` for
  all `k` and `x`. The theorems that name it take it as an assumption. For frequencies
  comparable to the levels it is a theorem on a doubling space whose heat kernel satisfies a
  Gaussian upper bound for `0 < t ≤ 1` (`ContinuousSpectralBasis.GaussianBound.kernelBound`;
  Coulhon–Kerkyacharian–Petrushev, J. Fourier Anal. Appl. 18 (2012), Theorem 3.4 with the
  estimate (2.10)), and under Mhaskar's power volumes and power Gaussian bound, which take the
  place of doubling and the Gaussian bound (arXiv:1612.02368, Definition 1;
  `ContinuousSpectralBasis.PowerGaussianBound.kernelBound_of_measureReal_ball_le`). The Fourier
  basis of the torus satisfies it (`Torus.kernelBound_fourierEigenbasis`,
  `Torus.kernelBound_fourierEigenbasis_of_gaussianBound`). Mhaskar also states the localisation
  as Theorem 6, proved by Maggioni and Mhaskar, Appl. Comput. Harmon. Anal. 24 (2008), under
  finite speed of wave propagation and a bound of the Christoffel function, and derives the bound
  as Proposition 4(b).
* **Uniform bounds on `L_p`**: under the kernel bound, by the symmetry of the kernel and Schur's
  test (`MeasureTheory.eLpNorm_integral_mul_le_of_schur`), one constant `C_h` bounds
  `‖T_{h,k}‖_{L_p → L_p}` for every `k` and every `1 ≤ p ≤ ∞`
  (`ContinuousSpectralBasis.KernelBound.exists_norm_multiplier_le`). On `L_2` Parseval's identity
  gives `‖T_{h,k}‖_{L_2 → L_2} ≤ sup |h|` without the kernel bound
  (`ContinuousSpectralBasis.norm_multiplier_two_le`).
* **Smooth cut-offs**: with the cut-off `η` (`ContinuousSpectralBasis.spectralCutoff`), a smooth
  bump equal to `1` on `[-1, 1]` and to `0` outside `(-4, 4)`, the multiplier `T_{η,k}` fixes the
  diffusion polynomials of level `< n` for `c n ≤ 2^k`
  (`ContinuousSpectralBasis.multiplier_spectralCutoff_eq_self`) and takes values in those of level
  `< n` for `c (2^(k+1) + 1) < n`
  (`ContinuousSpectralBasis.multiplier_spectralCutoff_mem_basisScheme`). Moreover
  `T_{η,k} f → f` in `L_p` for `1 ≤ p < ∞`
  (`ContinuousSpectralBasis.KernelBound.tendsto_multiplier_spectralCutoff`): on `L_2` by
  Parseval's identity, on `L_∞ ⊆ L_p` by interpolation with the uniform bound in `L_∞`, and on
  `L_p` by the density of `L_∞` and the uniform bound in `L_p`. Hence the diffusion polynomials
  are dense in `L_p`, `p < ∞` (`ContinuousSpectralBasis.KernelBound.dense_basisScheme`), and an
  element of `L_p`, `1 ≤ p ≤ ∞`, is determined by its coefficients
  (`ContinuousSpectralBasis.KernelBound.spectralCoeff_injective`). For `2 ≤ p ≤ ∞` the
  coefficients determine the element without the kernel bound
  (`ContinuousSpectralBasis.spectralCoeff_injective_of_two_le`).
-/

@[expose] public section

open MeasureTheory Filter Topology Function ComplexConjugate
open scoped ENNReal BoundedContinuousFunction

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]

namespace ContinuousSpectralBasis

variable {ι : Type*} {μ : Measure M} [IsFiniteMeasure μ] (B : ContinuousSpectralBasis ι μ)

/-! ### Frequencies comparable to the levels -/

/-- **Frequencies comparable to the levels**: `ν : I → ℝ` with `ν_i ≥ 0`,
`λ(i) ≤ c (ν_i + 1)` and `ν_i ≤ c (λ(i) + 1)` for a constant `c ≥ 1`. For the eigenbasis of a
Laplacian with eigenvalues `λ_i`, `ν_i = √λ_i` is the frequency, and levels such as
`⌊√(1 + λ_i)⌋` satisfy the bound with `c = 1`; the `+ 1` on both sides allows level `1` at
frequency `0`. A hypothesis on the basis and the frequencies. -/
structure FrequencyBound (ν : ι → ℝ) (c : ℝ) : Prop where
  /-- The constant is at least `1`. -/
  one_le : 1 ≤ c
  /-- The frequencies are nonnegative. -/
  nonneg : ∀ i, 0 ≤ ν i
  /-- The level is bounded by the frequency: `λ(i) ≤ c (ν_i + 1)`. -/
  level_le : ∀ i, (B.level i : ℝ) ≤ c * (ν i + 1)
  /-- The frequency is bounded by the level: `ν_i ≤ c (λ(i) + 1)`. -/
  freq_le : ∀ i, ν i ≤ c * (B.level i + 1)

variable {B} {ν : ι → ℝ} {c : ℝ}

namespace FrequencyBound

/-- A frequency `ν_i ≤ ρ` has level `λ(i) ≤ c (ρ + 1)`. -/
theorem level_le_of_freq_le (hν : B.FrequencyBound ν c) {i : ι} {ρ : ℝ} (hi : ν i ≤ ρ) :
    (B.level i : ℝ) ≤ c * (ρ + 1) :=
  (hν.level_le i).trans (mul_le_mul_of_nonneg_left (by linarith)
    (zero_le_one.trans hν.one_le))

/-- A level `λ(i) < n` has frequency `ν_i ≤ c n`. -/
theorem freq_le_of_level_lt (hν : B.FrequencyBound ν c) {i : ι} {n : ℕ} (hi : B.level i < n) :
    ν i ≤ c * n := by
  have hle : (B.level i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  exact (hν.freq_le i).trans (mul_le_mul_of_nonneg_left hle (zero_le_one.trans hν.one_le))

/-- Only finitely many frequencies are at most `ρ`, since their levels are at most
`c (ρ + 1)`. -/
theorem finite_freq_le (hν : B.FrequencyBound ν c) (ρ : ℝ) : {i | ν i ≤ ρ}.Finite :=
  (B.finite_level (⌊c * (ρ + 1)⌋₊ + 1)).subset fun _ hi =>
    Nat.lt_succ_of_le (Nat.le_floor (hν.level_le_of_freq_le hi))

/-- **The multiplier vanishes outside a level set**: if `h(u) = 0` for `u > R` and
`c (√R 2^k + 1) < n`, every index with `h(ν_i²/4^k) ≠ 0` has level `< n`, since then
`ν_i ≤ √R 2^k`. -/
theorem support_subset_spectralLevelSet (hν : B.FrequencyBound ν c) {h : ℝ → ℝ} {R : ℝ}
    (hR : ∀ u, R < u → h u = 0) {k n : ℕ} (hn : c * (√R * 2 ^ k + 1) < n) :
    (support fun i => h (ν i ^ 2 / 4 ^ k)) ⊆ B.spectralLevelSet n := by
  intro i hi
  rw [Finset.mem_coe, mem_spectralLevelSet]
  have h4 : (0 : ℝ) < 4 ^ k := by positivity
  have hle : ν i ^ 2 / 4 ^ k ≤ R := not_lt.1 fun hlt => hi (hR _ hlt)
  have hR0 : 0 ≤ R := le_trans (by positivity) hle
  have hsq : ν i ^ 2 ≤ (√R * 2 ^ k) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hR0, Real.two_pow_sq_eq_four_pow]
    exact (div_le_iff₀ h4).1 hle
  have hfreq : ν i ≤ √R * 2 ^ k :=
    (pow_le_pow_iff_left₀ (hν.nonneg i) (by positivity) two_ne_zero).1 hsq
  exact_mod_cast (hν.level_le_of_freq_le hfreq).trans_lt hn

/-- For a compactly supported `h`, the indices with `h(ν_i²/4^k) ≠ 0` have level `< n` for every
large `n`. -/
theorem eventually_support_subset (hν : B.FrequencyBound ν c) {h : ℝ → ℝ}
    (hh : HasCompactSupport h) (k : ℕ) :
    ∀ᶠ n in atTop, (support fun i => h (ν i ^ 2 / 4 ^ k)) ⊆ B.spectralLevelSet n := by
  obtain ⟨R, -, hR⟩ := hh.exists_pos_le_norm
  have hR' : ∀ u, R < u → h u = 0 := fun u hu =>
    hR u (by rw [Real.norm_eq_abs]; exact hu.le.trans (le_abs_self u))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (c * (√R * 2 ^ k + 1))]
    with n hn
  exact hν.support_subset_spectralLevelSet hR' hn

end FrequencyBound

/-! ### Coefficients -/

variable (B)

/-- The function `conj(ẽ_i) f` is integrable for `f ∈ L_1`, since `ẽ_i` is bounded and
continuous (Mathlib's `MeasureTheory.Integrable.bdd_mul`). -/
theorem integrable_conj_basisFun_mul (i : ι) (f : Lp ℂ 1 μ) :
    Integrable (fun x => conj (B.basisFun i x) * f x) μ :=
  (L1.integrable_coeFn f).bdd_mul (c := ‖B.basisFun i‖)
    (Complex.continuous_conj.comp (B.basisFun i).continuous).aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Complex.norm_conj]; exact (B.basisFun i).norm_coe_le_norm x)

/-- The **coefficient functional on `L_1`**: `f ↦ ⟨ẽ_i, f⟩ = ∫ conj(ẽ_i) f dμ`, a bounded linear
functional of norm at most `sup |ẽ_i|`. -/
noncomputable def spectralCoeffL1 (i : ι) : Lp ℂ 1 μ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, conj (B.basisFun i x) * f x ∂μ
      map_add' := fun f g => by
        rw [← integral_add (B.integrable_conj_basisFun_mul i f)
          (B.integrable_conj_basisFun_mul i g)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [hx, Pi.add_apply, mul_add]
      map_smul' := fun a f => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul a f] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul, mul_left_comm] }
    ‖B.basisFun i‖ fun f => by
      change ‖∫ x, conj (B.basisFun i x) * f x ∂μ‖ ≤ ‖B.basisFun i‖ * ‖f‖
      rw [L1.norm_eq_integral_norm, ← integral_const_mul]
      refine norm_integral_le_of_norm_le ((L1.integrable_coeFn f).norm.const_mul _)
        (ae_of_all _ fun x => ?_)
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right ((B.basisFun i).norm_coe_le_norm x) (norm_nonneg _)

/-- The coefficient functional on `L_1` is the integral `∫ conj(ẽ_i) f dμ`. -/
theorem spectralCoeffL1_apply (i : ι) (f : Lp ℂ 1 μ) :
    B.spectralCoeffL1 i f = ∫ x, conj (B.basisFun i x) * f x ∂μ :=
  rfl

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The **coefficient** `⟨ẽ_i, f⟩ = ∫ conj(ẽ_i) f dμ` of `f ∈ L_p`, `1 ≤ p ≤ ∞`: the coefficient
functional on `L_1` after the inclusion `L_p ↪ L_1`. -/
noncomputable def spectralCoeff (i : ι) : Lp ℂ p μ →L[ℂ] ℂ :=
  (B.spectralCoeffL1 i).comp (Lp.inclusionOfExponentLe (𝕜 := ℂ) μ (Fact.out : (1 : ℝ≥0∞) ≤ p))

/-- The coefficient of `f ∈ L_p` is the functional on `L_1` at the class of `f` in `L_1`, by
definition. -/
theorem spectralCoeffL1_inclusion (i : ι) (f : Lp ℂ p μ) :
    B.spectralCoeffL1 i (Lp.inclusionOfExponentLe (𝕜 := ℂ) μ (Fact.out : (1 : ℝ≥0∞) ≤ p) f) =
      B.spectralCoeff i f :=
  rfl

/-- The coefficient of `f ∈ L_p` is the integral `∫ conj(ẽ_i) f dμ`. -/
theorem spectralCoeff_apply (i : ι) (f : Lp ℂ p μ) :
    B.spectralCoeff i f = ∫ x, conj (B.basisFun i x) * f x ∂μ := by
  rw [← spectralCoeffL1_inclusion, spectralCoeffL1_apply]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_inclusionOfExponentLe (𝕜 := ℂ) (Fact.out : (1 : ℝ≥0∞) ≤ p) f]
    with x hx
  rw [hx]

/-- **The coefficients do not depend on the exponent**: for `p ≤ r`, the coefficient of the class
in `L_p` of `f ∈ L_r` is the coefficient of `f`. -/
theorem spectralCoeff_inclusion {r : ℝ≥0∞} [Fact (1 ≤ r)] (hpr : p ≤ r) (i : ι) (f : Lp ℂ r μ) :
    B.spectralCoeff i (Lp.inclusionOfExponentLe (𝕜 := ℂ) μ hpr f) = B.spectralCoeff i f := by
  rw [← spectralCoeffL1_inclusion, ← spectralCoeffL1_inclusion, Lp.inclusionOfExponentLe_comp]

/-- The coefficient of the class of a bounded continuous function `g` is `∫ conj(ẽ_i) g dμ`. -/
theorem spectralCoeff_toLp (i : ι) (g : M →ᵇ ℂ) :
    B.spectralCoeff i (BoundedContinuousFunction.toLp p μ ℂ g) =
      ∫ x, conj (B.basisFun i x) * g x ∂μ := by
  rw [spectralCoeff_apply]
  refine integral_congr_ae ?_
  filter_upwards [BoundedContinuousFunction.coeFn_toLp (E := ℂ) p μ ℂ g] with x hx
  rw [hx]

/-- **On `L_2` the coefficient is the coefficient of the Hilbert basis**:
`⟨ẽ_i, f⟩ = ⟨e_i, f⟩` for `f ∈ L_2`. -/
theorem spectralCoeff_two (i : ι) (f : Lp ℂ 2 μ) : B.spectralCoeff i f = B.basis.repr f i := by
  rw [spectralCoeff_apply, B.basis.repr_apply_apply, ← B.toLp_basisFun, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [BoundedContinuousFunction.coeFn_toLp (E := ℂ) 2 μ ℂ (B.basisFun i)] with x hx
  rw [hx, RCLike.inner_apply, mul_comm]

/-- **Orthonormality**: `⟨ẽ_i, ẽ_j⟩ = 1` if `i = j` and `0` otherwise, in every `L_p`. -/
theorem spectralCoeff_toLp_basisFun [DecidableEq ι] (i j : ι) :
    B.spectralCoeff i (BoundedContinuousFunction.toLp p μ ℂ (B.basisFun j)) =
      if i = j then 1 else 0 := by
  rw [spectralCoeff_toLp, ← spectralCoeff_toLp (p := 2), B.toLp_basisFun, spectralCoeff_two,
    B.basis.repr_self, lp.single_apply, Pi.single_apply]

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

variable {B} in
/-- **Diffusion polynomials have no coefficients of high level**: if `a ∈ L_p` is an approximant
of complexity `n` of the scheme of the basis (the class of a combination of the `ẽ_j` with
`λ(j) < n`) and `λ(i) ≥ n`, then `⟨ẽ_i, a⟩ = 0`, by orthonormality
(`ContinuousSpectralBasis.spectralCoeff_toLp_basisFun`). -/
theorem spectralCoeff_eq_zero_of_mem_basisScheme {n : ℕ} {a : Lp ℂ p μ}
    (ha : a ∈ B.basisScheme.toLp p n) {i : ι} (hi : n ≤ B.level i) :
    B.spectralCoeff i a = 0 := by
  classical
  obtain ⟨g, hg, rfl⟩ := FunctionScheme.mem_toLp_ofContinuous.1 ha
  have hle : B.basisSpan n ≤ LinearMap.ker ((B.spectralCoeff (p := p) i).comp
      (BoundedContinuousFunction.toLp p μ ℂ)).toLinearMap := by
    rw [basisSpan, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    have hij : i ≠ j := by
      rintro rfl
      exact absurd hj (not_lt.2 hi)
    simp [spectralCoeff_toLp_basisFun, hij]
  exact LinearMap.mem_ker.1 (hle hg)

/-! ### Spectral multipliers -/

variable (ν) in
/-- The **spectral multiplier on `L_1`** with values in the bounded continuous functions:
`f ↦ ∑_i h(ν_i²/4^k) ⟨ẽ_i, f⟩ ẽ_i`, a sum over the finitely many `i` with `h(ν_i²/4^k) ≠ 0` (as a
`finsum`; it is `0` if there are infinitely many). For compactly supported `h` and frequencies
comparable to the levels the sum is finite
(`ContinuousSpectralBasis.FrequencyBound.eventually_support_subset`). -/
noncomputable def multiplierBCF (h : ℝ → ℝ) (k : ℕ) : Lp ℂ 1 μ →L[ℂ] (M →ᵇ ℂ) :=
  ∑ᶠ i, ((h (ν i ^ 2 / 4 ^ k) : ℝ) : ℂ) • (B.spectralCoeffL1 i).smulRight (B.basisFun i)

variable (ν) in
/-- The **spectral multiplier** `T_{h,k} = h(L/4^k)` on `L_p`, `1 ≤ p ≤ ∞`:
`f ↦ ∑_i h(ν_i²/4^k) ⟨ẽ_i, f⟩ ẽ_i`, the multiplier on `L_1` after the inclusion `L_p ↪ L_1`,
followed by the class map of bounded continuous functions into `L_p`. -/
noncomputable def multiplier (h : ℝ → ℝ) (k : ℕ) : Lp ℂ p μ →L[ℂ] Lp ℂ p μ :=
  (BoundedContinuousFunction.toLp p μ ℂ).comp ((B.multiplierBCF ν h k).comp
    (Lp.inclusionOfExponentLe (𝕜 := ℂ) μ (Fact.out : (1 : ℝ≥0∞) ≤ p)))

variable {B} {h : ℝ → ℝ} {k : ℕ}

/-- The multiplier on `L_p` is the class of the multiplier on `L_1` at the class of `f` in
`L_1`, by definition. -/
theorem multiplier_apply (f : Lp ℂ p μ) :
    B.multiplier ν h k f = BoundedContinuousFunction.toLp p μ ℂ (B.multiplierBCF ν h k
      (Lp.inclusionOfExponentLe (𝕜 := ℂ) μ (Fact.out : (1 : ℝ≥0∞) ≤ p) f)) :=
  rfl

/-- **The multipliers at different exponents agree**: for `p ≤ r` and `f ∈ L_r`, the class in
`L_p` of `T_{h,k} f` is `T_{h,k}` of the class of `f` in `L_p`. -/
theorem multiplier_inclusion {r : ℝ≥0∞} [Fact (1 ≤ r)] (hpr : p ≤ r) (f : Lp ℂ r μ) :
    Lp.inclusionOfExponentLe (𝕜 := ℂ) μ hpr (B.multiplier ν h k f) =
      B.multiplier ν h k (Lp.inclusionOfExponentLe (𝕜 := ℂ) μ hpr f) := by
  rw [multiplier_apply, multiplier_apply, BoundedContinuousFunction.inclusionOfExponentLe_toLp,
    Lp.inclusionOfExponentLe_comp]

/-- The multiplier on `L_1` as a finite sum over any finite set `s` that contains every index with
`h(ν_i²/4^k) ≠ 0`. -/
theorem multiplierBCF_eq_sum {s : Finset ι}
    (hs : (support fun i => h (ν i ^ 2 / 4 ^ k)) ⊆ s) :
    B.multiplierBCF ν h k =
      ∑ i ∈ s, ((h (ν i ^ 2 / 4 ^ k) : ℝ) : ℂ) •
        (B.spectralCoeffL1 i).smulRight (B.basisFun i) := by
  refine finsum_eq_sum_of_support_subset _ fun i hi => hs (mem_support.2 fun h0 => ?_)
  exact mem_support.1 hi (by
    rw [h0, Complex.ofReal_zero]
    exact zero_smul ℂ ((B.spectralCoeffL1 i).smulRight (B.basisFun i)))

/-- The multiplier on `L_1` at `f` as the finite sum `∑_{i ∈ s} h(ν_i²/4^k) ⟨ẽ_i, f⟩ ẽ_i`. -/
theorem multiplierBCF_apply_eq_sum {s : Finset ι}
    (hs : (support fun i => h (ν i ^ 2 / 4 ^ k)) ⊆ s) (f : Lp ℂ 1 μ) :
    B.multiplierBCF ν h k f =
      ∑ i ∈ s, ((h (ν i ^ 2 / 4 ^ k) : ℝ) : ℂ) • B.spectralCoeffL1 i f • B.basisFun i := by
  rw [multiplierBCF_eq_sum hs, sum_apply]
  simp only [smul_apply, ContinuousLinearMap.smulRight_apply]

/-- **The multiplier acts on the coefficients**: `⟨ẽ_j, T_{h,k} f⟩ = h(ν_j²/4^k) ⟨ẽ_j, f⟩` for
compactly supported `h`. -/
theorem spectralCoeff_multiplier (hν : B.FrequencyBound ν c) (hh : HasCompactSupport h) (j : ι)
    (f : Lp ℂ p μ) :
    B.spectralCoeff j (B.multiplier ν h k f) =
      ((h (ν j ^ 2 / 4 ^ k) : ℝ) : ℂ) * B.spectralCoeff j f := by
  classical
  obtain ⟨n, hn⟩ := (hν.eventually_support_subset hh k).exists
  rw [multiplier_apply, multiplierBCF_apply_eq_sum hn, map_sum, map_sum]
  simp only [map_smul, spectralCoeff_toLp_basisFun, spectralCoeffL1_inclusion, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  split_ifs with hj
  · rfl
  · have h0 : h (ν j ^ 2 / 4 ^ k) = 0 := by
      by_contra h0
      exact hj (hn (mem_support.2 h0))
    rw [h0, Complex.ofReal_zero, zero_mul]

/-- **The multiplier on a basis function**: for compactly supported `h`, the multiplier on `L_1`
maps the class of `ẽ_j` to `h(ν_j²/4^k) ẽ_j`. In the finite sum defining the multiplier only the
term `i = j` survives, by orthonormality
(`ContinuousSpectralBasis.spectralCoeffL1_toLp_basisFun`); if `j` is not in the range of
summation, then `h(ν_j²/4^k) = 0`. -/
theorem multiplierBCF_toLp_basisFun (hν : B.FrequencyBound ν c) (hh : HasCompactSupport h)
    (k : ℕ) (j : ι) :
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
theorem multiplier_toLp_basisFun (hν : B.FrequencyBound ν c) (hh : HasCompactSupport h) (k : ℕ)
    (j : ι) :
    B.multiplier ν h k (BoundedContinuousFunction.toLp p μ ℂ (B.basisFun j)) =
      ((h (ν j ^ 2 / 4 ^ k) : ℝ) : ℂ) • BoundedContinuousFunction.toLp p μ ℂ (B.basisFun j) := by
  rw [multiplier_apply, BoundedContinuousFunction.inclusionOfExponentLe_toLp,
    multiplierBCF_toLp_basisFun hν hh, map_smul]

/-- A multiplier with `h(u) = 0` for `u > R` takes values in the approximants of complexity `n`
of the scheme of the basis in `L_p`, for every `n > c (√R 2^k + 1)`. -/
theorem multiplier_mem_basisScheme (hν : B.FrequencyBound ν c) {R : ℝ}
    (hR : ∀ u, R < u → h u = 0) {n : ℕ} (hn : c * (√R * 2 ^ k + 1) < n) (f : Lp ℂ p μ) :
    B.multiplier ν h k f ∈ B.basisScheme.toLp p n := by
  rw [multiplier_apply, multiplierBCF_apply_eq_sum (hν.support_subset_spectralLevelSet hR hn)]
  refine FunctionScheme.toLp_mem_toLp_ofContinuous ?_
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (B.basisFun_mem_basisSpan (B.mem_spectralLevelSet.1 hi)))

/-- **The multipliers are linear in `h`**: `T_{h₁ - h₂, k} = T_{h₁,k} - T_{h₂,k}` for compactly
supported `h₁`, `h₂`. -/
theorem multiplier_sub (hν : B.FrequencyBound ν c) {h₁ h₂ : ℝ → ℝ}
    (hh₁ : HasCompactSupport h₁) (hh₂ : HasCompactSupport h₂) (k : ℕ) :
    B.multiplier (p := p) ν (h₁ - h₂) k = B.multiplier ν h₁ k - B.multiplier ν h₂ k := by
  obtain ⟨n, hn₁, hn₂⟩ :=
    ((hν.eventually_support_subset hh₁ k).and (hν.eventually_support_subset hh₂ k)).exists
  have hn : (support fun i => (h₁ - h₂) (ν i ^ 2 / 4 ^ k)) ⊆ B.spectralLevelSet n :=
    (support_sub _ _).trans (Set.union_subset hn₁ hn₂)
  ext1 f
  rw [sub_apply, multiplier_apply, multiplier_apply, multiplier_apply,
    ← map_sub, multiplierBCF_apply_eq_sum hn, multiplierBCF_apply_eq_sum hn₁,
    multiplierBCF_apply_eq_sum hn₂, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.sub_apply, Complex.ofReal_sub, sub_smul]

/-- **Rescaling**: the multiplier of `h(4 ·)` at the scale `k + 1` is the multiplier of `h` at the
scale `k`, since `4 ν²/4^(k+1) = ν²/4^k`. -/
theorem multiplier_comp_mul_four (h : ℝ → ℝ) (k : ℕ) :
    B.multiplier (p := p) ν (fun u => h (4 * u)) (k + 1) = B.multiplier ν h k := by
  have hBCF : B.multiplierBCF ν (fun u => h (4 * u)) (k + 1) = B.multiplierBCF ν h k := by
    unfold multiplierBCF
    refine finsum_congr fun i => ?_
    dsimp only
    rw [show 4 * (ν i ^ 2 / 4 ^ (k + 1)) = ν i ^ 2 / 4 ^ k by field_simp; ring]
  rw [multiplier, multiplier, hBCF]

/-! ### The kernel -/

variable (B ν) in
/-- The **kernel** of the multiplier: `κ_{h,k}(x, y) = ∑_i h(ν_i²/4^k) ẽ_i(x) conj(ẽ_i(y))`, a sum
over the finitely many `i` with `h(ν_i²/4^k) ≠ 0` (as a `finsum`). -/
noncomputable def multiplierKernel (h : ℝ → ℝ) (k : ℕ) (x y : M) : ℂ :=
  ∑ᶠ i, ((h (ν i ^ 2 / 4 ^ k) : ℝ) : ℂ) * (B.basisFun i x * conj (B.basisFun i y))

/-- The kernel as a finite sum over any finite set `s` that contains every index with
`h(ν_i²/4^k) ≠ 0`. -/
theorem multiplierKernel_eq_sum_of_support_subset {s : Finset ι}
    (hs : (support fun i => h (ν i ^ 2 / 4 ^ k)) ⊆ s) (x y : M) :
    B.multiplierKernel ν h k x y =
      ∑ i ∈ s, ((h (ν i ^ 2 / 4 ^ k) : ℝ) : ℂ) * (B.basisFun i x * conj (B.basisFun i y)) := by
  refine finsum_eq_sum_of_support_subset _ fun i hi => hs (mem_support.2 fun h0 => ?_)
  exact mem_support.1 hi (by rw [h0, Complex.ofReal_zero, zero_mul])

/-- **The kernel as a sum over a level set**: if `h(u) = 0` for `u > R` and
`c (√R 2^k + 1) < n`, then `κ_{h,k}(x, y) = ∑_{λ(i) < n} h(ν_i²/4^k) ẽ_i(x) conj(ẽ_i(y))`. -/
theorem multiplierKernel_eq_sum (hν : B.FrequencyBound ν c) {R : ℝ}
    (hR : ∀ u, R < u → h u = 0) {n : ℕ} (hn : c * (√R * 2 ^ k + 1) < n) (x y : M) :
    B.multiplierKernel ν h k x y = ∑ i ∈ B.spectralLevelSet n,
      ((h (ν i ^ 2 / 4 ^ k) : ℝ) : ℂ) * (B.basisFun i x * conj (B.basisFun i y)) :=
  multiplierKernel_eq_sum_of_support_subset (hν.support_subset_spectralLevelSet hR hn) x y

/-- **Hermitian symmetry of the kernel** for real `h`: `κ(y, x) = conj(κ(x, y))`. -/
theorem multiplierKernel_swap (x y : M) :
    B.multiplierKernel ν h k y x = conj (B.multiplierKernel ν h k x y) := by
  rw [multiplierKernel, multiplierKernel, starRingEnd_apply, ← starAddEquiv_apply,
    AddEquiv.map_finsum]
  refine finsum_congr fun i => ?_
  rw [starAddEquiv_apply, star_mul', star_mul', ← starRingEnd_apply, ← starRingEnd_apply,
    ← starRingEnd_apply, Complex.conj_ofReal, Complex.conj_conj, mul_comm (B.basisFun i y)]

/-- **The kernel is symmetric in absolute value**: `|κ(x, y)| = |κ(y, x)|`, so its row and column
integrals agree. -/
theorem norm_multiplierKernel_symm (x y : M) :
    ‖B.multiplierKernel ν h k x y‖ = ‖B.multiplierKernel ν h k y x‖ := by
  rw [multiplierKernel_swap, Complex.norm_conj]

/-- **The kernel is measurable** on `M × M` for compactly supported `h`: a finite sum of products
of a continuous function of `x` and a continuous function of `y`. -/
theorem measurable_multiplierKernel (hν : B.FrequencyBound ν c) (hh : HasCompactSupport h) (k : ℕ) :
    Measurable (uncurry (B.multiplierKernel ν h k)) := by
  obtain ⟨n, hn⟩ := (hν.eventually_support_subset hh k).exists
  have heq : uncurry (B.multiplierKernel ν h k) = fun z => ∑ i ∈ B.spectralLevelSet n,
      ((h (ν i ^ 2 / 4 ^ k) : ℝ) : ℂ) * (B.basisFun i z.1 * conj (B.basisFun i z.2)) :=
    funext fun z => multiplierKernel_eq_sum_of_support_subset hn z.1 z.2
  rw [heq]
  refine Finset.measurable_fun_sum _ fun i _ => measurable_const.mul ?_
  exact ((B.basisFun i).continuous.measurable.comp measurable_fst).mul
    ((Complex.continuous_conj.comp (B.basisFun i).continuous).measurable.comp measurable_snd)

/-- **The kernel is continuous in the second variable** for compactly supported `h`: for every
point `x`, `y ↦ κ_{h,k}(x, y)` is a finite sum of continuous functions of `y`
(`ContinuousSpectralBasis.multiplierKernel_eq_sum_of_support_subset`). -/
theorem continuous_multiplierKernel_right (hν : B.FrequencyBound ν c) (hh : HasCompactSupport h)
    (k : ℕ) (x : M) : Continuous (B.multiplierKernel ν h k x) := by
  obtain ⟨n, hn⟩ := (hν.eventually_support_subset hh k).exists
  have heq : B.multiplierKernel ν h k x = fun y => ∑ i ∈ B.spectralLevelSet n,
      ((h (ν i ^ 2 / 4 ^ k) : ℝ) : ℂ) * (B.basisFun i x * conj (B.basisFun i y)) :=
    funext fun y => multiplierKernel_eq_sum_of_support_subset hn x y
  rw [heq]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_const.mul
    (Complex.continuous_conj.comp (B.basisFun i).continuous))

variable (B ν) in
/-- The **kernel at a point as a bounded continuous function**: for `x ∈ M`, the function
`y ↦ ∑_i h(ν_i²/4^k) ẽ_i(x) conj(ẽ_i(y))` in `C_b(M)`, a sum over the finitely many `i` with
`h(ν_i²/4^k) ≠ 0` (as a `finsum`; it is `0` if there are infinitely many). For compactly
supported `h` and frequencies comparable to the levels it is `κ_{h,k}(x, ·)`
(`ContinuousSpectralBasis.multiplierKernelBCF_apply`). -/
noncomputable def multiplierKernelBCF (h : ℝ → ℝ) (k : ℕ) (x : M) : M →ᵇ ℂ :=
  ∑ᶠ i, (((h (ν i ^ 2 / 4 ^ k) : ℝ) : ℂ) * B.basisFun i x) • star (B.basisFun i)

/-- The bounded continuous function `ContinuousSpectralBasis.multiplierKernelBCF` at `x` is the
kernel `y ↦ κ_{h,k}(x, y)`, for compactly supported `h`: both are the sum over the same finite set
of indices. -/
theorem multiplierKernelBCF_apply (hν : B.FrequencyBound ν c) (hh : HasCompactSupport h)
    (k : ℕ) (x y : M) : B.multiplierKernelBCF ν h k x y = B.multiplierKernel ν h k x y := by
  obtain ⟨n, hn⟩ := (hν.eventually_support_subset hh k).exists
  have hs : (support fun i => (((h (ν i ^ 2 / 4 ^ k) : ℝ) : ℂ) * B.basisFun i x) •
      star (B.basisFun i)) ⊆ B.spectralLevelSet n := fun i hi =>
    hn (mem_support.2 fun h0 => hi (by
      dsimp only
      rw [h0, Complex.ofReal_zero, zero_mul, zero_smul]))
  rw [multiplierKernelBCF, finsum_eq_sum_of_support_subset _ hs,
    multiplierKernel_eq_sum_of_support_subset hn, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [FunLike.coe_smul, Pi.smul_apply, BoundedContinuousFunction.star_apply, smul_eq_mul, mul_assoc,
    starRingEnd_apply]

/-- **The multiplier is the integral operator of the kernel**: for compactly supported `h`,
`T_{h,k} f(x) = ∫ κ_{h,k}(x, y) f(y) dμ(y)` for every `f ∈ L_1` and every point `x`. -/
theorem multiplierBCF_apply (hν : B.FrequencyBound ν c) (hh : HasCompactSupport h)
    (f : Lp ℂ 1 μ) (x : M) :
    B.multiplierBCF ν h k f x = ∫ y, B.multiplierKernel ν h k x y * f y ∂μ := by
  obtain ⟨n, hn⟩ := (hν.eventually_support_subset hh k).exists
  have hterm : ∀ i, (fun y => ((h (ν i ^ 2 / 4 ^ k) : ℝ) : ℂ) *
      (B.basisFun i x * conj (B.basisFun i y)) * f y) = fun y =>
      (((h (ν i ^ 2 / 4 ^ k) : ℝ) : ℂ) * B.basisFun i x) * (conj (B.basisFun i y) * f y) :=
    fun i => funext fun y => by ring
  simp_rw [multiplierKernel_eq_sum_of_support_subset hn, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => by
    rw [hterm i]; exact (B.integrable_conj_basisFun_mul i f).const_mul _]
  simp only [hterm, integral_const_mul, multiplierBCF_apply_eq_sum hn,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, spectralCoeffL1_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **The multiplier on `L_p` is the integral operator of the kernel**: for compactly supported
`h` and `f ∈ L_p`, `T_{h,k} f = ∫ κ_{h,k}(·, y) f(y) dμ(y)` almost everywhere. -/
theorem coeFn_multiplier (hν : B.FrequencyBound ν c) (hh : HasCompactSupport h) (f : Lp ℂ p μ) :
    B.multiplier ν h k f =ᵐ[μ] fun x => ∫ y, B.multiplierKernel ν h k x y * f y ∂μ := by
  filter_upwards [BoundedContinuousFunction.coeFn_toLp (E := ℂ) p μ ℂ (B.multiplierBCF ν h k
    (Lp.inclusionOfExponentLe (𝕜 := ℂ) μ (Fact.out : (1 : ℝ≥0∞) ≤ p) f))] with x hx
  rw [multiplier_apply, hx, multiplierBCF_apply hν hh]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_inclusionOfExponentLe (𝕜 := ℂ) (Fact.out : (1 : ℝ≥0∞) ≤ p) f]
    with y hy
  rw [hy]

/-! ### The kernel bound and uniform bounds on `L_p` -/

variable (B ν) in
/-- The **kernel bound**, the analytic hypothesis of the theory of diffusion polynomials in `L_p`:
for every smooth compactly supported real `h` there is `C_h < ∞` with
`∫ |κ_{h,k}(x, y)| dμ(y) ≤ C_h` for every scale `k` and every point `x`. The theorems that name it
take it as an assumption. For frequencies comparable to the levels it is a theorem in two
geometric settings: on a pseudo-metric space with a doubling measure whose heat kernel satisfies
a Gaussian upper bound for `0 < t ≤ 1` (`ContinuousSpectralBasis.GaussianBound.kernelBound`;
Coulhon–Kerkyacharian–Petrushev, J. Fourier Anal. Appl. 18 (2012), Theorem 3.4 with the
estimate (2.10)), and for power volumes `μ(B(x, r)) ≤ C_V r^q` in place of doubling, with
`|p_t(x, y)| t^(q/2) ≤ C e^(-c ρ(x, y)²/t)` for `0 < t ≤ 1`
(`ContinuousSpectralBasis.PowerGaussianBound.kernelBound_of_measureReal_ball_le`; the
hypotheses of Mhaskar, arXiv:1612.02368, Definition 1). The Fourier basis of the torus satisfies
it (`Torus.kernelBound_fourierEigenbasis`, `Torus.kernelBound_fourierEigenbasis_of_gaussianBound`).
In the literature it also follows from finite speed of wave propagation and a bound of the
Christoffel function (Maggioni–Mhaskar, Appl. Comput. Harmon. Anal. 24 (2008); stated as
Theorem 6 and Proposition 4(b) of Mhaskar, arXiv:1612.02368). -/
structure KernelBound : Prop where
  /-- For every smooth compactly supported real `h`, the row integrals `∫ |κ_{h,k}(x, ·)|` are
  bounded uniformly in `k` and `x`. -/
  bound : ∀ h : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h → HasCompactSupport h →
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (k : ℕ) (x : M), ∫⁻ y, ‖B.multiplierKernel ν h k x y‖ₑ ∂μ ≤ C

/-- **Schur's test for a multiplier**: if `∫ |κ_{h,k}(x, y)| dμ(y) ≤ C` for every `x`, then
`‖T_{h,k} f‖_p ≤ C ‖f‖_p` for every `1 ≤ p ≤ ∞`, since the column integrals equal the row
integrals (`ContinuousSpectralBasis.norm_multiplierKernel_symm`) and
`C^(1 - 1/p) C^(1/p) = C` (`MeasureTheory.eLpNorm_integral_mul_le_of_schur`). -/
theorem eLpNorm_multiplier_le (hν : B.FrequencyBound ν c) (hh : HasCompactSupport h)
    {C : ℝ≥0∞} (hC : ∀ x, ∫⁻ y, ‖B.multiplierKernel ν h k x y‖ₑ ∂μ ≤ C) (f : Lp ℂ p μ) :
    eLpNorm (B.multiplier ν h k f) p μ ≤ C * eLpNorm f p μ := by
  have hp : 1 ≤ p := Fact.out
  have hcol : ∀ y, ∫⁻ x, ‖B.multiplierKernel ν h k x y‖ₑ ∂μ ≤ C := fun y => by
    simpa only [← ofReal_norm, norm_multiplierKernel_symm (x := y)] using hC y
  have ht : p.toReal⁻¹ ≤ 1 := by
    rcases eq_or_ne p ∞ with rfl | hpt
    · simp
    · exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hpt hp)
  rw [eLpNorm_congr_ae (coeFn_multiplier hν hh f)]
  refine (eLpNorm_integral_mul_le_of_schur hp
    (measurable_multiplierKernel hν hh k).aestronglyMeasurable (Lp.aestronglyMeasurable f)
    (ae_of_all _ hC) (ae_of_all _ hcol)).trans_eq ?_
  rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 ht) (inv_nonneg.2 ENNReal.toReal_nonneg),
    sub_add_cancel, ENNReal.rpow_one]

/-- **Operator norm of a multiplier**: if `∫ |κ_{h,k}(x, y)| dμ(y) ≤ C < ∞` for every `x`, then
`‖T_{h,k}‖_{L_p → L_p} ≤ C` for every `1 ≤ p ≤ ∞`. -/
theorem norm_multiplier_le (hν : B.FrequencyBound ν c) (hh : HasCompactSupport h) {C : ℝ≥0∞}
    (hCt : C ≠ ∞) (hC : ∀ x, ∫⁻ y, ‖B.multiplierKernel ν h k x y‖ₑ ∂μ ≤ C) :
    ‖B.multiplier (p := p) ν h k‖ ≤ C.toReal := by
  refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun f => ?_
  rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hCt (Lp.eLpNorm_ne_top f))
    (eLpNorm_multiplier_le hν hh hC f)

/-- **The multipliers are bounded on `L_p` uniformly in the scale and in the exponent**: under the
kernel bound, for every smooth compactly supported real `h` there is one constant `C` with
`‖T_{h,k}‖_{L_p → L_p} ≤ C` for every exponent `1 ≤ p ≤ ∞` and every scale `k`; the constant
`C_h` of the kernel bound serves. -/
theorem KernelBound.exists_norm_multiplier_le (hK : B.KernelBound ν) (hν : B.FrequencyBound ν c)
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (hh : HasCompactSupport h) :
    ∃ C : ℝ, ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ), ‖B.multiplier (p := p) ν h k‖ ≤ C := by
  obtain ⟨C, hCt, hC⟩ := hK.bound h hs hh
  refine ⟨C.toReal, ?_⟩
  intro p _ k
  exact norm_multiplier_le hν hh hCt (hC k)

/-- **On `L_2` the multipliers are bounded by `sup |h|`**, with no kernel bound: for frequencies
comparable to the levels and a compactly supported real `h` with `|h(u)| ≤ M` for every `u`,
`‖T_{h,k}‖_{L_2 → L_2} ≤ M` for every `k`. The multiplier multiplies the coefficients in the
Hilbert basis by `h(ν_i²/4^k)` (`ContinuousSpectralBasis.spectralCoeff_multiplier`), and
Parseval's identity turns the bound of the coefficients into the bound of the norm. -/
theorem norm_multiplier_two_le (hν : B.FrequencyBound ν c) (hh : HasCompactSupport h) {M : ℝ}
    (hM : ∀ u, |h u| ≤ M) : ‖B.multiplier (p := 2) ν h k‖ ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine ContinuousLinearMap.opNorm_le_bound _ hM0 fun f => ?_
  rw [← B.basis.repr.norm_map, ← B.basis.repr.norm_map f, ← Real.norm_of_nonneg hM0, ← norm_smul]
  refine lp.norm_mono (by norm_num) fun i => ?_
  rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hM0, ← spectralCoeff_two,
    ← spectralCoeff_two, spectralCoeff_multiplier hν hh, norm_mul, Complex.norm_real,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)

/-! ### The smooth cut-off -/

/-- The **spectral cut-off** `η`: a smooth function on `ℝ` with values in `[0, 1]`, equal to `1`
on `[-1, 1]` and to `0` outside `(-4, 4)`; Mathlib's bump function (`ContDiffBump`) with centre
`0`, inner radius `1` and outer radius `4`. -/
noncomputable def spectralCutoff : ℝ → ℝ :=
  ⇑(⟨1, 4, one_pos, by norm_num⟩ : ContDiffBump (0 : ℝ))

/-- `η(u) = 1` for `|u| ≤ 1`. -/
theorem spectralCutoff_eq_one {u : ℝ} (hu : |u| ≤ 1) : spectralCutoff u = 1 :=
  ContDiffBump.one_of_mem_closedBall _ (by rwa [Metric.mem_closedBall, Real.dist_0_eq_abs])

/-- `η(u) = 0` for `|u| ≥ 4`. -/
theorem spectralCutoff_eq_zero {u : ℝ} (hu : 4 ≤ |u|) : spectralCutoff u = 0 :=
  ContDiffBump.zero_of_le_dist _ (by rwa [Real.dist_0_eq_abs])

/-- `η(u) = 0` for `u > 4`. -/
theorem spectralCutoff_eq_zero_of_four_lt {u : ℝ} (hu : 4 < u) : spectralCutoff u = 0 :=
  spectralCutoff_eq_zero (by rw [abs_of_pos (by linarith)]; exact hu.le)

/-- `η ≥ 0`. -/
theorem spectralCutoff_nonneg (u : ℝ) : 0 ≤ spectralCutoff u :=
  ContDiffBump.nonneg _

/-- `η ≤ 1`. -/
theorem spectralCutoff_le_one (u : ℝ) : spectralCutoff u ≤ 1 :=
  ContDiffBump.le_one _

/-- `η` is smooth. -/
theorem contDiff_spectralCutoff {n : ℕ∞} : ContDiff ℝ n spectralCutoff :=
  ContDiffBump.contDiff _

/-- `η` has compact support. -/
theorem hasCompactSupport_spectralCutoff : HasCompactSupport spectralCutoff :=
  ContDiffBump.hasCompactSupport _

/-- `|1 - η(u)| ≤ 1`, since `0 ≤ η ≤ 1`. -/
theorem norm_one_sub_spectralCutoff_le (u : ℝ) : ‖(1 : ℂ) - spectralCutoff u‖ ≤ 1 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [spectralCutoff_nonneg u, spectralCutoff_le_one u]

/-! ### The cut-off multipliers on diffusion polynomials -/

/-- **The cut-off is `1` on the low levels**: if `c n ≤ 2^k`, every index of level `< n` has
`η(ν_i²/4^k) = 1`, since `ν_i ≤ c n ≤ 2^k`. -/
theorem FrequencyBound.spectralCutoff_eq_one_of_level_lt (hν : B.FrequencyBound ν c) {n k : ℕ}
    (hnk : c * n ≤ 2 ^ k) {i : ι} (hi : B.level i < n) : spectralCutoff (ν i ^ 2 / 4 ^ k) = 1 := by
  have hle : ν i ^ 2 / 4 ^ k ≤ 1 := by
    rw [div_le_one (by positivity), ← Real.two_pow_sq_eq_four_pow]
    exact pow_le_pow_left₀ (hν.nonneg i) ((hν.freq_le_of_level_lt hi).trans hnk) 2
  exact spectralCutoff_eq_one (by rwa [abs_of_nonneg (by positivity)])

/-- **Diffusion polynomials are fixed by the cut-off multipliers**: for `a` in the span of level
`< n` and `c n ≤ 2^k`, the cut-off multiplier `T_{η,k}` maps the class of `a` in `L_1` to `a`.
Both sides are linear in `a`, so it suffices to check the basis functions `ẽ_i` of level `< n`,
which span; `T_{η,k} ẽ_i = η(ν_i²/4^k) ẽ_i`
(`ContinuousSpectralBasis.multiplierBCF_toLp_basisFun`), and `η(ν_i²/4^k) = 1`
(`ContinuousSpectralBasis.FrequencyBound.spectralCutoff_eq_one_of_level_lt`). -/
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

/-- **The cut-off multipliers fix the diffusion polynomials of low level** in `L_p`: for `a` in
the approximants of complexity `n` of the scheme of the basis in `L_p` and `c n ≤ 2^k`,
`T_{η,k} a = a` (`ContinuousSpectralBasis.multiplierBCF_spectralCutoff_toLp`). -/
theorem multiplier_spectralCutoff_eq_self (hν : B.FrequencyBound ν c) {n k : ℕ}
    (hnk : c * n ≤ 2 ^ k) {a : Lp ℂ p μ} (ha : a ∈ B.basisScheme.toLp p n) :
    B.multiplier ν spectralCutoff k a = a := by
  obtain ⟨g, hg, rfl⟩ := FunctionScheme.mem_toLp_ofContinuous.1 ha
  have hreal : BoundedContinuousFunction.toLp (E := ℂ) p μ ℝ g =
      BoundedContinuousFunction.toLp p μ ℂ g := rfl
  rw [hreal, multiplier_apply, BoundedContinuousFunction.inclusionOfExponentLe_toLp,
    multiplierBCF_spectralCutoff_toLp hν hnk hg]

/-- **The cut-off multipliers take values in diffusion polynomials**: for `c (2^(k+1) + 1) < n`
and every `f ∈ L_p`, `T_{η,k} f` lies in the approximants of complexity `n` of the scheme of the
basis in `L_p`. Since `η(u) = 0` for `u > 4`, only frequencies `ν_i ≤ 2^(k+1)` contribute
(`ContinuousSpectralBasis.multiplier_mem_basisScheme` with `R = 4`). -/
theorem multiplier_spectralCutoff_mem_basisScheme (hν : B.FrequencyBound ν c) {k n : ℕ}
    (hn : c * (2 ^ (k + 1) + 1) < n) (f : Lp ℂ p μ) :
    B.multiplier ν spectralCutoff k f ∈ B.basisScheme.toLp p n := by
  refine multiplier_mem_basisScheme hν (R := 4) (fun u hu => spectralCutoff_eq_zero_of_four_lt hu)
    ?_ f
  rwa [show √(4 : ℝ) = 2 by norm_num, ← pow_succ']

/-! ### Convergence of the cut-off multipliers -/

/-- **Comparison with the truncation in `L_2`**: if `c n ≤ 2^k`, then
`‖g - T_{η,k} g‖_2 ≤ ‖g - P_n g‖_2` for the truncation `P_n` to the levels `< n`. The coefficients
of `g - T_{η,k} g` are `(1 - η(ν_i²/4^k)) ⟨e_i, g⟩`; they vanish at the levels `< n`, where
`ν_i ≤ c n ≤ 2^k` (`ContinuousSpectralBasis.FrequencyBound.spectralCutoff_eq_one_of_level_lt`),
and are at most `|⟨e_i, g⟩|` elsewhere. -/
theorem norm_sub_multiplier_spectralCutoff_le (hν : B.FrequencyBound ν c) {n k : ℕ}
    (hnk : c * n ≤ 2 ^ k) (g : Lp ℂ 2 μ) :
    ‖g - B.multiplier ν spectralCutoff k g‖ ≤ ‖g - B.levelTruncate n g‖ := by
  rw [← B.basis.repr.norm_map, ← B.basis.repr.norm_map (g - B.levelTruncate n g)]
  refine lp.norm_mono (by norm_num) fun i => ?_
  have hcoeff : B.basis.repr (g - B.multiplier ν spectralCutoff k g) i =
      (1 - (spectralCutoff (ν i ^ 2 / 4 ^ k) : ℂ)) * B.basis.repr g i := by
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, ← spectralCoeff_two, ← spectralCoeff_two,
      spectralCoeff_multiplier hν hasCompactSupport_spectralCutoff]
    ring
  rw [hcoeff, B.repr_sub_levelTruncate]
  split_ifs with hi
  · rw [hν.spectralCutoff_eq_one_of_level_lt hnk hi]
    simp
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_one_sub_spectralCutoff_le _)

/-- **The cut-off multipliers converge on `L_2`**: `T_{η,k} g → g` in `L_2` for every `g`, by the
comparison with the truncations (`ContinuousSpectralBasis.norm_sub_multiplier_spectralCutoff_le`
with `n = ⌊2^k / c⌋`) and their convergence. -/
theorem tendsto_multiplier_spectralCutoff_two (hν : B.FrequencyBound ν c) (g : Lp ℂ 2 μ) :
    Tendsto (fun k => B.multiplier ν spectralCutoff k g) atTop (𝓝 g) := by
  have hc : 0 < c := zero_lt_one.trans_le hν.one_le
  have hN : Tendsto (fun k : ℕ => ⌊(2 : ℝ) ^ k / c⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_div_const hc)
  have hP := (B.spectralProjectionScheme.tendsto_of_dense B.closure_iUnion_toScheme g).comp hN
  rw [tendsto_iff_norm_sub_tendsto_zero] at hP ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hP
  have hk : c * ⌊(2 : ℝ) ^ k / c⌋₊ ≤ 2 ^ k :=
    calc c * ⌊(2 : ℝ) ^ k / c⌋₊ ≤ c * ((2 : ℝ) ^ k / c) := by
          gcongr; exact Nat.floor_le (by positivity)
      _ = 2 ^ k := mul_div_cancel₀ _ hc.ne'
  rw [norm_sub_rev, norm_sub_rev (comp _ _ k)]
  exact norm_sub_multiplier_spectralCutoff_le hν hk g

/-- **The cut-off multipliers converge on the essentially bounded functions**, in `L_p` for every
`1 ≤ p < ∞`, under the kernel bound: `T_{η,k} a - a → 0` in `L_2`
(`ContinuousSpectralBasis.tendsto_multiplier_spectralCutoff_two`), and `T_{η,k} a - a` is bounded
in `L_∞` uniformly in `k` (`ContinuousSpectralBasis.KernelBound.exists_norm_multiplier_le` at
`p = ∞`), so it tends to `0` in every `L_p`, `p < ∞`
(`MeasureTheory.tendsto_eLpNorm_of_tendsto_eLpNorm_of_ae_bound`). -/
theorem KernelBound.tendsto_multiplier_spectralCutoff_topInclusion (hK : B.KernelBound ν)
    (hν : B.FrequencyBound ν c) (hp : p ≠ ∞) (a : Lp ℂ ∞ μ) :
    Tendsto (fun k => B.multiplier ν spectralCutoff k (Lp.topInclusion (𝕜 := ℝ) μ p a)) atTop
      (𝓝 (Lp.topInclusion (𝕜 := ℝ) μ p a)) := by
  obtain ⟨C, hC⟩ := hK.exists_norm_multiplier_le hν contDiff_spectralCutoff
    hasCompactSupport_spectralCutoff
  have hincl : ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)] (k : ℕ),
      B.multiplier ν spectralCutoff k (Lp.topInclusion (𝕜 := ℝ) μ q a) =
        Lp.topInclusion (𝕜 := ℝ) μ q (B.multiplier ν spectralCutoff k a) :=
    fun q _ k => (multiplier_inclusion le_top a).symm
  have h2 := tendsto_multiplier_spectralCutoff_two hν (Lp.topInclusion (𝕜 := ℝ) μ 2 a)
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at h2 ⊢
  simp only [hincl, Lp.eLpNorm_topInclusion_sub_topInclusion] at h2 ⊢
  have hbd : ∀ k, ∀ᵐ x ∂μ, ‖(⇑(B.multiplier ν spectralCutoff k a) - ⇑a) x‖ₑ ≤
      ENNReal.ofReal ((C + 1) * ‖a‖) := fun k => by
    filter_upwards [Lp.coeFn_sub (B.multiplier ν spectralCutoff k a) a,
      ae_le_eLpNormEssSup (f := ⇑(B.multiplier ν spectralCutoff k a - a)) (μ := μ)]
      with x h1 h2
    rw [← h1]
    refine h2.trans ?_
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable _), ← Lp.eNorm_def, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖B.multiplier ν spectralCutoff k a - a‖
        ≤ ‖B.multiplier ν spectralCutoff k a‖ + ‖a‖ := norm_sub_le _ _
      _ ≤ C * ‖a‖ + ‖a‖ := by
          gcongr; exact (B.multiplier ν spectralCutoff k).le_of_opNorm_le (hC ∞ k) a
      _ = (C + 1) * ‖a‖ := by ring
  exact tendsto_eLpNorm_of_tendsto_eLpNorm_of_ae_bound
    (fun k => (Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)) ENNReal.ofReal_ne_top
    hbd two_ne_zero h2 hp

/-- **The cut-off multipliers converge in `L_p`**, `1 ≤ p < ∞`, under the kernel bound:
`T_{η,k} f → f` for every `f ∈ L_p`. The multipliers are bounded uniformly in `k`
(`ContinuousSpectralBasis.KernelBound.exists_norm_multiplier_le`), hence equicontinuous, so the
set of `f` with `T_{η,k} f → f` is closed; it contains the dense set of the essentially bounded
functions (`MeasureTheory.Lp.denseRange_topInclusion`). -/
theorem KernelBound.tendsto_multiplier_spectralCutoff (hK : B.KernelBound ν)
    (hν : B.FrequencyBound ν c) (hp : p ≠ ∞) (f : Lp ℂ p μ) :
    Tendsto (fun k => B.multiplier ν spectralCutoff k f) atTop (𝓝 f) := by
  obtain ⟨C, hC⟩ := hK.exists_norm_multiplier_le hν contDiff_spectralCutoff
    hasCompactSupport_spectralCutoff
  have hiff := (NormedSpace.equicontinuous_tfae
    fun k => B.multiplier (p := p) ν spectralCutoff k).out 6 2
  have heq : Equicontinuous ((↑) ∘ fun k => B.multiplier (p := p) ν spectralCutoff k) :=
    hiff.1 ⟨C, hC p⟩
  have hcl := heq.isClosed_setOfPred_tendsto (l := atTop) continuous_id
  have hsub : Set.range (Lp.topInclusion (E := ℂ) (𝕜 := ℝ) μ p) ⊆
      {f | Tendsto (fun k => B.multiplier ν spectralCutoff k f) atTop (𝓝 (id f))} := by
    rintro _ ⟨a, rfl⟩
    exact hK.tendsto_multiplier_spectralCutoff_topInclusion hν hp a
  have hall := hcl.closure_subset_iff.2 hsub
  rw [(Lp.denseRange_topInclusion hp).closure_range] at hall
  exact hall (Set.mem_univ f)

/-- **The diffusion polynomials are dense in `L_p`**, `1 ≤ p < ∞`, under the kernel bound: the
closure of the union of the approximants of the scheme of the basis in `L_p` is `L_p`, since
`T_{η,k} f → f` and `T_{η,k} f` is an approximant
(`ContinuousSpectralBasis.multiplier_spectralCutoff_mem_basisScheme`). -/
theorem KernelBound.dense_basisScheme (hK : B.KernelBound ν) (hν : B.FrequencyBound ν c)
    (hp : p ≠ ∞) : closure (⋃ n, B.basisScheme.toLp p n) = Set.univ := by
  refine Set.eq_univ_of_forall fun f => mem_closure_of_tendsto
    (hK.tendsto_multiplier_spectralCutoff hν hp f) (Eventually.of_forall fun k => ?_)
  obtain ⟨n, hn⟩ := exists_nat_gt (c * (2 ^ (k + 1) + 1))
  exact Set.mem_iUnion.2 ⟨n, multiplier_spectralCutoff_mem_basisScheme hν hn f⟩

/-- A multiplier vanishes at every `f ∈ L_p` whose coefficients all vanish. -/
theorem multiplier_eq_zero_of_spectralCoeff_eq_zero (hν : B.FrequencyBound ν c)
    (hh : HasCompactSupport h) {f : Lp ℂ p μ} (hf : ∀ i, B.spectralCoeff i f = 0) :
    B.multiplier ν h k f = 0 := by
  obtain ⟨n, hn⟩ := (hν.eventually_support_subset hh k).exists
  rw [multiplier_apply, multiplierBCF_apply_eq_sum hn]
  simp only [spectralCoeffL1_inclusion, hf, zero_smul, smul_zero, Finset.sum_const_zero, map_zero]

/-- **An element of `L_p`, `2 ≤ p ≤ ∞`, with vanishing coefficients is zero**, with no kernel
bound: the class of `f` in `L_2` has the same coefficients
(`ContinuousSpectralBasis.spectralCoeff_inclusion`), which are its coefficients in the Hilbert
basis (`ContinuousSpectralBasis.spectralCoeff_two`); so the class is `0`, and so is `f`. -/
theorem eq_zero_of_spectralCoeff_eq_zero_of_two_le (h2 : 2 ≤ p) {f : Lp ℂ p μ}
    (hf : ∀ i, B.spectralCoeff i f = 0) : f = 0 := by
  have hrepr : B.basis.repr (Lp.inclusionOfExponentLe (𝕜 := ℂ) μ h2 f) = 0 := by
    refine lp.ext (funext fun i => ?_)
    rw [← spectralCoeff_two, spectralCoeff_inclusion, hf]
    rfl
  have h0 : Lp.inclusionOfExponentLe (𝕜 := ℂ) μ h2 f = 0 :=
    B.basis.repr.injective (hrepr.trans (map_zero _).symm)
  exact Lp.inclusionOfExponentLe_injective h2 (h0.trans (map_zero _).symm)

/-- **The coefficients determine the element of `L_p`**, `2 ≤ p ≤ ∞`, with no kernel bound:
`f ↦ (⟨ẽ_i, f⟩)_i` is injective on `L_p`. -/
theorem spectralCoeff_injective_of_two_le (h2 : 2 ≤ p) :
    Injective fun (f : Lp ℂ p μ) (i : ι) => B.spectralCoeff i f := by
  intro f g hfg
  rw [← sub_eq_zero]
  refine eq_zero_of_spectralCoeff_eq_zero_of_two_le (B := B) h2 fun i => ?_
  rw [map_sub, sub_eq_zero]
  exact congrFun hfg i

/-- **An element of `L_p` with vanishing coefficients is zero**, for every `1 ≤ p ≤ ∞`, under the
kernel bound. For `p ≥ 2` this needs no kernel bound
(`ContinuousSpectralBasis.eq_zero_of_spectralCoeff_eq_zero_of_two_le`); for `p < 2`,
`T_{η,k} f = 0` for every `k` and `T_{η,k} f → f`
(`ContinuousSpectralBasis.KernelBound.tendsto_multiplier_spectralCutoff`). -/
theorem KernelBound.eq_zero_of_spectralCoeff_eq_zero (hK : B.KernelBound ν)
    (hν : B.FrequencyBound ν c) {f : Lp ℂ p μ} (hf : ∀ i, B.spectralCoeff i f = 0) : f = 0 := by
  rcases le_or_gt 2 p with h2 | h2
  · exact eq_zero_of_spectralCoeff_eq_zero_of_two_le h2 hf
  · have ht := hK.tendsto_multiplier_spectralCutoff hν (ne_top_of_lt h2) f
    simp only [multiplier_eq_zero_of_spectralCoeff_eq_zero hν hasCompactSupport_spectralCutoff hf]
      at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds

/-- **The coefficients determine the element**: under the kernel bound, `f ↦ (⟨ẽ_i, f⟩)_i` is
injective on `L_p` for every `1 ≤ p ≤ ∞`. -/
theorem KernelBound.spectralCoeff_injective (hK : B.KernelBound ν) (hν : B.FrequencyBound ν c) :
    Injective fun (f : Lp ℂ p μ) (i : ι) => B.spectralCoeff i f := by
  intro f g hfg
  rw [← sub_eq_zero]
  refine hK.eq_zero_of_spectralCoeff_eq_zero hν fun i => ?_
  rw [map_sub, sub_eq_zero]
  exact congrFun hfg i

end ContinuousSpectralBasis
