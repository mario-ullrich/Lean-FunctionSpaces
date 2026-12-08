/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/
module

public import FunctionSpaces.MeasureSpaces.Spectral.LocalWeyl
public import FunctionSpaces.MeasureSpaces.Spectral.SpectralMultipliers
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The heat semigroup and the heat kernel of a continuous spectral basis

Let `(e_i)` be a continuous spectral basis of `L_2(μ)` (`ContinuousSpectralBasis`), with bounded
continuous representatives `ẽ_i` and levels `λ(i)`, and let `ν : I → ℝ` be frequencies. The
operator `L` with `L e_i = ν_i² e_i` generates the **heat semigroup**

`e^(-zL) f = ∑_i e^(-z ν_i²) ⟨e_i, f⟩ e_i`   for `Re z ≥ 0`,

a diagonal operator in the basis (`SpectralScheme.diagOp`) of norm at most `1`
(`ContinuousSpectralBasis.heatSemigroup`). Its **heat kernel**
is `p_t(x, y) = ∑_i e^(-t ν_i²) ẽ_i(x) conj(ẽ_i(y))` (`ContinuousSpectralBasis.heatKernel`).

* **The heat form** `⟨e^(-zL) f, g⟩ = ∑_i e^(-z ν_i²) ⟨e_i, f⟩ conj(⟨e_i, g⟩)`
  (`ContinuousSpectralBasis.heatForm`) is a total function of `z`, equal to Lean's inner product
  `⟪g, e^(-zL) f⟫`, which is conjugate-linear in the first argument
  (`ContinuousSpectralBasis.inner_heatSemigroup`), bounded by
  `‖f‖ ‖g‖` for `Re z ≥ 0` (`ContinuousSpectralBasis.norm_heatForm_le`) and holomorphic on
  `Re z > 0` (`ContinuousSpectralBasis.differentiableOn_heatForm`, from Mathlib's
  `Complex.differentiableOn_tsum_of_summable_norm`). It is the function to which the
  Phragmén–Lindelöf principle with Gaussian decay (`Complex.norm_le_mul_exp_neg_re_inv`) applies.
* **Counting** under the local Weyl bound `∑_{λ(i) < n} |ẽ_i(x)|² ≤ C n^D`: there are at most
  `C n^D μ(M)` indices of level `< n` (`ContinuousSpectralBasis.card_spectralLevelSet_le`), and
  `‖ẽ_i‖_∞² ≤ C (λ(i) + 1)^D` (`ContinuousSpectralBasis.norm_basisFun_sq_le`). With frequencies
  comparable to the levels this gives the **heat trace bound**
  `∑_i e^(-t ν_i²) ‖ẽ_i‖_∞² < ∞` for `t > 0`
  (`ContinuousSpectralBasis.summable_exp_neg_mul_norm_basisFun_sq`), the one summability
  hypothesis of the kernel lemmas below. Conversely, at `t = (c₀ n)^(-2)` the heat trace on the
  diagonal bounds the sums of the local Weyl bound,
  `∑_{λ(i) < n} |ẽ_i(x)|² ≤ e ∑_i e^(-t ν_i²) |ẽ_i(x)|²`
  (`ContinuousSpectralBasis.sum_norm_basisFun_sq_le_exp_mul_tsum`,
  `ContinuousSpectralBasis.localWeylBound_of_tsum_le`). The index set of a spectral scheme is
  countable (`SpectralScheme.countable_index`).
* **Three kinds of sums** meet here: pointwise series of functions, series in the bounded
  continuous functions `C_b(M)`, and series in `L_2(μ)`. They are joined by one lemma: if
  `∑_i |b_i| ‖ẽ_i‖_∞ < ∞`, the class in `L_2` of the bounded continuous function `∑_i b_i ẽ_i` is
  `∑_i b_i e_i` (`ContinuousSpectralBasis.toLp_tsum_smul_basisFun`), its coefficients are the `b_i`
  (`ContinuousSpectralBasis.repr_toLp_tsum_smul_basisFun`), and its value at `x` is
  `∑_i b_i ẽ_i(x)` (`ContinuousSpectralBasis.tsum_smul_basisFun_apply`).
* **The heat kernel** is Hermitian (`ContinuousSpectralBasis.heatKernel_swap`), measurable on
  `M × M` as the limit of the sums over the level sets
  (`ContinuousSpectralBasis.measurable_heatKernel`), and real on the diagonal,
  `p_t(x, x) = ∑_i e^(-t ν_i²) |ẽ_i(x)|²` (`ContinuousSpectralBasis.heatKernel_self`). Its
  section `p_t(·, x)` is an element of `L_2` (`ContinuousSpectralBasis.heatSection`) with
  `‖p_t(·, x)‖_2² = p_{2t}(x, x)` (`ContinuousSpectralBasis.ofReal_norm_sq_heatSection`),
  `e^(-sL) p_t(·, x) = p_{s+t}(·, x)` (`ContinuousSpectralBasis.heatSemigroup_heatSection`) and
  `⟪p_t(·, x), f⟫ = ∫ p_t(x, y) f(y) dμ(y)`
  (`ContinuousSpectralBasis.inner_heatSection_eq_integral`). At a real time `t ≥ 0` with the heat
  trace bound the heat semigroup is the integral operator of its kernel:
  `e^(-tL) f(x) = ∫ p_t(x, y) f(y) dμ(y)` for almost every `x`
  (`ContinuousSpectralBasis.heatSemigroup_apply_ae`).

The heat semigroup and its kernel are the objects of Coulhon–Sikora (Proc. Lond. Math. Soc. 96
(2008)) and Coulhon–Kerkyacharian–Petrushev (J. Fourier Anal. Appl. 18 (2012), Section 1.1),
here for the diagonal operator of a continuous spectral basis, where no unbounded-operator theory
is needed.
-/

@[expose] public section

open MeasureTheory Filter Topology ComplexConjugate
open scoped ENNReal BoundedContinuousFunction InnerProductSpace lp

/-! ### Gaussian factors -/

/-- `|e^(-z a²)| ≤ 1` for `Re z ≥ 0` and real `a`: the modulus is `e^(-Re z · a²)`, as in
Mathlib's `norm_cexp_neg_mul_sq` (`Complex.norm_exp`, `Complex.re_ofReal_mul`). -/
theorem norm_cexp_neg_mul_sq_le_one {z : ℂ} (hz : 0 ≤ z.re) (a : ℝ) :
    ‖Complex.exp (-z * (a : ℂ) ^ 2)‖ ≤ 1 := by
  rw [Complex.norm_exp, ← Complex.ofReal_pow, mul_comm, Complex.re_ofReal_mul, Complex.neg_re,
    Real.exp_le_one_iff]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) (neg_nonpos.2 hz)

/-- At real times the complex exponential is the real one:
`e^(-t a²)` in `ℂ` is the real number `e^(-t a²)` (Mathlib's `Complex.ofReal_exp`). -/
theorem cexp_neg_ofReal_mul_sq (t a : ℝ) :
    Complex.exp (-(t : ℂ) * (a : ℂ) ^ 2) = ((Real.exp (-t * a ^ 2) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp]
  push_cast
  ring_nf

/-- `∑_k (k + 1)^r e^(-a k) < ∞` for real `r` and `a > 0`: compare with Mathlib's
`Real.summable_pow_mul_exp_neg_nat_mul` at the integer exponent `⌈r⌉`. -/
theorem summable_add_one_rpow_mul_exp_neg_mul (r : ℝ) {a : ℝ} (ha : 0 < a) :
    Summable fun k : ℕ => ((k : ℝ) + 1) ^ r * Real.exp (-a * k) := by
  have hs : Summable fun k : ℕ =>
      Real.exp a * (((k + 1 : ℕ) : ℝ) ^ ⌈r⌉₊ * Real.exp (-a * ((k + 1 : ℕ) : ℝ))) :=
    ((summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul ⌈r⌉₊ ha)).mul_left _
  refine hs.of_nonneg_of_le (fun k => by positivity) fun k => ?_
  have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [k.cast_nonneg (α := ℝ)]
  calc ((k : ℝ) + 1) ^ r * Real.exp (-a * k)
      ≤ ((k : ℝ) + 1) ^ (⌈r⌉₊ : ℝ) * Real.exp (-a * k) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil r))
          (Real.exp_pos _).le
    _ = Real.exp a * (((k + 1 : ℕ) : ℝ) ^ ⌈r⌉₊ * Real.exp (-a * ((k + 1 : ℕ) : ℝ))) := by
        rw [Real.rpow_natCast, mul_left_comm, ← Real.exp_add]
        push_cast
        ring_nf

/-! ### Diagonal operators of a spectral scheme -/

namespace SpectralScheme

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (S : SpectralScheme ι H)

include S in
/-- **The index set of a spectral scheme is countable**: it is the union over `n` of the finite
level sets `{i : λ(i) < n}` (Mathlib's `Set.countable_iUnion`). -/
theorem countable_index : Countable ι := by
  have h : ⋃ n : ℕ, {i | S.level i < n} = Set.univ :=
    Set.eq_univ_of_forall fun i => Set.mem_iUnion.2 ⟨S.level i + 1, Nat.lt_succ_self _⟩
  exact Set.countable_univ_iff.1 (h ▸ Set.countable_iUnion fun n => (S.finite_level n).countable)

/-- **Bessel's inequality in summable form**: `∑_i |⟨e_i, f⟩|² < ∞` (Mathlib's
`Orthonormal.inner_products_summable`). -/
theorem summable_norm_repr_sq (f : H) : Summable fun i => ‖S.basis.repr f i‖ ^ 2 := by
  simpa only [S.basis.repr_apply_apply] using S.basis.orthonormal.inner_products_summable (x := f)

/-- **Products of coefficients are summable**: `∑_i |⟨e_i, f⟩| |⟨e_i, g⟩| < ∞`, since
`ab ≤ a² + b²` for `a, b ≥ 0`. -/
theorem summable_norm_repr_mul (f g : H) :
    Summable fun i => ‖S.basis.repr f i‖ * ‖S.basis.repr g i‖ := by
  refine ((S.summable_norm_repr_sq f).add (S.summable_norm_repr_sq g)).of_nonneg_of_le
    (fun i => by positivity) fun i => ?_
  nlinarith [sq_nonneg (‖S.basis.repr f i‖ - ‖S.basis.repr g i‖),
    norm_nonneg (S.basis.repr f i), norm_nonneg (S.basis.repr g i)]

/-- **Parseval's identity**: `‖f‖² = ∑_i |⟨e_i, f⟩|²` (Mathlib's `lp.norm_rpow_eq_tsum` for the
coefficient sequence, an isometric image of `f`). -/
theorem norm_sq_eq_tsum_repr (f : H) : ‖f‖ ^ 2 = ∑' i, ‖S.basis.repr f i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (S.basis.repr f)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at h
  exact h

/-- **The inner product in coefficients**: `⟨f, g⟩ = ∑_i conj(⟨e_i, f⟩) ⟨e_i, g⟩` (Mathlib's
`LinearIsometryEquiv.inner_map_map` and `lp.inner_eq_tsum`). -/
theorem inner_eq_tsum_repr (f g : H) :
    ⟪f, g⟫_ℂ = ∑' i, conj (S.basis.repr f i) * S.basis.repr g i := by
  rw [← S.basis.repr.inner_map_map, lp.inner_eq_tsum]
  exact tsum_congr fun i => RCLike.inner_apply' _ _

/-- **Coefficients of a convergent series**: if `∑_i b_i e_i = f`, then `⟨e_j, f⟩ = b_j`, by the
continuity of `⟨e_j, ·⟫` and orthonormality. -/
theorem repr_eq_of_hasSum {b : ι → ℂ} {f : H} (h : HasSum (fun i => b i • S.basis i) f) (j : ι) :
    S.basis.repr f j = b j := by
  classical
  have h' := h.mapL (innerSL ℂ (S.basis j))
  simp only [innerSL_apply_apply, inner_smul_right, orthonormal_iff_ite.mp S.basis.orthonormal,
    mul_ite, mul_one, mul_zero] at h'
  have hsingle : HasSum (fun i => if j = i then b i else 0) (b j) := by
    convert hasSum_ite_eq j (b j) using 2 with i
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  rw [S.basis.repr_apply_apply]
  exact h'.unique hsingle

/-- The **diagonal operator on `ℓ²`** of a bounded sequence `m`, `|m_i| ≤ C`:
`c ↦ (m_i c_i)_i`. -/
noncomputable def diagL2 (m : ι → ℂ) (C : ℝ) (hm : ∀ i, ‖m i‖ ≤ C) :
    ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun c => ⟨fun i => m i * c i, ((lp.memℓp c).norm.const_mul C).mono fun i => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hm i) (norm_nonneg _)⟩
      map_add' := fun c c' => by
        ext i
        change m i * (c + c') i = m i * c i + m i * c' i
        rw [lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun a c => by
        ext i
        change m i * (a • c) i = a * (m i * c i)
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        ring }
    (max C 0) fun c => by
      calc _ ≤ ‖((max C 0 : ℝ) : ℂ) • c‖ := by
            refine lp.norm_mono (p := 2) (by norm_num) fun i => ?_
            change ‖m i * c i‖ ≤ ‖(((max C 0 : ℝ) : ℂ) • c) i‖
            rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (le_max_right C 0)]
            exact mul_le_mul_of_nonneg_right ((hm i).trans (le_max_left C 0)) (norm_nonneg _)
        _ = max C 0 * ‖c‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_max_right C 0)]

/-- The diagonal operator on `ℓ²` multiplies the `i`-th coordinate by `m_i`. -/
theorem diagL2_apply {m : ι → ℂ} {C : ℝ} (hm : ∀ i, ‖m i‖ ≤ C) (c : ℓ²(ι, ℂ)) (i : ι) :
    diagL2 m C hm c i = m i * c i :=
  rfl

/-- The diagonal operator on `ℓ²` of `m` with `|m_i| ≤ C`, `C ≥ 0`, has norm at most `C`
(Mathlib's `LinearMap.mkContinuous_norm_le`). -/
theorem norm_diagL2_le {m : ι → ℂ} {C : ℝ} (hm : ∀ i, ‖m i‖ ≤ C) (hC : 0 ≤ C) :
    ‖diagL2 m C hm‖ ≤ C := by
  unfold diagL2
  exact (LinearMap.mkContinuous_norm_le _ (le_max_right C 0) _).trans_eq (max_eq_left hC)

/-- The **diagonal operator** `f ↦ ∑_i m_i ⟨e_i, f⟩ e_i` of a bounded sequence `m`, `|m_i| ≤ C`,
in the basis of the scheme: the diagonal operator on `ℓ²` (`SpectralScheme.diagL2`) conjugated
by the coefficient isometry. -/
noncomputable def diagOp (m : ι → ℂ) (C : ℝ) (hm : ∀ i, ‖m i‖ ≤ C) : H →L[ℂ] H :=
  (S.basis.repr.symm.toLinearIsometry.toContinuousLinearMap).comp
    ((diagL2 m C hm).comp S.basis.repr.toLinearIsometry.toContinuousLinearMap)

/-- The diagonal operator multiplies the `i`-th coefficient by `m_i`. -/
theorem repr_diagOp {m : ι → ℂ} {C : ℝ} (hm : ∀ i, ‖m i‖ ≤ C) (f : H) (i : ι) :
    S.basis.repr (S.diagOp m C hm f) i = m i * S.basis.repr f i := by
  change S.basis.repr (S.basis.repr.symm (diagL2 m C hm (S.basis.repr f))) i = _
  rw [LinearIsometryEquiv.apply_symm_apply, diagL2_apply]

/-- The diagonal operator of `m` with `|m_i| ≤ C`, `C ≥ 0`, has norm at most `C`. -/
theorem norm_diagOp_le {m : ι → ℂ} {C : ℝ} (hm : ∀ i, ‖m i‖ ≤ C) (hC : 0 ≤ C) :
    ‖S.diagOp m C hm‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun f => ?_
  change ‖S.basis.repr.symm (diagL2 m C hm (S.basis.repr f))‖ ≤ C * ‖f‖
  rw [LinearIsometryEquiv.norm_map, ← S.basis.repr.norm_map f]
  exact (diagL2 m C hm).le_of_opNorm_le (norm_diagL2_le hm hC) _

end SpectralScheme

namespace ContinuousSpectralBasis

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
variable {ι : Type*} {μ : Measure M} [IsFiniteMeasure μ] (B : ContinuousSpectralBasis ι μ)
variable {ν : ι → ℝ}

/-! ### The heat semigroup -/

variable (ν) in
/-- The **heat semigroup** `e^(-zL)` for `Re z ≥ 0`: the diagonal operator
`f ↦ ∑_i e^(-z ν_i²) ⟨e_i, f⟩ e_i` of norm at most `1`, the semigroup generated by the operator
`L` with `L e_i = ν_i² e_i`. -/
noncomputable def heatSemigroup (z : ℂ) (hz : 0 ≤ z.re) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  B.diagOp (fun i => Complex.exp (-z * (ν i : ℂ) ^ 2)) 1 fun i =>
    norm_cexp_neg_mul_sq_le_one hz (ν i)

variable (ν) in
/-- The heat semigroup multiplies the `i`-th coefficient by `e^(-z ν_i²)`. -/
theorem repr_heatSemigroup {z : ℂ} (hz : 0 ≤ z.re) (f : Lp ℂ 2 μ) (i : ι) :
    B.basis.repr (B.heatSemigroup ν z hz f) i =
      Complex.exp (-z * (ν i : ℂ) ^ 2) * B.basis.repr f i :=
  B.repr_diagOp _ f i

variable (ν) in
/-- **The heat semigroup is a contraction**: `‖e^(-zL)‖ ≤ 1` for `Re z ≥ 0`. -/
theorem norm_heatSemigroup_le_one {z : ℂ} (hz : 0 ≤ z.re) : ‖B.heatSemigroup ν z hz‖ ≤ 1 :=
  B.norm_diagOp_le _ zero_le_one

variable (ν) in
/-- **The semigroup law** `e^(-(z + w)L) = e^(-zL) e^(-wL)` for `Re z, Re w ≥ 0`. -/
theorem heatSemigroup_add {z w : ℂ} (hz : 0 ≤ z.re) (hw : 0 ≤ w.re) (hzw : 0 ≤ (z + w).re) :
    B.heatSemigroup ν (z + w) hzw = (B.heatSemigroup ν z hz).comp (B.heatSemigroup ν w hw) := by
  ext1 f
  refine B.basis.repr.injective (lp.ext (funext fun i => ?_))
  rw [ContinuousLinearMap.comp_apply, B.repr_heatSemigroup ν hzw, B.repr_heatSemigroup ν hz,
    B.repr_heatSemigroup ν hw, ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

variable (ν) in
/-- **The adjoint of `e^(-zL)` is `e^(-conj(z) L)`**: `⟨e^(-conj(z) L) f, g⟩ = ⟨f, e^(-zL) g⟩`
(Mathlib's `ContinuousLinearMap.eq_adjoint_iff`), since `conj(e^(-z ν²)) = e^(-conj(z) ν²)`. -/
theorem adjoint_heatSemigroup {z : ℂ} (hz : 0 ≤ z.re) (hz' : 0 ≤ (conj z).re) :
    ContinuousLinearMap.adjoint (B.heatSemigroup ν z hz) = B.heatSemigroup ν (conj z) hz' := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro f g
  rw [B.inner_eq_tsum_repr, B.inner_eq_tsum_repr]
  refine tsum_congr fun i => ?_
  rw [B.repr_heatSemigroup ν hz', B.repr_heatSemigroup ν hz, map_mul, ← Complex.exp_conj, map_mul,
    map_neg, Complex.conj_conj, map_pow, Complex.conj_ofReal]
  ring

variable (ν) in
/-- The **heat form** `∑_i e^(-z ν_i²) ⟨e_i, f⟩ conj(⟨e_i, g⟩)`, the pairing `⟨e^(-zL) f, g⟩`
(linear in `f`, conjugate-linear in `g`; in Lean's convention it is `⟪g, e^(-zL) f⟫`,
`ContinuousSpectralBasis.inner_heatSemigroup`). It is a total function of `z ∈ ℂ`; the series
converges for `Re z ≥ 0`. -/
noncomputable def heatForm (z : ℂ) (f g : Lp ℂ 2 μ) : ℂ :=
  ∑' i, Complex.exp (-z * (ν i : ℂ) ^ 2) * B.basis.repr f i * conj (B.basis.repr g i)

variable (ν) in
/-- **The heat form is the inner product with the semigroup**: Lean's `⟪g, e^(-zL) f⟫`,
conjugate-linear in `g`, is the heat form of `f` and `g`, by Parseval's identity
(`SpectralScheme.inner_eq_tsum_repr`). -/
theorem inner_heatSemigroup {z : ℂ} (hz : 0 ≤ z.re) (f g : Lp ℂ 2 μ) :
    ⟪g, B.heatSemigroup ν z hz f⟫_ℂ = B.heatForm ν z f g := by
  rw [B.inner_eq_tsum_repr, heatForm]
  refine tsum_congr fun i => ?_
  rw [B.repr_heatSemigroup ν hz]
  ring

variable (ν) in
/-- **The heat form is bounded**: `|⟨e^(-zL) f, g⟩| ≤ ‖f‖ ‖g‖` for `Re z ≥ 0`, by the
Cauchy–Schwarz inequality and `‖e^(-zL)‖ ≤ 1`. -/
theorem norm_heatForm_le {z : ℂ} (hz : 0 ≤ z.re) (f g : Lp ℂ 2 μ) :
    ‖B.heatForm ν z f g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [← B.inner_heatSemigroup ν hz]
  calc ‖⟪g, B.heatSemigroup ν z hz f⟫_ℂ‖ ≤ ‖g‖ * ‖B.heatSemigroup ν z hz f‖ :=
        norm_inner_le_norm _ _
    _ ≤ ‖g‖ * (1 * ‖f‖) := by
        gcongr
        exact ContinuousLinearMap.le_of_opNorm_le _ (B.norm_heatSemigroup_le_one ν hz) f
    _ = ‖f‖ * ‖g‖ := by ring

variable (ν) in
/-- **The heat form is holomorphic** on the open right half-plane `Re z > 0`: a series of entire
functions dominated by the summable sequence `|⟨e_i, f⟩| |⟨e_i, g⟩|`
(`SpectralScheme.summable_norm_repr_mul`, Mathlib's
`Complex.differentiableOn_tsum_of_summable_norm`). -/
theorem differentiableOn_heatForm (f g : Lp ℂ 2 μ) :
    DifferentiableOn ℂ (fun z => B.heatForm ν z f g) {z | 0 < z.re} := by
  unfold heatForm
  refine Complex.differentiableOn_tsum_of_summable_norm (B.summable_norm_repr_mul f g) (fun i => ?_)
    (isOpen_lt continuous_const Complex.continuous_re) fun i z hz => ?_
  · exact (((differentiable_id.neg.mul_const _).cexp.mul_const _).mul_const _).differentiableOn
  · rw [norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _)
      (norm_cexp_neg_mul_sq_le_one (le_of_lt hz) _)) (norm_nonneg _)

/-! ### Counting under the local Weyl bound -/

/-- The level sets `{λ < n}` increase with `n`. -/
theorem spectralLevelSet_mono : Monotone B.spectralLevelSet := fun _ _ h _ hi =>
  B.mem_spectralLevelSet.2 ((B.mem_spectralLevelSet.1 hi).trans_le h)

/-- Every finite set of indices lies in some level set `{λ < n}`. -/
theorem exists_subset_spectralLevelSet (u : Finset ι) : ∃ n, u ⊆ B.spectralLevelSet n :=
  ⟨u.sup B.level + 1, fun _ hi =>
    B.mem_spectralLevelSet.2 (Nat.lt_succ_of_le (Finset.le_sup hi))⟩

/-- **The level sets exhaust the index set**: `n ↦ {λ < n}` tends to the filter of all finite
sets (Mathlib's `Filter.tendsto_atTop_finset_of_monotone`), so the sums over the level sets of a
summable family converge to its sum. -/
theorem tendsto_spectralLevelSet_atTop : Tendsto B.spectralLevelSet atTop atTop :=
  tendsto_atTop_finset_of_monotone B.spectralLevelSet_mono fun i =>
    ⟨B.level i + 1, B.mem_spectralLevelSet.2 (Nat.lt_succ_self _)⟩

/-- **Summation over the levels**: if `0 ≤ a_i ≤ φ(λ(i))`, the level sets satisfy
`#{λ < k + 1} ≤ N_k` and `∑_k N_k φ(k) < ∞` with `φ ≥ 0`, then `∑_i a_i < ∞`. A finite sum of
the `a_i` lies below the sum over a level set `{λ < n}`, which splits into the fibres
`{λ = k}`, `k < n` (Mathlib's `Finset.sum_fiberwise_of_maps_to`). -/
theorem summable_of_le_level {a : ι → ℝ} {φ N : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (haφ : ∀ i, a i ≤ φ (B.level i)) (hφ : ∀ k, 0 ≤ φ k)
    (hN : ∀ k, ((B.spectralLevelSet (k + 1)).card : ℝ) ≤ N k)
    (hs : Summable fun k => N k * φ k) : Summable a := by
  classical
  have hNφ : ∀ k, 0 ≤ N k * φ k := fun k =>
    mul_nonneg ((Nat.cast_nonneg _).trans (hN k)) (hφ k)
  refine summable_of_sum_le ha (c := ∑' k, N k * φ k) fun u => ?_
  obtain ⟨n, hn⟩ := B.exists_subset_spectralLevelSet u
  have hmaps : ∀ i ∈ B.spectralLevelSet n, B.level i ∈ Finset.range n := fun i hi =>
    Finset.mem_range.2 (B.mem_spectralLevelSet.1 hi)
  have hfib : ∀ k, ∑ i ∈ B.spectralLevelSet n with B.level i = k, φ (B.level i) ≤ N k * φ k := by
    intro k
    rw [Finset.sum_congr rfl fun i hi => congrArg φ (Finset.mem_filter.1 hi).2, Finset.sum_const,
      nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (Finset.card_le_card fun i hi => ?_)).trans
      (hN k)) (hφ k)
    exact B.mem_spectralLevelSet.2 (by rw [(Finset.mem_filter.1 hi).2]; exact Nat.lt_succ_self k)
  calc ∑ i ∈ u, a i ≤ ∑ i ∈ B.spectralLevelSet n, a i :=
        Finset.sum_le_sum_of_subset_of_nonneg hn fun i _ _ => ha i
    _ ≤ ∑ i ∈ B.spectralLevelSet n, φ (B.level i) := Finset.sum_le_sum fun i _ => haφ i
    _ = ∑ k ∈ Finset.range n, ∑ i ∈ B.spectralLevelSet n with B.level i = k, φ (B.level i) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ k ∈ Finset.range n, N k * φ k := Finset.sum_le_sum fun k _ => hfib k
    _ ≤ ∑' k, N k * φ k := hs.sum_le_tsum _ fun k _ => hNφ k

/-- The basis functions have `L_2` norm one: `∫ |ẽ_i|² dμ = 1` (Mathlib's
`BoundedContinuousFunction.inner_toLp` at `ẽ_i`, `ẽ_i`). -/
theorem integral_norm_basisFun_sq (i : ι) : ∫ x, ‖B.basisFun i x‖ ^ 2 ∂μ = 1 := by
  have h1 : ⟪B.basis i, B.basis i⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, B.basis.orthonormal.1 i]
    simp
  have hae : (B.basis i : M → ℂ) =ᵐ[μ] B.basisFun i := by
    rw [← B.toLp_basisFun i]
    exact BoundedContinuousFunction.coeFn_toLp (E := ℂ) 2 μ ℂ (B.basisFun i)
  have h2 : ∫ x, ⟪(B.basis i : M → ℂ) x, (B.basis i : M → ℂ) x⟫_ℂ ∂μ =
      ∫ x, ((‖B.basisFun i x‖ ^ 2 : ℝ) : ℂ) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [L2.inner_def, h2, integral_complex_ofReal] at h1
  exact_mod_cast h1

/-- `|ẽ_i|²` is integrable: a bounded continuous function on a finite measure space. -/
theorem integrable_norm_basisFun_sq (i : ι) : Integrable (fun x => ‖B.basisFun i x‖ ^ 2) μ :=
  Integrable.of_bound ((B.basisFun i).continuous.norm.pow 2).aestronglyMeasurable
    (‖B.basisFun i‖ ^ 2) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((B.basisFun i).norm_coe_le_norm x) 2)

/-- **Counting the indices of low level** under the local Weyl bound: for `n ≥ 1` there are at
most `C n^D μ(M)` indices of level `< n`, by integrating `∑_{λ(i) < n} |ẽ_i(x)|² ≤ C n^D` over
`M` (`ContinuousSpectralBasis.integral_norm_basisFun_sq`). -/
theorem card_spectralLevelSet_le {D C : ℝ} (hW : B.LocalWeylBound D C) {n : ℕ} (hn : 1 ≤ n) :
    ((B.spectralLevelSet n).card : ℝ) ≤ C * (n : ℝ) ^ D * μ.real Set.univ := by
  calc ((B.spectralLevelSet n).card : ℝ)
      = ∑ i ∈ B.spectralLevelSet n, ∫ x, ‖B.basisFun i x‖ ^ 2 ∂μ := by
        simp [B.integral_norm_basisFun_sq]
    _ = ∫ x, ∑ i ∈ B.spectralLevelSet n, ‖B.basisFun i x‖ ^ 2 ∂μ :=
        (integral_finsetSum _ fun i _ => B.integrable_norm_basisFun_sq i).symm
    _ ≤ ∫ _x, C * (n : ℝ) ^ D ∂μ :=
        integral_mono (integrable_finsetSum _ fun i _ => B.integrable_norm_basisFun_sq i)
          (integrable_const _) fun x => hW.le n hn x
    _ = C * (n : ℝ) ^ D * μ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]

/-- **Sup norms of the basis functions** under the local Weyl bound:
`‖ẽ_i‖_∞² ≤ C (λ(i) + 1)^D`. This is the Nikolskii inequality from `L_2` to `L_∞`
(`ContinuousSpectralBasis.norm_sq_le_of_localWeyl`) at `n = λ(i) + 1` for `ẽ_i`, whose class
`e_i` has norm one. -/
theorem norm_basisFun_sq_le {D C : ℝ} (hW : B.LocalWeylBound D C) (i : ι) :
    ‖B.basisFun i‖ ^ 2 ≤ C * ((B.level i : ℝ) + 1) ^ D := by
  have h := norm_sq_le_of_localWeyl hW (n := B.level i + 1) (by omega)
    (B.basisFun_mem_basisSpan (Nat.lt_succ_self _))
  rw [B.toLp_basisFun, B.basis.orthonormal.1 i, one_pow, mul_one] at h
  push_cast at h
  exact h

variable {B} in
/-- **Gaussian factors decay exponentially in the level**: for frequencies comparable to the
levels and `t ≥ 0`, `e^(-t ν_i²) ≤ e^(3t) e^(-(2t/c) λ(i))`, since `ν² ≥ 2ν - 1` and
`ν_i ≥ λ(i)/c - 1`. -/
theorem FrequencyBound.exp_neg_mul_sq_le {c : ℝ} (hν : B.FrequencyBound ν c) {t : ℝ}
    (ht : 0 ≤ t) (i : ι) :
    Real.exp (-t * ν i ^ 2) ≤ Real.exp (3 * t) * Real.exp (-(2 * t / c) * B.level i) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have hc : 0 < c := zero_lt_one.trans_le hν.one_le
  have hlev : (B.level i : ℝ) / c ≤ ν i + 1 := (div_le_iff₀' hc).2 (hν.level_le i)
  have hsq : 2 * ν i - 1 ≤ ν i ^ 2 := by nlinarith [sq_nonneg (ν i - 1)]
  have h1 := mul_le_mul_of_nonneg_left hsq ht
  have h2 := mul_le_mul_of_nonneg_left hlev ht
  have heq : -(2 * t / c) * (B.level i : ℝ) = -2 * (t * ((B.level i : ℝ) / c)) := by ring
  rw [heq]
  nlinarith

variable {B} in
/-- **The heat trace bound**: for frequencies comparable to the levels and the local Weyl bound,
`∑_i e^(-t ν_i²) ‖ẽ_i‖_∞² < ∞` for every `t > 0`. The terms are at most
`e^(3t) e^(-(2t/c) λ(i)) C (λ(i) + 1)^D`
(`ContinuousSpectralBasis.FrequencyBound.exp_neg_mul_sq_le`,
`ContinuousSpectralBasis.norm_basisFun_sq_le`), and there are at most `C (k + 1)^D μ(M)` indices
of level `k` (`ContinuousSpectralBasis.card_spectralLevelSet_le`). -/
theorem summable_exp_neg_mul_norm_basisFun_sq {c D C : ℝ} (hν : B.FrequencyBound ν c)
    (hW : B.LocalWeylBound D C) {t : ℝ} (ht : 0 < t) :
    Summable fun i => Real.exp (-t * ν i ^ 2) * ‖B.basisFun i‖ ^ 2 := by
  have hc : 0 < c := zero_lt_one.trans_le hν.one_le
  have ha : 0 < 2 * t / c := div_pos (by linarith) hc
  have hC := hW.nonneg
  refine B.summable_of_le_level
    (φ := fun k => Real.exp (3 * t) * Real.exp (-(2 * t / c) * k) * (C * ((k : ℝ) + 1) ^ D))
    (N := fun k => C * ((k : ℝ) + 1) ^ D * μ.real Set.univ) (fun i => by positivity)
    (fun i => ?_) (fun k => by positivity) (fun k => ?_) ?_
  · exact mul_le_mul (hν.exp_neg_mul_sq_le ht.le i) (B.norm_basisFun_sq_le hW i) (by positivity)
      (by positivity)
  · have h := B.card_spectralLevelSet_le hW (n := k + 1) (by omega)
    push_cast at h
    exact h
  · have hs := (summable_add_one_rpow_mul_exp_neg_mul (D + D) ha).mul_left
      (C * μ.real Set.univ * Real.exp (3 * t) * C)
    refine hs.congr fun k => ?_
    rw [Real.rpow_add (by positivity)]
    ring

/-- **Monotonicity of the heat trace bound in time**: summability of
`e^(-t ν_i²) ‖ẽ_i‖_∞²` at `t` gives it at every `s ≥ t`. -/
theorem summable_exp_neg_mul_norm_basisFun_sq_of_le {t s : ℝ}
    (hs : Summable fun i => Real.exp (-t * ν i ^ 2) * ‖B.basisFun i‖ ^ 2) (hts : t ≤ s) :
    Summable fun i => Real.exp (-s * ν i ^ 2) * ‖B.basisFun i‖ ^ 2 :=
  hs.of_nonneg_of_le (fun i => by positivity) fun i =>
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith [sq_nonneg (ν i)]))
      (by positivity)

/-! ### The local Weyl bound from the heat trace on the diagonal -/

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

/-! ### Series of basis functions: pointwise, in `C_b(M)` and in `L_2` -/

/-- **Absolutely summable series of basis functions converge in `C_b(M)`**: if
`∑_i |b_i| ‖ẽ_i‖_∞ < ∞`, then `∑_i b_i ẽ_i` is summable in the bounded continuous functions
(Mathlib's `Summable.of_norm_bounded`). -/
theorem summable_smul_basisFun {b : ι → ℂ} (hb : Summable fun i => ‖b i‖ * ‖B.basisFun i‖) :
    Summable fun i => b i • B.basisFun i :=
  hb.of_norm_bounded fun i => (norm_smul (b i) (B.basisFun i)).le

/-- **Pointwise values of a series in `C_b(M)`**: `(∑_i b_i ẽ_i)(x) = ∑_i b_i ẽ_i(x)`, by the
continuity of the evaluation at `x` (Mathlib's `BoundedContinuousFunction.evalCLM`). -/
theorem tsum_smul_basisFun_apply {b : ι → ℂ} (hb : Summable fun i => ‖b i‖ * ‖B.basisFun i‖)
    (x : M) : (∑' i, b i • B.basisFun i) x = ∑' i, b i * B.basisFun i x := by
  have h := (BoundedContinuousFunction.evalCLM ℂ x).map_tsum (B.summable_smul_basisFun hb)
  simpa only [BoundedContinuousFunction.evalCLM_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul] using h

/-- **The series in `L_2`**: if `∑_i |b_i| ‖ẽ_i‖_∞ < ∞`, then `∑_i b_i e_i` converges in `L_2`
to the class of the bounded continuous function `∑_i b_i ẽ_i`, the image of the series in
`C_b(M)` under the continuous class map. -/
theorem hasSum_smul_basis {b : ι → ℂ} (hb : Summable fun i => ‖b i‖ * ‖B.basisFun i‖) :
    HasSum (fun i => b i • B.basis i)
      (BoundedContinuousFunction.toLp (E := ℂ) 2 μ ℂ (∑' i, b i • B.basisFun i)) := by
  have h := (B.summable_smul_basisFun hb).hasSum.mapL
    (BoundedContinuousFunction.toLp (E := ℂ) 2 μ ℂ)
  simpa only [map_smul, B.toLp_basisFun] using h

/-- **The bridge between the three kinds of sums**: if `∑_i |b_i| ‖ẽ_i‖_∞ < ∞`, the class in
`L_2` of the bounded continuous function `∑_i b_i ẽ_i` is the sum `∑_i b_i e_i` in `L_2`. -/
theorem toLp_tsum_smul_basisFun {b : ι → ℂ} (hb : Summable fun i => ‖b i‖ * ‖B.basisFun i‖) :
    BoundedContinuousFunction.toLp (E := ℂ) 2 μ ℂ (∑' i, b i • B.basisFun i) =
      ∑' i, b i • B.basis i :=
  (B.hasSum_smul_basis hb).tsum_eq.symm

/-- **The coefficients of `∑_i b_i ẽ_i`** are the `b_j`, for `∑_i |b_i| ‖ẽ_i‖_∞ < ∞`
(`SpectralScheme.repr_eq_of_hasSum`). -/
theorem repr_toLp_tsum_smul_basisFun {b : ι → ℂ}
    (hb : Summable fun i => ‖b i‖ * ‖B.basisFun i‖) (j : ι) :
    B.basis.repr (BoundedContinuousFunction.toLp (E := ℂ) 2 μ ℂ (∑' i, b i • B.basisFun i)) j =
      b j :=
  B.repr_eq_of_hasSum (B.hasSum_smul_basis hb) j

/-! ### The heat kernel -/

variable (ν) in
/-- The **heat kernel** `p_t(x, y) = ∑_i e^(-t ν_i²) ẽ_i(x) conj(ẽ_i(y))`. The series converges
absolutely for `t > 0` under the heat trace bound
(`ContinuousSpectralBasis.summable_heatKernel`); it is `0` where it does not converge. -/
noncomputable def heatKernel (t : ℝ) (x y : M) : ℂ :=
  ∑' i, ((Real.exp (-t * ν i ^ 2) : ℝ) : ℂ) * (B.basisFun i x * conj (B.basisFun i y))

/-- **The heat kernel is Hermitian**: `p_t(y, x) = conj(p_t(x, y))` (Mathlib's
`Complex.conj_tsum`). -/
theorem heatKernel_swap (t : ℝ) (x y : M) :
    B.heatKernel ν t y x = conj (B.heatKernel ν t x y) := by
  rw [heatKernel, heatKernel, Complex.conj_tsum]
  refine tsum_congr fun i => ?_
  rw [map_mul, map_mul, Complex.conj_conj, Complex.conj_ofReal, mul_comm (B.basisFun i y)]

/-- `|p_t(x, y)| = |p_t(y, x)|`. -/
theorem norm_heatKernel_symm (t : ℝ) (x y : M) :
    ‖B.heatKernel ν t x y‖ = ‖B.heatKernel ν t y x‖ := by
  rw [heatKernel_swap B t x y, Complex.norm_conj]

/-- **The heat kernel on the diagonal is real**:
`p_t(x, x) = ∑_i e^(-t ν_i²) |ẽ_i(x)|²` (Mathlib's `Complex.ofReal_tsum` and
`Complex.mul_conj`). -/
theorem heatKernel_self (t : ℝ) (x : M) :
    B.heatKernel ν t x x = ((∑' i, Real.exp (-t * ν i ^ 2) * ‖B.basisFun i x‖ ^ 2 : ℝ) : ℂ) := by
  rw [heatKernel, Complex.ofReal_tsum]
  refine tsum_congr fun i => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

/-- **Absolute convergence of the heat kernel** under the heat trace bound at time `t`: the terms
are bounded by `e^(-t ν_i²) ‖ẽ_i‖_∞²`. -/
theorem summable_heatKernel {t : ℝ}
    (hs : Summable fun i => Real.exp (-t * ν i ^ 2) * ‖B.basisFun i‖ ^ 2) (x y : M) :
    Summable fun i =>
      ((Real.exp (-t * ν i ^ 2) : ℝ) : ℂ) * (B.basisFun i x * conj (B.basisFun i y)) :=
  hs.of_norm_bounded fun i => by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul ((B.basisFun i).norm_coe_le_norm x)
      ((B.basisFun i).norm_coe_le_norm y) (norm_nonneg _) (norm_nonneg _)).trans_eq
      (pow_two _).symm) (Real.exp_pos _).le

/-- **The heat kernel is measurable** on `M × M` under the heat trace bound at time `t`: it is the
pointwise limit of the sums over the level sets `{λ < n}`
(`ContinuousSpectralBasis.tendsto_spectralLevelSet_atTop`), each a finite sum of products of a
continuous function of `x` and a continuous function of `y` (Mathlib's
`measurable_of_tendsto_metrizable`). -/
theorem measurable_heatKernel {t : ℝ}
    (hs : Summable fun i => Real.exp (-t * ν i ^ 2) * ‖B.basisFun i‖ ^ 2) :
    Measurable (Function.uncurry (B.heatKernel ν t)) := by
  refine measurable_of_tendsto_metrizable (f := fun n (z : M × M) =>
    ∑ i ∈ B.spectralLevelSet n, ((Real.exp (-t * ν i ^ 2) : ℝ) : ℂ) *
      (B.basisFun i z.1 * conj (B.basisFun i z.2))) (fun n => ?_) ?_
  · exact Finset.measurable_fun_sum _ fun i _ => measurable_const.mul
      (((B.basisFun i).continuous.measurable.comp measurable_fst).mul
        ((Complex.continuous_conj.comp (B.basisFun i).continuous).measurable.comp measurable_snd))
  · exact tendsto_pi_nhds.2 fun z =>
      (B.summable_heatKernel hs z.1 z.2).hasSum.comp B.tendsto_spectralLevelSet_atTop

/-! ### The heat kernel as an element of `L_2` -/

variable (ν) in
/-- The **section** `p_t(·, x)` of the heat kernel as an element of `L_2`:
`∑_i e^(-t ν_i²) conj(ẽ_i(x)) e_i`. The series converges under the heat trace bound
(`ContinuousSpectralBasis.summable_heatSection_coeff`); it is `0` where it does not converge. -/
noncomputable def heatSection (t : ℝ) (x : M) : Lp ℂ 2 μ :=
  ∑' i, (((Real.exp (-t * ν i ^ 2) : ℝ) : ℂ) * conj (B.basisFun i x)) • B.basis i

/-- The coefficients `e^(-t ν_i²) conj(ẽ_i(x))` of the section `p_t(·, x)` satisfy the hypothesis
of `ContinuousSpectralBasis.toLp_tsum_smul_basisFun` under the heat trace bound. -/
theorem summable_heatSection_coeff {t : ℝ}
    (hs : Summable fun i => Real.exp (-t * ν i ^ 2) * ‖B.basisFun i‖ ^ 2) (x : M) :
    Summable fun i =>
      ‖((Real.exp (-t * ν i ^ 2) : ℝ) : ℂ) * conj (B.basisFun i x)‖ * ‖B.basisFun i‖ :=
  hs.of_nonneg_of_le (fun i => by positivity) fun i => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_conj,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
      ((B.basisFun i).norm_coe_le_norm x) (norm_nonneg _)).trans_eq (pow_two _).symm)
      (Real.exp_pos _).le

/-- The section `p_t(·, x)` is the class of the bounded continuous function
`∑_i e^(-t ν_i²) conj(ẽ_i(x)) ẽ_i` (`ContinuousSpectralBasis.toLp_tsum_smul_basisFun`). -/
theorem heatSection_eq_toLp {t : ℝ}
    (hs : Summable fun i => Real.exp (-t * ν i ^ 2) * ‖B.basisFun i‖ ^ 2) (x : M) :
    B.heatSection ν t x = BoundedContinuousFunction.toLp (E := ℂ) 2 μ ℂ
      (∑' i, (((Real.exp (-t * ν i ^ 2) : ℝ) : ℂ) * conj (B.basisFun i x)) • B.basisFun i) :=
  (B.toLp_tsum_smul_basisFun (B.summable_heatSection_coeff hs x)).symm

/-- **The coefficients of `p_t(·, x)`** are `e^(-t ν_j²) conj(ẽ_j(x))`. -/
theorem repr_heatSection {t : ℝ}
    (hs : Summable fun i => Real.exp (-t * ν i ^ 2) * ‖B.basisFun i‖ ^ 2) (x : M) (j : ι) :
    B.basis.repr (B.heatSection ν t x) j =
      ((Real.exp (-t * ν j ^ 2) : ℝ) : ℂ) * conj (B.basisFun j x) := by
  rw [B.heatSection_eq_toLp hs x]
  exact B.repr_toLp_tsum_smul_basisFun (B.summable_heatSection_coeff hs x) j

/-- **The section `p_t(·, x)` is the function `y ↦ p_t(y, x)`** almost everywhere. -/
theorem coeFn_heatSection {t : ℝ}
    (hs : Summable fun i => Real.exp (-t * ν i ^ 2) * ‖B.basisFun i‖ ^ 2) (x : M) :
    B.heatSection ν t x =ᵐ[μ] fun y => B.heatKernel ν t y x := by
  rw [B.heatSection_eq_toLp hs x]
  filter_upwards [BoundedContinuousFunction.coeFn_toLp (E := ℂ) 2 μ ℂ
    (∑' i, (((Real.exp (-t * ν i ^ 2) : ℝ) : ℂ) * conj (B.basisFun i x)) • B.basisFun i)]
    with y hy
  rw [hy, B.tsum_smul_basisFun_apply (B.summable_heatSection_coeff hs x), heatKernel]
  refine tsum_congr fun i => ?_
  ring

/-- **The norm of `p_t(·, x)`**: `‖p_t(·, x)‖_2² = ∑_i e^(-2t ν_i²) |ẽ_i(x)|²`, by Parseval's
identity (`SpectralScheme.norm_sq_eq_tsum_repr`). -/
theorem norm_sq_heatSection {t : ℝ}
    (hs : Summable fun i => Real.exp (-t * ν i ^ 2) * ‖B.basisFun i‖ ^ 2) (x : M) :
    ‖B.heatSection ν t x‖ ^ 2 = ∑' i, Real.exp (-(2 * t) * ν i ^ 2) * ‖B.basisFun i x‖ ^ 2 := by
  rw [B.norm_sq_eq_tsum_repr]
  refine tsum_congr fun i => ?_
  rw [B.repr_heatSection hs x i, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_conj, mul_pow, sq (Real.exp _),
    ← Real.exp_add]
  ring_nf

/-- **`‖p_t(·, x)‖_2² = p_{2t}(x, x)`** (`ContinuousSpectralBasis.norm_sq_heatSection`,
`ContinuousSpectralBasis.heatKernel_self`). -/
theorem ofReal_norm_sq_heatSection {t : ℝ}
    (hs : Summable fun i => Real.exp (-t * ν i ^ 2) * ‖B.basisFun i‖ ^ 2) (x : M) :
    ((‖B.heatSection ν t x‖ ^ 2 : ℝ) : ℂ) = B.heatKernel ν (2 * t) x x := by
  rw [B.norm_sq_heatSection hs x, B.heatKernel_self]

/-- **The semigroup moves the section in time**: `e^(-sL) p_t(·, x) = p_{s+t}(·, x)` for real
`s ≥ 0`, coefficient by coefficient (`ContinuousSpectralBasis.repr_heatSection`). -/
theorem heatSemigroup_heatSection {t s : ℝ}
    (hs : Summable fun i => Real.exp (-t * ν i ^ 2) * ‖B.basisFun i‖ ^ 2)
    (hz : 0 ≤ (s : ℂ).re) (x : M) :
    B.heatSemigroup ν s hz (B.heatSection ν t x) = B.heatSection ν (s + t) x := by
  have hs0 : 0 ≤ s := by rwa [Complex.ofReal_re] at hz
  have hst := B.summable_exp_neg_mul_norm_basisFun_sq_of_le hs (le_add_of_nonneg_left hs0)
  refine B.basis.repr.injective (lp.ext (funext fun i => ?_))
  have hexp : Real.exp (-s * ν i ^ 2) * Real.exp (-t * ν i ^ 2) =
      Real.exp (-(s + t) * ν i ^ 2) := by
    rw [← Real.exp_add]
    ring_nf
  rw [B.repr_heatSemigroup ν hz, B.repr_heatSection hs x i, B.repr_heatSection hst x i,
    cexp_neg_ofReal_mul_sq, ← mul_assoc, ← Complex.ofReal_mul, hexp]

/-- **Pairing with the section**: `⟪p_t(·, x), f⟫ = ∫ p_t(x, y) f(y) dμ(y)` for `f ∈ L_2`, with
Lean's inner product, conjugate-linear in the first argument, since
`conj(p_t(y, x)) = p_t(x, y)` (`ContinuousSpectralBasis.heatKernel_swap`, Mathlib's
`MeasureTheory.L2.inner_def`). -/
theorem inner_heatSection_eq_integral {t : ℝ}
    (hs : Summable fun i => Real.exp (-t * ν i ^ 2) * ‖B.basisFun i‖ ^ 2) (x : M)
    (f : Lp ℂ 2 μ) :
    ⟪B.heatSection ν t x, f⟫_ℂ = ∫ y, B.heatKernel ν t x y * f y ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [B.coeFn_heatSection hs x] with y hy
  rw [RCLike.inner_apply', hy, B.heatKernel_swap t y x]

/-- The coefficients `e^(-t ν_i²) ⟨e_i, f⟩` of `e^(-tL) f` satisfy the hypothesis of
`ContinuousSpectralBasis.toLp_tsum_smul_basisFun` under the heat trace bound, since
`ab ≤ a² + b²` and `∑_i |⟨e_i, f⟩|² < ∞`. -/
theorem summable_heatSemigroup_coeff {t : ℝ} (ht : 0 ≤ t)
    (hs : Summable fun i => Real.exp (-t * ν i ^ 2) * ‖B.basisFun i‖ ^ 2) (f : Lp ℂ 2 μ) :
    Summable fun i =>
      ‖((Real.exp (-t * ν i ^ 2) : ℝ) : ℂ) * B.basis.repr f i‖ * ‖B.basisFun i‖ := by
  refine ((B.summable_norm_repr_sq f).add hs).of_nonneg_of_le (fun i => by positivity)
    fun i => ?_
  have he : Real.exp (-t * ν i ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ht) (sq_nonneg _))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  set a := ‖B.basis.repr f i‖
  set b := ‖B.basisFun i‖
  set e := Real.exp (-t * ν i ^ 2)
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  nlinarith [sq_nonneg (a - b), mul_nonneg he0 (sq_nonneg (a - b)), mul_nonneg ha hb]

/-- **The heat semigroup is the integral operator of the heat kernel** at real times `t ≥ 0`
under the heat trace bound at `t`: `e^(-tL) f(x) = ∫ p_t(x, y) f(y) dμ(y)` for almost every `x`.
Both sides have the coefficients `e^(-t ν_i²) ⟨e_i, f⟩`: the left side is the class of the
bounded continuous function `∑_i e^(-t ν_i²) ⟨e_i, f⟩ ẽ_i`
(`ContinuousSpectralBasis.toLp_tsum_smul_basisFun`), and its value at `x` is
`⟪p_t(·, x), f⟫` by Parseval's identity
(`ContinuousSpectralBasis.inner_heatSection_eq_integral`). -/
theorem heatSemigroup_apply_ae {t : ℝ}
    (hs : Summable fun i => Real.exp (-t * ν i ^ 2) * ‖B.basisFun i‖ ^ 2)
    (hz : 0 ≤ (t : ℂ).re) (f : Lp ℂ 2 μ) :
    B.heatSemigroup ν t hz f =ᵐ[μ] fun x => ∫ y, B.heatKernel ν t x y * f y ∂μ := by
  have ht : 0 ≤ t := by simpa using hz
  have hb := B.summable_heatSemigroup_coeff ht hs f
  have heq : B.heatSemigroup ν t hz f = BoundedContinuousFunction.toLp (E := ℂ) 2 μ ℂ
      (∑' i, (((Real.exp (-t * ν i ^ 2) : ℝ) : ℂ) * B.basis.repr f i) • B.basisFun i) := by
    refine B.basis.repr.injective (lp.ext (funext fun i => ?_))
    rw [B.repr_toLp_tsum_smul_basisFun hb i, B.repr_heatSemigroup ν hz, cexp_neg_ofReal_mul_sq]
  rw [heq]
  filter_upwards [BoundedContinuousFunction.coeFn_toLp (E := ℂ) 2 μ ℂ
    (∑' i, (((Real.exp (-t * ν i ^ 2) : ℝ) : ℂ) * B.basis.repr f i) • B.basisFun i)] with x hx
  rw [hx, B.tsum_smul_basisFun_apply hb, ← B.inner_heatSection_eq_integral hs x f,
    B.inner_eq_tsum_repr]
  refine tsum_congr fun i => ?_
  rw [B.repr_heatSection hs x i, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  ring

end ContinuousSpectralBasis
