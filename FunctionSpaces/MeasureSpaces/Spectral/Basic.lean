/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/
module

public import ApproximationSpaces.Jackson
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Spectral schemes and Sobolev spaces in a Hilbert space

A **spectral scheme** in a complex Hilbert space `H` is a Hilbert basis `(e_i)_{i ∈ I}` together
with a **level** `lvl : I → ℕ` with finite level sets (`SpectralScheme`).  The approximants of
complexity `n` are the combinations of the basis elements of level `< n`,

`A n = span {e_i : lvl i < n}`.

Examples: the Fourier basis of `L_2(𝕋^d)` with `lvl k = max_i |k_i|`; an eigenbasis of a
Laplacian on a compact manifold with `lvl` the integer part of the square root of the
eigenvalue.

The **Sobolev space** of order `s ≥ 0` is the image of `ℓ²(I)` under the diagonal operator

`J_s c = ∑_i (1 + lvl i)^(-s) c_i e_i`   (`SpectralScheme.sobolevEmbed`),

with the norm of `ℓ²`: `f ∈ H^s` iff `∑_i (1 + lvl i)^(2s) |⟨e_i, f⟩|² < ∞`
(`mem_range_sobolevEmbed_iff`).  This is the Bessel-potential description of `L_2` Sobolev
spaces; it needs no new normed space, since `ℓ²` already is one.  The weights act through the
diagonal operator `c ↦ (m_i c_i)_i` of a bounded sequence `m` on `ℓ²` (`SpectralScheme.diagL2`).

By Parseval's identity both approximation inequalities hold with constant `1`:

* **Jackson**: `E_n(J_s c) ≤ n^(-s) ‖c‖` (`jacksonBound`), since the error of the truncation to
  levels `< n` involves only coefficients of level `≥ n`;
* **Bernstein**: every `a ∈ A n` is `J_s c` with `‖c‖ ≤ n^s ‖a‖` (`liftBound`), since `a` has
  only coefficients of level `< n`.

So `J_s` is a smoothness space of order `s` for the scheme (`toSmoothnessSpace`).
-/

@[expose] public section

open scoped ENNReal InnerProductSpace lp

/-- A **spectral scheme**: a Hilbert basis with a level function whose level sets are finite. -/
structure SpectralScheme (ι H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- The Hilbert basis. -/
  basis : HilbertBasis ι ℂ H
  /-- The level of a basis element. -/
  level : ι → ℕ
  finite_level : ∀ n, {i | level i < n}.Finite

namespace SpectralScheme

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : SpectralScheme ι H)

/-- The approximants of complexity `n`: combinations of basis elements of level `< n`. -/
noncomputable def levelSpan (n : ℕ) : Submodule ℂ H :=
  Submodule.span ℂ (S.basis '' {i | S.level i < n})

/-- `A_0 = {0}`: no basis element has level `< 0`. -/
@[simp]
theorem levelSpan_zero : S.levelSpan 0 = ⊥ := by simp [levelSpan]

/-- The spans increase with `n`. -/
theorem levelSpan_mono : Monotone S.levelSpan := fun _ _ h =>
  Submodule.span_mono (Set.image_mono fun _ hi => lt_of_lt_of_le hi h)

/-- The spectral scheme as an approximation scheme. -/
noncomputable def toScheme : ApproximationScheme H :=
  ApproximationScheme.ofSubmodules (fun n => (S.levelSpan n).restrictScalars ℝ) (by simp)
    (fun _ _ h => S.levelSpan_mono h)

/-- The approximants of the spectral scheme are the spans. -/
@[simp]
theorem mem_toScheme {n : ℕ} {a : H} : a ∈ S.toScheme n ↔ a ∈ S.levelSpan n := Iff.rfl

/-- An approximant of complexity `n` has no coefficients of level `≥ n`. -/
theorem repr_eq_zero_of_mem_levelSpan {n : ℕ} {a : H} (ha : a ∈ S.levelSpan n) {i : ι}
    (hi : n ≤ S.level i) : S.basis.repr a i = 0 := by
  rw [S.basis.repr_apply_apply]
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨j, hj, rfl⟩
    have hij : i ≠ j := by
      rintro rfl; exact absurd hj (not_lt.2 hi)
    exact S.basis.orthonormal.2 hij
  · simp
  · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
  · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]

/-- The **truncation** of `f` to levels `< n`, `∑_{lvl i < n} ⟨e_i, f⟩ e_i`, an approximant. -/
noncomputable def levelTruncate (n : ℕ) (f : H) : H :=
  ∑ i ∈ (S.finite_level n).toFinset, S.basis.repr f i • S.basis i

/-- The truncation `P_n f` lies in `A_n`. -/
theorem levelTruncate_mem_levelSpan (n : ℕ) (f : H) : S.levelTruncate n f ∈ S.levelSpan n :=
  Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i, by simpa using hi, rfl⟩)

/-- The coefficients of `levelTruncate n f` are those of `f` at levels `< n`. -/
theorem repr_levelTruncate (n : ℕ) (f : H) (i : ι) :
    S.basis.repr (S.levelTruncate n f) i = if S.level i < n then S.basis.repr f i else 0 := by
  classical
  rw [S.basis.repr_apply_apply, levelTruncate]
  simp only [inner_sum, inner_smul_right, orthonormal_iff_ite.mp S.basis.orthonormal, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- The coefficients of `f - levelTruncate n f` are those of `f` at levels `≥ n`. -/
theorem repr_sub_levelTruncate (n : ℕ) (f : H) (i : ι) :
    S.basis.repr (f - S.levelTruncate n f) i = if S.level i < n then 0 else S.basis.repr f i := by
  rw [map_sub, lp.coeFn_sub, Pi.sub_apply, repr_levelTruncate]
  split_ifs <;> simp

/-- The **weight** `(1 + lvl i)^s`. -/
noncomputable def levelWeight (s : ℝ) (i : ι) : ℝ := ((1 + S.level i : ℕ) : ℝ) ^ s

/-- The weights `(1 + λ(i))^s` are positive. -/
theorem levelWeight_pos (s : ℝ) (i : ι) : 0 < S.levelWeight s i :=
  Real.rpow_pos_of_pos (by positivity) s

/-- For `s ≥ 0` the weights are at least `1`. -/
theorem one_le_levelWeight {s : ℝ} (hs : 0 ≤ s) (i : ι) : 1 ≤ S.levelWeight s i :=
  Real.one_le_rpow (by simp) hs

/-- The inverse weight as a complex number has modulus `(1 + λ(i))^(-s)`. -/
theorem norm_ofReal_inv_levelWeight (s : ℝ) (i : ι) :
    ‖((S.levelWeight s i)⁻¹ : ℂ)‖ = (S.levelWeight s i)⁻¹ := by
  rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 (S.levelWeight_pos s i))]

/-- The weight as a complex number has modulus `(1 + λ(i))^s`. -/
theorem norm_ofReal_levelWeight (s : ℝ) (i : ι) :
    ‖(S.levelWeight s i : ℂ)‖ = S.levelWeight s i := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (S.levelWeight_pos s i)]

/-- The weights are nonzero. -/
theorem ofReal_levelWeight_ne_zero (s : ℝ) (i : ι) : (S.levelWeight s i : ℂ) ≠ 0 := by
  simpa using (S.levelWeight_pos s i).ne'

/-- At level `≥ n` the inverse weight is at most `n^(-s)`. -/
theorem inv_levelWeight_le {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (hn : 1 ≤ n) {i : ι} (hi : n ≤ S.level i) :
    (S.levelWeight s i)⁻¹ ≤ (n : ℝ) ^ (-s) := by
  rw [levelWeight, ← Real.rpow_neg (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hn)
    (by exact_mod_cast (show n ≤ 1 + S.level i by omega)) (neg_nonpos.2 hs)

/-- At level `< n` the weight is at most `n^s`. -/
theorem levelWeight_le {s : ℝ} (hs : 0 ≤ s) {n : ℕ} {i : ι} (hi : S.level i < n) :
    S.levelWeight s i ≤ (n : ℝ) ^ s :=
  Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show 1 + S.level i ≤ n by omega)) hs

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

/-- The diagonal operator `c ↦ ((1 + lvl i)^(-s) c_i)_i` on `ℓ²`, a contraction for `s ≥ 0`: the
diagonal operator on `ℓ²` (`SpectralScheme.diagL2`) of the inverse weights, which have modulus at
most `1`. -/
noncomputable def diagInvLevelWeight (s : ℝ) (hs : 0 ≤ s) : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ) :=
  diagL2 (fun i => ((S.levelWeight s i)⁻¹ : ℂ)) 1 fun i => by
    rw [S.norm_ofReal_inv_levelWeight]
    exact inv_le_one_of_one_le₀ (S.one_le_levelWeight hs i)

/-- The diagonal operator multiplies the `i`-th coordinate by `(1 + λ(i))^(-s)`. -/
theorem diagInvLevelWeight_apply (s : ℝ) (hs : 0 ≤ s) (c : ℓ²(ι, ℂ)) (i : ι) :
    S.diagInvLevelWeight s hs c i = ((S.levelWeight s i)⁻¹ : ℂ) * c i := rfl

/-- The **Sobolev embedding** `J_s c = ∑_i (1 + lvl i)^(-s) c_i e_i` of `ℓ²` into `H`; its
range is the Sobolev space of order `s`. -/
noncomputable def sobolevEmbed (s : ℝ) (hs : 0 ≤ s) : ℓ²(ι, ℂ) →L[ℂ] H :=
  (S.basis.repr.symm.toLinearIsometry.toContinuousLinearMap).comp (S.diagInvLevelWeight s hs)

/-- The coefficients of `J_s c` are `(1 + λ(i))^(-s) c_i`. -/
theorem repr_sobolevEmbed (s : ℝ) (hs : 0 ≤ s) (c : ℓ²(ι, ℂ)) (i : ι) :
    S.basis.repr (S.sobolevEmbed s hs c) i = ((S.levelWeight s i)⁻¹ : ℂ) * c i := by
  change S.basis.repr (S.basis.repr.symm (S.diagInvLevelWeight s hs c)) i = _
  rw [LinearIsometryEquiv.apply_symm_apply, diagInvLevelWeight_apply]

/-- `J_s` is injective. -/
theorem sobolevEmbed_injective (s : ℝ) (hs : 0 ≤ s) :
    Function.Injective (S.sobolevEmbed s hs) := fun c c' h => by
  ext i
  have := congrArg (fun f => S.basis.repr f i) h
  simp only [repr_sobolevEmbed] at this
  exact mul_left_cancel₀ (inv_ne_zero (S.ofReal_levelWeight_ne_zero s i)) (by simpa using this)

/-- An element of `ℓ²` with prescribed weighted coefficients is mapped to `f`. -/
theorem sobolevEmbed_weighted (s : ℝ) (hs : 0 ≤ s) {f : H}
    (h : Memℓp (fun i => (S.levelWeight s i : ℂ) * S.basis.repr f i) 2) :
    S.sobolevEmbed s hs ⟨_, h⟩ = f := by
  refine S.basis.repr.injective (lp.ext (funext fun i => ?_))
  rw [repr_sobolevEmbed]
  change ((S.levelWeight s i)⁻¹ : ℂ) * ((S.levelWeight s i : ℂ) * S.basis.repr f i) =
    S.basis.repr f i
  rw [← mul_assoc, inv_mul_cancel₀ (S.ofReal_levelWeight_ne_zero s i), one_mul]

/-- **The Sobolev space as a set**: `f = J_s c` for some `c ∈ ℓ²` exactly when
`∑_i (1 + lvl i)^(2s) |⟨e_i, f⟩|² < ∞`. -/
theorem mem_range_sobolevEmbed_iff (s : ℝ) (hs : 0 ≤ s) (f : H) :
    f ∈ Set.range (S.sobolevEmbed s hs) ↔
      Memℓp (fun i => (S.levelWeight s i : ℂ) * S.basis.repr f i) 2 := by
  constructor
  · rintro ⟨c, rfl⟩
    convert lp.memℓp c using 1
    funext i
    rw [repr_sobolevEmbed, ← mul_assoc, mul_inv_cancel₀ (S.ofReal_levelWeight_ne_zero s i), one_mul]
  · intro h
    exact ⟨⟨_, h⟩, S.sobolevEmbed_weighted s hs h⟩

/-- **The truncation error of a Sobolev element**: `‖J_s c - P_n J_s c‖ ≤ n^(-s) ‖c‖` for
`n ≥ 1`, by Parseval's identity, since only the coefficients of level `≥ n` remain and
`(1 + lvl i)^(-s) ≤ n^(-s)` there. -/
theorem norm_sub_levelTruncate_le (s : ℝ) (hs : 0 ≤ s) {n : ℕ} (hn : 1 ≤ n) (c : ℓ²(ι, ℂ)) :
    ‖S.sobolevEmbed s hs c - S.levelTruncate n (S.sobolevEmbed s hs c)‖ ≤ (n : ℝ) ^ (-s) * ‖c‖ := by
  set f := S.sobolevEmbed s hs c
  rw [← S.basis.repr.norm_map]
  calc ‖S.basis.repr (f - S.levelTruncate n f)‖ ≤ ‖(((n : ℝ) ^ (-s) : ℝ) : ℂ) • c‖ := by
        refine lp.norm_mono (by norm_num) fun i => ?_
        rw [repr_sub_levelTruncate, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        split_ifs with hi
        · simp only [norm_zero]; positivity
        · rw [repr_sobolevEmbed, norm_mul, norm_mul, S.norm_ofReal_inv_levelWeight,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
          gcongr
          exact S.inv_levelWeight_le hs hn (not_lt.1 hi)
    _ = (n : ℝ) ^ (-s) * ‖c‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

/-- **Jackson's inequality** for the Sobolev space: `E_n(J_s c) ≤ n^(-s) ‖c‖`, with the
truncation as approximant (`SpectralScheme.norm_sub_levelTruncate_le`). -/
theorem jacksonBound (s : ℝ) (hs : 0 ≤ s) :
    ApproximationScheme.JacksonBound ((S.sobolevEmbed s hs).restrictScalars ℝ) S.toScheme s 1 := by
  intro n hn c
  refine (ENNReal.toReal_mono eNorm_ne_top (ApproximationScheme.approxError_le_of_mem
    (S.levelTruncate_mem_levelSpan n (S.sobolevEmbed s hs c)) _)).trans ?_
  rw [toReal_eNorm, one_mul]
  exact S.norm_sub_levelTruncate_le s hs hn c

/-- **Bernstein's inequality** for the Sobolev space: every `a ∈ A n` is `J_s c` with
`‖c‖ ≤ n^s ‖a‖`. -/
theorem liftBound (s : ℝ) (hs : 0 ≤ s) :
    ApproximationScheme.LiftBound ((S.sobolevEmbed s hs).restrictScalars ℝ) S.toScheme s 1 := by
  intro n hn a ha
  have hle : ∀ i, ‖(S.levelWeight s i : ℂ) * S.basis.repr a i‖ ≤
      (n : ℝ) ^ s * ‖S.basis.repr a i‖ := fun i => by
    rw [norm_mul, S.norm_ofReal_levelWeight]
    by_cases hi : S.level i < n
    · gcongr; exact S.levelWeight_le hs hi
    · rw [S.repr_eq_zero_of_mem_levelSpan ha (not_lt.1 hi)]; simp
  have hmem : Memℓp (fun i => (S.levelWeight s i : ℂ) * S.basis.repr a i) 2 :=
    (((lp.memℓp (S.basis.repr a)).norm).const_mul ((n : ℝ) ^ s)).mono hle
  refine ⟨⟨_, hmem⟩, S.sobolevEmbed_weighted s hs hmem, ?_⟩
  rw [one_mul, ← S.basis.repr.norm_map]
  calc ‖(⟨_, hmem⟩ : ℓ²(ι, ℂ))‖ ≤ ‖(((n : ℝ) ^ s : ℝ) : ℂ) • S.basis.repr a‖ := by
        refine lp.norm_mono (by norm_num) fun i => ?_
        change ‖(S.levelWeight s i : ℂ) * S.basis.repr a i‖ ≤
          ‖((((n : ℝ) ^ s : ℝ) : ℂ) • S.basis.repr a) i‖
        have hn0 : (0 : ℝ) < (n : ℝ) ^ s := Real.rpow_pos_of_pos (by exact_mod_cast hn) s
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul (((n : ℝ) ^ s : ℝ) : ℂ),
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn0]
        exact hle i
    _ = (n : ℝ) ^ s * ‖S.basis.repr a‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

/-- **The Sobolev space of order `s > 0` is a smoothness space** for the spectral scheme, with
Jackson and Bernstein constants `1`. -/
noncomputable def toSmoothnessSpace (s : ℝ) (hs : 0 < s) :
    ApproximationScheme.SmoothnessSpace S.toScheme ℓ²(ι, ℂ) where
  incl := (S.sobolevEmbed s hs.le).restrictScalars ℝ
  injective := S.sobolevEmbed_injective s hs.le
  order := s
  order_pos := hs
  jacksonConst := 1
  jacksonConst_nonneg := zero_le_one
  bernsteinConst := 1
  bernsteinConst_nonneg := zero_le_one
  jackson := S.jacksonBound s hs.le
  bernstein := S.liftBound s hs.le

end SpectralScheme
