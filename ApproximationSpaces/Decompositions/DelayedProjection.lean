/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/
module

public import ApproximationSpaces.Decompositions.Projection

/-!
# Characterisation by dyadic blocks for delayed projection schemes

A projection scheme (`ApproximationScheme.ProjectionScheme`) consists of projections onto the
sets `A n`. Smooth operators such as the spectral multipliers `h(L/4^k)` of a smooth cut-off `h`
fix the approximants of complexity `2^k` and take values in the larger set of complexity
`2^(k+m)`, for a fixed **delay** `m`. A **delayed projection scheme**
(`ApproximationScheme.DelayedProjectionScheme`) consists of bounded linear maps `P_k : X → X`,
`k ∈ ℕ`, with

* `P_k f ∈ A_{2^(k+m)}` for every `f ∈ X`,
* `P_k a = a` for every `a ∈ A_{2^k}`,
* `‖P_k‖ ≤ M` for every `k`.

For such a scheme:

* `P_k` is a near-best approximation with a delay, by the **Lebesgue inequality**
  `E_{2^(k+m)}(f) ≤ ‖f - P_k f‖ ≤ (1 + M) E_{2^k}(f)`
  (`ApproximationScheme.DelayedProjectionScheme.approxError_two_pow_add_le_enorm_sub`,
  `ApproximationScheme.DelayedProjectionScheme.enorm_sub_le_approxError_two_pow`);
* `A^s_q` is characterised by the **dyadic blocks** `Δ_k f = P_{k+1} f - P_k f`: for `s > 0`,
  `1 ≤ q ≤ ∞` and `P_k f → f`,

  `‖f‖_{A^s_q} ≍ ‖P_0 f‖ + ‖(2^(ks) ‖Δ_k f‖)_k‖_{ℓ_q}`

  (`ApproximationScheme.DelayedProjectionScheme.delayedBlockNorm_le_approxNormDyadic`,
  `ApproximationScheme.DelayedProjectionScheme.approxNormDyadic_le_delayedBlockNorm`,
  `ApproximationScheme.DelayedProjectionScheme.memApprox_iff_delayedBlockNorm_lt_top`).
  The delay costs the factor `2^(ms)` in the second inequality. In a complete space a finite
  block quasi-norm, `s > 0`, makes `(P_k f)_k` converge
  (`ApproximationScheme.DelayedProjectionScheme.exists_tendsto_of_delayedBlockNorm_ne_top`), and
  `P_k f → f` for every `f` in the closure of `⋃ A n`
  (`ApproximationScheme.DelayedProjectionScheme.tendsto_apply_of_mem_closure`).

A projection scheme restricted to the complexities `2^k` is a delayed projection scheme with
delay `0` and the same block quasi-norm
(`ApproximationScheme.ProjectionScheme.toDelayedProjectionScheme`,
`ApproximationScheme.ProjectionScheme.delayedBlockNorm_toDelayedProjectionScheme`). The
characterisation for projection schemes (`ApproximationSpaces.Decompositions.Projection`) stays
separate: a projection scheme has a projection for every complexity `n`, its hypothesis is the
convergence `P_n f → f` along all `n`, and its constant is `1 + 2C_s`.

An example is the scheme of the smooth spectral cut-offs of diffusion polynomials
(`ContinuousSpectralBasis.cutoffProjectionScheme`). For `1 ≤ p < ∞` the de la Vallée Poussin
operators `V_k` on the torus (`Torus.valleePoussin`), convolutions with kernels of the same
`L_1` norm, have the two properties of such a scheme with delay `#d + 2`: they fix the
trigonometric polynomials of degree `< 2^k` (`Torus.valleePoussin_eq_self`) and take values in
those of degree `< 2^(k+#d+2)` (`Torus.valleePoussin_mem_trigPolyLp`).
-/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace ApproximationScheme

open ENNReal (lqNorm dyadicWeight)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A **delayed projection scheme** with delay `m`: bounded linear maps `P_k`, `k ∈ ℕ`, with
values in the approximants of complexity `2^(k+m)` that fix the approximants of complexity `2^k`,
uniformly bounded by `M`. For `m = 0` they are projections onto the sets `A_{2^k}`. -/
structure DelayedProjectionScheme (A : ApproximationScheme X) (m : ℕ) where
  /-- The operator of scale `k`. -/
  P : ℕ → X →L[ℝ] X
  /-- `P_k` takes values in the approximants of complexity `2^(k+m)`. -/
  mem : ∀ k f, P k f ∈ A (2 ^ (k + m))
  /-- `P_k` fixes the approximants of complexity `2^k`. -/
  proj : ∀ k, ∀ a ∈ A (2 ^ k), P k a = a
  /-- The uniform bound on the operators. -/
  bound : ℝ
  /-- `‖P_k‖ ≤ M` for every `k`. -/
  norm_le : ∀ k, ‖P k‖ ≤ bound

namespace DelayedProjectionScheme

variable {A : ApproximationScheme X} {m : ℕ} (DP : A.DelayedProjectionScheme m)

/-- `‖P_k f‖ ≤ M ‖f‖`. -/
theorem enorm_apply_le_bound (k : ℕ) (f : X) :
    ‖DP.P k f‖ₑ ≤ ENNReal.ofReal DP.bound * ‖f‖ₑ := by
  refine ((DP.P k).le_opENorm f).trans ?_
  gcongr
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (DP.norm_le k)

/-- **The delayed approximation**: `P_k f` is an approximant of complexity `2^(k+m)`, so
`E_{2^(k+m)}(f) ≤ ‖f - P_k f‖`. -/
theorem approxError_two_pow_add_le_enorm_sub (k : ℕ) (f : X) :
    A.approxError f (2 ^ (k + m)) ≤ ‖f - DP.P k f‖ₑ :=
  approxError_le_of_mem (DP.mem k f) f

/-- **The Lebesgue inequality** of a delayed projection scheme:
`‖f - P_k f‖ ≤ (1 + M) E_{2^k}(f)`, since `P_k` fixes the approximants of complexity `2^k`. -/
theorem enorm_sub_le_approxError_two_pow (k : ℕ) (f : X) :
    ‖f - DP.P k f‖ₑ ≤ (1 + ENNReal.ofReal DP.bound) * A.approxError f (2 ^ k) :=
  le_mul_approxError_of_forall_mem
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩)
    fun a ha => enorm_sub_apply_le_of_apply_eq (DP.enorm_apply_le_bound k) (DP.proj k a ha) f

/-- **Convergence on the closure of the approximants**: if `f` lies in the closure of `⋃ A n`,
then `P_k f → f`, since `‖f - P_k f‖ ≤ (1 + M) E_{2^k}(f)` and `E_n(f) → 0`
(`ApproximationScheme.tendsto_approxError_zero_iff`). -/
theorem tendsto_apply_of_mem_closure {f : X} (hf : f ∈ closure (⋃ n, A n)) :
    Tendsto (fun k => DP.P k f) atTop (𝓝 f) := by
  have hE := ((tendsto_approxError_zero_iff (A := A) f).2 hf).comp
    (tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two)
  have hbound : Tendsto (fun k => (1 + ENNReal.ofReal DP.bound) * A.approxError f (2 ^ k))
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hE (Or.inr (ENNReal.add_ne_top.2
      ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩))
  have h0 : Tendsto (fun k => ‖f - DP.P k f‖ₑ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound (fun _ => bot_le)
      (DP.enorm_sub_le_approxError_two_pow · f)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
  simpa [Function.comp_def, norm_sub_rev] using this

/-! ### Dyadic blocks -/

/-- The **dyadic block** `Δ_k f = P_{k+1} f - P_k f` of a delayed projection scheme. -/
noncomputable def delayedBlock (k : ℕ) (f : X) : X := DP.P (k + 1) f - DP.P k f

/-- A block is controlled by the error: `‖Δ_k f‖ ≤ 2 (1 + M) E_{2^k}(f)`, by the Lebesgue
inequality at the scales `k` and `k + 1`. -/
theorem enorm_delayedBlock_le (k : ℕ) (f : X) :
    ‖DP.delayedBlock k f‖ₑ ≤ 2 * (1 + ENNReal.ofReal DP.bound) * A.approxError f (2 ^ k) := by
  calc ‖DP.delayedBlock k f‖ₑ = ‖(f - DP.P k f) - (f - DP.P (k + 1) f)‖ₑ := by
        rw [delayedBlock]; congr 1; abel
    _ ≤ ‖f - DP.P k f‖ₑ + ‖f - DP.P (k + 1) f‖ₑ := eNorm_sub_le
    _ ≤ (1 + ENNReal.ofReal DP.bound) * A.approxError f (2 ^ k) +
          (1 + ENNReal.ofReal DP.bound) * A.approxError f (2 ^ k) := by
        gcongr
        · exact DP.enorm_sub_le_approxError_two_pow k f
        · exact (DP.enorm_sub_le_approxError_two_pow _ f).trans (by
            gcongr; exact approxError_anti f (Nat.pow_le_pow_right two_pos (Nat.le_succ k)))
    _ = _ := by ring

/-- The **block quasi-norm** `‖P_0 f‖ + ‖(2^(ks) ‖Δ_k f‖)_k‖_{ℓ_q}` of a delayed projection
scheme. -/
noncomputable def delayedBlockNorm (s : ℝ) (q : ℝ≥0∞) (f : X) : ℝ≥0∞ :=
  ‖DP.P 0 f‖ₑ + lqNorm q (fun k => dyadicWeight s k * ‖DP.delayedBlock k f‖ₑ)

variable {s : ℝ} {q : ℝ≥0∞}

/-- **The blocks are controlled by the approximation norm**: for every `s` and `q`,
`‖P_0 f‖ + ‖(2^(ks) ‖Δ_k f‖)_k‖_q ≤ (M + 2 (1 + M)) ‖f‖^dyadic`. -/
theorem delayedBlockNorm_le_approxNormDyadic (f : X) :
    DP.delayedBlockNorm s q f ≤
      (ENNReal.ofReal DP.bound + 2 * (1 + ENNReal.ofReal DP.bound)) * A.approxNormDyadic s q f := by
  set c := 2 * (1 + ENNReal.ofReal DP.bound)
  have hlq : lqNorm q (fun k => dyadicWeight s k * ‖DP.delayedBlock k f‖ₑ) ≤
      c * lqNorm q (A.approxSeqDyadic s f) := by
    rw [← ENNReal.lqNorm_const_mul]
    refine ENNReal.lqNorm_mono fun k => ?_
    rw [approxSeqDyadic, mul_left_comm]
    gcongr
    exact DP.enorm_delayedBlock_le k f
  calc DP.delayedBlockNorm s q f
      ≤ ENNReal.ofReal DP.bound * ‖f‖ₑ + c * lqNorm q (A.approxSeqDyadic s f) :=
        add_le_add (DP.enorm_apply_le_bound 0 f) hlq
    _ ≤ (ENNReal.ofReal DP.bound + c) * ‖f‖ₑ + (ENNReal.ofReal DP.bound + c) *
          lqNorm q (A.approxSeqDyadic s f) := by
        gcongr
        · exact le_self_add
        · exact le_add_self
    _ = _ := by rw [approxNormDyadic, mul_add]

/-- **The error is the norm of the tail of the blocks**: if `P_k f → f`, then
`‖f - P_k f‖ ≤ ∑_{i ≥ 0} ‖Δ_{k+i} f‖` (Mathlib's `edist_le_tsum_of_edist_le_of_tendsto`). -/
theorem enorm_sub_le_tsum_delayedBlock {f : X} (hf : Tendsto (fun k => DP.P k f) atTop (𝓝 f))
    (k : ℕ) : ‖f - DP.P k f‖ₑ ≤ ∑' i, ‖DP.delayedBlock (k + i) f‖ₑ := by
  rw [← eDist_eq_eNorm_sub, edist_comm]
  refine edist_le_tsum_of_edist_le_of_tendsto (fun i => ‖DP.delayedBlock i f‖ₑ) (fun i => ?_) hf k
  rw [eDist_eq_eNorm_sub, eNorm_sub_rev]
  rfl

/-- The sequence that dominates the differences of the shifted approximants:
`d_i = ‖P_0 f‖` for `i + 1 = m`, `d_i = ‖Δ_{i-m} f‖` for `i ≥ m`, and `d_i = 0` otherwise. -/
private noncomputable def shiftedBlockSeq (f : X) (i : ℕ) : ℝ≥0∞ :=
  (if i + 1 = m then ‖DP.P 0 f‖ₑ else 0) + if m ≤ i then ‖DP.delayedBlock (i - m) f‖ₑ else 0

/-- The errors are dominated by the tails of the shifted sequence of blocks: if `P_k f → f`, then
`E_{2^j}(f) ≤ ∑_{i ≥ 0} d_{j+i}`. The approximants `x_i = 0` for `i < m` and `x_i = P_{i-m} f`
for `i ≥ m` have complexity `2^i`, converge to `f`, and `‖x_{i+1} - x_i‖ ≤ d_i`. -/
private theorem approxError_le_tsum_shiftedBlockSeq {f : X}
    (hf : Tendsto (fun k => DP.P k f) atTop (𝓝 f)) (j : ℕ) :
    A.approxError f (2 ^ j) ≤ ∑' i, DP.shiftedBlockSeq f (j + i) := by
  set x : ℕ → X := fun i => if i < m then 0 else DP.P (i - m) f with hx
  have hmem : x j ∈ A (2 ^ j) := by
    by_cases hj : j < m
    · simp only [hx, hj, ↓reduceIte]
      exact A.zero_mem _
    · simp only [hx, hj, ↓reduceIte]
      simpa only [Nat.sub_add_cancel (not_lt.1 hj)] using DP.mem (j - m) f
  have hlim : Tendsto x atTop (𝓝 f) := by
    refine (hf.comp (tendsto_sub_atTop_nat m)).congr' ?_
    filter_upwards [eventually_ge_atTop m] with i hi
    simp only [hx, Function.comp_apply, not_lt.2 hi, ↓reduceIte]
  have hd : ∀ i, edist (x i) (x (i + 1)) ≤ DP.shiftedBlockSeq f i := fun i => by
    rw [eDist_eq_eNorm_sub, shiftedBlockSeq]
    rcases lt_trichotomy (i + 1) m with h | h | h
    · have hxi : x i = 0 := by simp only [hx, show i < m by omega, ↓reduceIte]
      have hxs : x (i + 1) = 0 := by simp only [hx, h, ↓reduceIte]
      rw [hxi, hxs, sub_zero, eNorm_zero]
      exact bot_le
    · have hxi : x i = 0 := by simp only [hx, show i < m by omega, ↓reduceIte]
      have hxs : x (i + 1) = DP.P 0 f := by
        simp only [hx, show ¬ i + 1 < m by omega, ↓reduceIte, show i + 1 - m = 0 by omega]
      rw [hxi, hxs, zero_sub, eNorm_neg]
      exact le_self_add.trans_eq' (by simp [h])
    · have hxi : x i = DP.P (i - m) f := by simp only [hx, show ¬ i < m by omega, ↓reduceIte]
      have hxs : x (i + 1) = DP.P (i - m + 1) f := by
        simp only [hx, show ¬ i + 1 < m by omega, ↓reduceIte, show i + 1 - m = i - m + 1 by omega]
      rw [hxi, hxs, eNorm_sub_rev]
      simp only [show i + 1 ≠ m by omega, show m ≤ i by omega, ↓reduceIte, zero_add]
      rfl
  calc A.approxError f (2 ^ j) ≤ ‖f - x j‖ₑ := approxError_le_of_mem hmem f
    _ = edist (x j) f := by rw [edist_comm, eDist_eq_eNorm_sub]
    _ ≤ _ := edist_le_tsum_of_edist_le_of_tendsto _ hd hlim j

/-- The weighted shifted sequence `(2^(js) d_j)_j` has `ℓ_q` norm at most
`2^(ms) (‖P_0 f‖ + ‖(2^(ks) ‖Δ_k f‖)_k‖_q)` for `s ≥ 0` and `1 ≤ q ≤ ∞`: the term `‖P_0 f‖` sits
at the index `m - 1`, and the blocks are moved `m` places to the right
(`ENNReal.lqNorm_ite_eq`, `ENNReal.lqNorm_shiftRight_le`). -/
private theorem lqNorm_shiftedBlockSeq_le (hs : 0 ≤ s) (hq : 1 ≤ q) (f : X) :
    lqNorm q (fun j => dyadicWeight s j * DP.shiftedBlockSeq f j) ≤
      dyadicWeight s m * DP.delayedBlockNorm s q f := by
  set L := lqNorm q (fun k => dyadicWeight s k * ‖DP.delayedBlock k f‖ₑ)
  have h1 : lqNorm q (fun j => if j = m - 1 then dyadicWeight s m * ‖DP.P 0 f‖ₑ else 0) =
      dyadicWeight s m * ‖DP.P 0 f‖ₑ :=
    ENNReal.lqNorm_ite_eq (zero_lt_one.trans_le hq).ne' _ _
  have h2 : lqNorm q (fun j => dyadicWeight s m * if m ≤ j then
      dyadicWeight s (j - m) * ‖DP.delayedBlock (j - m) f‖ₑ else 0) ≤ dyadicWeight s m * L := by
    rw [ENNReal.lqNorm_const_mul]
    gcongr
    exact ENNReal.lqNorm_shiftRight_le (q := q) m
      (fun k => dyadicWeight s k * ‖DP.delayedBlock k f‖ₑ)
  calc _ ≤ lqNorm q (fun j => (if j = m - 1 then dyadicWeight s m * ‖DP.P 0 f‖ₑ else 0) +
          dyadicWeight s m * if m ≤ j then
            dyadicWeight s (j - m) * ‖DP.delayedBlock (j - m) f‖ₑ else 0) := by
        refine ENNReal.lqNorm_mono fun j => ?_
        rw [shiftedBlockSeq, mul_add]
        refine add_le_add ?_ ?_
        · split_ifs with ha hb hb
          · gcongr
            exact ENNReal.dyadicWeight_mono hs (by omega)
          · exact absurd (by omega) hb
          · simp
          · simp
        · split_ifs with ha
          · rw [← mul_assoc, ← ENNReal.dyadicWeight_add_nat, Nat.add_sub_cancel' ha]
          · simp
    _ ≤ dyadicWeight s m * ‖DP.P 0 f‖ₑ + dyadicWeight s m * L :=
        (ENNReal.lqNorm_add_le hq _ _).trans (add_le_add h1.le h2)
    _ = _ := by rw [delayedBlockNorm, mul_add]

/-- **The approximation norm is controlled by the blocks**: for `s ≥ 0`, `1 ≤ q ≤ ∞` and
`P_k f → f`, `‖f‖^dyadic ≤ C_s (1 + 2^(ms)) (‖P_0 f‖ + ‖(2^(ks) ‖Δ_k f‖)_k‖_q)` with
`C_s = (1 - 2^(-s))⁻¹`, finite for `s > 0`. The approximants `x_j = 0` for `j < m` and
`x_j = P_{j-m} f` for `j ≥ m` have complexity `2^j`; their differences are `P_0 f` at `j = m - 1`
and the blocks `Δ_{j-m} f` for `j ≥ m`. Hardy's inequality for tails (`ENNReal.hardy_tail_le`)
and the shift of the blocks by `m` places give the bound; the shift costs the factor `2^(ms)`.
The route through the shifted sequence of blocks, instead of the shifted series
`ApproximationScheme.shiftSeq` of block decompositions, needs only `P_k f → f`, no summability
of the blocks, and gives the factor `2^(ms)` in place of `2^((m+1)s)`. -/
theorem approxNormDyadic_le_delayedBlockNorm (hs : 0 ≤ s) (hq : 1 ≤ q) {f : X}
    (hf : Tendsto (fun k => DP.P k f) atTop (𝓝 f)) :
    A.approxNormDyadic s q f ≤
      (1 - (2 : ℝ≥0∞) ^ (-s))⁻¹ * (1 + dyadicWeight s m) * DP.delayedBlockNorm s q f := by
  set Cs := (1 - (2 : ℝ≥0∞) ^ (-s))⁻¹
  set L := lqNorm q (fun k => dyadicWeight s k * ‖DP.delayedBlock k f‖ₑ)
  have hC1 : 1 ≤ Cs := ENNReal.one_le_one_sub_two_rpow_neg_inv s
  have hf' : ‖f‖ₑ ≤ Cs * DP.delayedBlockNorm s q f := by
    have h0 := DP.enorm_sub_le_tsum_delayedBlock hf 0
    simp only [zero_add] at h0
    calc ‖f‖ₑ = ‖DP.P 0 f + (f - DP.P 0 f)‖ₑ := by congr 1; abel
      _ ≤ ‖DP.P 0 f‖ₑ + Cs * L := (eNorm_add_le _ _).trans (by
          gcongr; exact h0.trans (ENNReal.tsum_le_lqNorm_dyadicWeight hq s _))
      _ ≤ Cs * ‖DP.P 0 f‖ₑ + Cs * L := by gcongr; exact le_mul_of_one_le_left' hC1
      _ = Cs * DP.delayedBlockNorm s q f := by rw [delayedBlockNorm, mul_add]
  have hD : lqNorm q (A.approxSeqDyadic s f) ≤
      Cs * (dyadicWeight s m * DP.delayedBlockNorm s q f) :=
    calc lqNorm q (A.approxSeqDyadic s f)
        ≤ lqNorm q (fun j => dyadicWeight s j * ∑' i, DP.shiftedBlockSeq f (j + i)) :=
          ENNReal.lqNorm_mono fun j => by
            rw [approxSeqDyadic]
            gcongr
            exact DP.approxError_le_tsum_shiftedBlockSeq hf j
      _ ≤ Cs * lqNorm q (fun j => dyadicWeight s j * DP.shiftedBlockSeq f j) :=
          ENNReal.hardy_tail_le hq s (DP.shiftedBlockSeq f)
      _ ≤ Cs * (dyadicWeight s m * DP.delayedBlockNorm s q f) :=
          mul_le_mul_right (DP.lqNorm_shiftedBlockSeq_le hs hq f) Cs
  calc A.approxNormDyadic s q f = ‖f‖ₑ + lqNorm q (A.approxSeqDyadic s f) := rfl
    _ ≤ Cs * DP.delayedBlockNorm s q f + Cs * (dyadicWeight s m * DP.delayedBlockNorm s q f) :=
        add_le_add hf' hD
    _ = _ := by ring

/-- **A finite block quasi-norm makes `P_k f` converge**: in a complete space, for `s > 0`,
`1 ≤ q ≤ ∞` and `‖P_0 f‖ + ‖(2^(ks) ‖Δ_k f‖)_k‖_q < ∞`, the blocks are summable,
`∑_k ‖Δ_k f‖ ≤ C_s ‖(2^(ks) ‖Δ_k f‖)_k‖_q` (`ENNReal.tsum_le_lqNorm_dyadicWeight`), so `(P_k f)_k`
is a Cauchy sequence (Mathlib's `cauchySeq_of_edist_le_of_tsum_ne_top`). -/
theorem exists_tendsto_of_delayedBlockNorm_ne_top [CompleteSpace X] (hs : 0 < s) (hq : 1 ≤ q)
    {f : X} (h : DP.delayedBlockNorm s q f ≠ ∞) :
    ∃ g, Tendsto (fun k => DP.P k f) atTop (𝓝 g) := by
  have hL : lqNorm q (fun k => dyadicWeight s k * ‖DP.delayedBlock k f‖ₑ) ≠ ∞ :=
    ne_top_of_le_ne_top h le_add_self
  have hsum : ∑' k, ‖DP.delayedBlock k f‖ₑ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.one_sub_two_rpow_neg_inv_ne_top hs) hL)
      (ENNReal.tsum_le_lqNorm_dyadicWeight hq s _)
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_edist_le_of_tsum_ne_top _ (fun k => ?_) hsum)
  rw [eDist_eq_eNorm_sub, eNorm_sub_rev]
  rfl

/-- **Elements of `A^s_q` have a finite block quasi-norm**, for `s ≥ 0` and `1 ≤ q ≤ ∞`
(`ApproximationScheme.DelayedProjectionScheme.delayedBlockNorm_le_approxNormDyadic`). -/
theorem delayedBlockNorm_lt_top_of_memApprox (hs : 0 ≤ s) (hq : 1 ≤ q) {f : X}
    (h : A.MemApprox s q f) : DP.delayedBlockNorm s q f < ∞ := by
  rw [memApprox_iff_approxNormDyadic_lt_top hq hs] at h
  exact (DP.delayedBlockNorm_le_approxNormDyadic f).trans_lt (ENNReal.mul_lt_top
    (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top (by norm_num)
      (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩)⟩) h)

/-- **Characterisation of `A^s_q` by the blocks of a delayed projection scheme**: for `s > 0`,
`1 ≤ q ≤ ∞` and `P_k f → f`, `f ∈ A^s_q` iff `‖P_0 f‖ + ‖(2^(ks) ‖Δ_k f‖)_k‖_q < ∞`. -/
theorem memApprox_iff_delayedBlockNorm_lt_top (hs : 0 < s) (hq : 1 ≤ q) {f : X}
    (hf : Tendsto (fun k => DP.P k f) atTop (𝓝 f)) :
    A.MemApprox s q f ↔ DP.delayedBlockNorm s q f < ∞ := by
  refine ⟨DP.delayedBlockNorm_lt_top_of_memApprox hs.le hq, fun h => ?_⟩
  rw [memApprox_iff_approxNormDyadic_lt_top hq hs.le]
  exact (DP.approxNormDyadic_le_delayedBlockNorm hs.le hq hf).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.one_sub_two_rpow_neg_inv_ne_top hs).lt_top
      (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.dyadicWeight_lt_top s m⟩)) h)

end DelayedProjectionScheme

namespace ProjectionScheme

variable {A : ApproximationScheme X}

/-- **A projection scheme is a delayed projection scheme with delay `0`**: its projections onto
the approximants of the complexities `2^k`, `k ∈ ℕ`. -/
def toDelayedProjectionScheme (PS : A.ProjectionScheme) : A.DelayedProjectionScheme 0 where
  P k := PS.P (2 ^ k)
  mem k f := PS.mem (2 ^ k) f
  proj k a ha := PS.proj (2 ^ k) a ha
  bound := PS.bound
  norm_le k := PS.norm_le (2 ^ k)

/-- The block quasi-norm of the restricted scheme is the block quasi-norm of the projection
scheme: the restricted scheme starts with `P_1`, and its blocks are the dyadic blocks
`P_{2^(k+1)} f - P_{2^k} f`. -/
theorem delayedBlockNorm_toDelayedProjectionScheme (PS : A.ProjectionScheme) (s : ℝ)
    (q : ℝ≥0∞) (f : X) : PS.toDelayedProjectionScheme.delayedBlockNorm s q f = PS.blockNorm s q f :=
  rfl

end ProjectionScheme

end ApproximationScheme
