/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/
module

public import FunctionSpaces.MeasureSpaces.Spectral.SpectralMultipliers
public import FunctionSpaces.Analysis.PowerWeights

/-!
# The Bessel potential of a continuous spectral basis on `L_p`

Let `(e_i)` be a continuous spectral basis of `L_2(μ)` with bounded continuous representatives
`ẽ_i`, levels `λ(i)` and frequencies `ν_i` comparable to the levels
(`ContinuousSpectralBasis.FrequencyBound`), and let `T_{h,k}` be the spectral multiplier
`f ↦ ∑_i h(ν_i²/4^k) ⟨ẽ_i, f⟩ ẽ_i` (`ContinuousSpectralBasis.multiplier`). This file builds the
Bessel potential `J_r` of order `r`, the operator with coefficients
`w_r(ν_i²) ≍ (1 + ν_i²)^(-r/2)`, out of finitely many fixed multipliers at dyadic scales, so that
the kernel bound (`ContinuousSpectralBasis.KernelBound`) makes it bounded on every `L_p`,
`1 ≤ p ≤ ∞`.

* **Dyadic partition of unity**: with the spectral cut-off `η`
  (`ContinuousSpectralBasis.spectralCutoff`) and the dyadic bump `φ(v) = η(v) - η(4v)`
  (`ContinuousSpectralBasis.dyadicBump`), which vanishes for `|v| ≤ 1/4` and for `|v| ≥ 4`,
  `η(u) + ∑_{k=1}^K φ(u/4^k) = η(u/4^K)`, which is `1` for `|u| ≤ 4^K`
  (`ContinuousSpectralBasis.spectralCutoff_add_sum_dyadicBump`,
  `ContinuousSpectralBasis.hasSum_dyadicBump`). The multiplier of the dyadic bump is a block of
  the cut-off multipliers, `T_{φ,k+1} = T_{η,k+1} - T_{η,k}`
  (`ContinuousSpectralBasis.multiplier_dyadicBump`).
* **The weight** `w_r(u) = η(u) + (1 - η(u)) |u|^(-r/2)`
  (`ContinuousSpectralBasis.potentialWeight`) is smooth and positive, and
  `(1 + u)^(-r/2) ≤ w_r(u) ≤ 5^(r/2) (1 + u)^(-r/2)` for `u ≥ 0` and `r ≥ 0`; above a cut-off
  scale it is the power, `(1 - η(u/4^K)) w_r(u) = (1 - η(u/4^K)) |u|^(-r/2)` for `K ≥ 1`
  (`ContinuousSpectralBasis.one_sub_spectralCutoff_mul_potentialWeight`). With the smooth
  compactly supported functions `ψ_a(v) = φ(v) |v|^a` (`ContinuousSpectralBasis.rpowBump`),
  `h_r = ψ_{-r/2}`, `g_r = ψ_{r/2}` and `g_0(u) = η(u/4) / w_r(u)`
  (`ContinuousSpectralBasis.lowInvWeight`), for every real `u`
  `w_r(u) = η(u) + ∑_{k ≥ 1} 2^(-kr) h_r(u/4^k)` and
  `w_r(u)⁻¹ = g_0(u) + ∑_{k ≥ 2} 2^(kr) g_r(u/4^k)`, sums with finitely many nonzero terms
  (`ContinuousSpectralBasis.hasSum_potentialWeight`,
  `ContinuousSpectralBasis.hasSum_inv_potentialWeight`).
* **The Bessel potential** `J_r = T_{η,0} + ∑_{k ≥ 1} 2^(-kr) T_{h_r,k}`
  (`ContinuousSpectralBasis.spectralBesselPotential`). Whenever the series converges in operator
  norm, `⟨ẽ_i, J_r g⟩ = w_r(ν_i²) ⟨ẽ_i, g⟩`
  (`ContinuousSpectralBasis.spectralCoeff_spectralBesselPotential_of_summable`). Under the kernel
  bound and for `r > 0` the series converges, `J_r` is injective, and `f = J_r g` for some
  `g ∈ L_p` iff `(w_r(ν_i²)⁻¹ ⟨ẽ_i, f⟩)_i` is the coefficient sequence of an element of `L_p`
  (`ContinuousSpectralBasis.KernelBound.mem_range_spectralBesselPotential_iff`). For `p = 2` the
  series converges without the kernel bound, and the range of `J_r` is the Sobolev space `H^r` of
  the spectral scheme (`ContinuousSpectralBasis.range_spectralBesselPotential_two`), since
  `w_r(ν_i²)⁻¹ ≍ (1 + λ(i))^r`.

Using `w_r` instead of `(1 + u)^(-r/2)` keeps the kernel bound qualitative: only the fixed
multipliers `η`, `h_r`, `g_0` and `g_r` occur, at the scales `4^k`.
-/

@[expose] public section

open MeasureTheory Filter Topology Function
open scoped ENNReal

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]

namespace ContinuousSpectralBasis

/-! ### The dyadic bump and the dyadic partition of unity -/

/-- The **dyadic bump** `φ(v) = η(v) - η(4v)`, with the spectral cut-off `η`
(`ContinuousSpectralBasis.spectralCutoff`): a smooth function that vanishes for `|v| ≤ 1/4` and
for `|v| ≥ 4`. Its dilates `φ(u/4^k)`, `k ≥ 1`, together with `η` form a dyadic partition of
unity of the real line (`ContinuousSpectralBasis.spectralCutoff_add_sum_dyadicBump`). -/
noncomputable def dyadicBump (v : ℝ) : ℝ :=
  spectralCutoff v - spectralCutoff (4 * v)

/-- `φ(v) = 0` for `|v| ≤ 1/4`, where `η(v) = η(4v) = 1`. -/
theorem dyadicBump_eq_zero_of_abs_le {v : ℝ} (hv : |v| ≤ 1 / 4) : dyadicBump v = 0 := by
  have h4 : |4 * v| ≤ 1 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
  rw [dyadicBump, spectralCutoff_eq_one (hv.trans (by norm_num)), spectralCutoff_eq_one h4,
    sub_self]

/-- `φ(v) = 0` for `|v| ≥ 4`, where `η(v) = η(4v) = 0`. -/
theorem dyadicBump_eq_zero_of_le_abs {v : ℝ} (hv : 4 ≤ |v|) : dyadicBump v = 0 := by
  have h4 : 4 ≤ |4 * v| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
  rw [dyadicBump, spectralCutoff_eq_zero hv, spectralCutoff_eq_zero h4, sub_self]

/-- `φ` is smooth. -/
theorem contDiff_dyadicBump {n : ℕ∞} : ContDiff ℝ n dyadicBump :=
  contDiff_spectralCutoff.sub (contDiff_spectralCutoff.comp (contDiff_const.mul contDiff_id))

/-- `φ` has compact support. -/
theorem hasCompactSupport_dyadicBump : HasCompactSupport dyadicBump :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) 4) fun v hv => by
    rw [Metric.mem_closedBall, Real.dist_0_eq_abs, not_le] at hv
    exact dyadicBump_eq_zero_of_le_abs hv.le

/-- **Telescoping**: `∑_{k < K} φ(u/4^(m+k+1)) = η(u/4^(m+K)) - η(u/4^m)`, since
`φ(u/4^(j+1)) = η(u/4^(j+1)) - η(u/4^j)`. -/
theorem sum_dyadicBump (u : ℝ) (m K : ℕ) :
    ∑ k ∈ Finset.range K, dyadicBump (u / 4 ^ (m + k + 1)) =
      spectralCutoff (u / 4 ^ (m + K)) - spectralCutoff (u / 4 ^ m) := by
  have h : ∀ k, dyadicBump (u / 4 ^ (m + k + 1)) =
      spectralCutoff (u / 4 ^ (m + (k + 1))) - spectralCutoff (u / 4 ^ (m + k)) := fun k => by
    rw [dyadicBump, ← add_assoc, show 4 * (u / 4 ^ (m + k + 1)) = u / 4 ^ (m + k) by
      rw [pow_succ]; field_simp]
  simp only [h]
  exact (Finset.sum_range_sub (fun k => spectralCutoff (u / 4 ^ (m + k))) K).trans (by
    rw [add_zero])

/-- **The dyadic partition of unity**: `η(u) + ∑_{k=1}^K φ(u/4^k) = η(u/4^K)` for every `u`. -/
theorem spectralCutoff_add_sum_dyadicBump (u : ℝ) (K : ℕ) :
    spectralCutoff u + ∑ k ∈ Finset.range K, dyadicBump (u / 4 ^ (k + 1)) =
      spectralCutoff (u / 4 ^ K) := by
  have h := sum_dyadicBump u 0 K
  simp only [zero_add, pow_zero, div_one] at h
  rw [h]
  ring

/-- `η(u) + ∑_{k=1}^K φ(u/4^k) = 1` for `|u| ≤ 4^K`. -/
theorem spectralCutoff_add_sum_dyadicBump_eq_one {u : ℝ} {K : ℕ} (hu : |u| ≤ 4 ^ K) :
    spectralCutoff u + ∑ k ∈ Finset.range K, dyadicBump (u / 4 ^ (k + 1)) = 1 := by
  rw [spectralCutoff_add_sum_dyadicBump]
  exact spectralCutoff_eq_one (by rw [Real.abs_div_four_pow, div_le_one (by positivity)]; exact hu)

/-- **The dyadic bumps sum to `1 - η`**: for every `u` and `m`,
`∑_{k ≥ 0} φ(u/4^(m+k+1)) = 1 - η(u/4^m)`, a sum with finitely many nonzero terms. -/
theorem hasSum_dyadicBump (u : ℝ) (m : ℕ) :
    HasSum (fun k : ℕ => dyadicBump (u / 4 ^ (m + k + 1))) (1 - spectralCutoff (u / 4 ^ m)) := by
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt |u| (by norm_num : (1 : ℝ) < 4)
  have hzero : ∀ k ∉ Finset.range K, dyadicBump (u / 4 ^ (m + k + 1)) = 0 := fun k hk => by
    rw [Finset.mem_range, not_lt] at hk
    refine dyadicBump_eq_zero_of_abs_le ?_
    have hle : (4 : ℝ) ^ K ≤ 4 ^ (m + k) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h4 : (1 : ℝ) / 4 * 4 ^ (m + k + 1) = 4 ^ (m + k) := by rw [pow_succ]; ring
    rw [Real.abs_div_four_pow, div_le_iff₀ (by positivity), h4]
    linarith
  have h1 : spectralCutoff (u / 4 ^ (m + K)) = 1 := spectralCutoff_eq_one (by
    rw [Real.abs_div_four_pow, div_le_one (by positivity)]
    exact hK.le.trans (pow_le_pow_right₀ (by norm_num) (by omega)))
  have h : HasSum (fun k : ℕ => dyadicBump (u / 4 ^ (m + k + 1)))
      (∑ k ∈ Finset.range K, dyadicBump (u / 4 ^ (m + k + 1))) :=
    hasSum_sum_of_ne_finset_zero hzero
  rwa [sum_dyadicBump, h1] at h

/-! ### The weight of the Bessel potential -/

/-- The **potential weight** `w_r(u) = η(u) + (1 - η(u)) |u|^(-r/2)`, with the spectral cut-off
`η`: a smooth positive function, equal to `1` for `|u| ≤ 1` and to `|u|^(-r/2)` for `|u| ≥ 4`.
For `r ≥ 0` and `u ≥ 0` it is comparable to `(1 + u)^(-r/2)`
(`ContinuousSpectralBasis.rpow_neg_le_potentialWeight`,
`ContinuousSpectralBasis.potentialWeight_le_rpow_neg`). The Bessel potential of order `r` uses it
in place of `(1 + u)^(-r/2)` because it expands into finitely many fixed multipliers at dyadic
scales (`ContinuousSpectralBasis.hasSum_potentialWeight`). -/
noncomputable def potentialWeight (r u : ℝ) : ℝ :=
  spectralCutoff u + (1 - spectralCutoff u) * |u| ^ (-r / 2)

/-- `w_r(u) = 1` for `|u| ≤ 1`. -/
theorem potentialWeight_eq_one (r : ℝ) {u : ℝ} (hu : |u| ≤ 1) : potentialWeight r u = 1 := by
  rw [potentialWeight, spectralCutoff_eq_one hu, sub_self, zero_mul, add_zero]

/-- `w_r(u) = |u|^(-r/2)` for `|u| ≥ 4`. -/
theorem potentialWeight_eq_rpow (r : ℝ) {u : ℝ} (hu : 4 ≤ |u|) :
    potentialWeight r u = |u| ^ (-r / 2) := by
  rw [potentialWeight, spectralCutoff_eq_zero hu, sub_zero, one_mul, zero_add]

/-- **The weight above a cut-off scale**: for `K ≥ 1`,
`(1 - η(u/4^K)) w_r(u) = (1 - η(u/4^K)) |u|^(-r/2)`, since `η(u/4^K) = 1` for `|u| ≤ 4^K` and
`w_r(u) = |u|^(-r/2)` for `|u| ≥ 4`. -/
theorem one_sub_spectralCutoff_mul_potentialWeight (r u : ℝ) {K : ℕ} (hK1 : 1 ≤ K) :
    (1 - spectralCutoff (u / 4 ^ K)) * potentialWeight r u =
      (1 - spectralCutoff (u / 4 ^ K)) * |u| ^ (-r / 2) := by
  rcases le_or_gt |u| (4 ^ K) with hu | hu
  · rw [spectralCutoff_eq_one (by rw [Real.abs_div_four_pow, div_le_one (by positivity)]; exact hu),
      sub_self, zero_mul, zero_mul]
  · rw [potentialWeight_eq_rpow r ((le_self_pow₀ (by norm_num) (by omega)).trans hu.le)]

/-- `w_r(u) > 0` for all real `r` and `u`. -/
theorem potentialWeight_pos (r u : ℝ) : 0 < potentialWeight r u := by
  rcases le_or_gt |u| 1 with hu | hu
  · rw [potentialWeight_eq_one r hu]
    exact one_pos
  · have h1 : 0 ≤ 1 - spectralCutoff u := sub_nonneg.2 (spectralCutoff_le_one u)
    have h2 : 0 < |u| ^ (-r / 2) := Real.rpow_pos_of_pos (by linarith) _
    rcases (spectralCutoff_nonneg u).eq_or_lt with h | h
    · rw [potentialWeight, ← h, sub_zero, one_mul, zero_add]
      exact h2
    · exact add_pos_of_pos_of_nonneg h (mul_nonneg h1 h2.le)

/-- `w_r` is smooth: `1 - η` vanishes for `|u| < 1`. -/
theorem contDiff_potentialWeight (r : ℝ) {n : ℕ∞} : ContDiff ℝ n (potentialWeight r) :=
  contDiff_spectralCutoff.add (contDiff_mul_abs_rpow (contDiff_const.sub contDiff_spectralCutoff)
    one_pos (fun v hv => by
      change (1 : ℝ) - spectralCutoff v = 0
      rw [spectralCutoff_eq_one hv.le, sub_self]) _)

/-- `w_r ≤ 1` for `r ≥ 0`. -/
theorem potentialWeight_le_one {r : ℝ} (hr : 0 ≤ r) (u : ℝ) : potentialWeight r u ≤ 1 := by
  rcases le_or_gt |u| 1 with hu | hu
  · rw [potentialWeight_eq_one r hu]
  · have h : |u| ^ (-r / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu.le (by linarith)
    have h1 := spectralCutoff_le_one u
    rw [potentialWeight]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h)]

/-- **Lower bound of the weight**: `(1 + u)^(-r/2) ≤ w_r(u)` for `u ≥ 0` and `r ≥ 0`. -/
theorem rpow_neg_le_potentialWeight {r : ℝ} (hr : 0 ≤ r) {u : ℝ} (hu : 0 ≤ u) :
    (1 + u) ^ (-r / 2) ≤ potentialWeight r u := by
  have hle1 : (1 + u) ^ (-r / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  rcases le_or_gt u 1 with hu1 | hu1
  · rw [potentialWeight_eq_one r (by rwa [abs_of_nonneg hu])]
    exact hle1
  · have hle2 : (1 + u) ^ (-r / 2) ≤ |u| ^ (-r / 2) := by
      rw [abs_of_nonneg hu]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
    have h1 := spectralCutoff_le_one u
    have h0 := spectralCutoff_nonneg u
    rw [potentialWeight]
    nlinarith [mul_le_mul_of_nonneg_left hle2 (sub_nonneg.2 h1),
      mul_le_mul_of_nonneg_left hle1 h0]

/-- **Upper bound of the weight**: `w_r(u) ≤ 5^(r/2) (1 + u)^(-r/2)` for `u ≥ 0` and `r ≥ 0`. For
`u ≤ 4`, `w_r(u) ≤ 1 ≤ (5/(1 + u))^(r/2)`; for `u ≥ 4`, `w_r(u) = u^(-r/2)` and
`1 + u ≤ 5u`. -/
theorem potentialWeight_le_rpow_neg {r : ℝ} (hr : 0 ≤ r) {u : ℝ} (hu : 0 ≤ u) :
    potentialWeight r u ≤ 5 ^ (r / 2) * (1 + u) ^ (-r / 2) := by
  have hpos : 0 < 1 + u := by linarith
  rcases le_or_gt u 4 with hu4 | hu4
  · refine (potentialWeight_le_one hr u).trans ?_
    rw [neg_div, Real.rpow_neg hpos.le, ← div_eq_mul_inv,
      one_le_div (Real.rpow_pos_of_pos hpos _)]
    exact Real.rpow_le_rpow hpos.le (by linarith) (by linarith)
  · rw [potentialWeight_eq_rpow r (by rw [abs_of_nonneg hu]; exact hu4.le), abs_of_nonneg hu]
    have h1 : (5 * u) ^ (-r / 2) ≤ (1 + u) ^ (-r / 2) :=
      Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by linarith)
    rw [Real.mul_rpow (by norm_num) hu] at h1
    calc u ^ (-r / 2) = 5 ^ (r / 2) * (5 ^ (-r / 2) * u ^ (-r / 2)) := by
          rw [← mul_assoc, ← Real.rpow_add (by norm_num), show r / 2 + -r / 2 = 0 by ring,
            Real.rpow_zero, one_mul]
      _ ≤ 5 ^ (r / 2) * (1 + u) ^ (-r / 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)

/-- `w_r(u)⁻¹ ≤ (1 + u)^(r/2)` for `u ≥ 0` and `r ≥ 0`. -/
theorem inv_potentialWeight_le {r : ℝ} (hr : 0 ≤ r) {u : ℝ} (hu : 0 ≤ u) :
    (potentialWeight r u)⁻¹ ≤ (1 + u) ^ (r / 2) := by
  have h := rpow_neg_le_potentialWeight hr hu
  rw [neg_div, Real.rpow_neg (by linarith)] at h
  exact (inv_le_comm₀ (potentialWeight_pos r u) (Real.rpow_pos_of_pos (by linarith) _)).2 h

/-- `(1 + u)^(r/2) ≤ 5^(r/2) w_r(u)⁻¹` for `u ≥ 0` and `r ≥ 0`. -/
theorem rpow_le_inv_potentialWeight {r : ℝ} (hr : 0 ≤ r) {u : ℝ} (hu : 0 ≤ u) :
    (1 + u) ^ (r / 2) ≤ 5 ^ (r / 2) * (potentialWeight r u)⁻¹ := by
  have h := potentialWeight_le_rpow_neg hr hu
  have hp : 0 < (1 + u) ^ (r / 2) := Real.rpow_pos_of_pos (by linarith) _
  rw [neg_div, Real.rpow_neg (by linarith), ← div_eq_mul_inv, le_div_iff₀ hp] at h
  rw [← div_eq_mul_inv, le_div_iff₀ (potentialWeight_pos r u), mul_comm]
  exact h

/-! ### The fixed multipliers -/

/-- The **dyadic bump times a power** `ψ_a(v) = φ(v) |v|^a`, with the dyadic bump `φ`
(`ContinuousSpectralBasis.dyadicBump`): smooth with compact support, since `φ` vanishes near `0`
and for `|v| ≥ 4`. The Bessel potential of order `r` uses the multiplier `h_r = ψ_{-r/2}`, its
inverse the multiplier `g_r = ψ_{r/2}`. -/
noncomputable def rpowBump (a v : ℝ) : ℝ :=
  dyadicBump v * |v| ^ a

/-- `ψ_a(v) = 0` for `|v| ≤ 1/4`. -/
theorem rpowBump_eq_zero_of_abs_le (a : ℝ) {v : ℝ} (hv : |v| ≤ 1 / 4) : rpowBump a v = 0 := by
  rw [rpowBump, dyadicBump_eq_zero_of_abs_le hv, zero_mul]

/-- `ψ_a(v) = 0` for `|v| ≥ 4`. -/
theorem rpowBump_eq_zero_of_le_abs (a : ℝ) {v : ℝ} (hv : 4 ≤ |v|) : rpowBump a v = 0 := by
  rw [rpowBump, dyadicBump_eq_zero_of_le_abs hv, zero_mul]

/-- `ψ_a` is smooth. -/
theorem contDiff_rpowBump (a : ℝ) {n : ℕ∞} : ContDiff ℝ n (rpowBump a) :=
  contDiff_mul_abs_rpow contDiff_dyadicBump (by norm_num : (0 : ℝ) < 1 / 4)
    (fun _ hv => dyadicBump_eq_zero_of_abs_le hv.le) a

/-- `ψ_a` has compact support. -/
theorem hasCompactSupport_rpowBump (a : ℝ) : HasCompactSupport (rpowBump a) :=
  hasCompactSupport_dyadicBump.mul_right (f' := fun v => |v| ^ a)

/-- **Scaling of `ψ`**: `2^(kt) ψ_{t/2}(u/4^k) = φ(u/4^k) |u|^(t/2)` for all real `t`, `u` and
`k ∈ ℕ`, since `(4^k)^(t/2) = 2^(kt)` and `|u/4^k|^(t/2) = |u|^(t/2) / (4^k)^(t/2)`. -/
theorem two_rpow_mul_rpowBump (t u : ℝ) (k : ℕ) :
    (2 : ℝ) ^ ((k : ℝ) * t) * rpowBump (t / 2) (u / 4 ^ k) =
      dyadicBump (u / 4 ^ k) * |u| ^ (t / 2) := by
  have h4 : (0 : ℝ) < 4 ^ k := by positivity
  have h24 : (2 : ℝ) ^ ((k : ℝ) * t) = ((4 : ℝ) ^ k) ^ (t / 2) := by
    rw [show (4 : ℝ) ^ k = 2 ^ ((2 * k : ℕ) : ℝ) by rw [Real.rpow_natCast, pow_mul]; norm_num,
      ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  have hpos : (0 : ℝ) < ((4 : ℝ) ^ k) ^ (t / 2) := Real.rpow_pos_of_pos h4 _
  rw [h24, rpowBump, Real.abs_div_four_pow, Real.div_rpow (abs_nonneg u) h4.le]
  field_simp

/-- The **low-frequency part of the inverse weight**: `g_0(u) = η(u/4) / w_r(u)`, a smooth
function that vanishes for `|u| ≥ 16`. -/
noncomputable def lowInvWeight (r u : ℝ) : ℝ :=
  spectralCutoff (u / 4) * (potentialWeight r u)⁻¹

/-- `g_0` is smooth, as `w_r` is smooth and positive. -/
theorem contDiff_lowInvWeight (r : ℝ) {n : ℕ∞} : ContDiff ℝ n (lowInvWeight r) :=
  (contDiff_spectralCutoff.comp (contDiff_id.div_const 4)).mul
    ((contDiff_potentialWeight r).inv fun u => (potentialWeight_pos r u).ne')

/-- `g_0` has compact support. -/
theorem hasCompactSupport_lowInvWeight (r : ℝ) : HasCompactSupport (lowInvWeight r) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) 16) fun u hu => by
    rw [Metric.mem_closedBall, Real.dist_0_eq_abs, not_le] at hu
    rw [lowInvWeight, spectralCutoff_eq_zero, zero_mul]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith

/-! ### Expansions of the weight and of its inverse -/

/-- **Expansion of the weight**: `w_r(u) - η(u) = ∑_{k ≥ 1} 2^(-kr) h_r(u/4^k)` with
`h_r = ψ_{-r/2}`, for all real `r` and `u`; only finitely many terms are nonzero. Each term is
`φ(u/4^k) |u|^(-r/2)` (`ContinuousSpectralBasis.two_rpow_mul_rpowBump`), and the dyadic bumps sum
to `1 - η(u)` (`ContinuousSpectralBasis.hasSum_dyadicBump`). -/
theorem hasSum_potentialWeight (r u : ℝ) :
    HasSum (fun k : ℕ => (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * r) * rpowBump (-r / 2) (u / 4 ^ (k + 1)))
      (potentialWeight r u - spectralCutoff u) := by
  convert (hasSum_dyadicBump u 0).mul_right (|u| ^ (-r / 2)) using 1
  · funext k
    rw [zero_add, neg_mul, ← mul_neg, two_rpow_mul_rpowBump]
  · rw [potentialWeight, pow_zero, div_one]
    ring

/-- `w_r(u) = η(u) + ∑_{k ≥ 1} 2^(-kr) h_r(u/4^k)` for all real `r` and `u`. -/
theorem potentialWeight_eq_tsum (r u : ℝ) :
    potentialWeight r u = spectralCutoff u +
      ∑' k : ℕ, (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * r) * rpowBump (-r / 2) (u / 4 ^ (k + 1)) := by
  rw [(hasSum_potentialWeight r u).tsum_eq]
  ring

/-- **Expansion of the inverse weight**: `w_r(u)⁻¹ - g_0(u) = ∑_{k ≥ 2} 2^(kr) g_r(u/4^k)` with
`g_r = ψ_{r/2}`, for all real `r` and `u`; only finitely many terms are nonzero. Each term is
`φ(u/4^k) |u|^(r/2)`, the dyadic bumps from `k = 2` on sum to `1 - η(u/4)`, and where
`η(u/4) ≠ 1`, `|u| > 4`, so `w_r(u)⁻¹ = |u|^(r/2)`. -/
theorem hasSum_inv_potentialWeight (r u : ℝ) :
    HasSum (fun k : ℕ => (2 : ℝ) ^ (((k + 2 : ℕ) : ℝ) * r) * rpowBump (r / 2) (u / 4 ^ (k + 2)))
      ((potentialWeight r u)⁻¹ - lowInvWeight r u) := by
  convert (hasSum_dyadicBump u 1).mul_right (|u| ^ (r / 2)) using 1
  · funext k
    rw [two_rpow_mul_rpowBump, show 1 + k + 1 = k + 2 by omega]
  · rw [pow_one, lowInvWeight]
    rcases le_or_gt |u / 4| 1 with hu | hu
    · rw [spectralCutoff_eq_one hu]
      ring
    · have h4 : 4 ≤ |u| := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hu
        linarith
      rw [potentialWeight_eq_rpow r h4, neg_div, Real.rpow_neg (abs_nonneg u), inv_inv]
      ring

/-- `w_r(u)⁻¹ = g_0(u) + ∑_{k ≥ 2} 2^(kr) g_r(u/4^k)` for all real `r` and `u`. -/
theorem inv_potentialWeight_eq_tsum (r u : ℝ) :
    (potentialWeight r u)⁻¹ = lowInvWeight r u +
      ∑' k : ℕ, (2 : ℝ) ^ (((k + 2 : ℕ) : ℝ) * r) * rpowBump (r / 2) (u / 4 ^ (k + 2)) := by
  rw [(hasSum_inv_potentialWeight r u).tsum_eq]
  ring

/-- **Finite expansion of the inverse weight**: for `|u| ≤ 4^(K+1)`,
`w_r(u)⁻¹ = g_0(u) + ∑_{k=2}^{K+1} 2^(kr) g_r(u/4^k)`, since the terms with `k ≥ K + 2` vanish. -/
theorem inv_potentialWeight_eq_sum (r : ℝ) {u : ℝ} {K : ℕ} (hu : |u| ≤ 4 ^ (K + 1)) :
    (potentialWeight r u)⁻¹ = lowInvWeight r u + ∑ k ∈ Finset.range K,
      (2 : ℝ) ^ (((k + 2 : ℕ) : ℝ) * r) * rpowBump (r / 2) (u / 4 ^ (k + 2)) := by
  have hzero : ∀ k ∉ Finset.range K,
      (2 : ℝ) ^ (((k + 2 : ℕ) : ℝ) * r) * rpowBump (r / 2) (u / 4 ^ (k + 2)) = 0 := fun k hk => by
    rw [Finset.mem_range, not_lt] at hk
    have hle : (4 : ℝ) ^ (K + 1) ≤ 4 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h4 : (1 : ℝ) / 4 * 4 ^ (k + 2) = 4 ^ (k + 1) := by rw [pow_succ 4 (k + 1)]; ring
    rw [rpowBump_eq_zero_of_abs_le _ (by
      rw [Real.abs_div_four_pow, div_le_iff₀ (by positivity), h4]; linarith), mul_zero]
  rw [(hasSum_sum_of_ne_finset_zero hzero).unique (hasSum_inv_potentialWeight r u)]
  ring

/-! ### Comparison of the weight with the levels -/

variable {ι : Type*} {μ : Measure M} [IsFiniteMeasure μ] {B : ContinuousSpectralBasis ι μ}
  {ν : ι → ℝ} {c : ℝ}

namespace FrequencyBound

/-- **The inverse weight is at most the level weight**: for frequencies comparable to the levels
with constant `c` and `r ≥ 0`, `w_r(ν_i²)⁻¹ ≤ (2c)^r (1 + λ(i))^r`. -/
theorem inv_potentialWeight_le_levelWeight (hν : B.FrequencyBound ν c) {r : ℝ} (hr : 0 ≤ r)
    (i : ι) : (potentialWeight r (ν i ^ 2))⁻¹ ≤ (2 * c) ^ r * B.levelWeight r i := by
  have hc : 0 < 2 * c := by linarith [hν.one_le]
  have hl0 : (0 : ℝ) ≤ B.level i := Nat.cast_nonneg _
  have hl : 1 + ν i ≤ 2 * c * (1 + B.level i) := by
    nlinarith [hν.freq_le i, hν.one_le]
  calc (potentialWeight r (ν i ^ 2))⁻¹ ≤ (1 + ν i ^ 2) ^ (r / 2) :=
        ContinuousSpectralBasis.inv_potentialWeight_le hr (sq_nonneg _)
    _ ≤ (1 + ν i) ^ r := Real.one_add_sq_rpow_half_le_one_add_rpow (hν.nonneg i) hr
    _ ≤ (2 * c * (1 + B.level i)) ^ r :=
        Real.rpow_le_rpow (by linarith [hν.nonneg i]) hl hr
    _ = (2 * c) ^ r * B.levelWeight r i := by
        rw [Real.mul_rpow hc.le (by positivity), SpectralScheme.levelWeight]
        push_cast
        rfl

/-- **The level weight is at most the inverse weight**: for frequencies comparable to the levels
with constant `c` and `r ≥ 0`, `(1 + λ(i))^r ≤ (2c)^r 10^(r/2) w_r(ν_i²)⁻¹`. -/
theorem levelWeight_le_inv_potentialWeight (hν : B.FrequencyBound ν c) {r : ℝ} (hr : 0 ≤ r)
    (i : ι) : B.levelWeight r i ≤ (2 * c) ^ r * 10 ^ (r / 2) * (potentialWeight r (ν i ^ 2))⁻¹ := by
  have hc : 0 < 2 * c := by linarith [hν.one_le]
  have hcr : 0 ≤ (2 * c) ^ r := Real.rpow_nonneg hc.le r
  have hl : 1 + (B.level i : ℝ) ≤ 2 * c * (1 + ν i) := by
    nlinarith [hν.level_le i, hν.one_le, hν.nonneg i]
  calc B.levelWeight r i = (1 + (B.level i : ℝ)) ^ r := by
        rw [SpectralScheme.levelWeight]
        push_cast
        rfl
    _ ≤ (2 * c * (1 + ν i)) ^ r := Real.rpow_le_rpow (by positivity) hl hr
    _ = (2 * c) ^ r * (1 + ν i) ^ r := Real.mul_rpow hc.le (by linarith [hν.nonneg i])
    _ ≤ (2 * c) ^ r * (2 ^ (r / 2) * (5 ^ (r / 2) * (potentialWeight r (ν i ^ 2))⁻¹)) := by
        refine mul_le_mul_of_nonneg_left
          ((Real.one_add_rpow_le_two_rpow_mul_one_add_sq_rpow (hν.nonneg i) hr).trans ?_) hcr
        exact mul_le_mul_of_nonneg_left (rpow_le_inv_potentialWeight hr (sq_nonneg _))
          (by positivity)
    _ = (2 * c) ^ r * 10 ^ (r / 2) * (potentialWeight r (ν i ^ 2))⁻¹ := by
        rw [show (10 : ℝ) ^ (r / 2) = 2 ^ (r / 2) * 5 ^ (r / 2) by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num]
        ring

/-- **Weighted `ℓ_q` conditions by the weight and by the levels agree**: for frequencies
comparable to the levels, `r ≥ 0`, every exponent `q` and every sequence `a`,
`(w_r(ν_i²)⁻¹ a_i)_i ∈ ℓ_q` iff `((1 + λ(i))^r a_i)_i ∈ ℓ_q`, by the two comparisons
`ContinuousSpectralBasis.FrequencyBound.inv_potentialWeight_le_levelWeight` and
`ContinuousSpectralBasis.FrequencyBound.levelWeight_le_inv_potentialWeight`. -/
theorem mem_lp_inv_potentialWeight_iff (hν : B.FrequencyBound ν c) {r : ℝ} (hr : 0 ≤ r)
    {q : ℝ≥0∞} (a : ι → ℂ) :
    Memℓp (fun i => ((potentialWeight r (ν i ^ 2) : ℂ))⁻¹ * a i) q ↔
      Memℓp (fun i => (B.levelWeight r i : ℂ) * a i) q := by
  have hc : 0 < 2 * c := by linarith [hν.one_le]
  have hcr : 0 ≤ (2 * c) ^ r := Real.rpow_nonneg hc.le r
  constructor
  · intro h
    refine (h.const_mul (((2 * c) ^ r * 10 ^ (r / 2) : ℝ) : ℂ)).mono' fun i => ?_
    rw [norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (B.levelWeight_pos r i).le,
      Real.norm_of_nonneg (potentialWeight_pos r _).le,
      Real.norm_of_nonneg (mul_nonneg hcr (by positivity)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hν.levelWeight_le_inv_potentialWeight hr i) (norm_nonneg _)
  · intro h
    refine (h.const_mul (((2 * c) ^ r : ℝ) : ℂ)).mono' fun i => ?_
    rw [norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (B.levelWeight_pos r i).le,
      Real.norm_of_nonneg (potentialWeight_pos r _).le, Real.norm_of_nonneg hcr, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hν.inv_potentialWeight_le_levelWeight hr i) (norm_nonneg _)

end FrequencyBound

/-! ### The multipliers of the dyadic bump -/

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The blocks of the cut-off multipliers are multipliers of the dyadic bump**:
`T_{φ,k+1} = T_{η,k+1} - T_{η,k}` for frequencies comparable to the levels, since
`φ = η - η(4 ·)` (`ContinuousSpectralBasis.multiplier_sub`) and `T_{η(4 ·),k+1} = T_{η,k}`
(`ContinuousSpectralBasis.multiplier_comp_mul_four`). -/
theorem multiplier_dyadicBump (hν : B.FrequencyBound ν c) (k : ℕ) :
    B.multiplier (p := p) ν dyadicBump (k + 1) =
      B.multiplier ν spectralCutoff (k + 1) - B.multiplier ν spectralCutoff k := by
  have hc4 : HasCompactSupport fun u => spectralCutoff (4 * u) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) 1) fun u hu => by
      rw [Metric.mem_closedBall, Real.dist_0_eq_abs, not_le] at hu
      refine spectralCutoff_eq_zero ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
  have hφ : dyadicBump = spectralCutoff - fun u => spectralCutoff (4 * u) :=
    funext fun v => by simp only [dyadicBump, Pi.sub_apply]
  rw [hφ, multiplier_sub hν hasCompactSupport_spectralCutoff hc4, multiplier_comp_mul_four]

/-! ### The Bessel potential -/

/-- **The coefficients commute with sums of operators**: if `∑_k S_k = S` in the operator norm of
`L_p`, then `∑_k ⟨ẽ_i, S_k g⟩ = ⟨ẽ_i, S g⟩` for every `g ∈ L_p` and every `i`. -/
theorem hasSum_spectralCoeff_apply {κ : Type*} {S : κ → Lp ℂ p μ →L[ℂ] Lp ℂ p μ}
    {T : Lp ℂ p μ →L[ℂ] Lp ℂ p μ} (hS : HasSum S T) (i : ι) (g : Lp ℂ p μ) :
    HasSum (fun k => B.spectralCoeff i (S k g)) (B.spectralCoeff i (T g)) :=
  (B.spectralCoeff i).hasSum ((ContinuousLinearMap.apply ℂ (Lp ℂ p μ) g).hasSum hS)

variable (B ν) in
/-- The **Bessel potential of order `r`** on `L_p`, `1 ≤ p ≤ ∞`:
`J_r = T_{η,0} + ∑_{k ≥ 1} 2^(-kr) T_{h_r,k}`, with the spectral cut-off `η` and the multiplier
`h_r = ψ_{-r/2}` (`ContinuousSpectralBasis.rpowBump`). For `r > 0` the series converges in
operator norm under the kernel bound
(`ContinuousSpectralBasis.KernelBound.hasSum_spectralBesselPotential`), and for `p = 2` without
it (`ContinuousSpectralBasis.summable_rpow_smul_multiplier_two`); then `J_r` multiplies the
coefficients by `w_r(ν_i²)`
(`ContinuousSpectralBasis.spectralCoeff_spectralBesselPotential_of_summable`), a weight
comparable to `(1 + ν_i²)^(-r/2)`. The definition needs no hypothesis: the sum of a series that
is not summable is `0`. -/
noncomputable def spectralBesselPotential (r : ℝ) : Lp ℂ p μ →L[ℂ] Lp ℂ p μ :=
  B.multiplier ν spectralCutoff 0 + ∑' k : ℕ,
    (((2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * r) : ℝ) : ℂ) • B.multiplier ν (rpowBump (-r / 2)) (k + 1)

/-- **Dyadic series of uniformly bounded multipliers converge**: if `‖T_{h,k}‖_{L_p → L_p} ≤ C` for
every `k` and `r > 0`, then the series `∑_k 2^(-kr) T_{h,k}` converges in the operator norm of
`L_p`, since the norms of its terms are at most `2^(-kr) C`, a summable sequence
(`Real.summable_two_rpow_neg_mul`). -/
theorem summable_rpow_smul_multiplier_of_norm_le {h : ℝ → ℝ} {C : ℝ}
    (hC : ∀ k, ‖B.multiplier (p := p) ν h k‖ ≤ C) {r : ℝ} (hr : 0 < r) :
    Summable fun k : ℕ => (((2 : ℝ) ^ (-(k : ℝ) * r) : ℝ) : ℂ) • B.multiplier (p := p) ν h k := by
  refine Summable.of_norm_bounded ((Real.summable_two_rpow_neg_mul hr).mul_right C) fun k => ?_
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hC k) (by positivity)

/-- **Dyadic series of multipliers converge under the kernel bound**: for a smooth compactly
supported real `h` and `r > 0`, the series `∑_k 2^(-kr) T_{h,k}` converges in the operator norm of
`L_p`, since `‖T_{h,k}‖ ≤ C_h` for every `k`
(`ContinuousSpectralBasis.KernelBound.exists_norm_multiplier_le`). -/
theorem KernelBound.summable_rpow_smul_multiplier (hK : B.KernelBound ν)
    (hν : B.FrequencyBound ν c) {h : ℝ → ℝ} (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h)
    (hh : HasCompactSupport h) {r : ℝ} (hr : 0 < r) :
    Summable fun k : ℕ => (((2 : ℝ) ^ (-(k : ℝ) * r) : ℝ) : ℂ) • B.multiplier (p := p) ν h k := by
  obtain ⟨C, hC⟩ := hK.exists_norm_multiplier_le hν hs hh
  exact summable_rpow_smul_multiplier_of_norm_le (hC p) hr

/-- **Dyadic series of multipliers converge on `L_2`**, with no kernel bound: for frequencies
comparable to the levels, a continuous compactly supported real `h` and `r > 0`, the series
`∑_k 2^(-kr) T_{h,k}` converges in the operator norm of `L_2`, since `h` is bounded and
`‖T_{h,k}‖_{L_2 → L_2} ≤ sup |h|` (`ContinuousSpectralBasis.norm_multiplier_two_le`). -/
theorem summable_rpow_smul_multiplier_two (hν : B.FrequencyBound ν c) {h : ℝ → ℝ}
    (hs : Continuous h) (hh : HasCompactSupport h) {r : ℝ} (hr : 0 < r) :
    Summable fun k : ℕ => (((2 : ℝ) ^ (-(k : ℝ) * r) : ℝ) : ℂ) • B.multiplier (p := 2) ν h k := by
  obtain ⟨M, hM⟩ := hs.bounded_above_of_compact_support hh
  have hM' : ∀ u, |h u| ≤ M := fun u => by
    rw [← Real.norm_eq_abs]
    exact hM u
  exact summable_rpow_smul_multiplier_of_norm_le (fun k => norm_multiplier_two_le hν hh hM') hr

/-- **The series of the Bessel potential has the sum `J_r - T_{η,0}`** whenever it converges in
the operator norm of `L_p`, by the definition of `J_r`. -/
theorem hasSum_spectralBesselPotential_of_summable {r : ℝ}
    (hS : Summable fun k : ℕ => (((2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * r) : ℝ) : ℂ) •
      B.multiplier (p := p) ν (rpowBump (-r / 2)) (k + 1)) :
    HasSum (fun k : ℕ => (((2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * r) : ℝ) : ℂ) •
        B.multiplier (p := p) ν (rpowBump (-r / 2)) (k + 1))
      (B.spectralBesselPotential ν r - B.multiplier ν spectralCutoff 0) := by
  rw [spectralBesselPotential, add_sub_cancel_left]
  exact hS.hasSum

/-- **The series of the Bessel potential converges**: under the kernel bound and for `r > 0`,
`∑_{k ≥ 1} 2^(-kr) T_{h_r,k} = J_r - T_{η,0}` in the operator norm of `L_p`. -/
theorem KernelBound.hasSum_spectralBesselPotential (hK : B.KernelBound ν)
    (hν : B.FrequencyBound ν c) {r : ℝ} (hr : 0 < r) :
    HasSum (fun k : ℕ => (((2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * r) : ℝ) : ℂ) •
        B.multiplier (p := p) ν (rpowBump (-r / 2)) (k + 1))
      (B.spectralBesselPotential ν r - B.multiplier ν spectralCutoff 0) :=
  hasSum_spectralBesselPotential_of_summable ((summable_nat_add_iff 1).2
    (hK.summable_rpow_smul_multiplier hν (contDiff_rpowBump (-r / 2))
      (hasCompactSupport_rpowBump (-r / 2)) hr))

/-- **The Bessel potential multiplies the coefficients by the weight** whenever its series
converges in the operator norm of `L_p`: then `⟨ẽ_i, J_r g⟩ = w_r(ν_i²) ⟨ẽ_i, g⟩` for every
`g ∈ L_p` and every `i`, by the expansion `w_r = η + ∑_{k ≥ 1} 2^(-kr) h_r(·/4^k)`
(`ContinuousSpectralBasis.hasSum_potentialWeight`). -/
theorem spectralCoeff_spectralBesselPotential_of_summable (hν : B.FrequencyBound ν c) {r : ℝ}
    (hS : Summable fun k : ℕ => (((2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * r) : ℝ) : ℂ) •
      B.multiplier (p := p) ν (rpowBump (-r / 2)) (k + 1)) (i : ι) (g : Lp ℂ p μ) :
    B.spectralCoeff i (B.spectralBesselPotential ν r g) =
      (potentialWeight r (ν i ^ 2) : ℂ) * B.spectralCoeff i g := by
  have h1 := hasSum_spectralCoeff_apply (B := B) (hasSum_spectralBesselPotential_of_summable hS) i g
  have h2 := (Complex.hasSum_ofReal.2 (hasSum_potentialWeight r (ν i ^ 2))).mul_right
    (B.spectralCoeff i g)
  have h3 := h1.unique (by
    convert h2 using 1
    funext k
    rw [smul_apply, map_smul,
      spectralCoeff_multiplier hν (hasCompactSupport_rpowBump (-r / 2)), smul_eq_mul,
      Complex.ofReal_mul, mul_assoc])
  rw [sub_apply, map_sub,
    spectralCoeff_multiplier hν hasCompactSupport_spectralCutoff, pow_zero, div_one,
    sub_eq_iff_eq_add] at h3
  rw [h3, Complex.ofReal_sub]
  ring

/-- **The Bessel potential multiplies the coefficients by the weight** under the kernel bound and
for `r > 0`: `⟨ẽ_i, J_r g⟩ = w_r(ν_i²) ⟨ẽ_i, g⟩` for every `g ∈ L_p` and every `i`. -/
theorem KernelBound.spectralCoeff_spectralBesselPotential (hK : B.KernelBound ν)
    (hν : B.FrequencyBound ν c) {r : ℝ} (hr : 0 < r) (i : ι) (g : Lp ℂ p μ) :
    B.spectralCoeff i (B.spectralBesselPotential ν r g) =
      (potentialWeight r (ν i ^ 2) : ℂ) * B.spectralCoeff i g :=
  spectralCoeff_spectralBesselPotential_of_summable hν
    (hK.hasSum_spectralBesselPotential hν hr).summable i g

/-- **The Bessel potential is injective**: under the kernel bound and for `r > 0`, since
`w_r > 0` and an element of `L_p` is determined by its coefficients
(`ContinuousSpectralBasis.KernelBound.spectralCoeff_injective`). -/
theorem KernelBound.spectralBesselPotential_injective (hK : B.KernelBound ν)
    (hν : B.FrequencyBound ν c) {r : ℝ} (hr : 0 < r) :
    Injective (B.spectralBesselPotential (p := p) ν r) := by
  intro f g hfg
  refine hK.spectralCoeff_injective hν (funext fun i => ?_)
  have h := congrArg (B.spectralCoeff i) hfg
  rw [hK.spectralCoeff_spectralBesselPotential hν hr,
    hK.spectralCoeff_spectralBesselPotential hν hr] at h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (potentialWeight_pos r _).ne') h

/-- **The range of the Bessel potential**, whenever its series converges in the operator norm of
`L_p` and the coefficients determine the elements of `L_p`: `f ∈ L_p` is `J_r g` for some
`g ∈ L_p` iff some `g ∈ L_p` has the coefficients `⟨ẽ_i, g⟩ = w_r(ν_i²)⁻¹ ⟨ẽ_i, f⟩` for every
`i`. -/
theorem mem_range_spectralBesselPotential_iff_of_summable (hν : B.FrequencyBound ν c) {r : ℝ}
    (hS : Summable fun k : ℕ => (((2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * r) : ℝ) : ℂ) •
      B.multiplier (p := p) ν (rpowBump (-r / 2)) (k + 1))
    (hinj : Injective fun (f : Lp ℂ p μ) (i : ι) => B.spectralCoeff i f) (f : Lp ℂ p μ) :
    f ∈ Set.range (B.spectralBesselPotential ν r) ↔ ∃ g : Lp ℂ p μ,
      ∀ i, B.spectralCoeff i g = ((potentialWeight r (ν i ^ 2) : ℂ))⁻¹ * B.spectralCoeff i f := by
  have hw : ∀ i, (potentialWeight r (ν i ^ 2) : ℂ) ≠ 0 := fun i =>
    Complex.ofReal_ne_zero.2 (potentialWeight_pos r _).ne'
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g, fun i => ?_⟩
    rw [spectralCoeff_spectralBesselPotential_of_summable hν hS, inv_mul_cancel_left₀ (hw i)]
  · rintro ⟨g, hg⟩
    refine ⟨g, hinj (funext fun i => ?_)⟩
    change B.spectralCoeff i (B.spectralBesselPotential ν r g) = B.spectralCoeff i f
    rw [spectralCoeff_spectralBesselPotential_of_summable hν hS, hg, mul_inv_cancel_left₀ (hw i)]

/-- **The range of the Bessel potential** under the kernel bound and for `r > 0`: `f ∈ L_p` is
`J_r g` for some `g ∈ L_p` iff some `g ∈ L_p` has the coefficients
`⟨ẽ_i, g⟩ = w_r(ν_i²)⁻¹ ⟨ẽ_i, f⟩` for every `i`. -/
theorem KernelBound.mem_range_spectralBesselPotential_iff (hK : B.KernelBound ν)
    (hν : B.FrequencyBound ν c) {r : ℝ} (hr : 0 < r) (f : Lp ℂ p μ) :
    f ∈ Set.range (B.spectralBesselPotential ν r) ↔ ∃ g : Lp ℂ p μ,
      ∀ i, B.spectralCoeff i g = ((potentialWeight r (ν i ^ 2) : ℂ))⁻¹ * B.spectralCoeff i f :=
  mem_range_spectralBesselPotential_iff_of_summable hν
    (hK.hasSum_spectralBesselPotential hν hr).summable (hK.spectralCoeff_injective hν) f

/-- **For `p = 2` the range of the Bessel potential is `H^r`**, with no kernel bound: for
frequencies comparable to the levels and `r > 0`, the range of `J_r` on `L_2` is the range of the
Sobolev embedding of order `r` of the spectral scheme (`SpectralScheme.sobolevEmbed`), the
elements `f` with `∑_i (1 + λ(i))^(2r) |⟨e_i, f⟩|² < ∞`. On `L_2` the series of `J_r` converges
(`ContinuousSpectralBasis.summable_rpow_smul_multiplier_two`), the coefficients determine the
element (`ContinuousSpectralBasis.spectralCoeff_injective_of_two_le`), and the weights
`w_r(ν_i²)⁻¹` and `(1 + λ(i))^r` are comparable
(`ContinuousSpectralBasis.FrequencyBound.mem_lp_inv_potentialWeight_iff`). -/
theorem range_spectralBesselPotential_two (hν : B.FrequencyBound ν c) {r : ℝ} (hr : 0 < r) :
    Set.range (B.spectralBesselPotential (p := 2) ν r) = Set.range (B.sobolevEmbed r hr.le) := by
  have hS := (summable_nat_add_iff 1).2 (summable_rpow_smul_multiplier_two hν
    (contDiff_rpowBump (-r / 2) (n := 0)).continuous (hasCompactSupport_rpowBump (-r / 2)) hr)
  ext f
  rw [mem_range_spectralBesselPotential_iff_of_summable hν hS
      (spectralCoeff_injective_of_two_le le_rfl), B.mem_range_sobolevEmbed_iff,
    ← hν.mem_lp_inv_potentialWeight_iff hr.le]
  constructor
  · rintro ⟨g, hg⟩
    convert lp.memℓp (B.basis.repr g) using 1
    funext i
    rw [← B.spectralCoeff_two i g, hg, spectralCoeff_two]
  · intro h
    refine ⟨B.basis.repr.symm ⟨_, h⟩, fun i => ?_⟩
    rw [spectralCoeff_two, LinearIsometryEquiv.apply_symm_apply, spectralCoeff_two]

end ContinuousSpectralBasis
