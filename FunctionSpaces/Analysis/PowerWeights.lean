/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Power weights on the real line

Elementary facts on the powers `|v|^a`, `(1 + x)^r`, `(1 + x²)^(r/2)` and `2^(-kr)`, the weights
from which the dyadic multipliers of a Bessel potential are built
(`FunctionSpaces.MeasureSpaces.Spectral.SpectralBesselPotential`).

* **Products with `|v|^a`** (`contDiff_mul_abs_rpow`): a `C^n` function that vanishes near `0`,
  times `|v|^a`, is `C^n` for every real `a`.
* **Dyadic dilation** (`Real.two_pow_sq_eq_four_pow`, `Real.abs_div_four_pow`): `(2^k)² = 4^k`
  and `|u/4^k| = |u|/4^k`.
* **Two forms of the Bessel weight** (`Real.one_add_sq_rpow_half_le_one_add_rpow`,
  `Real.one_add_rpow_le_two_rpow_mul_one_add_sq_rpow`): for `x ≥ 0` and `r ≥ 0`,
  `(1 + x²)^(r/2) ≤ (1 + x)^r ≤ 2^(r/2) (1 + x²)^(r/2)`. These are the `r`-th powers of the bounds
  `√(1 + x²) ≤ 1 + x ≤ √2 √(1 + x²)` of Mathlib's Japanese bracket (`sqrt_one_add_norm_sq_le`,
  `one_add_norm_le_sqrt_two_mul_sqrt`).
* **Dyadic geometric series** (`Real.two_rpow_neg_natCast_mul`, `Real.summable_two_rpow_neg_mul`):
  `2^(-kr) = (2^(-r))^k`, and `(2^(-kr))_{k ∈ ℕ}` is summable for `r > 0`.
* **Powers against exponential decay** (`summable_add_one_rpow_mul_exp_neg_mul`):
  `∑_k (k + 1)^r e^(-ak) < ∞` for real `r` and `a > 0`, the comparison series of the heat trace
  and of the Gaussian series.
-/

@[expose] public section

/-- **A smooth function vanishing near `0`, times `|v|^a`, is smooth**: if `f` is `C^n` and
`f(v) = 0` for `|v| < δ` with `δ > 0`, then `v ↦ f(v) |v|^a` is `C^n` for every real `a`. Away
from `0` the power `|v|^a` is smooth, and near `0` the product vanishes. -/
theorem contDiff_mul_abs_rpow {n : ℕ∞} {f : ℝ → ℝ} (hf : ContDiff ℝ n f) {δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ v, |v| < δ → f v = 0) (a : ℝ) : ContDiff ℝ n fun v => f v * |v| ^ a := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with v hv
    rw [Metric.mem_ball, Real.dist_0_eq_abs] at hv
    simp only [h0 v hv, zero_mul]
  · exact hf.contDiffAt.mul
      (ContDiffAt.rpow_const_of_ne (p := a) (contDiffAt_abs hx) (abs_ne_zero.2 hx))

namespace Real

/-- `(2^k)² = 4^k`. -/
theorem two_pow_sq_eq_four_pow (k : ℕ) : ((2 : ℝ) ^ k) ^ 2 = 4 ^ k := by
  rw [pow_right_comm]
  norm_num

/-- `|u/4^k| = |u|/4^k`. -/
theorem abs_div_four_pow (u : ℝ) (k : ℕ) : |u / 4 ^ k| = |u| / 4 ^ k := by
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ k)]

/-- `(1 + x²)^(r/2) ≤ (1 + x)^r` for `x ≥ 0` and `r ≥ 0`, since `1 + x² ≤ (1 + x)²`. -/
theorem one_add_sq_rpow_half_le_one_add_rpow {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) :
    (1 + x ^ 2) ^ (r / 2) ≤ (1 + x) ^ r := by
  calc (1 + x ^ 2) ^ (r / 2) ≤ ((1 + x) ^ 2) ^ (r / 2) :=
        Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
    _ = (1 + x) ^ r := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        congr 1
        push_cast
        ring

/-- `(1 + x)^r ≤ 2^(r/2) (1 + x²)^(r/2)` for `x ≥ 0` and `r ≥ 0`, since
`(1 + x)² ≤ 2 (1 + x²)`. -/
theorem one_add_rpow_le_two_rpow_mul_one_add_sq_rpow {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) :
    (1 + x) ^ r ≤ 2 ^ (r / 2) * (1 + x ^ 2) ^ (r / 2) := by
  rw [← Real.mul_rpow (by norm_num) (by positivity)]
  calc (1 + x) ^ r = ((1 + x) ^ 2) ^ (r / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        congr 1
        push_cast
        ring
    _ ≤ (2 * (1 + x ^ 2)) ^ (r / 2) :=
        Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg (1 - x)]) (by linarith)

/-- `2^(-kr) = (2^(-r))^k` for `k ∈ ℕ`. -/
theorem two_rpow_neg_natCast_mul (k : ℕ) (r : ℝ) : (2 : ℝ) ^ (-(k : ℝ) * r) = (2 ^ (-r)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

/-- The dyadic factors `2^(-kr)`, `k ∈ ℕ`, are summable for `r > 0`: a geometric series with
ratio `2^(-r) < 1` (`Real.two_rpow_neg_natCast_mul`). -/
theorem summable_two_rpow_neg_mul {r : ℝ} (hr : 0 < r) :
    Summable fun k : ℕ => (2 : ℝ) ^ (-(k : ℝ) * r) := by
  simp only [two_rpow_neg_natCast_mul]
  exact summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))

end Real

/-- `∑_k (k + 1)^r e^(-a k) < ∞` for real `r` and `a > 0`. Since `(k + 1)^r ≤ (k + 1)^⌈r⌉`, the
terms are at most `e^a (k + 1)^⌈r⌉ e^(-a (k + 1))`, the terms of Mathlib's
`Real.summable_pow_mul_exp_neg_nat_mul` shifted by one (`summable_nat_add_iff`). -/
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
