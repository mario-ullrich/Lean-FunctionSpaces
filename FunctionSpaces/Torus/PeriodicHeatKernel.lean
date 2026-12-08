/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/
module

public import FunctionSpaces.Torus.EuclideanConvolution
public import FunctionSpaces.Rd.MixedSmoothness.MixedSequences
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.Bounds
public import Mathlib.MeasureTheory.Group.AddCircle

/-!
# The periodic heat kernel on the torus

The heat kernel of the Fourier basis `(e_m)_{m ∈ ℤ^d}` of `L_2(𝕋^d)` with the frequencies `|m|`
is the series `∑_{m ∈ ℤ^d} e^(-t |m|²) e_m(x) conj(e_m(y))`. This file proves that it is a
product of one-dimensional theta functions with a Gaussian bound, and computes the volumes of
balls in `𝕋^d`. These are the facts behind the Gaussian heat-kernel bound of the torus.

* **The heat kernel of the circle** (`Torus.circleHeatKernel`):
  `θ_t(z) = ∑_{n ∈ ℤ} e^(-t n²) e^(2πinz)`, absolutely convergent for `t > 0`. By Poisson
  summation (Mathlib's theta identity `Complex.tsum_exp_neg_quadratic`,
  `Torus.circleHeatKernel_coe_eq_tsum`),
  `θ_t(u) = (π/t)^(1/2) ∑_{n ∈ ℤ} e^(-π² (u + n)²/t)` for real `u`, so `θ_t ≥ 0`
  (`Torus.circleHeatKernel_nonneg`).
* **The Gaussian bound on the circle** (`Torus.norm_circleHeatKernel_le`): for `0 < t ≤ 1`,
  `|θ_t(z)| ≤ 5 (π/t)^(1/2) e^(-π² ‖z‖²/t)`, with `‖z‖` the distance to `0`. For `|u| ≤ 1/2`,
  `(u + n)² ≥ u² + n² - |n|`, and `∑_n e^(-c (n² - |n|)) ≤ 1 + 2 + 2` for `c = π²/t ≥ 1`
  (`Torus.tsum_exp_neg_mul_sq_sub_abs_le`).
* **The torus** (`Torus.tsum_exp_mul_mFourier_mul_conj_eq_prod`,
  `Torus.norm_prod_circleHeatKernel_sub_le`): for `t > 0`,
  `∑_{m ∈ ℤ^d} e^(-t |m|²) e_m(x) conj(e_m(y)) = ∏_j θ_t(x_j - y_j)`, since the summands
  factorise over the coordinates and a sum of products of absolutely summable factors is the
  product of the sums (`Rd.tsum_prod_eq_prod_tsum_of_summable_norm`), and for `0 < t ≤ 1` this is
  at most
  `(5 (π/t)^(1/2))^d e^(-π² ρ(x, y)²/t)` in modulus, `ρ` the sup metric of `𝕋^d`.
* **Volumes of balls** (`Torus.volume_ball_eq_pow`, `Torus.measureReal_ball_le_pow`,
  `Torus.min_pow_le_measureReal_ball`, `Torus.volume_ball_two_mul_le`): for the sup metric and the
  normalised Haar measure, `μ(B(x, r)) = min(1, 2r)^d` for `r > 0` (Mathlib's
  `AddCircle.volume_closedBall` in each coordinate), hence
  `min(1, r)^d ≤ μ(B(x, r)) ≤ (2r)^d` and `μ(B(x, 2r)) ≤ 2^d μ(B(x, r))`.
-/

@[expose] public section

open MeasureTheory Metric Filter Topology UnitAddTorus Complex
open scoped ENNReal TorusHaar Real ComplexConjugate ComplexOrder

namespace Torus

/-! ### The heat kernel of the circle -/

/-- The **heat kernel of the circle** `θ_t(z) = ∑_{n ∈ ℤ} e^(-t n²) e_n(z)`, with the characters
`e_n(z) = e^(2πinz)` (Mathlib's `fourier`). For `t > 0` the series converges absolutely
(`Torus.summable_circleHeatKernel_term`). At a real representative `u` of `z` it is Mathlib's
Jacobi theta function `jacobiTheta₂ u (i t / π)`. -/
noncomputable def circleHeatKernel (t : ℝ) (z : UnitAddCircle) : ℂ :=
  ∑' n : ℤ, ((Real.exp (-t * (n : ℝ) ^ 2) : ℝ) : ℂ) * fourier n z

variable {t : ℝ}

/-- **The Gaussian weights are summable over `ℤ`**: `∑_{n ∈ ℤ} e^(-t n²) < ∞` for `t > 0`. This is
Mathlib's `HurwitzKernelBounds.summable_f_int` (the summands `e^(-π (n + a)² s)`) with `a = 0`
and `s = t / π`. -/
theorem summable_exp_neg_mul_int_sq (ht : 0 < t) :
    Summable fun n : ℤ => Real.exp (-t * (n : ℝ) ^ 2) := by
  refine (HurwitzKernelBounds.summable_f_int 0 0 (div_pos ht Real.pi_pos)).congr fun n => ?_
  simp only [HurwitzKernelBounds.f_int, pow_zero, one_mul, add_zero]
  congr 1
  field_simp

/-- The summands of `θ_t(z)` have modulus `|e^(-t n²) e_n(z)| = e^(-t n²)`, since the characters
take values in the unit circle (`Circle.norm_coe`). -/
theorem norm_circleHeatKernel_term (t : ℝ) (n : ℤ) (z : UnitAddCircle) :
    ‖((Real.exp (-t * (n : ℝ) ^ 2) : ℝ) : ℂ) * fourier n z‖ = Real.exp (-t * (n : ℝ) ^ 2) := by
  rw [norm_mul, show ‖fourier n z‖ = 1 from Circle.norm_coe _, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- **The series of `θ_t(z)` converges absolutely** for `t > 0`
(`Torus.summable_exp_neg_mul_int_sq`). -/
theorem summable_circleHeatKernel_term (ht : 0 < t) (z : UnitAddCircle) :
    Summable fun n : ℤ => ‖((Real.exp (-t * (n : ℝ) ^ 2) : ℝ) : ℂ) * fourier n z‖ := by
  simpa only [norm_circleHeatKernel_term] using summable_exp_neg_mul_int_sq ht

/-- **Poisson summation for the heat kernel of the circle**: for `t > 0` and real `u`,
`θ_t(u) = (π/t)^(1/2) ∑_{n ∈ ℤ} e^(-π² (u + n)²/t)`; in particular `θ_t(u)` is real. This is
Mathlib's theta identity `Complex.tsum_exp_neg_quadratic` with `a = t/π` and `b = i u`, after the
substitution `n ↦ -n` in the sum on the right. -/
theorem circleHeatKernel_coe_eq_tsum (ht : 0 < t) (u : ℝ) :
    circleHeatKernel t u =
      ((√(π / t) * ∑' n : ℤ, Real.exp (-π ^ 2 * (u + n) ^ 2 / t) : ℝ) : ℂ) := by
  have ha : 0 < ((t / π : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have hL : circleHeatKernel t u = ∑' n : ℤ,
      cexp (-π * ((t / π : ℝ) : ℂ) * n ^ 2 + 2 * π * (I * u) * n) := by
    refine tsum_congr fun n => ?_
    rw [fourier_coe_apply, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
  have hpre : (1 : ℂ) / ((t / π : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((√(π / t) : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, one_div, ← Complex.ofReal_inv,
      ← Real.sqrt_inv, inv_div]
  have hsum : ∑' n : ℤ, cexp (-π / ((t / π : ℝ) : ℂ) * (n + I * (I * u)) ^ 2) =
      ∑' n : ℤ, ((Real.exp (-π ^ 2 * (u + n) ^ 2 / t) : ℝ) : ℂ) := by
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n => ?_
    rw [Complex.ofReal_exp, Equiv.neg_apply]
    congr 1
    have hI : (((-n : ℤ) : ℂ) + I * (I * u)) = -((u : ℂ) + n) := by
      push_cast
      rw [← mul_assoc, I_mul_I]
      ring
    rw [hI]
    push_cast
    field_simp
  rw [hL, Complex.tsum_exp_neg_quadratic ha, hpre, hsum, Complex.ofReal_mul, Complex.ofReal_tsum]

/-! ### The Gaussian bound of the heat kernel of the circle -/

/-- For `|x| = n + 1` with `n ∈ ℕ` and `c ≥ 1`: `e^(-c (x² - |x|)) ≤ 2^(-n)`, since
`x² - |x| = n (n + 1) ≥ n` and `e^(-1) < 1/2` (Mathlib's `Real.exp_neg_one_lt_half`). -/
theorem exp_neg_mul_sq_sub_abs_le_half_pow {c x : ℝ} (hc : 1 ≤ c) {n : ℕ} (hx : |x| = n + 1) :
    Real.exp (-c * (x ^ 2 - |x|)) ≤ (1 / 2) ^ n := by
  rw [← sq_abs, hx]
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  calc Real.exp (-c * (((n : ℝ) + 1) ^ 2 - ((n : ℝ) + 1))) ≤ Real.exp (n * (-1)) := by
        refine Real.exp_le_exp.2 ?_
        nlinarith [mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 + n)]
    _ = Real.exp (-1) ^ n := Real.exp_nat_mul _ n
    _ ≤ (1 / 2) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_neg_one_lt_half.le n

/-- The terms of the Gaussian majorant at `n + 1`, `n ∈ ℕ`, are at most `2^(-n)` for `c ≥ 1`
(`Torus.exp_neg_mul_sq_sub_abs_le_half_pow` with `|n + 1| = n + 1`). -/
theorem exp_neg_mul_sq_sub_abs_add_one_le {c : ℝ} (hc : 1 ≤ c) (n : ℕ) :
    Real.exp (-c * ((((n : ℤ) + 1 : ℤ) : ℝ) ^ 2 - |(((n : ℤ) + 1 : ℤ) : ℝ)|)) ≤ (1 / 2) ^ n :=
  exp_neg_mul_sq_sub_abs_le_half_pow hc (by push_cast; exact abs_of_nonneg (by positivity))

/-- **The Gaussian majorant along the positive integers is summable**: for `c ≥ 1` the terms
`e^(-c (k² - |k|))` at `k = n + 1`, `n ∈ ℕ`, are dominated by `2^(-n)`
(`Torus.exp_neg_mul_sq_sub_abs_add_one_le`, `summable_geometric_two`). -/
theorem summable_exp_neg_mul_sq_sub_abs_add_one {c : ℝ} (hc : 1 ≤ c) :
    Summable fun n : ℕ =>
      Real.exp (-c * ((((n : ℤ) + 1 : ℤ) : ℝ) ^ 2 - |(((n : ℤ) + 1 : ℤ) : ℝ)|)) :=
  summable_geometric_two.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
    (exp_neg_mul_sq_sub_abs_add_one_le hc)

/-- **The Gaussian majorant along the positive integers sums to at most `2`**: for `c ≥ 1`,
`∑_{n ∈ ℕ} e^(-c ((n + 1)² - (n + 1))) ≤ ∑_n 2^(-n) = 2`
(`Torus.exp_neg_mul_sq_sub_abs_add_one_le`, `tsum_geometric_two`). -/
theorem tsum_exp_neg_mul_sq_sub_abs_add_one_le {c : ℝ} (hc : 1 ≤ c) :
    ∑' n : ℕ, Real.exp (-c * ((((n : ℤ) + 1 : ℤ) : ℝ) ^ 2 - |(((n : ℤ) + 1 : ℤ) : ℝ)|)) ≤ 2 :=
  ((summable_exp_neg_mul_sq_sub_abs_add_one hc).tsum_le_tsum
    (exp_neg_mul_sq_sub_abs_add_one_le hc) summable_geometric_two).trans tsum_geometric_two.le

/-- The Gaussian majorant is even: its terms at `-(n + 1)` and at `n + 1` agree, since
`(-x)² = x²` and `|-x| = |x|`. -/
theorem exp_neg_mul_sq_sub_abs_neg_add_one (c : ℝ) (n : ℕ) :
    Real.exp (-c * ((((-((n : ℤ) + 1)) : ℤ) : ℝ) ^ 2 - |(((-((n : ℤ) + 1)) : ℤ) : ℝ)|)) =
      Real.exp (-c * ((((n : ℤ) + 1 : ℤ) : ℝ) ^ 2 - |(((n : ℤ) + 1 : ℤ) : ℝ)|)) := by
  rw [Int.cast_neg, neg_sq, abs_neg]

/-- The Gaussian majorant `e^(-c (n² - |n|))`, `n ∈ ℤ`, is summable for `c ≥ 1`: its terms at
`n + 1` are summable over `n ∈ ℕ` (`Torus.summable_exp_neg_mul_sq_sub_abs_add_one`), its terms at
`-(n + 1)` are the same (`Torus.exp_neg_mul_sq_sub_abs_neg_add_one`), and
`Summable.of_add_one_of_neg_add_one` joins the two halves. -/
theorem summable_exp_neg_mul_sq_sub_abs {c : ℝ} (hc : 1 ≤ c) :
    Summable fun n : ℤ => Real.exp (-c * ((n : ℝ) ^ 2 - |(n : ℝ)|)) := by
  have h := summable_exp_neg_mul_sq_sub_abs_add_one hc
  exact Summable.of_add_one_of_neg_add_one h
    (h.congr fun n => (exp_neg_mul_sq_sub_abs_neg_add_one c n).symm)

/-- **The Gaussian majorant sums to at most `5`**: `∑_{n ∈ ℤ} e^(-c (n² - |n|)) ≤ 5` for
`c ≥ 1`. The term `n = 0` is `1`, and the terms at `n + 1` and at `-(n + 1)`, `n ∈ ℕ`, sum to at
most `2` each (`Torus.tsum_exp_neg_mul_sq_sub_abs_add_one_le`,
`Torus.exp_neg_mul_sq_sub_abs_neg_add_one`, `tsum_of_add_one_of_neg_add_one`). -/
theorem tsum_exp_neg_mul_sq_sub_abs_le {c : ℝ} (hc : 1 ≤ c) :
    ∑' n : ℤ, Real.exp (-c * ((n : ℝ) ^ 2 - |(n : ℝ)|)) ≤ 5 := by
  have h := summable_exp_neg_mul_sq_sub_abs_add_one hc
  have hneg := funext (exp_neg_mul_sq_sub_abs_neg_add_one c)
  rw [tsum_of_add_one_of_neg_add_one h (by rw [hneg]; exact h)]
  simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, abs_zero,
    sub_self, mul_zero, Real.exp_zero]
  rw [hneg]
  linarith [tsum_exp_neg_mul_sq_sub_abs_add_one_le hc]

/-- **The shifted Gaussians are dominated by the majorant**: for `|u| ≤ 1/2`, `t > 0` and
`n ∈ ℤ`, `e^(-π² (u + n)²/t) ≤ e^(-π² u²/t) e^(-(π²/t) (n² - |n|))`, since
`(u + n)² ≥ u² + n² - |n|` for `|u| ≤ 1/2`. -/
theorem exp_neg_sq_add_int_le {u : ℝ} (hu : |u| ≤ 1 / 2) (ht : 0 < t) (n : ℤ) :
    Real.exp (-π ^ 2 * (u + n) ^ 2 / t) ≤
      Real.exp (-π ^ 2 * u ^ 2 / t) * Real.exp (-(π ^ 2 / t) * ((n : ℝ) ^ 2 - |(n : ℝ)|)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h2 : -|(n : ℝ)| ≤ 2 * u * n := by
    have : |2 * u * n| ≤ |(n : ℝ)| := by
      rw [abs_mul, abs_mul, abs_two]
      nlinarith [abs_nonneg (n : ℝ)]
    linarith [neg_abs_le (2 * u * n)]
  have key : u ^ 2 + ((n : ℝ) ^ 2 - |(n : ℝ)|) ≤ (u + n) ^ 2 := by nlinarith
  have hsplit : -π ^ 2 * u ^ 2 / t + -(π ^ 2 / t) * ((n : ℝ) ^ 2 - |(n : ℝ)|) =
      -π ^ 2 * (u ^ 2 + ((n : ℝ) ^ 2 - |(n : ℝ)|)) / t := by ring
  rw [hsplit]
  refine div_le_div_of_nonneg_right ?_ ht.le
  nlinarith [mul_le_mul_of_nonneg_left key (sq_nonneg π)]

/-- **The periodised Gaussian converges**: `∑_{n ∈ ℤ} e^(-π² (u + n)²/t) < ∞` for `t > 0` and
real `u`. This is Mathlib's `HurwitzKernelBounds.summable_f_int` (the summands
`e^(-π (n + a)² s)`) with `a = u` and `s = π/t`. -/
theorem summable_exp_neg_sq_add_int (ht : 0 < t) (u : ℝ) :
    Summable fun n : ℤ => Real.exp (-π ^ 2 * (u + n) ^ 2 / t) := by
  refine (HurwitzKernelBounds.summable_f_int 0 u (div_pos Real.pi_pos ht)).congr fun n => ?_
  simp only [HurwitzKernelBounds.f_int, pow_zero, one_mul]
  congr 1
  field_simp
  ring

/-- **The periodised Gaussian is at most five times its central term**: for `|u| ≤ 1/2` and
`0 < t ≤ 1`, `∑_{n ∈ ℤ} e^(-π² (u + n)²/t) ≤ 5 e^(-π² u²/t)`, by the majorant
`Torus.exp_neg_sq_add_int_le` with `c = π²/t ≥ 1` (`Torus.tsum_exp_neg_mul_sq_sub_abs_le`). -/
theorem tsum_exp_neg_sq_add_int_le {u : ℝ} (hu : |u| ≤ 1 / 2) (ht : 0 < t) (ht1 : t ≤ 1) :
    ∑' n : ℤ, Real.exp (-π ^ 2 * (u + n) ^ 2 / t) ≤ 5 * Real.exp (-π ^ 2 * u ^ 2 / t) := by
  have hc : 1 ≤ π ^ 2 / t := by
    rw [le_div_iff₀ ht]
    nlinarith [Real.two_le_pi]
  have hg := (summable_exp_neg_mul_sq_sub_abs hc).mul_left (Real.exp (-π ^ 2 * u ^ 2 / t))
  calc ∑' n : ℤ, Real.exp (-π ^ 2 * (u + n) ^ 2 / t)
      ≤ ∑' n : ℤ, Real.exp (-π ^ 2 * u ^ 2 / t) *
          Real.exp (-(π ^ 2 / t) * ((n : ℝ) ^ 2 - |(n : ℝ)|)) :=
        (summable_exp_neg_sq_add_int ht u).tsum_le_tsum (exp_neg_sq_add_int_le hu ht) hg
    _ = Real.exp (-π ^ 2 * u ^ 2 / t) *
          ∑' n : ℤ, Real.exp (-(π ^ 2 / t) * ((n : ℝ) ^ 2 - |(n : ℝ)|)) := tsum_mul_left
    _ ≤ Real.exp (-π ^ 2 * u ^ 2 / t) * 5 :=
        mul_le_mul_of_nonneg_left (tsum_exp_neg_mul_sq_sub_abs_le hc) (Real.exp_pos _).le
    _ = 5 * Real.exp (-π ^ 2 * u ^ 2 / t) := mul_comm _ _

/-- **The heat kernel of the circle is nonnegative** for `t > 0`, as a complex number: `θ_t(z)`
is real and `≥ 0`, by Poisson summation (`Torus.circleHeatKernel_coe_eq_tsum`). -/
theorem circleHeatKernel_nonneg (ht : 0 < t) (z : UnitAddCircle) : 0 ≤ circleHeatKernel t z := by
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    rw [circleHeatKernel_coe_eq_tsum ht]
    exact Complex.zero_le_real.2
      (mul_nonneg (Real.sqrt_nonneg _) (tsum_nonneg fun _ => (Real.exp_pos _).le))

/-- **The Gaussian bound of the heat kernel of the circle**: for `0 < t ≤ 1` and every point `z`
of the circle, `|θ_t(z)| ≤ 5 (π/t)^(1/2) e^(-π² ‖z‖²/t)`, with `‖z‖` the distance from `z` to `0`
(the distance of a representative to `ℤ`). Write `z = u mod 1` with `|u| = ‖z‖ ≤ 1/2`
(`Torus.exists_coe_eq_abs_eq_norm`, `AddCircle.norm_le_half_period`), apply Poisson summation
(`Torus.circleHeatKernel_coe_eq_tsum`) and bound the periodised Gaussian
(`Torus.tsum_exp_neg_sq_add_int_le`). -/
theorem norm_circleHeatKernel_le (ht : 0 < t) (ht1 : t ≤ 1) (z : UnitAddCircle) :
    ‖circleHeatKernel t z‖ ≤ 5 * √(π / t) * Real.exp (-π ^ 2 * ‖z‖ ^ 2 / t) := by
  obtain ⟨u, rfl, hnorm⟩ := exists_coe_eq_abs_eq_norm z
  have hu : |u| ≤ 1 / 2 := by
    have h := AddCircle.norm_le_half_period (1 : ℝ) (x := (u : UnitAddCircle)) one_ne_zero
    rwa [abs_one, ← hnorm] at h
  have hle := tsum_exp_neg_sq_add_int_le hu ht ht1
  rw [circleHeatKernel_coe_eq_tsum ht, Complex.norm_real, Real.norm_of_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (tsum_nonneg fun _ => (Real.exp_pos _).le)), ← hnorm,
    sq_abs]
  calc √(π / t) * ∑' n : ℤ, Real.exp (-π ^ 2 * (u + n) ^ 2 / t)
      ≤ √(π / t) * (5 * Real.exp (-π ^ 2 * u ^ 2 / t)) :=
        mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
    _ = 5 * √(π / t) * Real.exp (-π ^ 2 * u ^ 2 / t) := by ring

/-! ### The periodic heat kernel on `𝕋^d` as a product -/

variable {d : Type*} [Fintype d]

/-- The squared Euclidean norm of a lattice point is the sum of the squared coordinates:
`|m|² = ∑_j m_j²` (`EuclideanSpace.real_norm_sq_eq`). -/
theorem norm_latticeVec_sq (m : d → ℤ) : ‖latticeVec m‖ ^ 2 = ∑ j, ((m j : ℤ) : ℝ) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

/-- **The Gaussian weight factorises over the coordinates**:
`e^(-t |m|²) e_m(z) = ∏_j e^(-t m_j²) e_{m_j}(z_j)` for `m ∈ ℤ^d` and `z ∈ 𝕋^d`
(`Real.exp_sum`, Mathlib's definition of `mFourier` as a product). -/
theorem exp_mul_mFourier_eq_prod (t : ℝ) (m : d → ℤ) (z : UnitAddTorus d) :
    ((Real.exp (-t * ‖latticeVec m‖ ^ 2) : ℝ) : ℂ) * mFourier m z =
      ∏ j, ((Real.exp (-t * ((m j : ℤ) : ℝ) ^ 2) : ℝ) : ℂ) * fourier (m j) (z j) := by
  rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Real.exp_sum, norm_latticeVec_sq,
    Finset.mul_sum]
  rfl

/-- **The Gaussian weights are summable over `ℤ^d`**: `∑_{m ∈ ℤ^d} e^(-t |m|²) < ∞` for `t > 0`,
as a product of one-dimensional sums (`Rd.summable_norm_prod_of_summable_norm`,
`Torus.summable_exp_neg_mul_int_sq`). -/
theorem summable_exp_neg_mul_norm_latticeVec_sq (ht : 0 < t) :
    Summable fun m : d → ℤ => Real.exp (-t * ‖latticeVec m‖ ^ 2) := by
  have h := Rd.summable_norm_prod_of_summable_norm (ι := d) (R := ℝ)
    (F := fun _ (n : ℤ) => Real.exp (-t * (n : ℝ) ^ 2)) fun _ => by
      simpa only [Real.norm_of_nonneg (Real.exp_pos _).le] using summable_exp_neg_mul_int_sq ht
  refine h.congr fun m => ?_
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
    norm_latticeVec_sq, Finset.mul_sum]

/-- **The periodic heat kernel on `𝕋^d` is a product of heat kernels of the circle**: for `t > 0`
and `z ∈ 𝕋^d`, `∑_{m ∈ ℤ^d} e^(-t |m|²) e_m(z) = ∏_j θ_t(z_j)`. The summands factorise
(`Torus.exp_mul_mFourier_eq_prod`) and each factor is absolutely summable
(`Torus.summable_circleHeatKernel_term`), so `Rd.tsum_prod_eq_prod_tsum_of_summable_norm`
applies. -/
theorem tsum_exp_mul_mFourier_eq_prod (ht : 0 < t) (z : UnitAddTorus d) :
    ∑' m : d → ℤ, ((Real.exp (-t * ‖latticeVec m‖ ^ 2) : ℝ) : ℂ) * mFourier m z =
      ∏ j, circleHeatKernel t (z j) := by
  simp_rw [exp_mul_mFourier_eq_prod]
  exact Rd.tsum_prod_eq_prod_tsum_of_summable_norm fun j =>
    summable_circleHeatKernel_term ht (z j)

/-- **The heat-kernel series of the Fourier basis**: for `t > 0` and `x, y ∈ 𝕋^d`,
`∑_{m ∈ ℤ^d} e^(-t |m|²) e_m(x) conj(e_m(y)) = ∏_j θ_t(x_j - y_j)`, since
`e_m(x) conj(e_m(y)) = e_m(x - y)` (`Torus.mFourier_sub_apply`,
`Torus.tsum_exp_mul_mFourier_eq_prod`). -/
theorem tsum_exp_mul_mFourier_mul_conj_eq_prod (ht : 0 < t) (x y : UnitAddTorus d) :
    ∑' m : d → ℤ, ((Real.exp (-t * ‖latticeVec m‖ ^ 2) : ℝ) : ℂ) *
        (mFourier m x * conj (mFourier m y)) =
      ∏ j, circleHeatKernel t (x j - y j) := by
  simp_rw [← mFourier_sub_apply]
  exact tsum_exp_mul_mFourier_eq_prod ht (x - y)

/-- The sup norm on `𝕋^d` is at most the Euclidean norm of the coordinates:
`‖z‖² ≤ ∑_j ‖z_j‖²` (`pi_norm_le_iff_of_nonneg`, `Real.abs_le_sqrt`). -/
theorem sq_norm_le_sum_sq_norm (z : UnitAddTorus d) : ‖z‖ ^ 2 ≤ ∑ j, ‖z j‖ ^ 2 := by
  have h : ‖z‖ ≤ √(∑ j, ‖z j‖ ^ 2) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    fun j => (le_abs_self _).trans (Real.abs_le_sqrt
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖z j‖) (Finset.mem_univ j)))
  calc ‖z‖ ^ 2 ≤ √(∑ j, ‖z j‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = ∑ j, ‖z j‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)

/-- **The Gaussian bound of the periodic heat kernel on `𝕋^d`**: for `0 < t ≤ 1` and
`x, y ∈ 𝕋^d`, `|∏_j θ_t(x_j - y_j)| ≤ (5 (π/t)^(1/2))^d e^(-π² ρ(x, y)²/t)` with the sup metric
`ρ` of `𝕋^d`. Multiply the bounds of the factors (`Torus.norm_circleHeatKernel_le`) and use
`ρ(x, y)² ≤ ∑_j ‖x_j - y_j‖²` (`Torus.sq_norm_le_sum_sq_norm`). -/
theorem norm_prod_circleHeatKernel_sub_le (ht : 0 < t) (ht1 : t ≤ 1) (x y : UnitAddTorus d) :
    ‖∏ j, circleHeatKernel t (x j - y j)‖ ≤
      (5 * √(π / t)) ^ Fintype.card d * Real.exp (-π ^ 2 * dist x y ^ 2 / t) := by
  rw [norm_prod]
  calc ∏ j, ‖circleHeatKernel t (x j - y j)‖
      ≤ ∏ j, (5 * √(π / t) * Real.exp (-π ^ 2 * ‖x j - y j‖ ^ 2 / t)) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          fun j _ => norm_circleHeatKernel_le ht ht1 _
    _ = (5 * √(π / t)) ^ Fintype.card d *
          Real.exp (∑ j, -π ^ 2 * ‖(x - y) j‖ ^ 2 / t) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
        rfl
    _ ≤ (5 * √(π / t)) ^ Fintype.card d * Real.exp (-π ^ 2 * dist x y ^ 2 / t) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        rw [← Finset.sum_div, ← Finset.mul_sum, dist_eq_norm]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left
          (sq_norm_le_sum_sq_norm (x - y)) (neg_nonpos.2 (sq_nonneg π))) ht.le

/-! ### Volumes of balls -/

/-- **The volume of a ball in the circle**: for the normalised Haar measure on `ℝ/ℤ`,
`μ(B(z, r)) = min(1, 2r)` (Mathlib's `AddCircle.volume_closedBall`, and
`AddCircle.closedBall_ae_eq_ball`: open and closed balls differ by a null set). -/
theorem volume_ball_unitAddCircle (z : UnitAddCircle) (r : ℝ) :
    volume (ball z r) = ENNReal.ofReal (min 1 (2 * r)) := by
  have h := AddCircle.volume_closedBall (T := 1) (x := z) r
  rw [measure_congr (AddCircle.closedBall_ae_eq_ball (T := 1) (x := z) (ε := r)),
    AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] at h
  exact h

/-- **The volume of a ball in the torus**: for the sup metric and the normalised Haar measure on
`𝕋^d` and `r > 0`, `μ(B(x, r)) = min(1, 2r)^d`. The ball is the product of the balls of the
coordinates (`ball_pi`), whose volumes are `min(1, 2r)` (`Torus.volume_ball_unitAddCircle`,
`MeasureTheory.volume_pi_pi`). -/
theorem volume_ball_eq_pow (x : UnitAddTorus d) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) = ENNReal.ofReal (min 1 (2 * r)) ^ Fintype.card d := by
  rw [ball_pi x hr, volume_pi_pi]
  simp only [volume_ball_unitAddCircle, Finset.prod_const, Finset.card_univ]

/-- The volume of a ball in the torus as a real number: `μ(B(x, r)) = min(1, 2r)^d` for `r > 0`
(`Torus.volume_ball_eq_pow`). -/
theorem measureReal_ball_eq_pow (x : UnitAddTorus d) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = min 1 (2 * r) ^ Fintype.card d := by
  rw [measureReal_def, volume_ball_eq_pow x hr, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (le_min zero_le_one (by linarith))]

/-- **Upper volume bound in the torus**: `μ(B(x, r)) ≤ (2r)^d` for `r ≥ 0`
(`Torus.measureReal_ball_eq_pow`). -/
theorem measureReal_ball_le_pow (x : UnitAddTorus d) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) ≤ (2 * r) ^ Fintype.card d := by
  rcases hr.eq_or_lt with rfl | hr
  · rw [ball_zero, measureReal_empty]
    positivity
  rw [measureReal_ball_eq_pow x hr]
  exact pow_le_pow_left₀ (le_min zero_le_one (by linarith)) (min_le_right _ _) _

/-- **Lower volume bound in the torus**: `min(1, r)^d ≤ μ(B(x, r))` for `r > 0`
(`Torus.measureReal_ball_eq_pow`). -/
theorem min_pow_le_measureReal_ball (x : UnitAddTorus d) {r : ℝ} (hr : 0 < r) :
    min 1 r ^ Fintype.card d ≤ volume.real (ball x r) := by
  rw [measureReal_ball_eq_pow x hr]
  exact pow_le_pow_left₀ (le_min zero_le_one hr.le) (min_le_min le_rfl (by linarith)) _

/-- **Ball doubling in the torus**: `μ(B(x, 2r)) ≤ 2^d μ(B(x, r))` for every `r`, since
`min(1, 4r) ≤ 2 min(1, 2r)` (`Torus.volume_ball_eq_pow`; both balls are empty for `r ≤ 0`). -/
theorem volume_ball_two_mul_le (x : UnitAddTorus d) (r : ℝ) :
    volume (ball x (2 * r)) ≤ 2 ^ Fintype.card d * volume (ball x r) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.2 (by linarith), measure_empty]
    exact zero_le
  rw [volume_ball_eq_pow x (by positivity), volume_ball_eq_pow x hr, ← mul_pow]
  refine pow_le_pow_left₀ zero_le ?_ _
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  exact min_le_min (by norm_num) (by linarith)

end Torus
