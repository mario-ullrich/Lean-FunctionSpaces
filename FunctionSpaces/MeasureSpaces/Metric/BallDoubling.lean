/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/
module

public import FunctionSpaces.Analysis.PowerWeights
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Doubling measures and Gaussian integrals over shells

This file proves the volume estimates of doubling measures on a pseudo-metric space and bounds
Gaussian integrals `∫ e^(-c ρ(x, y)²/r²) dμ(y)` by the volume of one ball. These are the
measure-theoretic ingredients of the Gaussian heat-kernel bounds.

Let `X` be a pseudo-metric space with a measure `μ` for which open balls are measurable. The
measure is **doubling** with constant `A` (`MeasureTheory.Measure.BallDoubling μ A`) if

`μ(B(x, 2r)) ≤ A μ(B(x, r))`   for all `x ∈ X` and all radii `r`,

with `B(x, r)` the open ball. This is the hypothesis (D) of the heat-kernel bounds; it is the
class `MeasureTheory.Measure.IsDoubling` of the Carleson project (`fpvandoorn/carleson`), with
the same field `measure_ball_two_le_same`. Mathlib's `IsUnifLocDoublingMeasure` controls closed
balls of small radius; the shells below need balls of every radius.

## Main results

* **Volumes of balls** under doubling: `μ(B(x, 2^m r)) ≤ A^m μ(B(x, r))`
  (`MeasureTheory.Measure.BallDoubling.measure_ball_two_pow_mul_le`); for `A ≤ 2^n` and
  `γ ≥ 1`, `μ(B(x, γr)) ≤ (2γ)^n μ(B(x, r))`
  (`MeasureTheory.Measure.BallDoubling.measure_ball_mul_le`), the same with the factor
  `A γ^D`, `D = log₂ A`, for `A ≥ 1`
  (`MeasureTheory.Measure.BallDoubling.measure_ball_mul_le_rpow`), and the comparison of balls
  with different centres `μ(B(x, r)) ≤ (2(1 + ρ(x, y)/r))^n μ(B(y, r))`
  (`MeasureTheory.Measure.BallDoubling.measure_ball_le_of_dist`); for finite `μ` also with real
  volumes (`MeasureTheory.Measure.BallDoubling.measureReal_ball_mul_le`,
  `MeasureTheory.Measure.BallDoubling.measureReal_ball_le_of_dist`).
* **Positivity and boundedness**: for `μ ≠ 0` every ball of positive radius has positive measure
  (`MeasureTheory.Measure.BallDoubling.measure_ball_pos_of_ne_zero`), so `μ` charges every
  nonempty open set (`MeasureTheory.Measure.BallDoubling.isOpenPosMeasure_of_ne_zero`). If `μ` is
  moreover finite, then `A ≥ 1`
  (`MeasureTheory.Measure.BallDoubling.one_le_of_isFiniteMeasure`; one ball of positive finite
  measure suffices, `MeasureTheory.Measure.BallDoubling.one_le_of_measure_ball_ne_zero_of_ne_top`),
  the space is bounded
  (`MeasureTheory.Measure.BallDoubling.exists_forall_dist_lt`,
  `MeasureTheory.Measure.BallDoubling.boundedSpace_of_ne_zero`), and the balls satisfy the volume
  lower bound `μ(B(x, r)) ≥ c₁ r^D` for `0 < r ≤ 1`
  (`MeasureTheory.Measure.BallDoubling.exists_mul_rpow_le_measureReal_ball`). This is
  Coulhon–Kerkyacharian–Petrushev, Proposition 2.1(a) and the estimate (2.5).
* **Shells**, for any measure: every point lies in one of the shells
  `B(x, (j + 1) R) \ B(x, j R)`, `j ∈ ℕ` (`Metric.exists_nat_mem_ball_diff_ball`), and if
  `f(y) ≤ b_j` whenever `j R ≤ ρ(x, y) < (j + 1) R`, then
  `∫ f dμ ≤ ∑_j b_j μ(B(x, (j + 1) R))` (`MeasureTheory.lintegral_le_tsum_mul_measure_ball`),
  in particular `∫ g(ρ(x, y)) dμ(y) ≤ ∑_j g(j R) μ(B(x, (j + 1) R))` for `g` nonincreasing on
  `[0, ∞)` (`MeasureTheory.lintegral_antitone_dist_le_tsum`).
* **Gaussian integrals.** The series `S(m, c) = ∑_j (j + 1)^m e^(-c j²)` converges for `c > 0`
  (`summable_pow_mul_exp_neg_mul_sq`), and `(2(1 + u))^m e^(-c u²)` is bounded on `[0, ∞)`
  (`exists_pow_mul_exp_neg_sq_le`). If `μ(B(x, (j + 1) r)) ≤ W (j + 1)^m` for all `j ∈ ℕ`, then
  `∫ e^(-c ρ(x, y)²/r²) dμ(y) ≤ S(m, c) W`
  (`MeasureTheory.lintegral_exp_neg_sq_dist_le_of_ball_le`) and, for `0 ≤ c' < c` and `R ≥ 0`,
  `∫_{ρ(x, y) ≥ R} e^(-c ρ(x, y)²/r²) dμ(y) ≤ e^(-c' R²/r²) S(m, c - c') W`
  (`MeasureTheory.setLIntegral_compl_ball_exp_neg_sq_dist_le_of_ball_le`). Under doubling with
  `A ≤ 2^n` the hypothesis holds with `m = n` and `W = 2^n μ(B(x, r))`
  (`MeasureTheory.Measure.BallDoubling.measure_ball_nat_succ_mul_le`), which gives
  `MeasureTheory.Measure.BallDoubling.lintegral_exp_neg_sq_dist_le` and
  `MeasureTheory.Measure.BallDoubling.setLIntegral_compl_ball_exp_neg_sq_dist_le`. The versions
  with the volume growth hypothesis alone also serve power volumes `μ(B(x, r)) ≤ κ r^q` in place
  of doubling. In multiplicative form: if `F(y) V ≤ a e^(-b ρ(x, y)²/s²)` for a volume
  `0 < V < ∞` and `μ(B(x, (j + 1) s)) ≤ K V (j + 1)^m`, then the integral of `F` over
  `ρ(x, y) ≥ r` is at most `a e^(-b' r²/s²) S(m, b - b') K` for `0 ≤ b' < b`
  (`MeasureTheory.setLIntegral_compl_ball_le_of_mul_le_exp`), with `V` the volume of a ball or a
  power of the radius.

## Idea of the proofs

The volume bounds iterate the doubling inequality `m` times, with `2^(m-1) ≤ γ < 2^m`
(`exists_nat_pow_near`). Boundedness: if `ρ(x, y) = 2s`, the balls `B(x, s)` and `B(y, s)` are
disjoint and `B(x, s) ⊆ B(y, 4s)`, so `μ(B(x, s)) ≤ A² μ(B(y, s))` and
`(1 + A²) μ(B(x, s)) ≤ A² μ(X)`. Since `μ(B(x, s)) → μ(X) > 0` as `s → ∞`
(`Monotone.measure_iUnion`), this bounds `s`. The shell estimate bounds `f(y)` by
`∑_j b_j 1_{B(x, (j + 1) R)}(y)`, using only the term `j = ⌊ρ(x, y)/R⌋`, and integrates term by
term (`MeasureTheory.lintegral_tsum`). The Gaussian series converges by comparison with
`(j + 1)^m e^(-c j)` (`summable_add_one_rpow_mul_exp_neg_mul`).

## References

* T. Coulhon, G. Kerkyacharian, P. Petrushev, *Heat kernel generated frames in the setting of
  Dirichlet spaces*, J. Fourier Anal. Appl. 18 (2012), (2.1), (2.2), Proposition 2.1 and
  (2.5).
* L. Becker et al., *Formalizing Carleson's theorem in Lean* (2026), and the Carleson project
  (`fpvandoorn/carleson`): the class `MeasureTheory.Measure.IsDoubling` and its lemmas
  `measure_ball_two_le_same_iterate`, `measure_ball_le_of_dist_le'` and
  `isOpenPosMeasure_of_isDoubling`.
* PaperLib (`google-deepmind/formal-papers`), `PaperLib/Analysis/SemigroupMultiplier/`, for
  polynomially doubling measures (`IsPolyDoublingMeasure`): the statements of the Gaussian
  integrals here are modelled on the shape of its `MeasureTheory.lintegral_poly_mul_exp_le` and
  `setLIntegral_compl_ball_exp_le`.
-/

@[expose] public section

open Metric Set
open scoped ENNReal NNReal

/-! ### The Gaussian series -/

/-- The series `∑_j (j + 1)^m e^(-c j²)` over `j ∈ ℕ` converges for `c > 0`. Since `j ≤ j²`, the
terms are at most `(j + 1)^m e^(-c j)`, the terms of the convergent series of
`summable_add_one_rpow_mul_exp_neg_mul`. -/
theorem summable_pow_mul_exp_neg_mul_sq (m : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable fun j : ℕ => ((j : ℝ) + 1) ^ m * Real.exp (-c * (j : ℝ) ^ 2) := by
  refine (summable_add_one_rpow_mul_exp_neg_mul m hc).of_nonneg_of_le (fun j => by positivity)
    fun j => ?_
  have hj : (j : ℝ) ≤ (j : ℝ) ^ 2 := by
    rw [sq]; exact_mod_cast Nat.le_mul_self j
  rw [Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by positivity)

/-- The function `u ↦ (2(1 + u))^m e^(-c u²)` is bounded on `[0, ∞)` for `c > 0`. With
`j = ⌊u⌋` (`Nat.floor_le`, `Nat.lt_floor_add_one`) the value is at most `4^m (j + 1)^m e^(-c j²)`,
a multiple of one term of the series of `summable_pow_mul_exp_neg_mul_sq`. -/
theorem exists_pow_mul_exp_neg_sq_le (m : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, 0 ≤ u → (2 * (1 + u)) ^ m * Real.exp (-c * u ^ 2) ≤ K := by
  have hS := summable_pow_mul_exp_neg_mul_sq m hc
  refine ⟨4 ^ m * ∑' j : ℕ, ((j : ℝ) + 1) ^ m * Real.exp (-c * (j : ℝ) ^ 2), ?_, fun u hu => ?_⟩
  · exact mul_pos (by positivity) (hS.tsum_pos (fun j => by positivity) 0 (by simp))
  have h1 : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu
  have h2 : u < ⌊u⌋₊ + 1 := Nat.lt_floor_add_one u
  have h3 : 2 * (1 + u) ≤ 4 * ((⌊u⌋₊ : ℝ) + 1) := by linarith
  have h4 : -c * u ^ 2 ≤ -c * (⌊u⌋₊ : ℝ) ^ 2 :=
    mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2) (by linarith)
  calc (2 * (1 + u)) ^ m * Real.exp (-c * u ^ 2)
      ≤ (4 * ((⌊u⌋₊ : ℝ) + 1)) ^ m * Real.exp (-c * (⌊u⌋₊ : ℝ) ^ 2) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) h3 m) (Real.exp_le_exp.2 h4)
          (by positivity) (by positivity)
    _ = 4 ^ m * (((⌊u⌋₊ : ℝ) + 1) ^ m * Real.exp (-c * (⌊u⌋₊ : ℝ) ^ 2)) := by
        rw [mul_pow, mul_assoc]
    _ ≤ _ := by
        gcongr
        exact hS.le_tsum _ fun j _ => by positivity

/-- The Gaussian `e^(-c (ρ/r)²)` is at most `e^(-c j²)` on the shell `ρ ≥ j r`, for `c ≥ 0`
and `r > 0`, by `Real.exp_le_exp` and `pow_le_pow_left₀`. -/
theorem exp_neg_mul_div_sq_le_of_mul_le {c r ρ : ℝ} (hc : 0 ≤ c) (hr : 0 < r) {j : ℕ}
    (hj : (j : ℝ) * r ≤ ρ) : Real.exp (-c * (ρ / r) ^ 2) ≤ Real.exp (-c * (j : ℝ) ^ 2) := by
  have hj' : (j : ℝ) ≤ ρ / r := by rwa [le_div_iff₀ hr]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hj' 2) (by linarith))

/-- Splitting a Gaussian far out: for `0 ≤ c'`, `0 ≤ R ≤ ρ` and any rate `c`,
`e^(-c (ρ/r)²) ≤ e^(-c' (R/r)²) e^(-(c - c') (ρ/r)²)`. On the complement of `B(x, R)` this
splits off the factor `e^(-c' R²/r²)`. The proof is `Real.exp_add` and `(R/r)² ≤ (ρ/r)²`. -/
theorem exp_neg_mul_div_sq_le_mul_of_le {c c' r R ρ : ℝ} (hc' : 0 ≤ c') (hR : 0 ≤ R)
    (hRρ : R ≤ ρ) :
    Real.exp (-c * (ρ / r) ^ 2) ≤
      Real.exp (-c' * (R / r) ^ 2) * Real.exp (-(c - c') * (ρ / r) ^ 2) := by
  rw [← Real.exp_add]
  gcongr
  have : (R / r) ^ 2 ≤ (ρ / r) ^ 2 := by
    rw [div_pow, div_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hR hRρ 2) (sq_nonneg r)
  nlinarith

/-- **Every point lies in a shell**: for `R > 0`, `y` lies in `B(x, (j + 1)R) \ B(x, jR)` with
`j = ⌊ρ(y, x)/R⌋` (`Nat.floor_le`, `Nat.lt_floor_add_one`). -/
theorem Metric.exists_nat_mem_ball_diff_ball {X : Type*} [PseudoMetricSpace X] (x : X) {R : ℝ}
    (hR : 0 < R) (y : X) : ∃ j : ℕ, y ∈ ball x (((j : ℝ) + 1) * R) \ ball x ((j : ℝ) * R) := by
  refine ⟨⌊dist y x / R⌋₊, mem_ball.2 ?_, fun h => ?_⟩
  · have h1 := Nat.lt_floor_add_one (dist y x / R)
    rwa [div_lt_iff₀ hR] at h1
  · have h1 := Nat.floor_le (div_nonneg dist_nonneg hR.le) (a := dist y x / R)
    rw [le_div_iff₀ hR] at h1
    exact absurd (mem_ball.1 h) (not_lt.2 h1)

namespace MeasureTheory

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-! ### Integrals over shells -/

section Shells

variable [OpensMeasurableSpace X]

/-- **Integrals over shells.** Let `R > 0` and let `f(y) ≤ b_j` whenever
`j R ≤ ρ(x, y) < (j + 1) R`. Then `∫ f dμ ≤ ∑_j b_j μ(B(x, (j + 1) R))`, for every measure `μ`.
The proof bounds `f(y)` by the term `j = ⌊ρ(x, y)/R⌋` of
`∑_j b_j 1_{B(x, (j + 1) R)}(y)` and integrates term by term (`MeasureTheory.lintegral_tsum`,
`MeasureTheory.lintegral_indicator_const`). -/
theorem lintegral_le_tsum_mul_measure_ball (μ : Measure X) (x : X) {R : ℝ} (hR : 0 < R)
    {f : X → ℝ≥0∞} {b : ℕ → ℝ≥0∞}
    (hf : ∀ (j : ℕ) (y : X), (j : ℝ) * R ≤ dist x y → dist x y < (j + 1) * R → f y ≤ b j) :
    ∫⁻ y, f y ∂μ ≤ ∑' j : ℕ, b j * μ (ball x ((j + 1) * R)) := by
  have hpt : ∀ y, f y ≤ ∑' j : ℕ, (ball x ((j + 1) * R)).indicator (fun _ => b j) y := by
    intro y
    have h1 : (⌊dist x y / R⌋₊ : ℝ) * R ≤ dist x y := by
      rw [← le_div_iff₀ hR]; exact Nat.floor_le (div_nonneg dist_nonneg hR.le)
    have h2 : dist x y < (⌊dist x y / R⌋₊ + 1) * R := by
      rw [← div_lt_iff₀ hR]; exact Nat.lt_floor_add_one _
    calc f y ≤ b ⌊dist x y / R⌋₊ := hf _ y h1 h2
      _ = (ball x ((⌊dist x y / R⌋₊ + 1) * R)).indicator (fun _ => b ⌊dist x y / R⌋₊) y := by
          rw [indicator_of_mem (mem_ball'.2 h2)]
      _ ≤ _ := le_tsum (fun j : ℕ => (ball x ((j + 1) * R)).indicator (fun _ => b j) y) _
  calc ∫⁻ y, f y ∂μ
      ≤ ∫⁻ y, ∑' j : ℕ, (ball x ((j + 1) * R)).indicator (fun _ => b j) y ∂μ := lintegral_mono hpt
    _ = ∑' j : ℕ, ∫⁻ y, (ball x ((j + 1) * R)).indicator (fun _ => b j) y ∂μ :=
        lintegral_tsum fun j => (measurable_const.indicator measurableSet_ball).aemeasurable
    _ = ∑' j : ℕ, b j * μ (ball x ((j + 1) * R)) := by
        congr 1; ext j; exact lintegral_indicator_const measurableSet_ball _

/-- **Radial functions over shells.** For `R > 0` and `g : ℝ → [0, ∞]` nonincreasing on `[0, ∞)`,
`∫ g(ρ(x, y)) dμ(y) ≤ ∑_j g(j R) μ(B(x, (j + 1) R))`, for any measure `μ`. The special case of
`MeasureTheory.lintegral_le_tsum_mul_measure_ball` with `b_j = g(j R)`. -/
theorem lintegral_antitone_dist_le_tsum (μ : Measure X) (x : X) {R : ℝ} (hR : 0 < R)
    {g : ℝ → ℝ≥0∞} (hg : AntitoneOn g (Ici 0)) :
    ∫⁻ y, g (dist x y) ∂μ ≤ ∑' j : ℕ, g (j * R) * μ (ball x ((j + 1) * R)) :=
  lintegral_le_tsum_mul_measure_ball μ x hR fun j _ h1 _ =>
    hg (mem_Ici.2 (by positivity : (0 : ℝ) ≤ j * R)) (mem_Ici.2 dist_nonneg) h1

/-- **Gaussian integral from volume growth.** Let `r > 0`, `c > 0`, and let the balls around `x`
grow at most polynomially, `μ(B(x, (j + 1) r)) ≤ W (j + 1)^m` for all `j ∈ ℕ`. Then
`∫ e^(-c ρ(x, y)²/r²) dμ(y) ≤ S W` with `S = ∑_j (j + 1)^m e^(-c j²)`, which depends only on
`m` and `c` (finite by `summable_pow_mul_exp_neg_mul_sq`). The volume growth replaces doubling;
the proof is `MeasureTheory.lintegral_le_tsum_mul_measure_ball` with `b_j = e^(-c j²)` and
`ENNReal.ofReal_tsum_of_nonneg`. -/
theorem lintegral_exp_neg_sq_dist_le_of_ball_le (μ : Measure X) (x : X) {r c : ℝ}
    {m : ℕ} (hr : 0 < r) (hc : 0 < c) {W : ℝ≥0∞}
    (hW : ∀ j : ℕ, μ (ball x ((j + 1) * r)) ≤ W * ((j : ℝ≥0∞) + 1) ^ m) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (-c * (dist x y / r) ^ 2)) ∂μ ≤
      ENNReal.ofReal (∑' j : ℕ, ((j : ℝ) + 1) ^ m * Real.exp (-c * (j : ℝ) ^ 2)) * W := by
  have hS := summable_pow_mul_exp_neg_mul_sq m hc
  calc ∫⁻ y, ENNReal.ofReal (Real.exp (-c * (dist x y / r) ^ 2)) ∂μ
      ≤ ∑' j : ℕ, ENNReal.ofReal (Real.exp (-c * (j : ℝ) ^ 2)) * μ (ball x ((j + 1) * r)) :=
        lintegral_le_tsum_mul_measure_ball μ x hr fun j y h1 _ =>
          ENNReal.ofReal_le_ofReal (exp_neg_mul_div_sq_le_of_mul_le hc.le hr h1)
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (Real.exp (-c * (j : ℝ) ^ 2)) * (W * ((j : ℝ≥0∞) + 1) ^ m) := by
        gcongr with j; exact hW j
    _ = ∑' j : ℕ, ENNReal.ofReal (((j : ℝ) + 1) ^ m * Real.exp (-c * (j : ℝ) ^ 2)) * W := by
        congr 1; ext j
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one]
        ring
    _ = _ := by
        rw [ENNReal.tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hS]

/-- **Gaussian tail from volume growth.** Let `r > 0`, `0 ≤ c' < c`, `R ≥ 0`, and
`μ(B(x, (j + 1) r)) ≤ W (j + 1)^m` for all `j ∈ ℕ`. Then the integral of `e^(-c ρ(x, y)²/r²)`
over `ρ(x, y) ≥ R` is at most `e^(-c' R²/r²) S W` with `S = ∑_j (j + 1)^m e^(-(c - c') j²)`.
Split the Gaussian (`exp_neg_mul_div_sq_le_mul_of_le`) and apply
`MeasureTheory.lintegral_exp_neg_sq_dist_le_of_ball_le` at the rate `c - c'`; with `c' = c/2`
the factor is `e^(-c R²/(2r²))`. -/
theorem setLIntegral_compl_ball_exp_neg_sq_dist_le_of_ball_le (μ : Measure X) (x : X)
    {r c c' R : ℝ} {m : ℕ} (hr : 0 < r) (hc' : 0 ≤ c') (hcc' : c' < c) (hR : 0 ≤ R)
    {W : ℝ≥0∞} (hW : ∀ j : ℕ, μ (ball x ((j + 1) * r)) ≤ W * ((j : ℝ≥0∞) + 1) ^ m) :
    ∫⁻ y in (ball x R)ᶜ, ENNReal.ofReal (Real.exp (-c * (dist x y / r) ^ 2)) ∂μ ≤
      ENNReal.ofReal (Real.exp (-c' * (R / r) ^ 2) *
        ∑' j : ℕ, ((j : ℝ) + 1) ^ m * Real.exp (-(c - c') * (j : ℝ) ^ 2)) * W := by
  have hpt : ∀ y ∈ (ball x R)ᶜ, ENNReal.ofReal (Real.exp (-c * (dist x y / r) ^ 2)) ≤
      ENNReal.ofReal (Real.exp (-c' * (R / r) ^ 2)) *
        ENNReal.ofReal (Real.exp (-(c - c') * (dist x y / r) ^ 2)) := by
    intro y hy
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      (exp_neg_mul_div_sq_le_mul_of_le hc' hR (not_lt.1 (mt mem_ball'.2 hy)))
  calc ∫⁻ y in (ball x R)ᶜ, ENNReal.ofReal (Real.exp (-c * (dist x y / r) ^ 2)) ∂μ
      ≤ ∫⁻ y in (ball x R)ᶜ, ENNReal.ofReal (Real.exp (-c' * (R / r) ^ 2)) *
          ENNReal.ofReal (Real.exp (-(c - c') * (dist x y / r) ^ 2)) ∂μ :=
        setLIntegral_mono' measurableSet_ball.compl hpt
    _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (-c' * (R / r) ^ 2)) *
          ENNReal.ofReal (Real.exp (-(c - c') * (dist x y / r) ^ 2)) ∂μ :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (Real.exp (-c' * (R / r) ^ 2)) *
          ∫⁻ y, ENNReal.ofReal (Real.exp (-(c - c') * (dist x y / r) ^ 2)) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (-c' * (R / r) ^ 2)) * (ENNReal.ofReal
          (∑' j : ℕ, ((j : ℝ) + 1) ^ m * Real.exp (-(c - c') * (j : ℝ) ^ 2)) * W) := by
        gcongr
        exact lintegral_exp_neg_sq_dist_le_of_ball_le μ x hr (sub_pos.2 hcc') hW
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]

/-- **Gaussian integrals over the complement of a ball, multiplicative form.** Let `V ∈ (0, ∞)`,
`a ≥ 0`, `s > 0`, `0 ≤ b' < b`, `r ≥ 0`, let `F(y) V ≤ a e^(-b (ρ(x, y)/s)²)` for all `y`, and
`μ(B(x, (j + 1) s)) ≤ K V (j + 1)^m` for all `j ∈ ℕ`. Then
`∫_{ρ(x, y) ≥ r} F dμ ≤ a e^(-b' (r/s)²) S K` with `S = ∑_j (j + 1)^m e^(-(b - b') j²)`. Multiply
by `V`, apply `MeasureTheory.setLIntegral_compl_ball_exp_neg_sq_dist_le_of_ball_le` with
`W = K V`, and cancel `V` (Mathlib's `ENNReal.mul_le_mul_iff_left`). The volume `V` is that of a
ball (doubling) or a power of the radius (power volumes). -/
theorem setLIntegral_compl_ball_le_of_mul_le_exp (μ : Measure X) (x : X) {F : X → ℝ≥0∞}
    {V K : ℝ≥0∞} {a b b' s r : ℝ} {m : ℕ} (hV0 : V ≠ 0) (hVt : V ≠ ∞) (ha : 0 ≤ a) (hs : 0 < s)
    (hb' : 0 ≤ b') (hbb' : b' < b) (hr : 0 ≤ r)
    (hF : ∀ y, F y * V ≤ ENNReal.ofReal (a * Real.exp (-b * (dist x y / s) ^ 2)))
    (hW : ∀ j : ℕ, μ (ball x ((j + 1) * s)) ≤ K * V * ((j : ℝ≥0∞) + 1) ^ m) :
    ∫⁻ y in (ball x r)ᶜ, F y ∂μ ≤
      ENNReal.ofReal (a * (Real.exp (-b' * (r / s) ^ 2) *
        ∑' j : ℕ, ((j : ℝ) + 1) ^ m * Real.exp (-(b - b') * (j : ℝ) ^ 2))) * K := by
  refine (ENNReal.mul_le_mul_iff_left hV0 hVt).1 ?_
  calc (∫⁻ y in (ball x r)ᶜ, F y ∂μ) * V = ∫⁻ y in (ball x r)ᶜ, F y * V ∂μ :=
        (lintegral_mul_const' V F hVt).symm
    _ ≤ ∫⁻ y in (ball x r)ᶜ, ENNReal.ofReal a *
          ENNReal.ofReal (Real.exp (-b * (dist x y / s) ^ 2)) ∂μ :=
        lintegral_mono fun y => (hF y).trans_eq (ENNReal.ofReal_mul ha)
    _ = ENNReal.ofReal a *
          ∫⁻ y in (ball x r)ᶜ, ENNReal.ofReal (Real.exp (-b * (dist x y / s) ^ 2)) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal a * (ENNReal.ofReal (Real.exp (-b' * (r / s) ^ 2) *
          ∑' j : ℕ, ((j : ℝ) + 1) ^ m * Real.exp (-(b - b') * (j : ℝ) ^ 2)) * (K * V)) := by
        gcongr
        exact setLIntegral_compl_ball_exp_neg_sq_dist_le_of_ball_le μ x hs hb' hbb' hr hW
    _ = _ := by
        rw [ENNReal.ofReal_mul ha]
        ring

end Shells

namespace Measure

/-! ### Doubling measures -/

/-- **Doubling measure**: doubling the radius of an open ball multiplies its measure by at most
the constant `A`, independently of the ball: `μ(B(x, 2r)) ≤ A μ(B(x, r))` for every centre `x`
and every radius `r` (for `r ≤ 0` both balls are empty). This is the class
`MeasureTheory.Measure.IsDoubling` of the Carleson project, with the same field, used here as an
explicit hypothesis. For a finite measure `μ ≠ 0` the constant satisfies `A ≥ 1`
(`MeasureTheory.Measure.BallDoubling.one_le_of_isFiniteMeasure`). -/
structure BallDoubling (μ : Measure X) (A : ℝ≥0) : Prop where
  /-- Doubling the radius multiplies the measure of a ball by at most `A`. -/
  measure_ball_two_le_same : ∀ (x : X) (r : ℝ), μ (ball x (2 * r)) ≤ A * μ (ball x r)

namespace BallDoubling

variable {μ : Measure X} {A : ℝ≥0}

/-- **Iterated doubling**: `μ(B(x, 2^m r)) ≤ A^m μ(B(x, r))`, by induction on `m`. The lemma
`measure_ball_two_le_same_iterate` of the Carleson project. -/
theorem measure_ball_two_pow_mul_le (h : μ.BallDoubling A) (x : X) (r : ℝ) (m : ℕ) :
    μ (ball x (2 ^ m * r)) ≤ (A : ℝ≥0∞) ^ m * μ (ball x r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc μ (ball x (2 ^ (m + 1) * r)) = μ (ball x (2 * (2 ^ m * r))) := by
          rw [pow_succ', mul_assoc]
      _ ≤ A * μ (ball x (2 ^ m * r)) := h.measure_ball_two_le_same x _
      _ ≤ A * ((A : ℝ≥0∞) ^ m * μ (ball x r)) := by gcongr
      _ = (A : ℝ≥0∞) ^ (m + 1) * μ (ball x r) := by rw [pow_succ', mul_assoc]

/-- Dilation by a factor `0 ≤ γ ≤ 2^m` multiplies the measure of a ball by at most `A^m`:
`μ(B(x, γ r)) ≤ A^m μ(B(x, r))`. For `r < 0` the left ball is empty. -/
theorem measure_ball_mul_le_of_le_two_pow (h : μ.BallDoubling A) {γ : ℝ} {m : ℕ}
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ 2 ^ m) (x : X) (r : ℝ) :
    μ (ball x (γ * r)) ≤ (A : ℝ≥0∞) ^ m * μ (ball x r) := by
  rcases le_or_gt 0 r with hr | hr
  · calc μ (ball x (γ * r)) ≤ μ (ball x (2 ^ m * r)) :=
          measure_mono (ball_subset_ball (mul_le_mul_of_nonneg_right hγ hr))
      _ ≤ _ := h.measure_ball_two_pow_mul_le x r m
  · rw [ball_eq_empty.2 (mul_nonpos_of_nonneg_of_nonpos hγ0 hr.le), measure_empty]
    exact zero_le

/-- **Polynomial doubling**: if `A ≤ 2^n`, then `μ(B(x, γ r)) ≤ (2γ)^n μ(B(x, r))` for `γ ≥ 1`.
With `2^k ≤ γ < 2^(k + 1)` (`exists_nat_pow_near`), dilation by `γ` costs
`A^(k + 1) ≤ (2^(k + 1))^n ≤ (2γ)^n`. Coulhon–Kerkyacharian–Petrushev, (2.1). A bound of the
form `μ(B(x, γ r)) ≤ C γ^d μ(B(x, r))`, here with `C = 2^n` and `d = n`, is the hypothesis
`IsPolyDoublingMeasure` of PaperLib. -/
theorem measure_ball_mul_le (h : μ.BallDoubling A) {n : ℕ} (hA : A ≤ 2 ^ n) {γ : ℝ}
    (hγ : 1 ≤ γ) (x : X) (r : ℝ) :
    μ (ball x (γ * r)) ≤ ENNReal.ofReal ((2 * γ) ^ n) * μ (ball x r) := by
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near hγ one_lt_two
  refine (h.measure_ball_mul_le_of_le_two_pow (by linarith) hk'.le x r).trans ?_
  gcongr
  have hA' : (A : ℝ≥0∞) ≤ 2 ^ n := by exact_mod_cast hA
  calc (A : ℝ≥0∞) ^ (k + 1) ≤ ((2 : ℝ≥0∞) ^ n) ^ (k + 1) := by gcongr
    _ = ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ n) := by
        rw [← pow_mul, mul_comm, pow_mul, ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal ((2 * γ) ^ n) := by
        gcongr
        rw [pow_succ']
        linarith

/-- **Doubling with the dimension `log₂ A`**: if `A ≥ 1`, then
`μ(B(x, γ r)) ≤ A γ^D μ(B(x, r))` for `γ ≥ 1`, with `D = log₂ A`. With `2^k ≤ γ < 2^(k + 1)`,
`A^(k + 1) = A (2^k)^D ≤ A γ^D` (`Real.rpow_logb`). This gives the volume lower bound
`r^D ≲ μ(B(x, r))` and the local Weyl bound with exponent `D`. -/
theorem measure_ball_mul_le_rpow (h : μ.BallDoubling A) (hA : 1 ≤ A) {γ : ℝ} (hγ : 1 ≤ γ)
    (x : X) (r : ℝ) :
    μ (ball x (γ * r)) ≤ A * ENNReal.ofReal (γ ^ Real.logb 2 A) * μ (ball x r) := by
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near hγ one_lt_two
  refine (h.measure_ball_mul_le_of_le_two_pow (by linarith) hk'.le x r).trans ?_
  have hA0 : (0 : ℝ) < A := by exact_mod_cast zero_lt_one.trans_le hA
  have hpow : (A : ℝ) ^ k = ((2 : ℝ) ^ k) ^ Real.logb 2 A := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast 2 k, ← Real.rpow_mul zero_le_two, mul_comm,
      Real.rpow_mul zero_le_two, Real.rpow_logb zero_lt_two one_lt_two.ne' hA0]
  gcongr
  rw [pow_succ']
  gcongr
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow NNReal.zero_le_coe, hpow]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) hk
    (Real.logb_nonneg one_lt_two (by exact_mod_cast hA)))

/-- **Balls with different centres**: if `A ≤ 2^n`, then
`μ(B(x, r)) ≤ (2(1 + ρ(x, y)/r))^n μ(B(y, r))`, since `B(x, r) ⊆ B(y, r + ρ(x, y))`
(`Metric.ball_subset_ball'`) and `BallDoubling.measure_ball_mul_le` with
`γ = 1 + ρ(x, y)/r`. For `r ≤ 0` the left side is `0`. Coulhon–Kerkyacharian–Petrushev,
(2.2). -/
theorem measure_ball_le_of_dist (h : μ.BallDoubling A) {n : ℕ} (hA : A ≤ 2 ^ n) (x y : X)
    (r : ℝ) :
    μ (ball x r) ≤ ENNReal.ofReal ((2 * (1 + dist x y / r)) ^ n) * μ (ball y r) := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  have hγ : 1 ≤ 1 + dist x y / r := le_add_of_nonneg_right (div_nonneg dist_nonneg hr.le)
  calc μ (ball x r) ≤ μ (ball y ((1 + dist x y / r) * r)) := by
        refine measure_mono (ball_subset_ball' (le_of_eq ?_))
        field_simp
    _ ≤ _ := h.measure_ball_mul_le hA hγ y r

/-- `BallDoubling.measure_ball_mul_le` for a finite measure, with real volumes:
`μ(B(x, γ r)) ≤ (2γ)^n μ(B(x, r))` for `γ ≥ 1` and `A ≤ 2^n` (`ENNReal.toReal_mono`). -/
theorem measureReal_ball_mul_le (h : μ.BallDoubling A) [IsFiniteMeasure μ] {n : ℕ}
    (hA : A ≤ 2 ^ n) {γ : ℝ} (hγ : 1 ≤ γ) (x : X) (r : ℝ) :
    μ.real (ball x (γ * r)) ≤ (2 * γ) ^ n * μ.real (ball x r) := by
  have := ENNReal.toReal_mono (by finiteness) (h.measure_ball_mul_le hA hγ x r)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def,
    ← measureReal_def] at this

/-- `BallDoubling.measure_ball_le_of_dist` for a finite measure, with real volumes:
`μ(B(x, r)) ≤ (2(1 + ρ(x, y)/r))^n μ(B(y, r))` for `A ≤ 2^n` (`ENNReal.toReal_mono`). -/
theorem measureReal_ball_le_of_dist (h : μ.BallDoubling A) [IsFiniteMeasure μ] {n : ℕ}
    (hA : A ≤ 2 ^ n) (x y : X) (r : ℝ) :
    μ.real (ball x r) ≤ (2 * (1 + dist x y / r)) ^ n * μ.real (ball y r) := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  have := ENNReal.toReal_mono (by finiteness) (h.measure_ball_le_of_dist hA x y r)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def,
    ← measureReal_def] at this

/-- **Volume growth from doubling**: if `A ≤ 2^n`, then
`μ(B(x, (j + 1) r)) ≤ 2^n μ(B(x, r)) (j + 1)^n` for `j ∈ ℕ`, the hypothesis of the Gaussian
integrals `MeasureTheory.lintegral_exp_neg_sq_dist_le_of_ball_le` with `W = 2^n μ(B(x, r))`;
the case `γ = j + 1` of `BallDoubling.measure_ball_mul_le`. -/
theorem measure_ball_nat_succ_mul_le (h : μ.BallDoubling A) {n : ℕ} (hA : A ≤ 2 ^ n) (x : X)
    (r : ℝ) (j : ℕ) :
    μ (ball x ((j + 1) * r)) ≤ 2 ^ n * μ (ball x r) * ((j : ℝ≥0∞) + 1) ^ n := by
  refine (h.measure_ball_mul_le hA (γ := (j : ℝ) + 1) (by simp) x r).trans (le_of_eq ?_)
  rw [mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  ring

/-- **Positivity of balls**: for a doubling measure `μ ≠ 0`, every ball of positive radius has
positive measure. Otherwise `μ(B(x, 2^m r)) ≤ A^m · 0 = 0` for all `m`, and the balls
`B(x, k)`, `k ∈ ℕ`, cover `X` (`Metric.iUnion_ball_nat`, `MeasureTheory.measure_iUnion_null`).
The measure may be infinite. -/
theorem measure_ball_pos_of_ne_zero (h : μ.BallDoubling A) (hμ : μ ≠ 0) (x : X) {r : ℝ}
    (hr : 0 < r) : 0 < μ (ball x r) := by
  rw [pos_iff_ne_zero]
  intro h0
  apply hμ
  rw [← measure_univ_eq_zero, ← iUnion_ball_nat x]
  refine measure_iUnion_null fun k => le_antisymm ?_ zero_le
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((k : ℝ) / r) one_lt_two
  calc μ (ball x k) ≤ μ (ball x (2 ^ m * r)) :=
        measure_mono (ball_subset_ball ((div_le_iff₀ hr).1 hm.le))
    _ ≤ (A : ℝ≥0∞) ^ m * μ (ball x r) := h.measure_ball_two_pow_mul_le x r m
    _ = 0 := by rw [h0, mul_zero]

/-- A doubling measure `μ ≠ 0` charges every nonempty open set
(`MeasureTheory.Measure.IsOpenPosMeasure`): such a set contains a ball of positive radius
(`Metric.isOpen_iff`), which has positive measure by
`BallDoubling.measure_ball_pos_of_ne_zero`. The lemma `isOpenPosMeasure_of_isDoubling` of the
Carleson project. -/
theorem isOpenPosMeasure_of_ne_zero (h : μ.BallDoubling A) (hμ : μ ≠ 0) :
    μ.IsOpenPosMeasure where
  open_pos U hU hne := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
    exact ((h.measure_ball_pos_of_ne_zero hμ x hε).trans_le (measure_mono hεU)).ne'

/-- **The doubling constant from one ball**: if some ball has measure in `(0, ∞)`,
`0 < μ(B(x, r)) < ∞`, and `μ` is doubling with constant `A`, then `A ≥ 1`. The ball is nonempty,
so `r > 0` (`MeasureTheory.nonempty_of_measure_ne_zero`, `Metric.nonempty_ball`), and
`μ(B(x, r)) ≤ μ(B(x, 2r)) ≤ A μ(B(x, r))`; divide by `μ(B(x, r))`
(`ENNReal.mul_le_mul_iff_left`). -/
theorem one_le_of_measure_ball_ne_zero_of_ne_top (h : μ.BallDoubling A) {x : X} {r : ℝ}
    (h0 : μ (ball x r) ≠ 0) (htop : μ (ball x r) ≠ ∞) : 1 ≤ A := by
  have hr : 0 < r := nonempty_ball.1 (nonempty_of_measure_ne_zero h0)
  have hle : 1 * μ (ball x r) ≤ A * μ (ball x r) := by
    rw [one_mul]
    calc μ (ball x r) ≤ μ (ball x (2 * r)) := measure_mono (ball_subset_ball (by linarith))
      _ ≤ A * μ (ball x r) := h.measure_ball_two_le_same x r
  exact_mod_cast (ENNReal.mul_le_mul_iff_left h0 htop).1 hle

/-- **The doubling constant of a finite measure**: if `μ ≠ 0` is finite and doubling with
constant `A`, then `A ≥ 1`. A ball `B(x, 1)` has measure in `(0, ∞)`
(`BallDoubling.measure_ball_pos_of_ne_zero`), so
`BallDoubling.one_le_of_measure_ball_ne_zero_of_ne_top` applies. -/
theorem one_le_of_isFiniteMeasure (h : μ.BallDoubling A) [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    1 ≤ A := by
  have : NeZero μ := ⟨hμ⟩
  obtain ⟨x⟩ := nonempty_of_neZero μ
  exact h.one_le_of_measure_ball_ne_zero_of_ne_top
    (h.measure_ball_pos_of_ne_zero hμ x one_pos).ne' (measure_ne_top μ _)

variable [OpensMeasurableSpace X]

/-- **Far points, one step**: for `s = ρ(x, y)/2`, `(1 + A²) μ(B(x, s)) ≤ A² μ(X)`. The balls
`B(x, s)` and `B(y, s)` are disjoint (`Metric.ball_disjoint_ball`) and `B(x, s) ⊆ B(y, 4s)`
(`Metric.ball_subset_ball'`), so `μ(B(x, s)) ≤ A² μ(B(y, s))` and
`μ(B(x, s)) + μ(B(y, s)) ≤ μ(X)`. -/
theorem one_add_sq_mul_measure_ball_le (h : μ.BallDoubling A) (x y : X) :
    (1 + (A : ℝ≥0∞) ^ 2) * μ (ball x (dist x y / 2)) ≤ (A : ℝ≥0∞) ^ 2 * μ univ := by
  have hs : 0 ≤ dist x y / 2 := by positivity
  have hsub : ball x (dist x y / 2) ⊆ ball y (2 ^ 2 * (dist x y / 2)) :=
    ball_subset_ball' (by linarith)
  have hdisj : Disjoint (ball x (dist x y / 2)) (ball y (dist x y / 2)) :=
    ball_disjoint_ball (by linarith)
  have h1 : μ (ball x (dist x y / 2)) ≤ (A : ℝ≥0∞) ^ 2 * μ (ball y (dist x y / 2)) :=
    (measure_mono hsub).trans (h.measure_ball_two_pow_mul_le y _ 2)
  have h2 : μ (ball x (dist x y / 2)) + μ (ball y (dist x y / 2)) ≤ μ univ := by
    rw [← measure_union hdisj measurableSet_ball]
    exact measure_mono (subset_univ _)
  calc (1 + (A : ℝ≥0∞) ^ 2) * μ (ball x (dist x y / 2))
      = μ (ball x (dist x y / 2)) + (A : ℝ≥0∞) ^ 2 * μ (ball x (dist x y / 2)) := by ring
    _ ≤ (A : ℝ≥0∞) ^ 2 * μ (ball y (dist x y / 2)) +
          (A : ℝ≥0∞) ^ 2 * μ (ball x (dist x y / 2)) := by gcongr
    _ = (A : ℝ≥0∞) ^ 2 * (μ (ball x (dist x y / 2)) + μ (ball y (dist x y / 2))) := by ring
    _ ≤ (A : ℝ≥0∞) ^ 2 * μ univ := by gcongr

/-- **A finite doubling measure lives on a bounded space**: if `μ ≠ 0` is finite and doubling,
all distances are bounded by one constant `R`. Since `μ(B(x, k)) → μ(X) > 0`
(`Monotone.measure_iUnion`, `Metric.iUnion_ball_nat`), some `k` has
`A² μ(X) < (1 + A²) μ(B(x, k))`, and then `ρ(x, y) < 2k` for all `y` by
`BallDoubling.one_add_sq_mul_measure_ball_le`. Coulhon–Kerkyacharian–Petrushev,
Proposition 2.1(a). -/
theorem exists_forall_dist_lt (h : μ.BallDoubling A) [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    ∃ R : ℝ, ∀ x y : X, dist x y < R := by
  have : NeZero μ := ⟨hμ⟩
  obtain ⟨x⟩ := nonempty_of_neZero μ
  have hsup : (1 + (A : ℝ≥0∞) ^ 2) * μ univ =
      ⨆ k : ℕ, (1 + (A : ℝ≥0∞) ^ 2) * μ (ball x k) := by
    rw [← ENNReal.mul_iSup, ← Monotone.measure_iUnion, iUnion_ball_nat]
    exact fun k l hkl => ball_subset_ball (by exact_mod_cast hkl)
  have hlt : (A : ℝ≥0∞) ^ 2 * μ univ < (1 + (A : ℝ≥0∞) ^ 2) * μ univ := by
    rw [add_mul, one_mul, add_comm]
    exact ENNReal.lt_add_right (by finiteness) (by rwa [Ne, measure_univ_eq_zero])
  rw [hsup, lt_iSup_iff] at hlt
  obtain ⟨k, hk⟩ := hlt
  have hfar : ∀ y, dist x y < 2 * k := by
    intro y
    by_contra hy
    have hky : (k : ℝ) ≤ dist x y / 2 := by linarith [not_lt.1 hy]
    exact (h.one_add_sq_mul_measure_ball_le x y).not_gt (hk.trans_le (by gcongr))
  refine ⟨4 * k, fun y z => ?_⟩
  calc dist y z ≤ dist x y + dist x z := dist_triangle_left y z x
    _ < 2 * k + 2 * k := add_lt_add (hfar y) (hfar z)
    _ = 4 * k := by ring

/-- A finite doubling measure `μ ≠ 0` lives on a bounded space (`Bornology.BoundedSpace`), by
`BallDoubling.exists_forall_dist_lt` and `Metric.isBounded_iff`. -/
theorem boundedSpace_of_ne_zero (h : μ.BallDoubling A) [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    BoundedSpace X := by
  obtain ⟨R, hR⟩ := h.exists_forall_dist_lt hμ
  exact Bornology.isBounded_univ.1 (Metric.isBounded_iff.2 ⟨R, fun x _ y _ => (hR x y).le⟩)

/-- **Volume lower bound**: if `μ ≠ 0` is finite and doubling with constant `A`, there is
`c₁ > 0` with `c₁ r^D ≤ μ(B(x, r))` for all `x` and `0 < r ≤ 1`, where `D = log₂ A`. With
`R ≥ 1` bounding all distances (`BallDoubling.exists_forall_dist_lt`), `X = B(x, R)` and
`BallDoubling.measure_ball_mul_le_rpow` with `γ = R/r` give `μ(X) ≤ A (R/r)^D μ(B(x, r))`, so
`c₁ = μ(X)/(A R^D)` works. Coulhon–Kerkyacharian–Petrushev, (2.5). -/
theorem exists_mul_rpow_le_measureReal_ball (h : μ.BallDoubling A) [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (x : X) (r : ℝ), 0 < r → r ≤ 1 →
      c₁ * r ^ Real.logb 2 A ≤ μ.real (ball x r) := by
  have hA := h.one_le_of_isFiniteMeasure hμ
  have hA0 : (0 : ℝ) < A := by exact_mod_cast zero_lt_one.trans_le hA
  obtain ⟨R, hR⟩ := h.exists_forall_dist_lt hμ
  have hU : 0 < μ.real univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (by rwa [Ne, measure_univ_eq_zero]) (measure_ne_top μ _)
  have hR1 : (0 : ℝ) < max R 1 := lt_max_of_lt_right one_pos
  refine ⟨μ.real univ / (A * max R 1 ^ Real.logb 2 A), by positivity, fun x r hr hr1 => ?_⟩
  have hγ : 1 ≤ max R 1 / r := by
    rw [le_div_iff₀ hr, one_mul]; exact hr1.trans (le_max_right _ _)
  have key := h.measure_ball_mul_le_rpow hA hγ x r
  rw [div_mul_cancel₀ _ hr.ne', eq_univ_of_forall fun y =>
    mem_ball.2 ((hR y x).trans_le (le_max_left R 1))] at key
  have key' : μ.real univ ≤ A * (max R 1 / r) ^ Real.logb 2 A * μ.real (ball x r) := by
    have := ENNReal.toReal_mono (by finiteness) key
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.coe_toReal, ← measureReal_def, ← measureReal_def] at this
  rw [Real.div_rpow hR1.le hr.le] at key'
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc μ.real univ * r ^ Real.logb 2 A
      ≤ A * (max R 1 ^ Real.logb 2 A / r ^ Real.logb 2 A) * μ.real (ball x r) *
          r ^ Real.logb 2 A := by gcongr
    _ = μ.real (ball x r) * (A * max R 1 ^ Real.logb 2 A) := by
        field_simp

/-- **Gaussian integral under doubling**: if `A ≤ 2^n`, `r > 0` and `c > 0`, then
`∫ e^(-c ρ(x, y)²/r²) dμ(y) ≤ 2^n S μ(B(x, r))` with `S = ∑_j (j + 1)^n e^(-c j²)`.
`MeasureTheory.lintegral_exp_neg_sq_dist_le_of_ball_le` with `W = 2^n μ(B(x, r))`
(`BallDoubling.measure_ball_nat_succ_mul_le`). The statement is modelled on the shape of
PaperLib's `MeasureTheory.lintegral_poly_mul_exp_le`. -/
theorem lintegral_exp_neg_sq_dist_le (h : μ.BallDoubling A) {n : ℕ} (hA : A ≤ 2 ^ n) (x : X)
    {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (-c * (dist x y / r) ^ 2)) ∂μ ≤
      ENNReal.ofReal (2 ^ n * ∑' j : ℕ, ((j : ℝ) + 1) ^ n * Real.exp (-c * (j : ℝ) ^ 2)) *
        μ (ball x r) := by
  refine (lintegral_exp_neg_sq_dist_le_of_ball_le μ x hr hc
    (h.measure_ball_nat_succ_mul_le hA x r)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  ring

/-- **Gaussian tail under doubling**: if `A ≤ 2^n`, `r > 0`, `0 ≤ c' < c` and `R ≥ 0`, the
integral of `e^(-c ρ(x, y)²/r²)` over `ρ(x, y) ≥ R` is at most
`e^(-c' R²/r²) 2^n S μ(B(x, r))` with `S = ∑_j (j + 1)^n e^(-(c - c') j²)`.
`MeasureTheory.setLIntegral_compl_ball_exp_neg_sq_dist_le_of_ball_le` with
`W = 2^n μ(B(x, r))`. The statement is modelled on the shape of PaperLib's
`setLIntegral_compl_ball_exp_le`. -/
theorem setLIntegral_compl_ball_exp_neg_sq_dist_le (h : μ.BallDoubling A) {n : ℕ}
    (hA : A ≤ 2 ^ n) (x : X) {r c c' R : ℝ} (hr : 0 < r) (hc' : 0 ≤ c') (hcc' : c' < c)
    (hR : 0 ≤ R) :
    ∫⁻ y in (ball x R)ᶜ, ENNReal.ofReal (Real.exp (-c * (dist x y / r) ^ 2)) ∂μ ≤
      ENNReal.ofReal (Real.exp (-c' * (R / r) ^ 2) * (2 ^ n *
        ∑' j : ℕ, ((j : ℝ) + 1) ^ n * Real.exp (-(c - c') * (j : ℝ) ^ 2))) * μ (ball x r) := by
  refine (setLIntegral_compl_ball_exp_neg_sq_dist_le_of_ball_le μ x hr hc' hcc' hR
    (h.measure_ball_nat_succ_mul_le hA x r)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_mul (Real.exp_nonneg _),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  ring

end BallDoubling

end Measure

end MeasureTheory
