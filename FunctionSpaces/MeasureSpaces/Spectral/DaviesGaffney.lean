/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/
module

public import FunctionSpaces.MeasureSpaces.Spectral.HeatSemigroup
public import FunctionSpaces.Analysis.Complex.PhragmenLindelofGaussian
public import FunctionSpaces.Analysis.Lp.IndicatorOperator
public import FunctionSpaces.MeasureSpaces.Metric.BallDoubling

/-!
# Davies–Gaffney estimates and the tail bound of the heat kernel

Let `(e_i)` be a continuous spectral basis of `L_2(μ)` on a pseudo-metric space `M`, with
frequencies `ν`, heat semigroup `e^(-tL)` (`ContinuousSpectralBasis.heatSemigroup`) and heat
kernel `p_t(x, y)` (`ContinuousSpectralBasis.heatKernel`). Two estimates in `L_2` form are the
interface between the geometric hypotheses (doubling and Gaussian upper bounds of the heat kernel)
and the analytic core that proves the kernel bound of the smooth spectral multipliers:

* **the Davies–Gaffney estimate** (`ContinuousSpectralBasis.DaviesGaffney`): for `0 < t ≤ 1`,
  `f_1`, `f_2 ∈ L_2` vanishing outside sets `U_1`, `U_2` at distance at least `r`,
  `|⟨e^(-tL) f_1, f_2⟩| ≤ C e^(-c r²/t) ‖f_1‖ ‖f_2‖`;
* **the tail bound** (`ContinuousSpectralBasis.HeatTailBound`): for `0 < t ≤ 1`, `r ≥ 0` and
  `γ ≥ 1`, `μ(B(x, γ √t)) ∫_{ρ(x, a) ≥ r} |p_t(a, x)|² dμ(a) ≤ C γ^n e^(-c r²/t)`.

Both follow from a Gaussian upper bound of the heat kernel on a doubling space
(Coulhon–Kerkyacharian–Petrushev, J. Fourier Anal. Appl. 18 (2012), Section 2; Coulhon–Sikora,
Proc. Lond. Math. Soc. 96 (2008), Section 3). From them:

* **Davies–Gaffney in complex time**
  (`ContinuousSpectralBasis.DaviesGaffney.norm_heatForm_le_exp`): for `Re z > 0`,
  `|⟨e^(-zL) f_1, f_2⟩| ≤ e^(-c r² Re(1/z)) ‖f_1‖ ‖f_2‖`, with no constant in front, by the
  Phragmén–Lindelöf principle with Gaussian decay (`Complex.norm_le_mul_exp_neg_re_inv`,
  Coulhon–Sikora, Proposition 2.2).
* **One shell** (`ContinuousSpectralBasis.norm_indicatorLp_heatSemigroup_heatSection_le`): for
  `Re w = σ ∈ (0, 1]`, `R = |w|/√σ` and a set `S` in the shell `jR ≤ ρ(·, x) < (j + 1)R`,
  `μ(S) ‖1_S e^(-wL) p_σ(·, x)‖_2² ≤ 4 C₂ ((j + 1)|w|/σ)^n e^(-c' j²)` with `c' = min(c₁, c₂)/4`,
  where `c₁` is the rate of the Davies–Gaffney estimate and `C₂`, `c₂` are the constants of the
  tail bound. The section is split at the ball `B(x, jR/2)`: the inner part by Davies–Gaffney in
  complex time, where `(jR/2)² Re(1/w) = j²/4` (`Complex.mul_norm_div_sqrt_re_sq_mul_re_inv`),
  the outer part by the tail bound.
* **The `L_1` bound** (`ContinuousSpectralBasis.lintegral_enorm_heatSemigroup_heatSection_le`):
  `∫ |e^(-wL) p_σ(·, x)| dμ ≤ K (|w|/σ)^n` for `0 < σ ≤ 1`, `Re w = σ` and every `x`, by the
  Cauchy–Schwarz inequality on each shell and the summation of the Gaussian factors.

No doubling hypothesis enters here: the volumes of the balls sit inside the tail bound.
-/

@[expose] public section

open MeasureTheory Metric
open scoped ENNReal InnerProductSpace

/-! ### Cut-offs in `L_2` -/

namespace Rd

section Cutoff

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- `‖1_s g‖_p ≤ ‖g‖_p` (`Rd.norm_toLp_indicator_le`). -/
theorem norm_indicatorLp_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : Set α} (hs : MeasurableSet s)
    (g : Lp ℂ p μ) : ‖indicatorLp hs g‖ ≤ ‖g‖ :=
  norm_toLp_indicator_le hs g

/-- **Cutting into a set and its complement**: `1_s g + 1_{sᶜ} g = g` (Mathlib's
`Set.indicator_self_add_compl_apply`). -/
theorem indicatorLp_add_indicatorLp_compl {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : Set α}
    (hs : MeasurableSet s) (g : Lp ℂ p μ) : indicatorLp hs g + indicatorLp hs.compl g = g := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (indicatorLp hs g) (indicatorLp hs.compl g),
    indicatorLp_apply_ae hs g, indicatorLp_apply_ae hs.compl g] with y h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3, Set.indicator_self_add_compl_apply]

/-- Cutting off the second factor of an inner product whose first factor is already cut off:
`⟨1_V g, 1_V h⟩ = ⟨1_V g, h⟩` in `L_2(μ)` (Mathlib's `MeasureTheory.L2.inner_def`,
`Rd.indicatorLp_apply_ae`). -/
theorem inner_indicatorLp_indicatorLp_right {V : Set α} (hV : MeasurableSet V)
    (g h : Lp ℂ 2 μ) :
    ⟪indicatorLp hV g, indicatorLp hV h⟫_ℂ = ⟪indicatorLp hV g, h⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [indicatorLp_apply_ae hV g, indicatorLp_apply_ae hV h] with a h1 h2
  rw [h1, h2]
  by_cases ha : a ∈ V
  · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha]
  · rw [Set.indicator_of_notMem ha, inner_zero_left, inner_zero_left]

/-- **The cut-off is an orthogonal projection**: `|⟨1_s g, g⟩| = ‖1_s g‖²` in `L_2`, since
`⟨1_s g, g⟩ = ⟨1_s g, 1_s g⟩` (`Rd.inner_indicatorLp_indicatorLp_right`, Mathlib's
`inner_self_eq_norm_sq_to_K`). -/
theorem norm_inner_indicatorLp_self {s : Set α} (hs : MeasurableSet s) (g : Lp ℂ 2 μ) :
    ‖⟪indicatorLp hs g, g⟫_ℂ‖ = ‖indicatorLp hs g‖ ^ 2 := by
  rw [← inner_indicatorLp_indicatorLp_right hs g g, inner_self_eq_norm_sq_to_K, norm_pow,
    RCLike.norm_ofReal, abs_norm]

/-- **Cauchy–Schwarz on a set**: `∫_s |g| dμ ≤ μ(s)^(1/2) ‖1_s g‖_2` for `g ∈ L_2` and a finite
measure (Mathlib's `MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ` for the restricted
measure). -/
theorem setLIntegral_enorm_le_sqrt_mul_norm_indicatorLp [IsFiniteMeasure μ] {s : Set α}
    (hs : MeasurableSet s) (g : Lp ℂ 2 μ) :
    ∫⁻ y in s, ‖g y‖ₑ ∂μ ≤ ENNReal.ofReal (√(μ.real s) * ‖indicatorLp hs g‖) := by
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict s) (p := 1) (q := 2)
    one_le_two (Lp.aestronglyMeasurable g).restrict
  have he : 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g).restrict,
    ← eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
    ← eLpNorm_congr_ae (indicatorLp_apply_ae hs g), ← Lp.eNorm_def, Measure.restrict_apply_univ,
    he] at h1
  refine h1.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_comm, ofReal_norm, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by norm_num), ofReal_measureReal]

/-- The cut-off to the complement of the ball of radius `0` is the identity, since that ball is
empty (Mathlib's `Metric.ball_zero`). -/
theorem indicatorLp_compl_ball_zero {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ν : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : X)
    (g : Lp ℂ p ν) : indicatorLp (measurableSet_ball (x := x) (ε := 0)).compl g = g := by
  refine Lp.ext ?_
  filter_upwards [indicatorLp_apply_ae (measurableSet_ball (x := x) (ε := 0)).compl g] with y hy
  rw [hy, Metric.ball_zero, Set.compl_empty, Set.indicator_univ]

end Cutoff

end Rd

/-! ### Two inequalities for the shells -/

/-- **Combining two estimates on a shell**: if `0 ≤ m ≤ V`, `0 ≤ v ≤ a + b`, `V a² ≤ E₁` and
`V b² ≤ E₂`, then `m v² ≤ 2 (E₁ + E₂)`, since `(a + b)² ≤ 2 (a² + b²)` (Mathlib's `add_sq_le`). -/
theorem mul_sq_le_two_mul_add_of_le_add {m V v a b E₁ E₂ : ℝ} (hm : 0 ≤ m) (hmV : m ≤ V)
    (hv : 0 ≤ v) (hvab : v ≤ a + b) (h₁ : V * a ^ 2 ≤ E₁) (h₂ : V * b ^ 2 ≤ E₂) :
    m * v ^ 2 ≤ 2 * (E₁ + E₂) := by
  have hv2 : v ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := (pow_le_pow_left₀ hv hvab 2).trans add_sq_le
  calc m * v ^ 2 ≤ V * (2 * (a ^ 2 + b ^ 2)) := mul_le_mul hmV hv2 (sq_nonneg v) (hm.trans hmV)
    _ = 2 * (V * a ^ 2 + V * b ^ 2) := by ring
    _ ≤ 2 * (E₁ + E₂) := by linarith

/-- **The Gaussian factors of the two parts of a shell** are bounded with the rate
`min(c₁, c₂)/4`: `2 (K e^(-c₁ (u/2)²) + K e^(-c₂ (u/2)²)) ≤ 4 K e^(-(min(c₁, c₂)/4) u²)` for
`K ≥ 0` (Mathlib's `Real.exp_le_exp`). -/
theorem two_mul_add_exp_le_four_mul_exp_min {K c₁ c₂ : ℝ} (hK : 0 ≤ K) (u : ℝ) :
    2 * (K * Real.exp (-c₁ * (u / 2) ^ 2) + K * Real.exp (-c₂ * (u / 2) ^ 2)) ≤
      4 * K * Real.exp (-(min c₁ c₂ / 4) * u ^ 2) := by
  have e₁ : Real.exp (-c₁ * (u / 2) ^ 2) ≤ Real.exp (-(min c₁ c₂ / 4) * u ^ 2) :=
    Real.exp_le_exp.2 (by nlinarith [min_le_left c₁ c₂, sq_nonneg u])
  have e₂ : Real.exp (-c₂ * (u / 2) ^ 2) ≤ Real.exp (-(min c₁ c₂ / 4) * u ^ 2) :=
    Real.exp_le_exp.2 (by nlinarith [min_le_right c₁ c₂, sq_nonneg u])
  nlinarith [mul_le_mul_of_nonneg_left e₁ hK, mul_le_mul_of_nonneg_left e₂ hK]

namespace ContinuousSpectralBasis

variable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [BorelSpace M]
variable {ι : Type*} {μ : Measure M} [IsFiniteMeasure μ] (B : ContinuousSpectralBasis ι μ)

/-- The **Davies–Gaffney estimate** with constants `C` and `c > 0`: for every time `0 < t ≤ 1`,
measurable sets `U`, `V` at distance at least `r ≥ 0` (every `a ∈ U` and `b ∈ V` have
`r ≤ ρ(a, b)`), and `f`, `g ∈ L_2(μ)`,

`|⟨e^(-tL) 1_U f, 1_V g⟩| ≤ C e^(-c r²/t) ‖f‖ ‖g‖`,

written with the heat form (`ContinuousSpectralBasis.heatForm`) and the multiplication by an
indicator (`Rd.indicatorLp`). A hypothesis on the basis and the frequencies; it follows from a
Gaussian upper bound of the heat kernel on a doubling space by Schur's test, and from a local
Dirichlet form by the argument of Davies and Gaffney (Coulhon–Sikora, (3.2), with `C = 1`,
`c = 1/4` and all times `t > 0`). -/
structure DaviesGaffney (ν : ι → ℝ) (C c : ℝ) : Prop where
  /-- The Gaussian rate is positive. -/
  pos : 0 < c
  /-- `|⟨e^(-tL) 1_U f, 1_V g⟩| ≤ C e^(-c r²/t) ‖f‖ ‖g‖` for `0 < t ≤ 1` and sets `U`, `V` at
  distance at least `r ≥ 0`. -/
  le : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ {U V : Set M} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (r : ℝ), 0 ≤ r → (∀ a ∈ U, ∀ b ∈ V, r ≤ dist a b) → ∀ f g : Lp ℂ 2 μ,
    ‖B.heatForm ν t (Rd.indicatorLp hU f) (Rd.indicatorLp hV g)‖ ≤
      C * Real.exp (-c * r ^ 2 / t) * (‖f‖ * ‖g‖)

/-- The **tail bound of the heat kernel** of order `n` with constants `C` and `c > 0`: for every
time `0 < t ≤ 1`, point `x`, radius `r ≥ 0` and dilation `γ ≥ 1`,

`μ(B(x, γ √t)) ‖1_{B(x, r)ᶜ} p_t(·, x)‖_2² ≤ C γ^n e^(-c r²/t)`,

with the section `p_t(·, x)` of the heat kernel in `L_2` (`ContinuousSpectralBasis.heatSection`)
and the multiplication by the indicator of the complement of the open ball (`Rd.indicatorLp`).
Under the heat trace bound at `t` the section is the function `y ↦ p_t(y, x)`
(`ContinuousSpectralBasis.coeFn_heatSection`), so the norm is
`(∫_{ρ(x, a) ≥ r} |p_t(a, x)|² dμ(a))^(1/2)`; the kernel bound from the tail bound assumes the
heat trace bound. The volume factor on the left with `γ ≥ 1` absorbs the volumes of larger balls. A
hypothesis on the basis and the frequencies; it follows from a Gaussian upper bound of the heat
kernel on a doubling space with constant `A ≤ 2^n`. -/
structure HeatTailBound (ν : ι → ℝ) (n : ℕ) (C c : ℝ) : Prop where
  /-- The Gaussian rate is positive. -/
  pos : 0 < c
  /-- `μ(B(x, γ √t)) ‖1_{B(x, r)ᶜ} p_t(·, x)‖_2² ≤ C γ^n e^(-c r²/t)` for `0 < t ≤ 1`, `r ≥ 0`
  and `γ ≥ 1`. -/
  le : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ (x : M) (r γ : ℝ), 0 ≤ r → 1 ≤ γ →
    μ.real (ball x (γ * √t)) *
        ‖Rd.indicatorLp (measurableSet_ball (x := x) (ε := r)).compl (B.heatSection ν t x)‖ ^ 2 ≤
      C * γ ^ n * Real.exp (-c * r ^ 2 / t)

variable {B} {ν : ι → ℝ} {n : ℕ} {C c C₁ c₁ C₂ c₂ : ℝ}

/-! ### The Davies–Gaffney estimate in complex time -/

/-- **The Davies–Gaffney estimate in complex time**: under the Davies–Gaffney estimate with
constants `C`, `c`, for `Re z > 0`, measurable sets `U`, `V` at distance at least `r ≥ 0` and
`f`, `g ∈ L_2`,

`|⟨e^(-zL) 1_U f, 1_V g⟩| ≤ e^(-c r² Re(1/z)) ‖f‖ ‖g‖`,

with no constant in front. The heat form is holomorphic in `Re z > 0` and bounded by `‖f‖ ‖g‖`
(`ContinuousSpectralBasis.differentiableOn_heatForm`, `ContinuousSpectralBasis.norm_heatForm_le`),
and decays like `C ‖f‖ ‖g‖ e^(-c r²/t)` at real times `0 < t ≤ 1`; the Phragmén–Lindelöf
principle with Gaussian decay (`Complex.norm_le_mul_exp_neg_re_inv`, with `γ = c r²`) applies
(Coulhon–Sikora, Proposition 2.2). -/
theorem DaviesGaffney.norm_heatForm_le_exp (hDG : B.DaviesGaffney ν C c) {z : ℂ}
    (hz : 0 < z.re) {U V : Set M} (hU : MeasurableSet U) (hV : MeasurableSet V) {r : ℝ}
    (hr : 0 ≤ r) (hUV : ∀ a ∈ U, ∀ b ∈ V, r ≤ dist a b) (f g : Lp ℂ 2 μ) :
    ‖B.heatForm ν z (Rd.indicatorLp hU f) (Rd.indicatorLp hV g)‖ ≤
      Real.exp (-c * r ^ 2 * (z⁻¹).re) * (‖f‖ * ‖g‖) := by
  have hbd : ∀ z : ℂ, 0 < z.re →
      ‖B.heatForm ν z (Rd.indicatorLp hU f) (Rd.indicatorLp hV g)‖ ≤ ‖f‖ * ‖g‖ := fun z hz =>
    (B.norm_heatForm_le ν hz.le _ _).trans (mul_le_mul (Rd.norm_indicatorLp_le hU f)
      (Rd.norm_indicatorLp_le hV g) (norm_nonneg _) (norm_nonneg _))
  have hA : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖B.heatForm ν t (Rd.indicatorLp hU f) (Rd.indicatorLp hV g)‖ ≤
        C * (‖f‖ * ‖g‖) * Real.exp (-(c * r ^ 2) / t) := fun t ht ht1 => by
    refine (hDG.le t ht ht1 hU hV r hr hUV f g).trans (le_of_eq ?_)
    rw [show -(c * r ^ 2) / t = -c * r ^ 2 / t by ring]
    ring
  have h := Complex.norm_le_mul_exp_neg_re_inv
    (F := fun z => B.heatForm ν z (Rd.indicatorLp hU f) (Rd.indicatorLp hV g))
    (mul_nonneg hDG.pos.le (sq_nonneg r)) (B.differentiableOn_heatForm ν _ _) hbd hA hz
  refine h.trans (le_of_eq ?_)
  rw [mul_comm, show -(c * r ^ 2) * (z⁻¹).re = -c * r ^ 2 * (z⁻¹).re by ring]

/-- **Separated cut-offs of the semigroup in complex time**: under the Davies–Gaffney estimate,
for `Re w > 0`, measurable sets `U`, `V` at distance at least `r ≥ 0` and `f ∈ L_2`,
`‖1_V e^(-wL) 1_U f‖² ≤ e^(-c r² Re(1/w)) ‖f‖²`. With `Φ = e^(-wL) 1_U f`,
`‖1_V Φ‖² = |⟨1_V Φ, Φ⟩|` (`Rd.norm_inner_indicatorLp_self`) is the heat form of `1_U f` and
`1_V Φ` (`ContinuousSpectralBasis.inner_heatSemigroup`), which
`ContinuousSpectralBasis.DaviesGaffney.norm_heatForm_le_exp` bounds; `‖Φ‖ ≤ ‖f‖`. -/
theorem DaviesGaffney.norm_sq_indicatorLp_heatSemigroup_indicatorLp_le
    (hDG : B.DaviesGaffney ν C c) {w : ℂ} (hw : 0 < w.re) {U V : Set M}
    (hU : MeasurableSet U) (hV : MeasurableSet V) {r : ℝ} (hr : 0 ≤ r)
    (hUV : ∀ a ∈ U, ∀ b ∈ V, r ≤ dist a b) (f : Lp ℂ 2 μ) :
    ‖Rd.indicatorLp hV (B.heatSemigroup ν w hw.le (Rd.indicatorLp hU f))‖ ^ 2 ≤
      Real.exp (-c * r ^ 2 * (w⁻¹).re) * ‖f‖ ^ 2 := by
  have hΦ : ‖B.heatSemigroup ν w hw.le (Rd.indicatorLp hU f)‖ ≤ ‖f‖ :=
    ((B.heatSemigroup ν w hw.le).le_of_opNorm_le (B.norm_heatSemigroup_le_one ν hw.le) _).trans
      (by rw [one_mul]; exact Rd.norm_indicatorLp_le hU f)
  rw [← Rd.norm_inner_indicatorLp_self hV, B.inner_heatSemigroup ν hw.le]
  calc _ ≤ Real.exp (-c * r ^ 2 * (w⁻¹).re) *
          (‖f‖ * ‖B.heatSemigroup ν w hw.le (Rd.indicatorLp hU f)‖) :=
        hDG.norm_heatForm_le_exp hw hU hV hr hUV f _
    _ ≤ Real.exp (-c * r ^ 2 * (w⁻¹).re) * (‖f‖ * ‖f‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΦ (norm_nonneg _))
          (Real.exp_pos _).le
    _ = Real.exp (-c * r ^ 2 * (w⁻¹).re) * ‖f‖ ^ 2 := by ring

/-! ### Consequences of the tail bound -/

/-- The constant of the tail bound is nonnegative (the bound at `t = 1`, `r = 0`, `γ = 1`). -/
theorem HeatTailBound.zero_le_const (hT : B.HeatTailBound ν n C c) (x : M) : 0 ≤ C := by
  have h := hT.le 1 one_pos le_rfl x 0 1 le_rfl le_rfl
  have h0 : 0 ≤ μ.real (ball x (1 * √1)) *
      ‖Rd.indicatorLp (measurableSet_ball (x := x) (ε := 0)).compl (B.heatSection ν 1 x)‖ ^ 2 :=
    mul_nonneg measureReal_nonneg (sq_nonneg _)
  simpa using h0.trans h

/-- **The norm of the section** from the tail bound at radius `0`:
`μ(B(x, γ √t)) ‖p_t(·, x)‖_2² ≤ C γ^n` for `0 < t ≤ 1` and `γ ≥ 1`
(`Rd.indicatorLp_compl_ball_zero`). -/
theorem HeatTailBound.measureReal_mul_norm_sq_heatSection_le (hT : B.HeatTailBound ν n C c)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (x : M) {γ : ℝ} (hγ : 1 ≤ γ) :
    μ.real (ball x (γ * √t)) * ‖B.heatSection ν t x‖ ^ 2 ≤ C * γ ^ n := by
  have h := hT.le t ht ht1 x 0 γ le_rfl hγ
  rwa [Rd.indicatorLp_compl_ball_zero, zero_pow two_ne_zero, mul_zero, zero_div, Real.exp_zero,
    mul_one] at h

/-- **The far part on a shell**: for `Re w = σ ∈ (0, 1]`, `R = |w|/√σ`, `γ ≥ 1` and `j ∈ ℕ`,
`μ(B(x, γ √σ)) ‖1_{B(x, jR/2)ᶜ} p_σ(·, x)‖_2² ≤ C γ^n e^(-c j²/4)`, from the tail bound at
radius `jR/2`, since `(jR/2)²/σ ≥ j²/4` (`Complex.sq_le_mul_norm_div_sqrt_re_sq_div_re`). -/
theorem HeatTailBound.measureReal_mul_norm_sq_indicatorLp_compl_ball_le
    (hT : B.HeatTailBound ν n C c) {w : ℂ} (hσ0 : 0 < w.re) (hσ1 : w.re ≤ 1) (x : M) (j : ℕ)
    {γ : ℝ} (hγ : 1 ≤ γ) :
    μ.real (ball x (γ * √w.re)) * ‖Rd.indicatorLp
        (measurableSet_ball (x := x) (ε := (j : ℝ) / 2 * (‖w‖ / √w.re))).compl
        (B.heatSection ν w.re x)‖ ^ 2 ≤ C * γ ^ n * Real.exp (-c * ((j : ℝ) / 2) ^ 2) := by
  have hC := hT.zero_le_const x
  refine (hT.le w.re hσ0 hσ1 x _ γ (by positivity) hγ).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonpos_left (Complex.sq_le_mul_norm_div_sqrt_re_sq_div_re hσ0 _)
    (neg_nonpos.2 hT.pos.le)

/-! ### One shell and the `L_1` bound -/

/-- **The semigroup applied to the section, on one shell** (Coulhon–Kerkyacharian–Petrushev,
Section 3, in `L_2` form): let `Re w = σ ∈ (0, 1]`, `R = |w|/√σ`, `j ∈ ℕ` and `S` a measurable set
with `jR ≤ ρ(y, x) < (j + 1)R` on `S`. Under the Davies–Gaffney estimate with rate `c₁` and the
tail bound of order `n` with constants `C₂`, `c₂`,

`μ(S) ‖1_S e^(-wL) p_σ(·, x)‖_2² ≤ 4 C₂ ((j + 1)|w|/σ)^n e^(-(min(c₁, c₂)/4) j²)`.

Split `p_σ(·, x)` at the ball `B(x, jR/2)`, at distance `≥ jR/2` from `S`. The inner part gives
`e^(-c₁ (jR/2)² Re(1/w)) ‖p_σ(·, x)‖² = e^(-c₁ j²/4) ‖p_σ(·, x)‖²`
(`ContinuousSpectralBasis.DaviesGaffney.norm_sq_indicatorLp_heatSemigroup_indicatorLp_le`,
`Complex.mul_norm_div_sqrt_re_sq_mul_re_inv`), the outer part the tail bound
(`ContinuousSpectralBasis.HeatTailBound.measureReal_mul_norm_sq_indicatorLp_compl_ball_le`), and
the volume `μ(S) ≤ μ(B(x, γ √σ))` with `γ = (j + 1)|w|/σ ≥ 1` is absorbed by the tail bound. -/
theorem norm_indicatorLp_heatSemigroup_heatSection_le (hDG : B.DaviesGaffney ν C₁ c₁)
    (hT : B.HeatTailBound ν n C₂ c₂) {w : ℂ} (hσ0 : 0 < w.re) (hσ1 : w.re ≤ 1)
    (x : M) (j : ℕ) {S : Set M} (hS : MeasurableSet S)
    (hS1 : S ⊆ ball x (((j : ℝ) + 1) * (‖w‖ / √w.re)))
    (hS2 : ∀ y ∈ S, (j : ℝ) * (‖w‖ / √w.re) ≤ dist y x) :
    μ.real S * ‖Rd.indicatorLp hS (B.heatSemigroup ν w hσ0.le (B.heatSection ν w.re x))‖ ^ 2 ≤
      4 * C₂ * (((j : ℝ) + 1) * ‖w‖ / w.re) ^ n *
        Real.exp (-(min c₁ c₂ / 4) * (j : ℝ) ^ 2) := by
  obtain ⟨γ, hγd⟩ : ∃ γ, γ = ((j : ℝ) + 1) * ‖w‖ / w.re := ⟨_, rfl⟩
  rw [← hγd]
  have hγ : 1 ≤ γ := hγd ▸ Complex.one_le_mul_norm_div_re hσ0 (by simp)
  have hball : ((j : ℝ) + 1) * (‖w‖ / √w.re) = γ * √w.re := by
    rw [hγd]; exact Complex.mul_norm_div_sqrt_re_eq hσ0 _
  have hC₂ := hT.zero_le_const x
  have hU := measurableSet_ball (x := x) (ε := (j : ℝ) / 2 * (‖w‖ / √w.re))
  set p := B.heatSection ν w.re x with hp
  have hsplit : Rd.indicatorLp hS (B.heatSemigroup ν w hσ0.le p) =
      Rd.indicatorLp hS (B.heatSemigroup ν w hσ0.le (Rd.indicatorLp hU p)) +
        Rd.indicatorLp hS (B.heatSemigroup ν w hσ0.le (Rd.indicatorLp hU.compl p)) := by
    conv_lhs => rw [← Rd.indicatorLp_add_indicatorLp_compl hU p]
    rw [map_add, map_add]
  have hUS : ∀ a ∈ ball x ((j : ℝ) / 2 * (‖w‖ / √w.re)), ∀ b ∈ S,
      (j : ℝ) / 2 * (‖w‖ / √w.re) ≤ dist a b := fun a ha b hb => by
    linarith [dist_triangle b a x, dist_comm a b, mem_ball.1 ha, hS2 b hb]
  have hnear := hDG.norm_sq_indicatorLp_heatSemigroup_indicatorLp_le hσ0 hU hS
    (by positivity) hUS p
  have hexp : -c₁ * ((j : ℝ) / 2 * (‖w‖ / √w.re)) ^ 2 * (w⁻¹).re = -c₁ * ((j : ℝ) / 2) ^ 2 := by
    rw [mul_assoc, Complex.mul_norm_div_sqrt_re_sq_mul_re_inv hσ0]
  rw [hexp] at hnear
  have hfar : ‖Rd.indicatorLp hS (B.heatSemigroup ν w hσ0.le (Rd.indicatorLp hU.compl p))‖ ≤
      ‖Rd.indicatorLp hU.compl p‖ :=
    (Rd.norm_indicatorLp_le hS _).trans (((B.heatSemigroup ν w hσ0.le).le_of_opNorm_le
      (B.norm_heatSemigroup_le_one ν hσ0.le) _).trans (by rw [one_mul]))
  have hP2 := hT.measureReal_mul_norm_sq_indicatorLp_compl_ball_le hσ0 hσ1 x j hγ
  have hpn := hT.measureReal_mul_norm_sq_heatSection_le hσ0 hσ1 x hγ
  have hsum : ‖Rd.indicatorLp hS (B.heatSemigroup ν w hσ0.le p)‖ ≤
      ‖Rd.indicatorLp hS (B.heatSemigroup ν w hσ0.le (Rd.indicatorLp hU p))‖ +
        ‖Rd.indicatorLp hS (B.heatSemigroup ν w hσ0.le (Rd.indicatorLp hU.compl p))‖ := by
    rw [hsplit]
    exact norm_add_le _ _
  have hmV : μ.real S ≤ μ.real (ball x (γ * √w.re)) :=
    measureReal_mono (hS1.trans (by rw [hball]))
  have h₁ : μ.real (ball x (γ * √w.re)) *
      ‖Rd.indicatorLp hS (B.heatSemigroup ν w hσ0.le (Rd.indicatorLp hU p))‖ ^ 2 ≤
        C₂ * γ ^ n * Real.exp (-c₁ * ((j : ℝ) / 2) ^ 2) :=
    calc _ ≤ μ.real (ball x (γ * √w.re)) * (Real.exp (-c₁ * ((j : ℝ) / 2) ^ 2) * ‖p‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnear measureReal_nonneg
      _ = Real.exp (-c₁ * ((j : ℝ) / 2) ^ 2) * (μ.real (ball x (γ * √w.re)) * ‖p‖ ^ 2) := by
          ring
      _ ≤ Real.exp (-c₁ * ((j : ℝ) / 2) ^ 2) * (C₂ * γ ^ n) :=
          mul_le_mul_of_nonneg_left hpn (Real.exp_pos _).le
      _ = C₂ * γ ^ n * Real.exp (-c₁ * ((j : ℝ) / 2) ^ 2) := by ring
  have h₂ : μ.real (ball x (γ * √w.re)) *
      ‖Rd.indicatorLp hS (B.heatSemigroup ν w hσ0.le (Rd.indicatorLp hU.compl p))‖ ^ 2 ≤
        C₂ * γ ^ n * Real.exp (-c₂ * ((j : ℝ) / 2) ^ 2) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hfar 2)
      measureReal_nonneg).trans hP2
  have hK : 0 ≤ C₂ * γ ^ n := mul_nonneg hC₂ (pow_nonneg (zero_le_one.trans hγ) n)
  calc _ ≤ 2 * (C₂ * γ ^ n * Real.exp (-c₁ * ((j : ℝ) / 2) ^ 2) +
        C₂ * γ ^ n * Real.exp (-c₂ * ((j : ℝ) / 2) ^ 2)) :=
        mul_sq_le_two_mul_add_of_le_add measureReal_nonneg hmV (norm_nonneg _) hsum h₁ h₂
    _ ≤ 4 * (C₂ * γ ^ n) * Real.exp (-(min c₁ c₂ / 4) * (j : ℝ) ^ 2) :=
        two_mul_add_exp_le_four_mul_exp_min hK (j : ℝ)
    _ = 4 * C₂ * γ ^ n * Real.exp (-(min c₁ c₂ / 4) * (j : ℝ) ^ 2) := by ring

/-- **The semigroup applied to the section, integrated over one shell**: under the hypotheses of
`ContinuousSpectralBasis.norm_indicatorLp_heatSemigroup_heatSection_le`,
`∫_S |e^(-wL) p_σ(·, x)| dμ ≤ 2 √C₂ ((j + 1)|w|/σ)^n e^(-(min(c₁, c₂)/8) j²)`, by the
Cauchy–Schwarz inequality on `S` (`Rd.setLIntegral_enorm_le_sqrt_mul_norm_indicatorLp`). -/
theorem setLIntegral_enorm_heatSemigroup_heatSection_le (hDG : B.DaviesGaffney ν C₁ c₁)
    (hT : B.HeatTailBound ν n C₂ c₂) {w : ℂ} (hσ0 : 0 < w.re) (hσ1 : w.re ≤ 1)
    (x : M) (j : ℕ) {S : Set M} (hS : MeasurableSet S)
    (hS1 : S ⊆ ball x (((j : ℝ) + 1) * (‖w‖ / √w.re)))
    (hS2 : ∀ y ∈ S, (j : ℝ) * (‖w‖ / √w.re) ≤ dist y x) :
    ∫⁻ y in S, ‖B.heatSemigroup ν w hσ0.le (B.heatSection ν w.re x) y‖ₑ ∂μ ≤
      ENNReal.ofReal (2 * √C₂ * (((j : ℝ) + 1) * ‖w‖ / w.re) ^ n *
        Real.exp (-(min c₁ c₂ / 8) * (j : ℝ) ^ 2)) := by
  refine (Rd.setLIntegral_enorm_le_sqrt_mul_norm_indicatorLp hS _).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hC₂ := hT.zero_le_const x
  have hγ : 1 ≤ ((j : ℝ) + 1) * ‖w‖ / w.re := Complex.one_le_mul_norm_div_re hσ0 (by simp)
  have key := B.norm_indicatorLp_heatSemigroup_heatSection_le hDG hT hσ0 hσ1 x j hS hS1 hS2
  obtain ⟨γ, hγd⟩ : ∃ γ, γ = ((j : ℝ) + 1) * ‖w‖ / w.re := ⟨_, rfl⟩
  rw [← hγd] at key hγ ⊢
  rw [← Real.sqrt_sq (norm_nonneg (Rd.indicatorLp hS _)), ← Real.sqrt_mul measureReal_nonneg,
    Real.sqrt_le_left (by positivity)]
  have he : Real.exp (-(min c₁ c₂ / 8) * (j : ℝ) ^ 2) ^ 2 =
      Real.exp (-(min c₁ c₂ / 4) * (j : ℝ) ^ 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsq : (2 * √C₂ * γ ^ n * Real.exp (-(min c₁ c₂ / 8) * (j : ℝ) ^ 2)) ^ 2 =
      4 * C₂ * (γ ^ n) ^ 2 * Real.exp (-(min c₁ c₂ / 4) * (j : ℝ) ^ 2) := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC₂, he]
    ring
  rw [hsq]
  refine key.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_self_pow₀ (one_le_pow₀ hγ) two_ne_zero) (by positivity)) (Real.exp_pos _).le)

/-- **The `L_1` bound of the semigroup applied to the section in complex time**
(Coulhon–Kerkyacharian–Petrushev, Section 3, in `L_2` form): under the Davies–Gaffney estimate
and the tail bound of order `n`, there is `K ≥ 0` with

`∫ |e^(-wL) p_σ(·, x)| dμ ≤ K (|w|/σ)^n`

for every `0 < σ ≤ 1`, every `w` with `Re w = σ` and every point `x`. The shells
`jR ≤ ρ(·, x) < (j + 1)R`, `R = |w|/√σ`, cover `M` (`Metric.exists_nat_mem_ball_diff_ball`,
Mathlib's `MeasureTheory.lintegral_iUnion_le`); on the `j`-th shell the integral is at most
`2 √C₂ ((j + 1)|w|/σ)^n e^(-(min(c₁, c₂)/8) j²)`
(`ContinuousSpectralBasis.setLIntegral_enorm_heatSemigroup_heatSection_le`), and
`∑_j (j + 1)^n e^(-c j²) < ∞` (`summable_pow_mul_exp_neg_mul_sq`). -/
theorem lintegral_enorm_heatSemigroup_heatSection_le (hDG : B.DaviesGaffney ν C₁ c₁)
    (hT : B.HeatTailBound ν n C₂ c₂) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ σ : ℝ, 0 < σ → σ ≤ 1 → ∀ (w : ℂ) (hw : 0 ≤ w.re), w.re = σ → ∀ x : M,
      ∫⁻ y, ‖B.heatSemigroup ν w hw (B.heatSection ν σ x) y‖ₑ ∂μ ≤
        ENNReal.ofReal (K * (‖w‖ / σ) ^ n) := by
  have hc : 0 < min c₁ c₂ / 8 := by have := lt_min hDG.pos hT.pos; positivity
  have hsum := summable_pow_mul_exp_neg_mul_sq n hc
  refine ⟨2 * √C₂ * ∑' j : ℕ, ((j : ℝ) + 1) ^ n * Real.exp (-(min c₁ c₂ / 8) * (j : ℝ) ^ 2),
    mul_nonneg (by positivity) (tsum_nonneg fun j => by positivity),
    fun σ hσ0 hσ1 w hw hre x => ?_⟩
  subst hre
  have hR : 0 < ‖w‖ / √w.re :=
    div_pos (lt_of_lt_of_le hσ0 (Complex.re_le_norm w)) (Real.sqrt_pos.2 hσ0)
  have hq : 0 ≤ ‖w‖ / w.re := div_nonneg (norm_nonneg _) hσ0.le
  set S : ℕ → Set M := fun j =>
    ball x (((j : ℝ) + 1) * (‖w‖ / √w.re)) \ ball x ((j : ℝ) * (‖w‖ / √w.re)) with hSdef
  have hcover : (⋃ j, S j) = Set.univ :=
    Set.iUnion_eq_univ_iff.2 fun y => Metric.exists_nat_mem_ball_diff_ball x hR y
  have hterm : ∀ j : ℕ, 2 * √C₂ * (((j : ℝ) + 1) * ‖w‖ / w.re) ^ n *
      Real.exp (-(min c₁ c₂ / 8) * (j : ℝ) ^ 2) = 2 * √C₂ * (‖w‖ / w.re) ^ n *
        (((j : ℝ) + 1) ^ n * Real.exp (-(min c₁ c₂ / 8) * (j : ℝ) ^ 2)) := fun j => by
    rw [mul_div_assoc, mul_pow]
    ring
  have hsum' := (hsum.mul_left (2 * √C₂ * (‖w‖ / w.re) ^ n)).congr fun j => (hterm j).symm
  calc ∫⁻ y, ‖B.heatSemigroup ν w hw (B.heatSection ν w.re x) y‖ₑ ∂μ
      = ∫⁻ y in ⋃ j, S j, ‖B.heatSemigroup ν w hw (B.heatSection ν w.re x) y‖ₑ ∂μ := by
        rw [hcover, setLIntegral_univ]
    _ ≤ ∑' j, ∫⁻ y in S j, ‖B.heatSemigroup ν w hw (B.heatSection ν w.re x) y‖ₑ ∂μ :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (2 * √C₂ * (((j : ℝ) + 1) * ‖w‖ / w.re) ^ n *
          Real.exp (-(min c₁ c₂ / 8) * (j : ℝ) ^ 2)) :=
        tsum_le_tsum fun j => B.setLIntegral_enorm_heatSemigroup_heatSection_le hDG hT
          hσ0 hσ1 x j (measurableSet_ball.diff measurableSet_ball) Set.sdiff_subset
          fun y hy => not_lt.1 fun h => hy.2 (mem_ball.2 h)
    _ = ENNReal.ofReal (∑' j : ℕ, 2 * √C₂ * (((j : ℝ) + 1) * ‖w‖ / w.re) ^ n *
          Real.exp (-(min c₁ c₂ / 8) * (j : ℝ) ^ 2)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun j => by rw [hterm]; positivity) hsum').symm
    _ = ENNReal.ofReal (2 * √C₂ * (∑' j : ℕ, ((j : ℝ) + 1) ^ n *
          Real.exp (-(min c₁ c₂ / 8) * (j : ℝ) ^ 2)) * (‖w‖ / w.re) ^ n) := by
        rw [tsum_congr hterm, tsum_mul_left]
        congr 1
        ring

end ContinuousSpectralBasis
