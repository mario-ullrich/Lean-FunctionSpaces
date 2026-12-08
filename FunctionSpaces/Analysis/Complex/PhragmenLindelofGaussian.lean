/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/
module

public import Mathlib.Analysis.Complex.PhragmenLindelof

/-!
# The Phragmén–Lindelöf principle with Gaussian decay on the real axis

Let `F` be holomorphic on the open right half-plane `Re z > 0` and bounded there by `B`. If on
the real segment `0 < t ≤ 1` the function decays like `|F(t)| ≤ A e^(-γ/t)` with `γ ∈ ℝ`, then
the decay passes to the whole half-plane with the constant `B` in front:

`|F(z)| ≤ B e^(-γ Re(1/z))`   for `Re z > 0`   (`Complex.norm_le_mul_exp_neg_re_inv`).

This is Proposition 2.2 of Coulhon–Sikora (Proc. Lond. Math. Soc. 96 (2008)), whose hypothesis
`|F(t)| ≤ A e^(at) e^(-γ/t)` for all `t > 0` gives the one here with the constant `A e^a`; only
the times `0 < t ≤ 1` are needed. It turns Davies–Gaffney estimates of a heat semigroup at real
times into estimates at complex times.

**Proof.** For `γ < 0` the bound `|F(z)| ≤ B` suffices, since `Re(1/z) > 0`. Let `γ ≥ 0`.
For `ε > 0` the function `g_ε(ζ) = e^(γζ) F((ζ + ε)⁻¹)` is holomorphic on
`Re ζ > -ε`, a neighbourhood of the closed right half-plane, and grows at most like `B e^(γ|ζ|)`.
On the imaginary axis `(ζ + ε)⁻¹` lies in the right half-plane, so `|g_ε| ≤ B` there. On the real
axis, for `x ≥ 1` the point `t = (x + ε)⁻¹` lies in `(0, 1]`, so
`|g_ε(x)| ≤ e^(γx) A e^(-γ(x + ε)) ≤ |A|`. Mathlib's Phragmén–Lindelöf principle in the right
half-plane (`PhragmenLindelof.right_half_plane_of_bounded_on_real`) gives `|g_ε| ≤ B` on
`Re ζ ≥ 0` (`Complex.norm_exp_mul_comp_inv_add_le`). At `ζ = z⁻¹ - ε` this reads
`|F(z)| ≤ B e^(-γ (Re(z⁻¹) - ε))`, and `ε → 0` gives the claim.

**The length scale of a complex time.** For `Re w > 0` the radius `R = |w|/√(Re w)` turns the
decay rate into a square: `(ρ R)² Re(1/w) = ρ²` (`Complex.mul_norm_div_sqrt_re_sq_mul_re_inv`),
and `ρ² ≤ (ρ R)²/Re w` (`Complex.sq_le_mul_norm_div_sqrt_re_sq_div_re`), since
`|w| ≥ Re w`. The radius `R` is the width of the shells around a point in the `L_1` bound of the
heat semigroup at the complex time `w`.
-/

@[expose] public section

open Filter Topology Asymptotics Set
open scoped Real

namespace Complex

/-- **The inverse of a point of the right half-plane lies in the right half-plane**:
`Re(z⁻¹) = Re z / |z|² > 0` for `Re z > 0` (Mathlib's `Complex.inv_re`). -/
theorem re_inv_pos {z : ℂ} (hz : 0 < z.re) : 0 < (z⁻¹).re := by
  rw [inv_re]
  exact div_pos hz (normSq_pos.2 fun h0 => by simp [h0] at hz)

/-- For `-ε < Re ζ` the point `(ζ + ε)⁻¹` lies in the open right half-plane. -/
theorem re_inv_add_ofReal_pos {ζ : ℂ} {ε : ℝ} (h : -ε < ζ.re) : 0 < ((ζ + ε)⁻¹).re :=
  re_inv_pos (by rw [add_re, ofReal_re]; linarith)

/-- The modulus of `e^(γζ) w` for real `γ` is `e^(γ Re ζ) |w|` (Mathlib's `Complex.norm_exp`). -/
theorem norm_exp_ofReal_mul_mul (γ : ℝ) (ζ w : ℂ) :
    ‖cexp (γ * ζ) * w‖ = Real.exp (γ * ζ.re) * ‖w‖ := by
  rw [norm_mul, norm_exp, re_ofReal_mul]

/-- **The shifted function is holomorphic near the closed right half-plane**: for `ε > 0` and `F`
holomorphic on `Re z > 0`, the function `ζ ↦ e^(γζ) F((ζ + ε)⁻¹)` is differentiable on the closed
right half-plane and continuous up to its boundary (Mathlib's `DifferentiableOn.diffContOnCl`),
since it is differentiable on the open set `Re ζ > -ε`. -/
theorem diffContOnCl_exp_mul_comp_inv_add {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z | 0 < z.re})
    (γ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    DiffContOnCl ℂ (fun ζ => cexp (γ * ζ) * F (ζ + ε)⁻¹) {ζ | 0 < ζ.re} := by
  have hinv : DifferentiableOn ℂ (fun ζ : ℂ => (ζ + ε)⁻¹) {ζ | -ε < ζ.re} :=
    (differentiableOn_id.add_const _).inv fun ζ hζ h0 => by
      have := re_inv_add_ofReal_pos (ε := ε) hζ
      have h0' : ζ + (ε : ℂ) = 0 := h0
      rw [h0', inv_zero, zero_re] at this
      exact lt_irrefl _ this
  have hd : DifferentiableOn ℂ (fun ζ => cexp (γ * ζ) * F (ζ + ε)⁻¹) {ζ | -ε < ζ.re} :=
    ((differentiable_id.const_mul _).cexp.differentiableOn).mul
      (hF.comp hinv fun ζ hζ => re_inv_add_ofReal_pos hζ)
  refine DifferentiableOn.diffContOnCl (hd.mono ?_)
  rw [closure_setOfPred_lt_re]
  exact fun ζ hζ => lt_of_lt_of_le (neg_lt_zero.2 hε) hζ

/-- **Boundedness of the shifted function on the positive real axis**: if
`|F(t)| ≤ A e^(-γ/t)` for `0 < t ≤ 1`, then `|e^(γx) F((x + ε)⁻¹)| ≤ |A|` for real `x ≥ 1` and
`ε, γ ≥ 0`, since `(x + ε)⁻¹ ∈ (0, 1]` and `e^(γx) e^(-γ(x + ε)) = e^(-γε) ≤ 1`. -/
theorem norm_exp_mul_comp_inv_add_real_le {F : ℂ → ℂ} {A γ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 ≤ ε)
    (hA : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖F t‖ ≤ A * Real.exp (-γ / t)) {x : ℝ} (hx : 1 ≤ x) :
    ‖cexp (γ * (x : ℂ)) * F ((x : ℂ) + ε)⁻¹‖ ≤ |A| := by
  have hpos : 0 < x + ε := by linarith
  have hcast : ((x : ℂ) + ε)⁻¹ = (((x + ε)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [norm_exp_ofReal_mul_mul, ofReal_re, hcast]
  have hF := hA _ (inv_pos.2 hpos) (inv_le_one_of_one_le₀ (by linarith))
  rw [div_inv_eq_mul] at hF
  calc Real.exp (γ * x) * ‖F (((x + ε)⁻¹ : ℝ) : ℂ)‖
      ≤ Real.exp (γ * x) * (A * Real.exp (-γ * (x + ε))) := by gcongr
    _ = A * Real.exp (-(γ * ε)) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    _ ≤ |A| * 1 := by
        gcongr
        · exact le_abs_self A
        · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hγ hε))
    _ = |A| := mul_one _

/-- **The Phragmén–Lindelöf step**: for `F` holomorphic and bounded by `B` on the open right
half-plane with `|F(t)| ≤ A e^(-γ/t)` for `0 < t ≤ 1`, `γ ≥ 0` and `ε > 0`, the shifted function
`g_ε(ζ) = e^(γζ) F((ζ + ε)⁻¹)` is bounded by `B` on the closed right half-plane. It is
holomorphic near the closed half-plane (`Complex.diffContOnCl_exp_mul_comp_inv_add`), bounded by
`B e^(γ|ζ|)` on the open half-plane, by `B` on the imaginary axis and by `|A|` on the real axis
for `x ≥ 1` (`Complex.norm_exp_mul_comp_inv_add_real_le`), so Mathlib's
`PhragmenLindelof.right_half_plane_of_bounded_on_real` applies with the growth exponent `1 < 2`. -/
theorem norm_exp_mul_comp_inv_add_le {F : ℂ → ℂ} {A B γ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 < ε)
    (hF : DifferentiableOn ℂ F {z | 0 < z.re}) (hB : ∀ z, 0 < z.re → ‖F z‖ ≤ B)
    (hA : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖F t‖ ≤ A * Real.exp (-γ / t)) {ζ : ℂ} (hζ : 0 ≤ ζ.re) :
    ‖cexp (γ * ζ) * F (ζ + ε)⁻¹‖ ≤ B := by
  have hFB : ∀ ζ : ℂ, -ε < ζ.re → ‖F (ζ + ε)⁻¹‖ ≤ B := fun ζ h =>
    hB _ (re_inv_add_ofReal_pos h)
  refine PhragmenLindelof.right_half_plane_of_bounded_on_real
    (f := fun w => cexp (γ * w) * F (w + ε)⁻¹) (z := ζ)
    (diffContOnCl_exp_mul_comp_inv_add hF γ hε) ⟨1, one_lt_two, γ, ?_⟩ ?_ (fun x => ?_) hζ
  · refine IsBigO.of_bound B (eventually_inf_principal.2 (Eventually.of_forall fun w hw => ?_))
    have hw' : -ε < w.re := lt_trans (neg_lt_zero.2 hε) hw
    rw [norm_exp_ofReal_mul_mul, Real.rpow_one, Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_comm B]
    exact mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (re_le_norm w) hγ))
      (hFB w hw') (norm_nonneg _) (Real.exp_pos _).le
  · exact isBoundedUnder_of_eventually_le (a := |A|) ((eventually_ge_atTop 1).mono
      fun x hx => norm_exp_mul_comp_inv_add_real_le hγ hε.le hA hx)
  · rw [norm_exp_ofReal_mul_mul, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul,
      sub_zero, mul_zero, Real.exp_zero, one_mul]
    exact hFB _ (by rw [mul_re, ofReal_re, ofReal_im, I_re, I_im]; simp [hε])

/-- **Phragmén–Lindelöf with Gaussian decay** (Coulhon–Sikora, Proposition 2.2, with the decay
assumed for `0 < t ≤ 1` only): let `F` be holomorphic on the open right half-plane `Re z > 0`,
with `|F(z)| ≤ B` there, and let `|F(t)| ≤ A e^(-γ/t)` for real `0 < t ≤ 1`, with `γ ∈ ℝ`. Then

`|F(z)| ≤ B e^(-γ Re(1/z))`   for every `z` with `Re z > 0`.

The bound involves only `B` and the rate `γ`; the constant `A` of the decay on the real segment
drops out. For `γ < 0` it follows from `|F(z)| ≤ B`, since `Re(z⁻¹) > 0`
(`Complex.re_inv_pos`) gives `e^(-γ Re(z⁻¹)) ≥ 1` (Mathlib's `Real.one_le_exp`). For `γ ≥ 0`
and `0 < ε < Re(z⁻¹)` the bound of `Complex.norm_exp_mul_comp_inv_add_le` at `ζ = z⁻¹ - ε` gives
`|F(z)| ≤ B e^(-γ (Re(z⁻¹) - ε))`; let `ε → 0` (Mathlib's `ge_of_tendsto`). -/
theorem norm_le_mul_exp_neg_re_inv {F : ℂ → ℂ} {A B γ : ℝ}
    (hF : DifferentiableOn ℂ F {z | 0 < z.re}) (hB : ∀ z, 0 < z.re → ‖F z‖ ≤ B)
    (hA : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖F t‖ ≤ A * Real.exp (-γ / t)) {z : ℂ} (hz : 0 < z.re) :
    ‖F z‖ ≤ B * Real.exp (-γ * (z⁻¹).re) := by
  have hz' : 0 < (z⁻¹).re := re_inv_pos hz
  rcases lt_or_ge γ 0 with hγ | hγ
  · exact (hB z hz).trans (le_mul_of_one_le_right ((norm_nonneg _).trans (hB z hz))
      (Real.one_le_exp (mul_nonneg (neg_nonneg.2 hγ.le) hz'.le)))
  have key : ∀ ε, 0 < ε → ε < (z⁻¹).re →
      ‖F z‖ ≤ B * Real.exp (-γ * ((z⁻¹).re - ε)) := by
    intro ε hε hεz
    have h := norm_exp_mul_comp_inv_add_le hγ hε hF hB hA (ζ := z⁻¹ - ε)
      (by rw [sub_re, ofReal_re]; linarith)
    rw [sub_add_cancel, inv_inv, norm_exp_ofReal_mul_mul, sub_re, ofReal_re] at h
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact h
  have hcont : Continuous fun ε : ℝ => B * Real.exp (-γ * ((z⁻¹).re - ε)) := by fun_prop
  have hlim : Tendsto (fun ε : ℝ => B * Real.exp (-γ * ((z⁻¹).re - ε))) (𝓝[>] 0)
      (𝓝 (B * Real.exp (-γ * (z⁻¹).re))) := by
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hz'] with ε hε
  exact key ε hε.1 hε.2

/-! ### The length scale of a complex time -/

/-- For `Re w > 0` and `R = |w|/√(Re w)`: `(ρ R)² Re(1/w) = ρ²`, since
`Re(1/w) = Re w/|w|²` (Mathlib's `Complex.inv_re`). -/
theorem mul_norm_div_sqrt_re_sq_mul_re_inv {w : ℂ} (hw : 0 < w.re) (ρ : ℝ) :
    (ρ * (‖w‖ / √w.re)) ^ 2 * (w⁻¹).re = ρ ^ 2 := by
  have hs : √w.re ^ 2 = w.re := Real.sq_sqrt hw.le
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 fun h => by simp [h] at hw
  have hr : w.re ≠ 0 := hw.ne'
  rw [inv_re, normSq_eq_norm_sq, mul_pow, div_pow, hs]
  field_simp

/-- For `Re w > 0` and `R = |w|/√(Re w)`: `ρ² ≤ (ρ R)²/Re w`, since `|w| ≥ Re w`
(Mathlib's `Complex.re_le_norm`). -/
theorem sq_le_mul_norm_div_sqrt_re_sq_div_re {w : ℂ} (hw : 0 < w.re) (ρ : ℝ) :
    ρ ^ 2 ≤ (ρ * (‖w‖ / √w.re)) ^ 2 / w.re := by
  have hs : √w.re ^ 2 = w.re := Real.sq_sqrt hw.le
  have hr : w.re ≠ 0 := hw.ne'
  have h1 : 1 ≤ ‖w‖ / w.re := (one_le_div hw).2 (re_le_norm w)
  have heq : (ρ * (‖w‖ / √w.re)) ^ 2 / w.re = ρ ^ 2 * (‖w‖ / w.re) ^ 2 := by
    rw [mul_pow, div_pow, hs, div_pow]
    field_simp
  rw [heq]
  exact le_mul_of_one_le_right (sq_nonneg ρ) (one_le_pow₀ h1)

/-- For `Re w > 0`: `a |w|/√(Re w) = (a |w|/Re w) √(Re w)` (Mathlib's `Real.mul_self_sqrt`). -/
theorem mul_norm_div_sqrt_re_eq {w : ℂ} (hw : 0 < w.re) (a : ℝ) :
    a * (‖w‖ / √w.re) = a * ‖w‖ / w.re * √w.re := by
  have hs : √w.re * √w.re = w.re := Real.mul_self_sqrt hw.le
  have hs0 : √w.re ≠ 0 := (Real.sqrt_pos.2 hw).ne'
  calc a * (‖w‖ / √w.re) = a * ‖w‖ * √w.re / (√w.re * √w.re) := by field_simp
    _ = a * ‖w‖ / w.re * √w.re := by rw [hs]; ring

/-- For `Re w > 0` and `a ≥ 1`: `a |w|/Re w ≥ 1`, since `|w| ≥ Re w` (Mathlib's
`Complex.re_le_norm`). -/
theorem one_le_mul_norm_div_re {w : ℂ} (hw : 0 < w.re) {a : ℝ} (ha : 1 ≤ a) :
    1 ≤ a * ‖w‖ / w.re := by
  rw [mul_div_assoc]
  exact one_le_mul_of_one_le_of_one_le ha ((one_le_div hw).2 (re_le_norm w))

end Complex
