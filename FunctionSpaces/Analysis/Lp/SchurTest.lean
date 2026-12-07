/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/
module

public import FunctionSpaces.Analysis.Lp.Young

/-!
# Schur's test for integral operators on `L_p`

Let `μ` and `ν` be s-finite measures on `X` and `Y`, and `κ : X → Y → ℂ` a jointly measurable
kernel with the **row bound** `∫ |κ(x, y)| dν(y) ≤ A` for almost every `x` and the **column
bound** `∫ |κ(x, y)| dμ(x) ≤ B` for almost every `y`. **Schur's test** says that the integral
operator `(T f)(x) = ∫ κ(x, y) f(y) dν(y)` satisfies

`‖T f‖_p ≤ A^(1 - 1/p) B^(1/p) ‖f‖_p`   for every `1 ≤ p ≤ ∞`

(`MeasureTheory.eLpNorm_integral_mul_le_of_schur`). For `1 ≤ p < ∞` this is the weighted Jensen
inequality `(∫ κ(x, ·) f)^p ≤ (∫ κ(x, ·))^(p-1) ∫ κ(x, ·) f^p`
(`MeasureTheory.lintegral_mul_rpow_le`) with the row bound, followed by Tonelli's theorem and the
column bound
(`MeasureTheory.lintegral_rpow_lintegral_mul_le_of_schur`, in `[0, ∞]`); for `p = ∞` only the row
bound enters (`MeasureTheory.eLpNorm_top_lintegral_mul_le_of_schur`). The form in `[0, ∞]` for
every `1 ≤ p ≤ ∞` is `MeasureTheory.eLpNorm_lintegral_mul_le_of_schur`.

**Schur's test at one point** bounds the integral against a single row `g = κ(x, ·)` with
`∫ |g| dν ≤ A` and `|g| ≤ M` almost everywhere: `|∫ g f dν| ≤ A^(1 - 1/p) M^(1/p) ‖f‖_p` for
every `1 ≤ p ≤ ∞` (`MeasureTheory.enorm_integral_mul_le_of_schur_row`, in `[0, ∞]`
`MeasureTheory.lintegral_mul_le_of_schur_row`), again by the weighted Jensen inequality. With
such bounds for every row it bounds the integral operator from `L_p` to `L_∞`.

The statements have the shape of Schur's test in the Lean project Tau Ceti
(`TauCeti.lintegral_rpow_lintegral_mul_le`, `TauCeti.eLpNorm_lintegral_mul_le`, file
`TauCeti/MeasureTheory/Integral/SchurTest.lean`): bounds in `[0, ∞]`, a separate row bound `A`
and column bound `B`, both required only almost everywhere. The names differ: Tau Ceti's name of
the power form, `lintegral_rpow_lintegral_mul_le`, is in this project the integral form of Young's
inequality (`MeasureTheory.lintegral_rpow_lintegral_mul_le`, convolution kernels on a group).
Mathlib has no Schur test for integral operators.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  [SFinite μ] [SFinite ν]

/-- **Schur's test in `[0, ∞]`**, the power form: for `1 ≤ p < ∞`, a jointly almost everywhere
measurable kernel `κ : X → Y → [0, ∞]` with `∫ κ(x, y) dν(y) ≤ A` for almost every `x` and
`∫ κ(x, y) dμ(x) ≤ B` for almost every `y`, and an almost everywhere measurable `f ≥ 0`,
`∫ (∫ κ(x, y) f(y) dν(y))^p dμ(x) ≤ A^(p-1) B ∫ f^p dν`. The weighted Jensen inequality
(`MeasureTheory.lintegral_mul_rpow_le`) with the weight `κ(x, ·)` bounds the inner power by
`A^(p-1) ∫ κ(x, y) f(y)^p dν(y)`; Tonelli's theorem and the column bound do the rest. -/
theorem lintegral_rpow_lintegral_mul_le_of_schur {p : ℝ} (hp : 1 ≤ p) {K : X → Y → ℝ≥0∞}
    (hK : AEMeasurable (Function.uncurry K) (μ.prod ν)) {f : Y → ℝ≥0∞} (hf : AEMeasurable f ν)
    {A B : ℝ≥0∞} (hA : ∀ᵐ x ∂μ, ∫⁻ y, K x y ∂ν ≤ A) (hB : ∀ᵐ y ∂ν, ∫⁻ x, K x y ∂μ ≤ B) :
    ∫⁻ x, (∫⁻ y, K x y * f y ∂ν) ^ p ∂μ ≤ A ^ (p - 1) * B * ∫⁻ y, f y ^ p ∂ν := by
  have hprod : AEMeasurable (Function.uncurry fun x y => K x y * f y ^ p) (μ.prod ν) :=
    hK.mul (hf.pow_const p).comp_snd
  have hx : ∀ᵐ x ∂μ, AEMeasurable (K x) ν :=
    hK.aestronglyMeasurable.prodMk_left.mono fun x hx => hx.aemeasurable
  have hy : ∀ᵐ y ∂ν, AEMeasurable (fun x => K x y) μ :=
    hK.prod_swap.aestronglyMeasurable.prodMk_left.mono fun y hy => hy.aemeasurable
  calc ∫⁻ x, (∫⁻ y, K x y * f y ∂ν) ^ p ∂μ
      ≤ ∫⁻ x, A ^ (p - 1) * ∫⁻ y, K x y * f y ^ p ∂ν ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hx, hA] with x hx hAx
        refine (lintegral_mul_rpow_le hp hx hf).trans ?_
        gcongr
    _ = A ^ (p - 1) * ∫⁻ x, ∫⁻ y, K x y * f y ^ p ∂ν ∂μ :=
        lintegral_const_mul'' _ hprod.lintegral_prod_right'
    _ = A ^ (p - 1) * ∫⁻ y, ∫⁻ x, K x y * f y ^ p ∂μ ∂ν := by
        rw [lintegral_lintegral_swap hprod]
    _ ≤ A ^ (p - 1) * ∫⁻ y, B * f y ^ p ∂ν := by
        gcongr 1
        refine lintegral_mono_ae ?_
        filter_upwards [hy, hB] with y hy hBy
        rw [lintegral_mul_const'' _ hy]
        gcongr
    _ = A ^ (p - 1) * B * ∫⁻ y, f y ^ p ∂ν := by
        rw [lintegral_const_mul'' _ (hf.pow_const p), mul_assoc]

omit [SFinite μ] in
/-- The integral `x ↦ ∫ κ(x, y) f(y) dν(y)` of a jointly almost everywhere measurable kernel
against an almost everywhere measurable `f ≥ 0` is almost everywhere strongly measurable
(Tonelli's theorem, `AEMeasurable.lintegral_prod_right'`). -/
theorem aestronglyMeasurable_lintegral_mul {K : X → Y → ℝ≥0∞}
    (hK : AEMeasurable (Function.uncurry K) (μ.prod ν)) {f : Y → ℝ≥0∞} (hf : AEMeasurable f ν) :
    AEStronglyMeasurable (fun x => ∫⁻ y, K x y * f y ∂ν) μ :=
  (hK.mul hf.comp_snd).lintegral_prod_right'.aestronglyMeasurable

omit [SFinite μ] in
/-- **Schur's test in `[0, ∞]` for `p = ∞`**: if `∫ κ(x, y) dν(y) ≤ A` for almost every `x`, then
`‖∫ κ(·, y) f(y) dν(y)‖_∞ ≤ A ‖f‖_∞`, since `f ≤ ‖f‖_∞` almost everywhere. -/
theorem eLpNorm_top_lintegral_mul_le_of_schur {K : X → Y → ℝ≥0∞}
    (hK : AEMeasurable (Function.uncurry K) (μ.prod ν)) {f : Y → ℝ≥0∞} (hf : AEMeasurable f ν)
    {A : ℝ≥0∞} (hA : ∀ᵐ x ∂μ, ∫⁻ y, K x y ∂ν ≤ A) :
    eLpNorm (fun x => ∫⁻ y, K x y * f y ∂ν) ∞ μ ≤ A * eLpNorm f ∞ ν := by
  have hx : ∀ᵐ x ∂μ, AEMeasurable (K x) ν :=
    hK.aestronglyMeasurable.prodMk_left.mono fun x hx => hx.aemeasurable
  have hfy : ∀ᵐ y ∂ν, f y ≤ eLpNorm f ∞ ν := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := ν)] with y hy
    rw [eNorm_eq_self] at hy
    exact hy.trans eLpNormEssSup_le_eLpNorm_top
  rw [eLpNorm_exponent_top (aestronglyMeasurable_lintegral_mul hK hf)]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  filter_upwards [hx, hA] with x hx hAx
  rw [eNorm_eq_self]
  calc ∫⁻ y, K x y * f y ∂ν ≤ ∫⁻ y, K x y * eLpNorm f ∞ ν ∂ν :=
        lintegral_mono_ae (hfy.mono fun y hy => by gcongr)
    _ = (∫⁻ y, K x y ∂ν) * eLpNorm f ∞ ν := lintegral_mul_const'' _ hx
    _ ≤ A * eLpNorm f ∞ ν := by gcongr

/-- **Schur's test in `[0, ∞]`** for every `1 ≤ p ≤ ∞`: under the row bound `A` and the column
bound `B`, both almost everywhere, `‖∫ κ(·, y) f(y) dν(y)‖_p ≤ A^(1 - 1/p) B^(1/p) ‖f‖_p`, with
`1/∞ = 0`. For `p < ∞` this is the `p`-th root of
`MeasureTheory.lintegral_rpow_lintegral_mul_le_of_schur`; for `p = ∞` it is
`MeasureTheory.eLpNorm_top_lintegral_mul_le_of_schur`. -/
theorem eLpNorm_lintegral_mul_le_of_schur {p : ℝ≥0∞} (hp : 1 ≤ p) {K : X → Y → ℝ≥0∞}
    (hK : AEMeasurable (Function.uncurry K) (μ.prod ν)) {f : Y → ℝ≥0∞} (hf : AEMeasurable f ν)
    {A B : ℝ≥0∞} (hA : ∀ᵐ x ∂μ, ∫⁻ y, K x y ∂ν ≤ A) (hB : ∀ᵐ y ∂ν, ∫⁻ x, K x y ∂μ ≤ B) :
    eLpNorm (fun x => ∫⁻ y, K x y * f y ∂ν) p μ ≤
      A ^ (1 - p.toReal⁻¹) * B ^ p.toReal⁻¹ * eLpNorm f p ν := by
  rcases eq_or_ne p ∞ with rfl | hpt
  · simpa using eLpNorm_top_lintegral_mul_le_of_schur hK hf hA
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  have hq0 : 0 < p.toReal := zero_lt_one.trans_le hq
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt (aestronglyMeasurable_lintegral_mul hK hf),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hf.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  calc (∫⁻ x, (∫⁻ y, K x y * f y ∂ν) ^ p.toReal ∂μ) ^ (1 / p.toReal)
      ≤ (A ^ (p.toReal - 1) * B * ∫⁻ y, f y ^ p.toReal ∂ν) ^ (1 / p.toReal) := by
        gcongr
        exact lintegral_rpow_lintegral_mul_le_of_schur hq hK hf hA hB
    _ = A ^ (1 - p.toReal⁻¹) * B ^ p.toReal⁻¹ * (∫⁻ y, f y ^ p.toReal ∂ν) ^ (1 / p.toReal) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, one_div]
        congr 3
        field_simp

/-- **Schur's test** for integral operators on `L_p`, `1 ≤ p ≤ ∞`: for s-finite measures `μ` on
`X` and `ν` on `Y`, a jointly almost everywhere strongly measurable kernel `κ : X → Y → ℂ` with
the row bound `∫ |κ(x, y)| dν(y) ≤ A` for almost every `x` and the column bound
`∫ |κ(x, y)| dμ(x) ≤ B` for almost every `y`, and an almost everywhere strongly measurable `f`,
`‖∫ κ(·, y) f(y) dν(y)‖_p ≤ A^(1 - 1/p) B^(1/p) ‖f‖_p`. The bound `|∫ κ f| ≤ ∫ |κ| |f|` reduces it
to `MeasureTheory.eLpNorm_lintegral_mul_le_of_schur`. The statement has the shape of Tau Ceti's
`TauCeti.eLpNorm_lintegral_mul_le`. -/
theorem eLpNorm_integral_mul_le_of_schur {p : ℝ≥0∞} (hp : 1 ≤ p) {K : X → Y → ℂ}
    (hK : AEStronglyMeasurable (Function.uncurry K) (μ.prod ν)) {f : Y → ℂ}
    (hf : AEStronglyMeasurable f ν) {A B : ℝ≥0∞} (hA : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂ν ≤ A)
    (hB : ∀ᵐ y ∂ν, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ B) :
    eLpNorm (fun x => ∫ y, K x y * f y ∂ν) p μ ≤
      A ^ (1 - p.toReal⁻¹) * B ^ p.toReal⁻¹ * eLpNorm f p ν := by
  have hmeas : AEStronglyMeasurable (fun x => ∫ y, K x y * f y ∂ν) μ :=
    (hK.mul hf.comp_snd).integral_prod_right'
  calc eLpNorm (fun x => ∫ y, K x y * f y ∂ν) p μ
      ≤ eLpNorm (fun x => ∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ∂ν) p μ := by
        refine eLpNorm_mono_eNorm hmeas fun x => ?_
        rw [eNorm_eq_self]
        refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
        simp_rw [eNorm_mul]
    _ ≤ A ^ (1 - p.toReal⁻¹) * B ^ p.toReal⁻¹ * eLpNorm (fun y => ‖f y‖ₑ) p ν :=
        eLpNorm_lintegral_mul_le_of_schur hp (K := fun x y => ‖K x y‖ₑ) hK.aemeasurable.eNorm
          hf.aemeasurable.eNorm hA hB
    _ = A ^ (1 - p.toReal⁻¹) * B ^ p.toReal⁻¹ * eLpNorm f p ν := by
        rw [eLpNorm_eNorm f hf]

omit [SFinite ν] in
/-- **Schur's test at one point**, in `[0, ∞]`: for `1 ≤ p ≤ ∞`, an almost everywhere measurable
`g : Y → [0, ∞]` with `∫ g dν ≤ A` and `g ≤ M` almost everywhere, and an almost everywhere
measurable `f : Y → [0, ∞]`, `∫ g f dν ≤ A^(1 - 1/p) M^(1/p) ‖f‖_p`, with `1/∞ = 0`. For `p < ∞`
the weighted Jensen inequality (`MeasureTheory.lintegral_mul_rpow_le`) gives
`(∫ g f)^p ≤ A^(p-1) ∫ g f^p ≤ A^(p-1) M ∫ f^p`; for `p = ∞`, `f ≤ ‖f‖_∞` almost everywhere. -/
theorem lintegral_mul_le_of_schur_row {p : ℝ≥0∞} (hp : 1 ≤ p) {g f : Y → ℝ≥0∞}
    (hg : AEMeasurable g ν) (hf : AEMeasurable f ν) {A M : ℝ≥0∞} (hA : ∫⁻ y, g y ∂ν ≤ A)
    (hM : ∀ᵐ y ∂ν, g y ≤ M) :
    ∫⁻ y, g y * f y ∂ν ≤ A ^ (1 - p.toReal⁻¹) * M ^ p.toReal⁻¹ * eLpNorm f p ν := by
  rcases eq_or_ne p ∞ with rfl | hpt
  · have hfy : ∀ᵐ y ∂ν, f y ≤ eLpNorm f ∞ ν := by
      filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := ν)] with y hy
      rw [eNorm_eq_self] at hy
      exact hy.trans eLpNormEssSup_le_eLpNorm_top
    simp only [ENNReal.toReal_top, inv_zero, sub_zero, ENNReal.rpow_one, ENNReal.rpow_zero,
      mul_one]
    calc ∫⁻ y, g y * f y ∂ν ≤ ∫⁻ y, g y * eLpNorm f ∞ ν ∂ν :=
          lintegral_mono_ae (hfy.mono fun y hy => by gcongr)
      _ = (∫⁻ y, g y ∂ν) * eLpNorm f ∞ ν := lintegral_mul_const'' _ hg
      _ ≤ A * eLpNorm f ∞ ν := by gcongr
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  have hq0 : 0 < p.toReal := zero_lt_one.trans_le hq
  have hpow : (∫⁻ y, g y * f y ∂ν) ^ p.toReal ≤
      A ^ (p.toReal - 1) * M * ∫⁻ y, f y ^ p.toReal ∂ν :=
    calc (∫⁻ y, g y * f y ∂ν) ^ p.toReal
        ≤ (∫⁻ y, g y ∂ν) ^ (p.toReal - 1) * ∫⁻ y, g y * f y ^ p.toReal ∂ν :=
          lintegral_mul_rpow_le hq hg hf
      _ ≤ A ^ (p.toReal - 1) * ∫⁻ y, M * f y ^ p.toReal ∂ν :=
          mul_le_mul' (ENNReal.rpow_le_rpow hA (sub_nonneg.2 hq))
            (lintegral_mono_ae (hM.mono fun y hy => by gcongr))
      _ = A ^ (p.toReal - 1) * M * ∫⁻ y, f y ^ p.toReal ∂ν := by
          rw [lintegral_const_mul'' _ (hf.pow_const _), mul_assoc]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hf.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  calc ∫⁻ y, g y * f y ∂ν = ((∫⁻ y, g y * f y ∂ν) ^ p.toReal) ^ (1 / p.toReal) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
    _ ≤ (A ^ (p.toReal - 1) * M * ∫⁻ y, f y ^ p.toReal ∂ν) ^ (1 / p.toReal) := by gcongr
    _ = A ^ (1 - p.toReal⁻¹) * M ^ p.toReal⁻¹ * (∫⁻ y, f y ^ p.toReal ∂ν) ^ (1 / p.toReal) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, one_div]
        congr 3
        field_simp

omit [SFinite ν] in
/-- **Schur's test at one point**: for `1 ≤ p ≤ ∞`, an almost everywhere strongly measurable
`g : Y → ℂ` with `∫ |g| dν ≤ A` and `|g| ≤ M` almost everywhere, and an almost everywhere strongly
measurable `f : Y → ℂ`, `|∫ g f dν| ≤ A^(1 - 1/p) M^(1/p) ‖f‖_p`, with `1/∞ = 0`. For a row
`g = κ(x, ·)` of a kernel this bounds the integral operator at the point `x`. The bound
`|∫ g f| ≤ ∫ |g| |f|` reduces it to `MeasureTheory.lintegral_mul_le_of_schur_row`. -/
theorem enorm_integral_mul_le_of_schur_row {p : ℝ≥0∞} (hp : 1 ≤ p) {g f : Y → ℂ}
    (hg : AEStronglyMeasurable g ν) (hf : AEStronglyMeasurable f ν) {A M : ℝ≥0∞}
    (hA : ∫⁻ y, ‖g y‖ₑ ∂ν ≤ A) (hM : ∀ᵐ y ∂ν, ‖g y‖ₑ ≤ M) :
    ‖∫ y, g y * f y ∂ν‖ₑ ≤ A ^ (1 - p.toReal⁻¹) * M ^ p.toReal⁻¹ * eLpNorm f p ν :=
  calc ‖∫ y, g y * f y ∂ν‖ₑ ≤ ∫⁻ y, ‖g y‖ₑ * ‖f y‖ₑ ∂ν := by
        refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
        simp_rw [eNorm_mul]
    _ ≤ A ^ (1 - p.toReal⁻¹) * M ^ p.toReal⁻¹ * eLpNorm (fun y => ‖f y‖ₑ) p ν :=
        lintegral_mul_le_of_schur_row hp hg.aemeasurable.eNorm hf.aemeasurable.eNorm hA hM
    _ = A ^ (1 - p.toReal⁻¹) * M ^ p.toReal⁻¹ * eLpNorm f p ν := by
        rw [eLpNorm_eNorm f hf]

end MeasureTheory
