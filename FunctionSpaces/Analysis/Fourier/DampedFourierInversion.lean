/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Damped Fourier inversion for smooth compactly supported functions

Let `h : ℝ → ℝ` be smooth with compact support. Then `G(τ) = h(τ) e^τ` is again smooth with
compact support, hence a Schwartz function (`Rd.expMulSchwartz`, Mathlib's
`HasCompactSupport.toSchwartzMap`), and Fourier inversion for `G` (Mathlib's normalisation
`𝓕G(ξ) = ∫ e^(-2πixξ) G(x) dx`, `FourierPair.fourierInv_fourier_eq`) writes `h` as a
superposition of damped exponentials:

`h(τ) = G(τ) e^(-τ) = ∫ 𝓕G(ξ) e^(-(1 - 2πiξ) τ) dξ`   (`Rd.ofReal_eq_integral_fourier_expMul`).

With `τ = 2σs` and `w(ξ) = σ (1 - 4πiξ)` the exponential splits as
`e^(-(1 - 2πiξ) 2σs) = e^(-σs) e^(-w(ξ) s)` (`Rd.ofReal_two_mul_eq_integral_fourier_expMul`).
Applied to `s = ν²` for the frequencies `ν` of a spectral basis, this represents the spectral
multiplier `h(2σL)` through the heat semigroup at the real time `σ` and at the complex times
`w(ξ)`, `Re w(ξ) = σ`.

The transform `𝓕G` is a Schwartz function, so `‖𝓕G(ξ)‖ (1 + |ξ|)^n` is integrable for every `n`
(`Rd.integrable_fourier_expMul_mul_pow`, Mathlib's `SchwartzMap.integrable_pow_mul`), and so is
`‖𝓕G(ξ)‖ ‖1 - 4πiξ‖^n = ‖𝓕G(ξ)‖ (‖w(ξ)‖/σ)^n`
(`Rd.integrable_norm_fourier_expMul_mul_norm_pow`). This integrability makes the constant of the
kernel bound under Gaussian heat-kernel bounds finite. The same representation, with `ĝ(u)` in
place of `𝓕G(ξ)`, is the formula (3.6) in the proof of Theorem 3.1 of
Coulhon–Kerkyacharian–Petrushev (J. Fourier Anal. Appl. 18, 2012).
-/

@[expose] public section

open MeasureTheory Complex Filter
open scoped FourierTransform SchwartzMap Real

namespace Rd

variable {h : ℝ → ℝ}

/-- `τ ↦ h(τ) e^τ` is smooth for smooth real `h` (Mathlib's `Complex.contDiff_exp`). -/
theorem contDiff_expMul (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun τ : ℝ => (h τ : ℂ) * cexp τ :=
  (ofRealCLM.contDiff.comp hs).mul (Complex.contDiff_exp.comp ofRealCLM.contDiff)

/-- `τ ↦ h(τ) e^τ` has compact support if `h` has: it vanishes wherever `h` does (Mathlib's
`HasCompactSupport.comp_left`, `HasCompactSupport.mul_right`). -/
theorem hasCompactSupport_expMul (hh : HasCompactSupport h) :
    HasCompactSupport fun τ : ℝ => (h τ : ℂ) * cexp τ :=
  (hh.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero).mul_right (f' := fun τ : ℝ => cexp τ)

/-- The **damped symbol** `G(τ) = h(τ) e^τ` of a smooth compactly supported real `h`, as a
Schwartz function on `ℝ` (Mathlib's `HasCompactSupport.toSchwartzMap`). -/
noncomputable def expMulSchwartz (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h)
    (hh : HasCompactSupport h) : 𝓢(ℝ, ℂ) :=
  (hasCompactSupport_expMul hh).toSchwartzMap (contDiff_expMul hs)

/-- The damped symbol takes the values `G(τ) = h(τ) e^τ`. -/
@[simp]
theorem expMulSchwartz_apply (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h)
    (hh : HasCompactSupport h) (τ : ℝ) : expMulSchwartz hs hh τ = (h τ : ℂ) * cexp τ :=
  rfl

/-- **Fourier inversion for the damped symbol**: `G(τ) = ∫ 𝓕G(ξ) e^(2πiξτ) dξ` for every real
`τ` (Mathlib's `FourierPair.fourierInv_fourier_eq` on the Schwartz space,
`SchwartzMap.fourierInv_coe`, `Real.fourierInv_eq'`). -/
theorem expMulSchwartz_eq_integral_fourier (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h)
    (hh : HasCompactSupport h) (τ : ℝ) :
    expMulSchwartz hs hh τ = ∫ ξ : ℝ, 𝓕 (expMulSchwartz hs hh) ξ * cexp (2 * π * ξ * τ * I) := by
  conv_lhs => rw [← FourierPair.fourierInv_fourier_eq (F := 𝓢(ℝ, ℂ)) (expMulSchwartz hs hh)]
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [smul_eq_mul, Real.inner_apply]
  rw [mul_comm]
  push_cast
  ring_nf

/-- **Damped Fourier inversion**: for a smooth compactly supported real `h`, the damped symbol
`G(τ) = h(τ) e^τ` (`Rd.expMulSchwartz`) satisfies, for every real `τ`,
`h(τ) = ∫ 𝓕G(ξ) e^(-(1 - 2πiξ) τ) dξ`, with Mathlib's normalisation
`𝓕G(ξ) = ∫ e^(-2πixξ) G(x) dx`. Multiply the inversion formula
(`Rd.expMulSchwartz_eq_integral_fourier`) by `e^(-τ)`. -/
theorem ofReal_eq_integral_fourier_expMul (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h)
    (hh : HasCompactSupport h) (τ : ℝ) :
    (h τ : ℂ) = ∫ ξ : ℝ, 𝓕 (expMulSchwartz hs hh) ξ * cexp (-((1 - 2 * π * ξ * I) * τ)) := by
  have h1 : (h τ : ℂ) = expMulSchwartz hs hh τ * cexp (-τ) := by
    rw [expMulSchwartz_apply, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
      mul_one]
  rw [h1, expMulSchwartz_eq_integral_fourier, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [mul_assoc, ← Complex.exp_add]
  ring_nf

/-- **Damped Fourier inversion in heat-semigroup form**: for a smooth compactly supported real
`h` with damped symbol `G` (`Rd.expMulSchwartz`) and all real `σ`, `s`,
`h(2σs) = ∫ 𝓕G(ξ) e^(-σs) e^(-w(ξ) s) dξ` with `w(ξ) = σ (1 - 4πiξ)`, since
`(1 - 2πiξ) 2σs = σs + w(ξ) s` (`Rd.ofReal_eq_integral_fourier_expMul` at `τ = 2σs`). -/
theorem ofReal_two_mul_eq_integral_fourier_expMul (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h)
    (hh : HasCompactSupport h) (σ s : ℝ) :
    (h (2 * σ * s) : ℂ) = ∫ ξ : ℝ, 𝓕 (expMulSchwartz hs hh) ξ *
      (((Real.exp (-σ * s) : ℝ) : ℂ) * cexp (-((σ : ℂ) * (1 - 4 * π * ξ * I)) * s)) := by
  rw [ofReal_eq_integral_fourier_expMul hs hh]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [ofReal_exp, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **The transform of the damped symbol decays faster than every power**: for a smooth compactly
supported real `h` with damped symbol `G` (`Rd.expMulSchwartz`) and every `n ∈ ℕ`,
`ξ ↦ ‖𝓕G(ξ)‖ (1 + |ξ|)^n` is integrable. Expand `(1 + |ξ|)^n` by the binomial theorem (`add_pow`);
each `|ξ|^k ‖𝓕G(ξ)‖` is integrable since `𝓕G` is a Schwartz function (Mathlib's
`SchwartzMap.integrable_pow_mul`). -/
theorem integrable_fourier_expMul_mul_pow (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h)
    (hh : HasCompactSupport h) (n : ℕ) :
    Integrable fun ξ : ℝ => ‖𝓕 (expMulSchwartz hs hh) ξ‖ * (1 + |ξ|) ^ n := by
  have h1 : ∀ ξ : ℝ, ‖𝓕 (expMulSchwartz hs hh) ξ‖ * (1 + |ξ|) ^ n = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * (‖ξ‖ ^ k * ‖𝓕 (expMulSchwartz hs hh) ξ‖) := by
    intro ξ
    rw [add_comm, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, Real.norm_eq_abs]
    ring
  simp_rw [h1]
  exact integrable_finsetSum _ fun k _ =>
    ((𝓕 (expMulSchwartz hs hh)).integrable_pow_mul volume k).const_mul _

/-- `‖1 - 4πiξ‖ ≤ 4π (1 + |ξ|)` for real `ξ`, by the triangle inequality (Mathlib's
`norm_sub_le`) and `1 ≤ 4π` (`Real.two_le_pi`). -/
theorem norm_one_sub_four_pi_mul_I_le (ξ : ℝ) :
    ‖(1 : ℂ) - 4 * π * ξ * I‖ ≤ 4 * π * (1 + |ξ|) := by
  calc ‖(1 : ℂ) - 4 * π * ξ * I‖ ≤ ‖(1 : ℂ)‖ + ‖(4 * π * ξ * I : ℂ)‖ := norm_sub_le _ _
    _ = 1 + 4 * π * |ξ| := by
        rw [norm_one, norm_mul, Complex.norm_I, mul_one,
          show (4 * π * ξ : ℂ) = ((4 * π * ξ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * π)]
    _ ≤ 4 * π * (1 + |ξ|) := by nlinarith [Real.two_le_pi, abs_nonneg ξ]

/-- **The integrability behind the kernel bound**: for a smooth compactly supported real `h`
with damped symbol `G` (`Rd.expMulSchwartz`) and every `n ∈ ℕ`,
`ξ ↦ ‖𝓕G(ξ)‖ ‖1 - 4πiξ‖^n` is integrable. Here `‖1 - 4πiξ‖ = ‖w(ξ)‖/σ` for
`w(ξ) = σ (1 - 4πiξ)`; the bound `‖1 - 4πiξ‖ ≤ 4π (1 + |ξ|)`
(`Rd.norm_one_sub_four_pi_mul_I_le`) reduces it to `Rd.integrable_fourier_expMul_mul_pow`. -/
theorem integrable_norm_fourier_expMul_mul_norm_pow (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h)
    (hh : HasCompactSupport h) (n : ℕ) :
    Integrable fun ξ : ℝ => ‖𝓕 (expMulSchwartz hs hh) ξ‖ * ‖(1 : ℂ) - 4 * π * ξ * I‖ ^ n := by
  refine ((integrable_fourier_expMul_mul_pow hs hh n).const_mul ((4 * π) ^ n)).mono'
    (by fun_prop) (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity), mul_left_comm, ← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_one_sub_four_pi_mul_I_le ξ) n) (norm_nonneg _)

end Rd
