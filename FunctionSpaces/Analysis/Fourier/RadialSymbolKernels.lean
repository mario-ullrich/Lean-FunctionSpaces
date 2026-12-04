/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/
module

public import FunctionSpaces.Analysis.Fourier.LittlewoodPaleyKernels
public import FunctionSpaces.Analysis.PowerWeights

/-!
# Kernels of radial symbols on `ℝ^n`

Let `V` be a finite-dimensional real inner product space of dimension `n`, such as `ℝ^n`, and let
`h : ℝ → ℝ` be smooth with compact support. The **radial symbol** `G(ξ) = h(‖ξ‖²)`
(`Rd.radialSymbol`) is smooth with compact support (`Rd.contDiff_radialSymbol`,
`Rd.hasCompactSupport_radialSymbol`), hence a Schwartz function (`Rd.radialSymbolSchwartz`,
Mathlib's `HasCompactSupport.toSchwartzMap`). Its inverse Fourier transform, the **radial
kernel** `Φ = 𝓕⁻¹ G` (`Rd.radialKernel`), is the inverse Fourier transform of a Schwartz function
(`Rd.radialKernel_eq_fourierInv_radialSymbolSchwartz`), so it is integrable with `𝓕Φ = G`
(`Rd.integrable_radialKernel`, `Rd.fourier_radialKernel`). Its dilation
`Φ_{2^k}(y) = 2^(kn) Φ(2^k y)` (`Rd.dilate`) has the rescaled symbol
`𝓕Φ_{2^k}(ξ) = h(‖ξ‖²/4^k)` (`Rd.fourier_dilate_radialKernel`) and the `L_1` norm of `Φ`
(`Rd.integral_norm_dilate`).

These kernels represent the smooth radial Fourier multipliers `h(|m|²/4^k)` on the torus as
convolutions (`FunctionSpaces.Torus.FourierMultiplierKernels`).
-/

@[expose] public section

open MeasureTheory
open scoped FourierTransform SchwartzMap

namespace Rd

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The **radial symbol** `G(ξ) = h(‖ξ‖²)` of a real function `h`, as a complex function on
`V`. -/
noncomputable def radialSymbol (h : ℝ → ℝ) (ξ : V) : ℂ :=
  ((h (‖ξ‖ ^ 2) : ℝ) : ℂ)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The radial symbol of a smooth `h` is smooth, since `ξ ↦ ‖ξ‖²` is smooth (Mathlib's
`contDiff_norm_sq`). -/
theorem contDiff_radialSymbol {h : ℝ → ℝ} (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (radialSymbol (V := V) h) :=
  Complex.ofRealCLM.contDiff.comp (hs.comp (contDiff_norm_sq ℝ))

omit [MeasurableSpace V] [BorelSpace V] in
/-- The radial symbol of a compactly supported `h` has compact support: if `h(u) = 0` for
`|u| ≥ R`, then `h(‖ξ‖²) = 0` outside the closed ball of radius `max(R, 1)`, where
`‖ξ‖² ≥ ‖ξ‖ > R`. -/
theorem hasCompactSupport_radialSymbol {h : ℝ → ℝ} (hh : HasCompactSupport h) :
    HasCompactSupport (radialSymbol (V := V) h) := by
  obtain ⟨R, -, hR⟩ := hh.exists_pos_le_norm
  refine HasCompactSupport.intro (isCompact_closedBall (0 : V) (max R 1)) fun ξ hξ => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hξ
  have h1 : 1 < ‖ξ‖ := (le_max_right R 1).trans_lt hξ
  have hRξ : R ≤ ‖ξ‖ ^ 2 := by nlinarith [le_max_left R 1]
  rw [radialSymbol, hR _ (by rwa [Real.norm_of_nonneg (by positivity)]), Complex.ofReal_zero]

/-- The **radial kernel** `Φ = 𝓕⁻¹ G`, the inverse Fourier transform of the radial symbol
`G(ξ) = h(‖ξ‖²)`. -/
noncomputable def radialKernel (h : ℝ → ℝ) : V → ℂ :=
  𝓕⁻ (radialSymbol (V := V) h)

/-- The radial symbol of a smooth compactly supported `h` as a **Schwartz function** (Mathlib's
`HasCompactSupport.toSchwartzMap`). -/
noncomputable def radialSymbolSchwartz {h : ℝ → ℝ} (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h)
    (hh : HasCompactSupport h) : 𝓢(V, ℂ) :=
  (hasCompactSupport_radialSymbol hh).toSchwartzMap (contDiff_radialSymbol hs)

/-- For smooth compactly supported `h`, the radial kernel is the inverse Fourier transform of the
Schwartz function `G` (Mathlib's `SchwartzMap.fourierInv_coe`). -/
theorem radialKernel_eq_fourierInv_radialSymbolSchwartz {h : ℝ → ℝ}
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (hh : HasCompactSupport h) :
    radialKernel (V := V) h = ⇑(𝓕⁻ (radialSymbolSchwartz (V := V) hs hh) : 𝓢(V, ℂ)) := by
  rw [SchwartzMap.fourierInv_coe]
  rfl

/-- The radial kernel of a smooth compactly supported `h` is integrable, being a Schwartz
function. -/
theorem integrable_radialKernel {h : ℝ → ℝ} (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h)
    (hh : HasCompactSupport h) : Integrable (radialKernel (V := V) h) := by
  rw [radialKernel_eq_fourierInv_radialSymbolSchwartz hs hh]
  exact SchwartzMap.integrable _

/-- **The Fourier transform of the radial kernel is the radial symbol**: `𝓕Φ = G` for smooth
compactly supported `h`, by Fourier inversion on the Schwartz space (Mathlib's
`FourierInvPair.fourier_fourierInv_eq`). -/
theorem fourier_radialKernel {h : ℝ → ℝ} (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h)
    (hh : HasCompactSupport h) : 𝓕 (radialKernel (V := V) h) = radialSymbol h := by
  rw [radialKernel_eq_fourierInv_radialSymbolSchwartz hs hh, ← SchwartzMap.fourier_coe,
    FourierInvPair.fourier_fourierInv_eq]
  rfl

/-- **The dilated radial kernel has the rescaled symbol**: for smooth compactly supported `h`,
`𝓕Φ_{2^k}(ξ) = h(‖ξ‖²/4^k)` for the dilation `Φ_{2^k}(y) = 2^(kn) Φ(2^k y)`, `n = dim V`, since
`𝓕Φ_{2^k}(ξ) = 𝓕Φ(2^(-k) ξ)` (`Rd.fourier_dilate`, `Rd.norm_two_pow_inv_smul`). -/
theorem fourier_dilate_radialKernel {h : ℝ → ℝ} (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h)
    (hh : HasCompactSupport h) (k : ℕ) (ξ : V) :
    𝓕 (dilate ((2 : ℝ) ^ k) (radialKernel (V := V) h)) ξ = ((h (‖ξ‖ ^ 2 / 4 ^ k) : ℝ) : ℂ) := by
  rw [fourier_dilate _ (by positivity), fourier_radialKernel hs hh, radialSymbol,
    norm_two_pow_inv_smul, div_pow, Real.two_pow_sq_eq_four_pow]

end Rd
