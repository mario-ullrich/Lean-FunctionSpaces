/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/
module

public import FunctionSpaces.Torus.PeriodicHeatKernel
public import FunctionSpaces.Torus.FourierMultiplierKernels
public import FunctionSpaces.MeasureSpaces.Spectral.GaussianBound

/-!
# Gaussian bounds of the heat kernel of the Fourier basis

The Fourier basis of `L_2(𝕋^d)` with the frequencies `ν_m = |m|` (`Torus.fourierEigenbasis`,
`Torus.frequencyBound_fourierEigenbasis`) satisfies the hypotheses of the theorem that Gaussian
heat-kernel bounds give the kernel bound (`FunctionSpaces.MeasureSpaces.Spectral.GaussianBound`).

* **The heat kernel is a product of heat kernels of the circle**
  (`Torus.heatKernel_fourierEigenbasis`): for `t > 0`,
  `p_t(x, y) = ∏_j θ_t(x_j - y_j)` with `θ_t(z) = ∑_{n ∈ ℤ} e^(-t n²) e_n(z)`
  (`Torus.circleHeatKernel`, `Torus.tsum_exp_mul_mFourier_mul_conj_eq_prod`).
* **The volume is doubling** (`Torus.ballDoubling_volume`) with constant `2^d`
  (`Torus.volume_ball_two_mul_le`), and `μ(B(x, r)) ≤ 2^d r^d`
  (`Torus.measureReal_ball_le_two_pow_mul_pow`).
* **The power Gaussian bound** (`Torus.powerGaussianBound_fourierEigenbasis`):
  `|p_t(x, y)| t^(d/2) ≤ (5√π)^d e^(-π² ρ(x, y)²/t)` for `0 < t ≤ 1`, with the sup metric `ρ` of
  the torus, from the bound `|θ_t(u)| ≤ 5 (π/t)^(1/2) e^(-π² ‖u‖²/t)` of the heat kernel of the
  circle (`Torus.norm_circleHeatKernel_le`), multiplied over the coordinates
  (`Torus.norm_prod_circleHeatKernel_sub_le`).
* **The Gaussian bound** (`Torus.gaussianBound_fourierEigenbasis`):
  `|p_t(x, y)| (μ(B(x, √t)) μ(B(y, √t)))^(1/2) ≤ (10√π)^d e^(-π² ρ(x, y)²/t)`, since
  `μ(B(x, √t)) ≤ 2^d t^(d/2)`.
* **The kernel bound from the general theorems**
  (`Torus.kernelBound_fourierEigenbasis_of_gaussianBound`): the kernel bound of the Fourier basis
  follows from the Gaussian bound and doubling
  (`ContinuousSpectralBasis.GaussianBound.kernelBound`), and from the power Gaussian bound and the
  volume bound (`Torus.kernelBound_fourierEigenbasis_of_powerGaussianBound`). This checks the
  general theorems against the direct proof `Torus.kernelBound_fourierEigenbasis`, which gives the
  explicit constant `‖𝓕⁻¹[h(|·|²)]‖_{L_1(ℝ^d)}`.
-/

@[expose] public section

open MeasureTheory Metric UnitAddTorus ComplexConjugate
open scoped ENNReal NNReal TorusHaar Real

namespace Torus

variable {d : Type*} [Fintype d]

/-- **The heat kernel of the Fourier basis**: with the frequencies `ν_m = |m|` and `t > 0`,
`p_t(x, y) = ∑_m e^(-t |m|²) e_m(x) conj(e_m(y)) = ∏_j θ_t(x_j - y_j)`
(`Torus.tsum_exp_mul_mFourier_mul_conj_eq_prod`). -/
theorem heatKernel_fourierEigenbasis {t : ℝ} (ht : 0 < t) (x y : UnitAddTorus d) :
    (fourierEigenbasis d).heatKernel (fun m => ‖latticeVec m‖) t x y =
      ∏ j, circleHeatKernel t (x j - y j) := by
  simp only [ContinuousSpectralBasis.heatKernel, fourierEigenbasis_basisFun, trigMonomial_apply]
  exact tsum_exp_mul_mFourier_mul_conj_eq_prod ht x y

/-- **The heat trace of the Fourier basis converges pointwise**: `∑_m e^(-t |m|²) |e_m(x)|² < ∞`
for `t > 0`, since `|e_m(x)| = 1` (`Torus.summable_exp_neg_mul_norm_latticeVec_sq`). -/
theorem summable_exp_neg_mul_norm_basisFun_fourierEigenbasis_sq {t : ℝ} (ht : 0 < t)
    (x : UnitAddTorus d) :
    Summable fun m : d → ℤ =>
      Real.exp (-t * ‖latticeVec m‖ ^ 2) * ‖(fourierEigenbasis d).basisFun m x‖ ^ 2 := by
  simpa only [fourierEigenbasis_basisFun, norm_trigMonomial_apply, one_pow, mul_one] using
    summable_exp_neg_mul_norm_latticeVec_sq (d := d) ht

/-- **The volume of the torus is doubling** with constant `2^d`: `μ(B(x, 2r)) ≤ 2^d μ(B(x, r))`
for every `x` and `r` (`Torus.volume_ball_two_mul_le`). -/
theorem ballDoubling_volume :
    (volume : Measure (UnitAddTorus d)).BallDoubling (2 ^ Fintype.card d) where
  measure_ball_two_le_same x r := by
    rw [ENNReal.coe_pow, ENNReal.coe_ofNat]
    exact volume_ball_two_mul_le x r

/-- **Upper volume bound of power type**: `μ(B(x, r)) ≤ 2^d r^d` for `r ≥ 0`, the volume
hypothesis `μ(B(x, r)) ≤ κ r^q` of the power Gaussian bound with `κ = 2^d` and `q = d`
(`Torus.measureReal_ball_le_pow`). -/
theorem measureReal_ball_le_two_pow_mul_pow (x : UnitAddTorus d) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) ≤ 2 ^ Fintype.card d * r ^ (Fintype.card d : ℝ) := by
  rw [Real.rpow_natCast, ← mul_pow]
  exact measureReal_ball_le_pow x hr

/-- **The power Gaussian bound of the Fourier basis**: with the frequencies `|m|`, for
`0 < t ≤ 1`, `|p_t(x, y)| t^(d/2) ≤ (5√π)^d e^(-π² ρ(x, y)²/t)`, with the sup metric of the
torus (`Torus.heatKernel_fourierEigenbasis`, `Torus.norm_prod_circleHeatKernel_sub_le`, and
`(π/t)^(1/2) t^(1/2) = π^(1/2)` by Mathlib's `Real.sqrt_div`). -/
theorem powerGaussianBound_fourierEigenbasis :
    (fourierEigenbasis d).PowerGaussianBound (fun m => ‖latticeVec m‖) (Fintype.card d : ℝ)
      ((5 * √π) ^ Fintype.card d) (π ^ 2) where
  pos := by positivity
  summable _ ht _ x := summable_exp_neg_mul_norm_basisFun_fourierEigenbasis_sq ht x
  le t ht ht1 x y := by
    rw [heatKernel_fourierEigenbasis ht, Real.rpow_natCast]
    calc ‖∏ j, circleHeatKernel t (x j - y j)‖ * √t ^ Fintype.card d
        ≤ (5 * √(π / t)) ^ Fintype.card d * Real.exp (-π ^ 2 * dist x y ^ 2 / t) *
            √t ^ Fintype.card d :=
          mul_le_mul_of_nonneg_right (norm_prod_circleHeatKernel_sub_le ht ht1 x y)
            (by positivity)
      _ = (5 * √(π / t) * √t) ^ Fintype.card d * Real.exp (-π ^ 2 * dist x y ^ 2 / t) := by
          rw [mul_pow]
          ring
      _ = (5 * √π) ^ Fintype.card d * Real.exp (-π ^ 2 * dist x y ^ 2 / t) := by
          rw [mul_assoc 5, Real.sqrt_div Real.pi_pos.le,
            div_mul_cancel₀ _ (Real.sqrt_pos.2 ht).ne']

/-- **The Gaussian bound of the Fourier basis**: with the frequencies `|m|`, for `0 < t ≤ 1`,
`|p_t(x, y)| (μ(B(x, √t)) μ(B(y, √t)))^(1/2) ≤ (10√π)^d e^(-π² ρ(x, y)²/t)`, from the power
Gaussian bound (`Torus.powerGaussianBound_fourierEigenbasis`) and
`μ(B(x, √t)) ≤ (2√t)^d` (`Torus.measureReal_ball_le_pow`). -/
theorem gaussianBound_fourierEigenbasis :
    (fourierEigenbasis d).GaussianBound (fun m => ‖latticeVec m‖)
      ((10 * √π) ^ Fintype.card d) (π ^ 2) where
  pos := by positivity
  summable _ ht _ x := summable_exp_neg_mul_norm_basisFun_fourierEigenbasis_sq ht x
  le t ht ht1 x y := by
    have hV : √(volume.real (ball x √t) * volume.real (ball y √t)) ≤
        (2 * √t) ^ Fintype.card d := by
      rw [Real.sqrt_le_left (by positivity)]
      calc volume.real (ball x √t) * volume.real (ball y √t)
          ≤ (2 * √t) ^ Fintype.card d * (2 * √t) ^ Fintype.card d :=
            mul_le_mul (measureReal_ball_le_pow x (Real.sqrt_nonneg t))
              (measureReal_ball_le_pow y (Real.sqrt_nonneg t)) measureReal_nonneg
              (by positivity)
        _ = ((2 * √t) ^ Fintype.card d) ^ 2 := by ring
    have hP := powerGaussianBound_fourierEigenbasis.le t ht ht1 x y
    rw [Real.rpow_natCast] at hP
    calc ‖(fourierEigenbasis d).heatKernel (fun m => ‖latticeVec m‖) t x y‖ *
          √(volume.real (ball x √t) * volume.real (ball y √t))
        ≤ ‖(fourierEigenbasis d).heatKernel (fun m => ‖latticeVec m‖) t x y‖ *
            (2 * √t) ^ Fintype.card d :=
          mul_le_mul_of_nonneg_left hV (norm_nonneg _)
      _ = 2 ^ Fintype.card d * (‖(fourierEigenbasis d).heatKernel (fun m => ‖latticeVec m‖)
            t x y‖ * √t ^ Fintype.card d) := by
          rw [mul_pow]
          ring
      _ ≤ 2 ^ Fintype.card d * ((5 * √π) ^ Fintype.card d *
            Real.exp (-π ^ 2 * dist x y ^ 2 / t)) :=
          mul_le_mul_of_nonneg_left hP (by positivity)
      _ = (10 * √π) ^ Fintype.card d * Real.exp (-π ^ 2 * dist x y ^ 2 / t) := by
          rw [show (10 : ℝ) * √π = 2 * (5 * √π) by ring, mul_pow 2 (5 * √π)]
          ring

/-- **The kernel bound of the Fourier basis from Gaussian heat-kernel bounds**: the Gaussian bound
(`Torus.gaussianBound_fourierEigenbasis`), the doubling of the volume
(`Torus.ballDoubling_volume`) and the frequency bound (`Torus.frequencyBound_fourierEigenbasis`)
give the kernel bound by `ContinuousSpectralBasis.GaussianBound.kernelBound`. This checks the
general theorem against the direct proof `Torus.kernelBound_fourierEigenbasis`. -/
theorem kernelBound_fourierEigenbasis_of_gaussianBound :
    (fourierEigenbasis d).KernelBound (fun m => ‖latticeVec m‖) :=
  gaussianBound_fourierEigenbasis.kernelBound ballDoubling_volume frequencyBound_fourierEigenbasis

/-- **The kernel bound of the Fourier basis from the power Gaussian bound**: the power Gaussian
bound (`Torus.powerGaussianBound_fourierEigenbasis`), the volume bound `μ(B(x, r)) ≤ 2^d r^d`
(`Torus.measureReal_ball_le_two_pow_mul_pow`) and the frequency bound give the kernel bound by
`ContinuousSpectralBasis.PowerGaussianBound.kernelBound_of_measureReal_ball_le`, the route with
the volume bound in place of doubling. -/
theorem kernelBound_fourierEigenbasis_of_powerGaussianBound :
    (fourierEigenbasis d).KernelBound (fun m => ‖latticeVec m‖) :=
  powerGaussianBound_fourierEigenbasis.kernelBound_of_measureReal_ball_le
    (fun x _ hr => measureReal_ball_le_two_pow_mul_pow x hr.le) frequencyBound_fourierEigenbasis

end Torus
