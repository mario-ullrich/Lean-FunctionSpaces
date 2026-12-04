/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/
module

public import FunctionSpaces.MeasureSpaces.Spectral.SpectralBesselPotential
public import ApproximationSpaces.Decompositions.DelayedProjection

/-!
# Smooth dyadic blocks of diffusion polynomials in `L_p`

Let `(e_i)` be a continuous spectral basis of `L_2(μ)` (`ContinuousSpectralBasis`) with bounded
continuous representatives `ẽ_i` and levels `λ(i)`, let `ν_i` be frequencies comparable to the
levels with constant `c ≥ 1` (`ContinuousSpectralBasis.FrequencyBound`), and assume the kernel
bound (`ContinuousSpectralBasis.KernelBound`). The cut-off multipliers
`T_{η,k} f = ∑_i η(ν_i²/4^k) ⟨ẽ_i, f⟩ ẽ_i` of the spectral cut-off `η`
(`ContinuousSpectralBasis.spectralCutoff`) describe the Besov spaces of the diffusion polynomials
in `L_p` for every `1 ≤ p ≤ ∞`, by smooth dyadic blocks.

* **A delayed projection scheme** (`ContinuousSpectralBasis.cutoffProjectionScheme`,
  `ContinuousSpectralBasis.delayedBlockNorm_cutoffProjectionScheme`): fix `k₀` with `c ≤ 2^k₀`.
  The operators `P_k = T_{η,k+k₀}` are bounded on `L_p` uniformly in `k`, fix the diffusion
  polynomials of level `< 2^k` (a level `< 2^k` has frequency `≤ c 2^k ≤ 2^(k+k₀)`, where
  `η = 1`; `ContinuousSpectralBasis.multiplier_spectralCutoff_eq_self`) and take values in the
  diffusion polynomials of level `< 2^(k+2k₀+2)` (a frequency `< 2^(k+k₀+1)` has level
  `≤ c (2^(k+k₀+1) + 1) < 2^(k+2k₀+2)`;
  `ContinuousSpectralBasis.multiplier_spectralCutoff_mem_basisScheme`). So they form a delayed
  projection scheme with delay `2k₀ + 2` (`ApproximationScheme.DelayedProjectionScheme`).
* **The limit is `f`** (`ContinuousSpectralBasis.tendsto_spectralCoeff_multiplier_spectralCutoff`,
  `ContinuousSpectralBasis.KernelBound.eq_of_tendsto_multiplier_spectralCutoff`): each coefficient
  of `T_{η,k} f` equals that of `f` for large `k`, so a limit of `T_{η,k+k₀} f` in `L_p` has the
  coefficients of `f` and is `f`, since the coefficients determine the elements of `L_p`.
* **Besov spaces by smooth dyadic blocks** (`ContinuousSpectralBasis.memBesov_iff_dyadicBlocks`):
  for `1 ≤ p ≤ ∞`, `s > 0` and `1 ≤ q ≤ ∞`, `f ∈ B^s_{p,q}` iff

  `‖T_{η,k₀} f‖_p + ‖(2^(ks) ‖T_{η,k+k₀+1} f - T_{η,k+k₀} f‖_p)_k‖_{ℓ_q} < ∞`.

  A finite block quasi-norm makes `T_{η,k+k₀} f` converge, and its limit is `f`; so no density
  hypothesis is needed, also for `p = ∞`.

* **One multiplier per block** (`ContinuousSpectralBasis.memBesov_iff_dyadicBumpBlocks`): with
  the dyadic bump `φ(v) = η(v) - η(4v)`, the block is the multiplier
  `T_{η,k+1} - T_{η,k} = T_{φ,k+1}` (`ContinuousSpectralBasis.multiplier_dyadicBump`), so
  `f ∈ B^s_{p,q}` iff `‖T_{η,k₀} f‖_p + ‖(2^(ks) ‖T_{φ,k+k₀+1} f‖_p)_k‖_{ℓ_q} < ∞`.

The theorem is the analogue under the kernel bound of the identification of the Besov spaces
defined by smooth spectral blocks with the approximation spaces, Coulhon, Kerkyacharian and
Petrushev, J. Fourier Anal. Appl. 18 (2012), Definition 6.1 and Proposition 6.2; at `p = ∞` it
holds in `L_∞` itself, where they work in the uniformly continuous bounded functions.
-/

@[expose] public section

open MeasureTheory Filter Topology Function FunctionScheme
open scoped ENNReal BoundedContinuousFunction

open ENNReal (lqNorm dyadicWeight)

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]

namespace ContinuousSpectralBasis

variable {ι : Type*} {μ : Measure M} [IsFiniteMeasure μ] {B : ContinuousSpectralBasis ι μ}
  {ν : ι → ℝ} {c : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### The cut-off multipliers as a delayed projection scheme -/

/-- **The cut-off multipliers form a delayed projection scheme**: under the kernel bound and for
`c ≤ 2^k₀`, the operators `P_k = T_{η,k+k₀}` (as real-linear maps on `L_p`) are uniformly bounded
(`ContinuousSpectralBasis.KernelBound.exists_norm_multiplier_le`), fix the approximants of
complexity `2^k`, since `c 2^k ≤ 2^(k+k₀)`
(`ContinuousSpectralBasis.multiplier_spectralCutoff_eq_self`), and take values in those of
complexity `2^(k+2k₀+2)` of the scheme of the basis in `L_p`
(`ContinuousSpectralBasis.multiplier_spectralCutoff_mem_basisScheme`): with `a = 2^k ≥ 1` and
`b = 2^k₀ ≥ 1`, `c (2^(k+k₀+1) + 1) ≤ b (2ab + 1) = 2ab² + b < 4ab² = 2^(k+2k₀+2)`. So they form
a delayed projection scheme with delay `2k₀ + 2`. -/
noncomputable def cutoffProjectionScheme (hK : B.KernelBound ν) (hν : B.FrequencyBound ν c)
    {k₀ : ℕ} (hk₀ : c ≤ 2 ^ k₀) :
    (B.basisScheme.toLp p).DelayedProjectionScheme (2 * k₀ + 2) where
  P k := (B.multiplier ν spectralCutoff (k + k₀)).restrictScalars ℝ
  mem k f := by
    refine multiplier_spectralCutoff_mem_basisScheme hν ?_ f
    have ha : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
    have hb : (1 : ℝ) ≤ 2 ^ k₀ := one_le_pow₀ one_le_two
    have hab : (1 : ℝ) ≤ 2 ^ k * 2 ^ k₀ := one_le_mul_of_one_le_of_one_le ha hb
    have hlt : (2 : ℝ) ^ k₀ < 2 * (2 ^ k * 2 ^ k₀) * 2 ^ k₀ := by
      nth_rewrite 1 [← one_mul ((2 : ℝ) ^ k₀)]
      exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
    have h1 : (2 : ℝ) ^ (k + k₀ + 1) = 2 * (2 ^ k * 2 ^ k₀) := by rw [pow_succ, pow_add]; ring
    have h2 : ((2 ^ (k + (2 * k₀ + 2)) : ℕ) : ℝ) = 4 * (2 ^ k * 2 ^ k₀) * 2 ^ k₀ := by
      push_cast
      rw [pow_add, pow_add, pow_mul']
      ring
    rw [h1, h2]
    calc c * (2 * (2 ^ k * 2 ^ k₀) + 1) ≤ 2 ^ k₀ * (2 * (2 ^ k * 2 ^ k₀) + 1) := by gcongr
      _ < 4 * (2 ^ k * 2 ^ k₀) * 2 ^ k₀ := by nlinarith
  proj k _ ha := by
    refine multiplier_spectralCutoff_eq_self hν ?_ ha
    push_cast
    rw [pow_add, mul_comm]
    exact mul_le_mul_of_nonneg_left hk₀ (by positivity)
  bound := Classical.choose (hK.exists_norm_multiplier_le hν contDiff_spectralCutoff
    hasCompactSupport_spectralCutoff)
  norm_le k := by
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact Classical.choose_spec (hK.exists_norm_multiplier_le hν contDiff_spectralCutoff
      hasCompactSupport_spectralCutoff) p (k + k₀)

/-- The operator of scale `k` of the delayed projection scheme is `T_{η,k+k₀}`. -/
theorem cutoffProjectionScheme_apply (hK : B.KernelBound ν) (hν : B.FrequencyBound ν c)
    {k₀ : ℕ} (hk₀ : c ≤ 2 ^ k₀) (k : ℕ) (f : Lp ℂ p μ) :
    (cutoffProjectionScheme hK hν hk₀).P k f = B.multiplier ν spectralCutoff (k + k₀) f :=
  rfl

/-- **The block quasi-norm of the cut-off multipliers**: the block quasi-norm of the delayed
projection scheme is `‖T_{η,k₀} f‖_p + ‖(2^(ks) ‖T_{η,k+k₀+1} f - T_{η,k+k₀} f‖_p)_k‖_{ℓ_q}`. -/
theorem delayedBlockNorm_cutoffProjectionScheme (hK : B.KernelBound ν)
    (hν : B.FrequencyBound ν c) {k₀ : ℕ} (hk₀ : c ≤ 2 ^ k₀) (s : ℝ) (q : ℝ≥0∞) (f : Lp ℂ p μ) :
    (cutoffProjectionScheme hK hν hk₀).delayedBlockNorm s q f =
      ‖B.multiplier ν spectralCutoff k₀ f‖ₑ + lqNorm q (fun k => dyadicWeight s k *
        ‖B.multiplier ν spectralCutoff (k + k₀ + 1) f -
          B.multiplier ν spectralCutoff (k + k₀) f‖ₑ) := by
  simp only [ApproximationScheme.DelayedProjectionScheme.delayedBlockNorm,
    ApproximationScheme.DelayedProjectionScheme.delayedBlock, cutoffProjectionScheme_apply,
    zero_add, Nat.add_right_comm _ 1 k₀]

/-! ### The limit of the cut-off multipliers -/

/-- **The cut-off multipliers converge coefficientwise**: for every `f ∈ L_p`, `1 ≤ p ≤ ∞`, and
every index `i`, `⟨ẽ_i, T_{η,k} f⟩ → ⟨ẽ_i, f⟩`. The coefficient of `T_{η,k} f` is
`η(ν_i²/4^k) ⟨ẽ_i, f⟩` (`ContinuousSpectralBasis.spectralCoeff_multiplier`), and
`η(ν_i²/4^k) = 1` once `c (λ(i) + 1) ≤ 2^k`
(`ContinuousSpectralBasis.FrequencyBound.spectralCutoff_eq_one_of_level_lt`). -/
theorem tendsto_spectralCoeff_multiplier_spectralCutoff (hν : B.FrequencyBound ν c) (i : ι)
    (f : Lp ℂ p μ) :
    Tendsto (fun k => B.spectralCoeff i (B.multiplier ν spectralCutoff k f)) atTop
      (𝓝 (B.spectralCoeff i f)) := by
  refine tendsto_const_nhds.congr' ?_
  have hev : ∀ᶠ k : ℕ in atTop, c * ((B.level i + 1 : ℕ) : ℝ) ≤ 2 ^ k :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop _
  filter_upwards [hev] with k hk
  rw [spectralCoeff_multiplier hν hasCompactSupport_spectralCutoff,
    hν.spectralCutoff_eq_one_of_level_lt hk (Nat.lt_succ_self _), Complex.ofReal_one, one_mul]

/-- **A limit of the cut-off multipliers is `f`**: under the kernel bound, if
`T_{η,k+k₀} f → g` in `L_p`, `1 ≤ p ≤ ∞`, then `g = f`. The coefficients of `g` are the limits of
those of `T_{η,k+k₀} f`, which are the coefficients of `f`
(`ContinuousSpectralBasis.tendsto_spectralCoeff_multiplier_spectralCutoff`), and the coefficients
determine the element (`ContinuousSpectralBasis.KernelBound.spectralCoeff_injective`). -/
theorem KernelBound.eq_of_tendsto_multiplier_spectralCutoff (hK : B.KernelBound ν)
    (hν : B.FrequencyBound ν c) {k₀ : ℕ} {f g : Lp ℂ p μ}
    (h : Tendsto (fun k => B.multiplier ν spectralCutoff (k + k₀) f) atTop (𝓝 g)) : g = f := by
  refine hK.spectralCoeff_injective hν (funext fun i => ?_)
  exact tendsto_nhds_unique (((B.spectralCoeff i).continuous.tendsto g).comp h)
    ((tendsto_spectralCoeff_multiplier_spectralCutoff hν i f).comp (tendsto_add_atTop_nat k₀))

/-! ### Besov spaces by smooth dyadic blocks -/

/-- **Besov spaces of diffusion polynomials by smooth dyadic blocks**: under the kernel bound,
for `c ≤ 2^k₀`, `1 ≤ p ≤ ∞`, `s > 0` and `1 ≤ q ≤ ∞`, `f ∈ B^s_{p,q}` iff
`‖T_{η,k₀} f‖_p + ‖(2^(ks) ‖T_{η,k+k₀+1} f - T_{η,k+k₀} f‖_p)_k‖_{ℓ_q} < ∞`. The cut-off
multipliers form a delayed projection scheme
(`ContinuousSpectralBasis.cutoffProjectionScheme`), whose blocks characterise the approximation
spaces when `T_{η,k+k₀} f → f`
(`ApproximationScheme.DelayedProjectionScheme.memApprox_iff_delayedBlockNorm_lt_top`). A finite
block quasi-norm makes `T_{η,k+k₀} f` converge
(`ApproximationScheme.DelayedProjectionScheme.exists_tendsto_of_delayedBlockNorm_ne_top`), and
the limit is `f` (`ContinuousSpectralBasis.KernelBound.eq_of_tendsto_multiplier_spectralCutoff`).
This is the analogue under the kernel bound of Coulhon–Kerkyacharian–Petrushev, J. Fourier Anal.
Appl. 18 (2012), Definition 6.1 and Proposition 6.2, for `1 ≤ q ≤ ∞`; at `p = ∞` it holds in
`L_∞` itself, where they work in the uniformly continuous bounded functions. -/
theorem memBesov_iff_dyadicBlocks (hK : B.KernelBound ν) (hν : B.FrequencyBound ν c) {k₀ : ℕ}
    (hk₀ : c ≤ 2 ^ k₀) {s : ℝ} (hs : 0 < s) {q : ℝ≥0∞} (hq : 1 ≤ q) {f : Lp ℂ p μ} :
    B.basisScheme.MemBesov p s q f ↔
      ‖B.multiplier ν spectralCutoff k₀ f‖ₑ + lqNorm q (fun k => dyadicWeight s k *
        ‖B.multiplier ν spectralCutoff (k + k₀ + 1) f -
          B.multiplier ν spectralCutoff (k + k₀) f‖ₑ) < ∞ := by
  set DP := cutoffProjectionScheme (p := p) hK hν hk₀
  rw [memBesov_iff_memApprox, ← delayedBlockNorm_cutoffProjectionScheme hK hν hk₀]
  refine ⟨DP.delayedBlockNorm_lt_top_of_memApprox hs.le hq, fun h => ?_⟩
  obtain ⟨g, hg⟩ := DP.exists_tendsto_of_delayedBlockNorm_ne_top hs hq h.ne
  have hgf : g = f := hK.eq_of_tendsto_multiplier_spectralCutoff hν hg
  rw [hgf] at hg
  exact (DP.memApprox_iff_delayedBlockNorm_lt_top hs hq hg).2 h

/-- **Besov spaces of diffusion polynomials by one multiplier per block**: under the kernel bound,
for `c ≤ 2^k₀`, `1 ≤ p ≤ ∞`, `s > 0` and `1 ≤ q ≤ ∞`, `f ∈ B^s_{p,q}` iff
`‖T_{η,k₀} f‖_p + ‖(2^(ks) ‖T_{φ,k+k₀+1} f‖_p)_k‖_{ℓ_q} < ∞`, with the dyadic bump
`φ(v) = η(v) - η(4v)` (`ContinuousSpectralBasis.dyadicBump`). The block is
`T_{φ,k+k₀+1} = T_{η,k+k₀+1} - T_{η,k+k₀}` (`ContinuousSpectralBasis.multiplier_dyadicBump`), so
this is `ContinuousSpectralBasis.memBesov_iff_dyadicBlocks`; it is the form of the Besov spaces by
smooth spectral blocks of Coulhon–Kerkyacharian–Petrushev, J. Fourier Anal. Appl. 18 (2012),
Definition 6.1. -/
theorem memBesov_iff_dyadicBumpBlocks (hK : B.KernelBound ν) (hν : B.FrequencyBound ν c)
    {k₀ : ℕ} (hk₀ : c ≤ 2 ^ k₀) {s : ℝ} (hs : 0 < s) {q : ℝ≥0∞} (hq : 1 ≤ q) {f : Lp ℂ p μ} :
    B.basisScheme.MemBesov p s q f ↔
      ‖B.multiplier ν spectralCutoff k₀ f‖ₑ + lqNorm q (fun k => dyadicWeight s k *
        ‖B.multiplier ν dyadicBump (k + k₀ + 1) f‖ₑ) < ∞ := by
  simp only [multiplier_dyadicBump hν, sub_apply]
  exact memBesov_iff_dyadicBlocks hK hν hk₀ hs hq

end ContinuousSpectralBasis
