/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/
module

public import FunctionSpaces.MeasureSpaces.Spectral.SpectralBesselPotential
public import FunctionSpaces.MeasureSpaces.Sobolev.Interpolation

/-!
# Jackson's and Bernstein's inequalities for diffusion polynomials in `L_p`

Let `(e_i)` be a continuous spectral basis of `L_2(μ)` with bounded continuous representatives
`ẽ_i`, levels `λ(i)` and frequencies `ν_i` comparable to the levels
(`ContinuousSpectralBasis.FrequencyBound`), let the kernel bound hold
(`ContinuousSpectralBasis.KernelBound`), and let `J_r` be the Bessel potential of order `r > 0`
on `L_p`, `1 ≤ p ≤ ∞` (`ContinuousSpectralBasis.spectralBesselPotential`), which multiplies the
coefficients by `w_r(ν_i²) ≍ (1 + ν_i²)^(-r/2)`. The approximants `S_n` are the diffusion
polynomials of level `< n`, the scheme of the basis in `L_p`.

* **Jackson's inequality** `E_n(J_r g)_p ≤ C n^(-r) ‖g‖_p`
  (`ContinuousSpectralBasis.KernelBound.exists_jacksonBound_spectralBesselPotential`). For
  `K ≥ 1`, `J_r - T_{η,K} J_r = ∑_{k ≥ K + 1} 2^(-kr) T_{h_r,k}` in operator norm
  (`ContinuousSpectralBasis.KernelBound.hasSum_sub_multiplier_comp_spectralBesselPotential`), so
  `‖J_r - T_{η,K} J_r‖ ≤ C 2^(-Kr)`, and `T_{η,K} J_r g` is a diffusion polynomial of level
  `< n` for every `n > c (2^(K+1) + 1)`.
* **Bernstein's inequality**: every `a ∈ S_n` is `J_r y` with `‖y‖_p ≤ C n^r ‖a‖_p`
  (`ContinuousSpectralBasis.KernelBound.exists_liftBound_spectralBesselPotential`). The partial
  inverse `P_K = T_{g_0,0} + ∑_{k=2}^{K+1} 2^(kr) T_{g_r,k}`
  (`ContinuousSpectralBasis.spectralBesselPartialInv`) has norm `≤ C 2^(Kr)` and inverts `J_r` on
  the elements without coefficients at frequencies above `2^(K+1)`; diffusion polynomials of level
  `< n` have no coefficients of level `≥ n`
  (`ContinuousSpectralBasis.spectralCoeff_eq_zero_of_mem_basisScheme`).
* **The Sobolev space `J_r(L_p)`**: `L_p` with the embedding `J_r` is a Sobolev space of order `r`
  for the scheme of the basis in `L_p` (`ContinuousSpectralBasis.KernelBound.lpSobolevSpace`).
  Hence, for `0 < s < r` and `1 ≤ q ≤ ∞`, `B^s_{p,q} = (L_p, J_r(L_p))_{s/r,q}`
  (`ContinuousSpectralBasis.KernelBound.memBesov_iff_memInclKMethod_spectralBesselPotential`),
  `J_r(L_p) ⊆ B^r_{p,∞}`
  (`ContinuousSpectralBasis.KernelBound.memBesov_top_spectralBesselPotential`), and
  `B^t_{p,q} ⊆ J_s(L_p)` for `0 < s < t` and `0 < q ≤ ∞`
  (`ContinuousSpectralBasis.KernelBound.exists_spectralBesselPotential_eq_of_memBesov`).
* **Every fine index**: for `0 < s < r` and `0 < q ≤ ∞`, `B^s_{p,q}` is the real interpolation
  space of the quasi-normed couple `(‖f‖_p, ‖f‖_p + Y_r(f))`, `Y_r(f) = inf {‖g‖_p : J_r g = f}`
  (`InterpCouple.rangeCouple`,
  `ContinuousSpectralBasis.KernelBound.memBesov_iff_memKMethod_spectralBesselPotential`), by the
  Jackson–Bernstein theorem for Sobolev spaces
  (`FunctionScheme.SobolevSpace.memBesov_iff_memKMethod`).
  The same theorem gives `B^s_{2,q} = (L_2, H^r)_{s/r,q}` for the Sobolev spaces `H^r` of the
  spectral scheme (`ContinuousSpectralBasis.memBesov_iff_memKMethod_sobolev`).

These mirror Coulhon–Kerkyacharian–Petrushev, J. Fourier Anal. Appl. 18 (2012), Theorems 3.13
(Bernstein), 3.15 (Jackson) and 3.16 (interpolation; there for their approximation spaces
`A^s_{p,q}`, which they identify with Besov spaces in their Section 6), and Mhaskar,
arXiv:1612.02368, Proposition 5(b), (c) (Jackson and Bernstein), proved in Maggioni–Mhaskar,
Appl. Comput. Harmon. Anal. 24 (2008), Theorem 6.1, with the potential `J_r` in place of the
powers of the operator.
-/

@[expose] public section

open MeasureTheory Filter Topology Function ApproximationScheme
open scoped ENNReal

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]

namespace ContinuousSpectralBasis

variable {ι : Type*} {μ : Measure M} [IsFiniteMeasure μ] {B : ContinuousSpectralBasis ι μ}
  {ν : ι → ℝ} {c : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### Jackson's inequality -/

/-- **Jackson's identity**: under the kernel bound, for `r > 0` and `K ≥ 1`,
`J_r - T_{η,K} J_r = ∑_{k ≥ K + 1} 2^(-kr) T_{h_r,k}` in the operator norm of `L_p`. Both sides
multiply the coefficient of index `i` by `(1 - η(ν_i²/4^K)) w_r(ν_i²)`: the dyadic bumps from the
scale `K + 1` on sum to `1 - η(·/4^K)` (`ContinuousSpectralBasis.hasSum_dyadicBump`), and
`w_r(u) = |u|^(-r/2)` where `η(u/4^K) ≠ 1`
(`ContinuousSpectralBasis.one_sub_spectralCutoff_mul_potentialWeight`). -/
theorem KernelBound.hasSum_sub_multiplier_comp_spectralBesselPotential (hK : B.KernelBound ν)
    (hν : B.FrequencyBound ν c) {r : ℝ} (hr : 0 < r) {K : ℕ} (hK1 : 1 ≤ K) :
    HasSum (fun k : ℕ => (((2 : ℝ) ^ (-((K + k + 1 : ℕ) : ℝ) * r) : ℝ) : ℂ) •
        B.multiplier (p := p) ν (rpowBump (-r / 2)) (K + k + 1))
      (B.spectralBesselPotential ν r -
        B.multiplier ν spectralCutoff K ∘L B.spectralBesselPotential ν r) := by
  have he : ∀ k, K + k + 1 = k + (K + 1) := fun k => by omega
  have hS : Summable fun k : ℕ => (((2 : ℝ) ^ (-((K + k + 1 : ℕ) : ℝ) * r) : ℝ) : ℂ) •
      B.multiplier (p := p) ν (rpowBump (-r / 2)) (K + k + 1) := by
    simp only [he]
    exact (summable_nat_add_iff (K + 1)).2 (hK.summable_rpow_smul_multiplier hν
      (contDiff_rpowBump (-r / 2)) (hasCompactSupport_rpowBump (-r / 2)) hr)
  obtain ⟨T, hT⟩ := hS
  suffices h : T = B.spectralBesselPotential ν r -
      B.multiplier ν spectralCutoff K ∘L B.spectralBesselPotential ν r from h ▸ hT
  ext1 g
  refine hK.spectralCoeff_injective hν (funext fun i => ?_)
  have hreal : HasSum (fun k : ℕ => (2 : ℝ) ^ (-((K + k + 1 : ℕ) : ℝ) * r) *
      rpowBump (-r / 2) (ν i ^ 2 / 4 ^ (K + k + 1)))
      ((1 - spectralCutoff (ν i ^ 2 / 4 ^ K)) * |ν i ^ 2| ^ (-r / 2)) := by
    convert (hasSum_dyadicBump (ν i ^ 2) K).mul_right (|ν i ^ 2| ^ (-r / 2)) using 1
    funext k
    rw [neg_mul, ← mul_neg, two_rpow_mul_rpowBump]
  have h1 := (hasSum_spectralCoeff_apply (B := B) hT i g).unique (by
    convert (Complex.hasSum_ofReal.2 hreal).mul_right (B.spectralCoeff i g) using 1
    funext k
    rw [smul_apply, map_smul, spectralCoeff_multiplier hν (hasCompactSupport_rpowBump (-r / 2)),
      smul_eq_mul, Complex.ofReal_mul, mul_assoc])
  dsimp only
  rw [h1, sub_apply, ContinuousLinearMap.comp_apply, map_sub,
    spectralCoeff_multiplier hν hasCompactSupport_spectralCutoff,
    hK.spectralCoeff_spectralBesselPotential hν hr,
    ← one_sub_spectralCutoff_mul_potentialWeight r _ hK1]
  push_cast
  ring

/-- **The tail of the potential**: under the kernel bound and for `r > 0` there is `C ≥ 0` with
`‖J_r - T_{η,K} J_r‖_{L_p → L_p} ≤ C 2^(-Kr)` for every `K ≥ 1`. By Jackson's identity
(`ContinuousSpectralBasis.KernelBound.hasSum_sub_multiplier_comp_spectralBesselPotential`) and the
uniform bound `‖T_{h_r,k}‖ ≤ C_0`, the norm is at most the geometric tail
`∑_{k ≥ K + 1} 2^(-kr) C_0 = 2^(-Kr) 2^(-r) (1 - 2^(-r))⁻¹ C_0`. -/
theorem KernelBound.exists_norm_sub_multiplier_comp_spectralBesselPotential_le
    (hK : B.KernelBound ν)
    (hν : B.FrequencyBound ν c) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, 1 ≤ K → ‖B.spectralBesselPotential (p := p) ν r -
      B.multiplier ν spectralCutoff K ∘L B.spectralBesselPotential ν r‖ ≤
        C * ((2 : ℝ) ^ K) ^ (-r) := by
  obtain ⟨C₀, hC₀⟩ := hK.exists_norm_multiplier_le hν (contDiff_rpowBump (-r / 2))
    (hasCompactSupport_rpowBump (-r / 2))
  have hC₀0 : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ p 0)
  have hρ0 : (0 : ℝ) < 2 ^ (-r) := by positivity
  have hρ1 : (2 : ℝ) ^ (-r) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h1ρ : 0 < 1 - (2 : ℝ) ^ (-r) := sub_pos.2 hρ1
  refine ⟨2 ^ (-r) * (1 - 2 ^ (-r))⁻¹ * C₀, by positivity, fun K hK1 => ?_⟩
  have hg : HasSum (fun k : ℕ => ((2 : ℝ) ^ (-r)) ^ (K + k + 1) * C₀)
      (((2 : ℝ) ^ (-r)) ^ K * (2 ^ (-r) * (1 - 2 ^ (-r))⁻¹ * C₀)) := by
    convert (hasSum_geometric_of_lt_one hρ0.le hρ1).mul_left
      (((2 : ℝ) ^ (-r)) ^ K * 2 ^ (-r) * C₀) using 1
    · funext k
      ring
    · ring
  refine ((hK.hasSum_sub_multiplier_comp_spectralBesselPotential hν hr hK1).norm_le_of_bounded hg
    fun k => ?_).trans_eq ?_
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.two_rpow_neg_natCast_mul]
    exact mul_le_mul_of_nonneg_left (hC₀ p _) (by positivity)
  · rw [Real.rpow_pow_comm (by norm_num)]
    ring

/-- **Jackson's inequality for the Bessel potential**: under the kernel bound and for `r > 0`
there is `C ≥ 0` with `E_n(J_r g)_p ≤ C n^(-r) ‖g‖_p` for every `g ∈ L_p` and `n ≥ 1`, for the
error of best approximation by diffusion polynomials of level `< n`. For `n ≥ 8c` choose `K` with
`2^K ≤ n/(8c) < 2^(K+1)`; then `T_{η,K+1} J_r g` has level `< n`
(`ContinuousSpectralBasis.multiplier_spectralCutoff_mem_basisScheme`), and
`‖J_r g - T_{η,K+1} J_r g‖_p ≤ C' 2^(-(K+1)r) ‖g‖_p ≤ C' (8c)^r n^(-r) ‖g‖_p`
(`ContinuousSpectralBasis.KernelBound.exists_norm_sub_multiplier_comp_spectralBesselPotential_le`).
For `n < 8c`,
`E_n(J_r g)_p ≤ ‖J_r‖ ‖g‖_p` and `(8c)^r n^(-r) ≥ 1`. This is Jackson's inequality of
Coulhon–Kerkyacharian–Petrushev, J. Fourier Anal. Appl. 18 (2012), Theorem 3.15, for the
potential `J_r` in place of the powers of the operator; their proof also expands `1 - η` into
dyadic bumps. -/
theorem KernelBound.exists_jacksonBound_spectralBesselPotential (hK : B.KernelBound ν)
    (hν : B.FrequencyBound ν c) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ JacksonBound ((B.spectralBesselPotential (p := p) ν r).restrictScalars ℝ)
      (B.basisScheme.toLp p) r C := by
  obtain ⟨C₁, hC₁, hT⟩ := hK.exists_norm_sub_multiplier_comp_spectralBesselPotential_le (p := p)
    hν hr
  set J := B.spectralBesselPotential (p := p) ν r
  have hc : 0 < c := zero_lt_one.trans_le hν.one_le
  refine ⟨(C₁ + ‖J‖) * (8 * c) ^ r, by positivity, fun n hn g => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  change ((B.basisScheme.toLp p).approxError (J g) n).toReal ≤ _
  rcases lt_or_ge (n : ℝ) (8 * c) with hsmall | hlarge
  · have hscale : (8 * c) ^ r * (n : ℝ) ^ (-r) = (8 * c / n) ^ r := by
      rw [Real.div_rpow (by positivity : (0 : ℝ) ≤ 8 * c) hn0.le, Real.rpow_neg hn0.le,
        div_eq_mul_inv]
    have h1 : 1 ≤ (8 * c / n) ^ r := Real.one_le_rpow ((one_le_div hn0).2 hsmall.le) hr.le
    have h2 := mul_le_mul_of_nonneg_left h1 (add_nonneg hC₁ (norm_nonneg J))
    calc ((B.basisScheme.toLp p).approxError (J g) n).toReal ≤ ‖J g‖ :=
          ENNReal.toReal_le_of_le_ofReal (norm_nonneg _)
            (by rw [ofReal_norm]; exact approxError_le_enorm _ _)
      _ ≤ ‖J‖ * ‖g‖ := J.le_opNorm g
      _ ≤ (C₁ + ‖J‖) * (8 * c) ^ r * (n : ℝ) ^ (-r) * ‖g‖ := by
          rw [mul_assoc (C₁ + ‖J‖), hscale]
          exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · obtain ⟨K, hK2, hK3⟩ := exists_nat_pow_near (x := (n : ℝ) / (8 * c))
      ((one_le_div (by positivity)).2 hlarge) one_lt_two
    have h8 : (2 : ℝ) ^ K * (8 * c) ≤ n := (le_div_iff₀ (by positivity)).1 hK2
    have hmem : B.multiplier ν spectralCutoff (K + 1) (J g) ∈ B.basisScheme.toLp p n := by
      refine multiplier_spectralCutoff_mem_basisScheme hν ?_ _
      rw [pow_succ, pow_succ]
      nlinarith
    have hK4 : ((2 : ℝ) ^ (K + 1)) ^ (-r) ≤ ((n : ℝ) / (8 * c)) ^ (-r) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hK3.le (by linarith)
    calc ((B.basisScheme.toLp p).approxError (J g) n).toReal
        ≤ ‖J g - B.multiplier ν spectralCutoff (K + 1) (J g)‖ :=
          ENNReal.toReal_le_of_le_ofReal (norm_nonneg _)
            (by rw [ofReal_norm]; exact approxError_le_of_mem hmem _)
      _ ≤ ‖J - B.multiplier ν spectralCutoff (K + 1) ∘L J‖ * ‖g‖ :=
          (J - B.multiplier ν spectralCutoff (K + 1) ∘L J).le_opNorm g
      _ ≤ C₁ * ((2 : ℝ) ^ (K + 1)) ^ (-r) * ‖g‖ :=
          mul_le_mul_of_nonneg_right (hT _ (by omega)) (norm_nonneg _)
      _ ≤ C₁ * ((n : ℝ) / (8 * c)) ^ (-r) * ‖g‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK4 hC₁) (norm_nonneg _)
      _ = C₁ * (8 * c) ^ r * (n : ℝ) ^ (-r) * ‖g‖ := by
          rw [Real.div_rpow hn0.le (by positivity),
            Real.rpow_neg (by positivity : (0 : ℝ) ≤ 8 * c), div_inv_eq_mul]
          ring
      _ ≤ (C₁ + ‖J‖) * (8 * c) ^ r * (n : ℝ) ^ (-r) * ‖g‖ := by
          gcongr
          linarith [norm_nonneg J]

/-! ### Bernstein's inequality -/

variable (B ν) in
/-- The **partial inverse of the Bessel potential** of order `r` at the scale `K`:
`P_K = T_{g_0,0} + ∑_{k=2}^{K+1} 2^(kr) T_{g_r,k}` on `L_p`, with the fixed multipliers `g_0`
(`ContinuousSpectralBasis.lowInvWeight`) and `g_r = ψ_{r/2}` (`ContinuousSpectralBasis.rpowBump`).
It multiplies the coefficients of the frequencies `ν_i ≤ 2^(K+1)` by `w_r(ν_i²)⁻¹`
(`ContinuousSpectralBasis.inv_potentialWeight_eq_sum`), so it inverts `J_r` on the elements whose
coefficients vanish at the higher frequencies
(`ContinuousSpectralBasis.KernelBound.spectralBesselPotential_spectralBesselPartialInv`). -/
noncomputable def spectralBesselPartialInv (r : ℝ) (K : ℕ) : Lp ℂ p μ →L[ℂ] Lp ℂ p μ :=
  B.multiplier ν (lowInvWeight r) 0 + ∑ k ∈ Finset.range K,
    (((2 : ℝ) ^ (((k + 2 : ℕ) : ℝ) * r) : ℝ) : ℂ) • B.multiplier ν (rpowBump (r / 2)) (k + 2)

/-- **Coefficients of the partial inverse**:
`⟨ẽ_i, P_K a⟩ = (g_0(ν_i²) + ∑_{k=2}^{K+1} 2^(kr) g_r(ν_i²/4^k)) ⟨ẽ_i, a⟩`, since each multiplier
multiplies the coefficients (`ContinuousSpectralBasis.spectralCoeff_multiplier`). -/
theorem spectralCoeff_spectralBesselPartialInv (hν : B.FrequencyBound ν c) (r : ℝ) (K : ℕ)
    (i : ι) (a : Lp ℂ p μ) :
    B.spectralCoeff i (B.spectralBesselPartialInv ν r K a) =
      ((lowInvWeight r (ν i ^ 2) + ∑ k ∈ Finset.range K, (2 : ℝ) ^ (((k + 2 : ℕ) : ℝ) * r) *
        rpowBump (r / 2) (ν i ^ 2 / 4 ^ (k + 2)) : ℝ) : ℂ) * B.spectralCoeff i a := by
  simp only [spectralBesselPartialInv, add_apply, sum_apply, smul_apply, map_add, map_sum,
    map_smul, spectralCoeff_multiplier hν (hasCompactSupport_lowInvWeight r),
    spectralCoeff_multiplier hν (hasCompactSupport_rpowBump (r / 2)), pow_zero, div_one,
    smul_eq_mul]
  push_cast
  rw [add_mul, Finset.sum_mul]
  exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)

/-- **The partial inverse inverts the potential on band-limited elements**: under the kernel bound
and for `r > 0`, if `⟨ẽ_i, a⟩ = 0` for every `i` with `ν_i² > 4^(K+1)`, then `J_r P_K a = a`. Both
sides have the same coefficients: for `ν_i² ≤ 4^(K+1)` the factor of `P_K` is `w_r(ν_i²)⁻¹`
(`ContinuousSpectralBasis.inv_potentialWeight_eq_sum`), and the other coefficients vanish. -/
theorem KernelBound.spectralBesselPotential_spectralBesselPartialInv (hK : B.KernelBound ν)
    (hν : B.FrequencyBound ν c) {r : ℝ} (hr : 0 < r) {K : ℕ} {a : Lp ℂ p μ}
    (ha : ∀ i, 4 ^ (K + 1) < ν i ^ 2 → B.spectralCoeff i a = 0) :
    B.spectralBesselPotential ν r (B.spectralBesselPartialInv ν r K a) = a := by
  refine hK.spectralCoeff_injective hν (funext fun i => ?_)
  dsimp only
  rw [hK.spectralCoeff_spectralBesselPotential hν hr, spectralCoeff_spectralBesselPartialInv hν]
  rcases le_or_gt (ν i ^ 2) (4 ^ (K + 1)) with hle | hlt
  · rw [← inv_potentialWeight_eq_sum r (by rwa [abs_of_nonneg (sq_nonneg _)]), ← mul_assoc,
      ← Complex.ofReal_mul, mul_inv_cancel₀ (potentialWeight_pos r _).ne', Complex.ofReal_one,
      one_mul]
  · rw [ha i hlt, mul_zero, mul_zero]

/-- **Norm of the partial inverse**: under the kernel bound and for `r > 0` there is `C ≥ 0` with
`‖P_K‖_{L_p → L_p} ≤ C 2^(Kr)` for every `K`. With `‖T_{g_0,0}‖ ≤ C_0` and `‖T_{g_r,k}‖ ≤ C_1`,
`‖P_K‖ ≤ C_0 + C_1 ∑_{k=2}^{K+1} 2^(kr) ≤ (C_0 + C_1 4^r (2^r - 1)⁻¹) 2^(Kr)`, a geometric sum. -/
theorem KernelBound.exists_norm_spectralBesselPartialInv_le (hK : B.KernelBound ν)
    (hν : B.FrequencyBound ν c) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ,
      ‖B.spectralBesselPartialInv (p := p) ν r K‖ ≤ C * ((2 : ℝ) ^ K) ^ r := by
  obtain ⟨C₀, hC₀⟩ := hK.exists_norm_multiplier_le hν (contDiff_lowInvWeight r)
    (hasCompactSupport_lowInvWeight r)
  obtain ⟨C₁, hC₁⟩ := hK.exists_norm_multiplier_le hν (contDiff_rpowBump (r / 2))
    (hasCompactSupport_rpowBump (r / 2))
  have hC₀0 : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ p 0)
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ p 0)
  have hx1 : (1 : ℝ) < 2 ^ r := Real.one_lt_rpow one_lt_two hr
  have hx0 : (0 : ℝ) < 2 ^ r - 1 := by linarith
  have hpow : ∀ m : ℕ, (2 : ℝ) ^ ((m : ℝ) * r) = ((2 : ℝ) ^ r) ^ m := fun m => by
    rw [← Real.rpow_mul_natCast (by norm_num), mul_comm]
  refine ⟨C₀ + C₁ * ((2 : ℝ) ^ r) ^ 2 * (2 ^ r - 1)⁻¹, by positivity, fun K => ?_⟩
  have hgeom : ∑ k ∈ Finset.range K, ((2 : ℝ) ^ r) ^ k ≤ ((2 : ℝ) ^ r) ^ K * (2 ^ r - 1)⁻¹ := by
    rw [geom_sum_eq hx1.ne', div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 hx0.le)
  have h1K : 1 ≤ ((2 : ℝ) ^ r) ^ K := one_le_pow₀ hx1.le
  calc ‖B.spectralBesselPartialInv (p := p) ν r K‖
      ≤ ‖B.multiplier (p := p) ν (lowInvWeight r) 0‖ + ∑ k ∈ Finset.range K,
          ‖(((2 : ℝ) ^ (((k + 2 : ℕ) : ℝ) * r) : ℝ) : ℂ) •
            B.multiplier (p := p) ν (rpowBump (r / 2)) (k + 2)‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ C₀ + ∑ k ∈ Finset.range K, C₁ * ((2 : ℝ) ^ r) ^ 2 * ((2 : ℝ) ^ r) ^ k := by
        refine add_le_add (hC₀ p 0) (Finset.sum_le_sum fun k _ => ?_)
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hpow]
        exact (mul_le_mul_of_nonneg_left (hC₁ p _) (by positivity)).trans_eq (by ring)
    _ = C₀ + C₁ * ((2 : ℝ) ^ r) ^ 2 * ∑ k ∈ Finset.range K, ((2 : ℝ) ^ r) ^ k := by
        rw [Finset.mul_sum]
    _ ≤ C₀ * ((2 : ℝ) ^ r) ^ K + C₁ * ((2 : ℝ) ^ r) ^ 2 * (((2 : ℝ) ^ r) ^ K * (2 ^ r - 1)⁻¹) :=
        add_le_add (le_mul_of_one_le_right hC₀0 h1K)
          (mul_le_mul_of_nonneg_left hgeom (by positivity))
    _ = (C₀ + C₁ * ((2 : ℝ) ^ r) ^ 2 * (2 ^ r - 1)⁻¹) * ((2 : ℝ) ^ K) ^ r := by
        rw [← Real.rpow_pow_comm (by norm_num)]
        ring

/-- **Bernstein's inequality for the Bessel potential**: under the kernel bound and for `r > 0`
there is `C ≥ 0` such that every diffusion polynomial `a ∈ L_p` of level `< n`, `n ≥ 1`, is
`J_r y` with `‖y‖_p ≤ C n^r ‖a‖_p`. Choose `K` with `2^K ≤ c n < 2^(K+1)` and `y = P_K a`: a level
`< n` has frequency `ν_i ≤ c n < 2^(K+1)`, so the coefficients of `a` vanish above `4^(K+1)`
(`ContinuousSpectralBasis.spectralCoeff_eq_zero_of_mem_basisScheme`), `J_r y = a`, and
`‖y‖_p ≤ C' 2^(Kr) ‖a‖_p ≤ C' c^r n^r ‖a‖_p`
(`ContinuousSpectralBasis.KernelBound.exists_norm_spectralBesselPartialInv_le`). -/
theorem KernelBound.exists_liftBound_spectralBesselPotential (hK : B.KernelBound ν)
    (hν : B.FrequencyBound ν c) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ LiftBound ((B.spectralBesselPotential (p := p) ν r).restrictScalars ℝ)
      (B.basisScheme.toLp p) r C := by
  obtain ⟨C₂, hC₂, hP⟩ := hK.exists_norm_spectralBesselPartialInv_le (p := p) hν hr
  have hc : 0 < c := zero_lt_one.trans_le hν.one_le
  refine ⟨C₂ * c ^ r, by positivity, fun n hn a ha => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨K, hK2, hK3⟩ := exists_nat_pow_near (x := c * n)
    (one_le_mul_of_one_le_of_one_le hν.one_le (by exact_mod_cast hn)) one_lt_two
  refine ⟨B.spectralBesselPartialInv ν r K a,
    hK.spectralBesselPotential_spectralBesselPartialInv hν hr fun i hi => ?_, ?_⟩
  · refine spectralCoeff_eq_zero_of_mem_basisScheme ha (not_lt.1 fun hlt => not_le.2 hi ?_)
    rw [← Real.two_pow_sq_eq_four_pow]
    exact pow_le_pow_left₀ (hν.nonneg i) ((hν.freq_le_of_level_lt hlt).trans hK3.le) 2
  · calc ‖B.spectralBesselPartialInv ν r K a‖
        ≤ ‖B.spectralBesselPartialInv (p := p) ν r K‖ * ‖a‖ := ContinuousLinearMap.le_opNorm _ a
      _ ≤ C₂ * (c * n) ^ r * ‖a‖ := mul_le_mul_of_nonneg_right ((hP K).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hK2 hr.le) hC₂))
          (norm_nonneg _)
      _ = C₂ * c ^ r * (n : ℝ) ^ r * ‖a‖ := by
          rw [Real.mul_rpow hc.le hn0.le]
          ring

/-! ### The Sobolev space `J_r(L_p)` and interpolation -/

/-- **The Sobolev space `J_r(L_p)`** of order `r > 0`, under the kernel bound: `L_p` with the
embedding `J_r` (the Bessel potential, injective by
`ContinuousSpectralBasis.KernelBound.spectralBesselPotential_injective`) is a Sobolev space for
the scheme of the basis in `L_p`, `1 ≤ p ≤ ∞`, with Jackson's and Bernstein's inequalities of
order `r`. The constants are chosen from
`ContinuousSpectralBasis.KernelBound.exists_jacksonBound_spectralBesselPotential` and
`ContinuousSpectralBasis.KernelBound.exists_liftBound_spectralBesselPotential`. -/
noncomputable def KernelBound.lpSobolevSpace (hK : B.KernelBound ν) (hν : B.FrequencyBound ν c)
    {r : ℝ} (hr : 0 < r) : B.basisScheme.SobolevSpace p (Lp ℂ p μ) where
  incl := (B.spectralBesselPotential ν r).restrictScalars ℝ
  injective := hK.spectralBesselPotential_injective hν hr
  order := r
  order_pos := hr
  jacksonConst := (hK.exists_jacksonBound_spectralBesselPotential hν hr).choose
  jacksonConst_nonneg := (hK.exists_jacksonBound_spectralBesselPotential hν hr).choose_spec.1
  bernsteinConst := (hK.exists_liftBound_spectralBesselPotential hν hr).choose
  bernsteinConst_nonneg := (hK.exists_liftBound_spectralBesselPotential hν hr).choose_spec.1
  jackson := (hK.exists_jacksonBound_spectralBesselPotential hν hr).choose_spec.2
  bernstein := (hK.exists_liftBound_spectralBesselPotential hν hr).choose_spec.2

/-- `J_r(L_p)` has order `r`. -/
@[simp]
theorem KernelBound.lpSobolevSpace_order (hK : B.KernelBound ν) (hν : B.FrequencyBound ν c)
    {r : ℝ} (hr : 0 < r) : (hK.lpSobolevSpace (p := p) hν hr).order = r :=
  rfl

/-- The embedding of `J_r(L_p)` is the Bessel potential `J_r`. -/
theorem KernelBound.lpSobolevSpace_incl (hK : B.KernelBound ν) (hν : B.FrequencyBound ν c)
    {r : ℝ} (hr : 0 < r) (g : Lp ℂ p μ) :
    (hK.lpSobolevSpace hν hr).incl g = B.spectralBesselPotential ν r g :=
  rfl

/-- **Besov spaces of diffusion polynomials as interpolation spaces**: under the kernel bound, for
`1 ≤ p ≤ ∞`, `0 < s < r` and `1 ≤ q ≤ ∞`, `f ∈ L_p` lies in `B^s_{p,q}` iff it lies in the real
interpolation space `(L_p, J_r(L_p))_{s/r,q}` of the continuous K-method with
`K(t, f) = inf_g (‖f - J_r g‖_p + t ‖g‖_p)`. This is the representation theorem for the Sobolev
space `J_r(L_p)` (`ApproximationScheme.SmoothnessSpace.memApprox_iff_memInclKMethod`,
`ContinuousSpectralBasis.KernelBound.lpSobolevSpace`). -/
theorem KernelBound.memBesov_iff_memInclKMethod_spectralBesselPotential (hK : B.KernelBound ν)
    (hν : B.FrequencyBound ν c) {r s : ℝ} (hs : 0 < s) (hsr : s < r) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {f : Lp ℂ p μ} :
    B.basisScheme.MemBesov p s q f ↔
      MemInclKMethod ((B.spectralBesselPotential (p := p) ν r).restrictScalars ℝ) (s / r) q f := by
  rw [FunctionScheme.memBesov_iff_memApprox]
  exact (hK.lpSobolevSpace hν (hs.trans hsr)).memApprox_iff_memInclKMethod hs hsr hq

/-- **`J_r(L_p) ⊆ B^r_{p,∞}`**: under the kernel bound and for `r > 0`, `J_r g` lies in the Besov
space `B^r_{p,∞}` of the scheme of the basis for every `g ∈ L_p`, by Jackson's inequality
(`ApproximationScheme.SmoothnessSpace.memApprox_top`). -/
theorem KernelBound.memBesov_top_spectralBesselPotential (hK : B.KernelBound ν)
    (hν : B.FrequencyBound ν c) {r : ℝ} (hr : 0 < r) (g : Lp ℂ p μ) :
    B.basisScheme.MemBesov p r ∞ (B.spectralBesselPotential ν r g) :=
  FunctionScheme.memBesov_iff_memApprox.2 ((hK.lpSobolevSpace hν hr).memApprox_top g)

/-- **`B^t_{p,q} ⊆ J_s(L_p)` for `t > s`**: under the kernel bound, for `0 < s < t` and
`0 < q ≤ ∞`, every `f` in the Besov space `B^t_{p,q}` of the scheme of the basis is `J_s g` for
some `g ∈ L_p`: `B^t_{p,q} ⊆ B^t_{p,∞}` (`FunctionScheme.MemBesov.mono`), and Bernstein's
inequality gives `B^t_{p,∞} ⊆ J_s(L_p)` for `t > s`
(`ApproximationScheme.SmoothnessSpace.exists_eq_of_lt`). -/
theorem KernelBound.exists_spectralBesselPotential_eq_of_memBesov (hK : B.KernelBound ν)
    (hν : B.FrequencyBound ν c) {s t : ℝ} (hs : 0 < s) (hst : s < t) {q : ℝ≥0∞} (hq0 : q ≠ 0)
    {f : Lp ℂ p μ} (hf : B.basisScheme.MemBesov p t q f) :
    ∃ g : Lp ℂ p μ, B.spectralBesselPotential ν s g = f :=
  (hK.lpSobolevSpace hν hs).exists_eq_of_lt hst le_top (FunctionScheme.memBesov_iff_memApprox.1
    (hf.mono hq0 (hs.trans hst).le (Or.inr ⟨rfl, le_top⟩)))

/-! ### Interpolation for every fine index -/

/-- **Besov spaces of diffusion polynomials as interpolation spaces, every fine index**: under the
kernel bound, for `1 ≤ p ≤ ∞`, `0 < s < r` and `0 < q ≤ ∞`, `f ∈ L_p` lies in `B^s_{p,q}` iff it
lies in the real interpolation space `(L_p, J_r(L_p))_{s/r,q}` of the quasi-normed couple
`(‖f‖_p, ‖f‖_p + Y_r(f))` with `Y_r(f) = inf {‖g‖_p : J_r g = f}`, the range couple of `J_r`
(`InterpCouple.rangeCouple`). This is `FunctionScheme.SobolevSpace.memBesov_iff_memKMethod` for
the Sobolev space `J_r(L_p)` (`ContinuousSpectralBasis.KernelBound.lpSobolevSpace`); for `q ≥ 1`
the continuous K-method of `J_r` describes the same space
(`ContinuousSpectralBasis.KernelBound.memBesov_iff_memInclKMethod_spectralBesselPotential`). -/
theorem KernelBound.memBesov_iff_memKMethod_spectralBesselPotential (hK : B.KernelBound ν)
    (hν : B.FrequencyBound ν c) {r s : ℝ} (hs : 0 < s) (hsr : s < r) {q : ℝ≥0∞} (hq : q ≠ 0)
    {f : Lp ℂ p μ} :
    B.basisScheme.MemBesov p s q f ↔
      (InterpCouple.rangeCouple
        ((B.spectralBesselPotential (p := p) ν r).restrictScalars ℝ)).MemKMethod (s / r) q f :=
  (hK.lpSobolevSpace hν (hs.trans hsr)).memBesov_iff_memKMethod hs hsr hq

/-- **Besov spaces of a continuous spectral basis as interpolation spaces of `L_2` and `H^r`, every
fine index**: for `0 < s < r` and `0 < q ≤ ∞`, `f ∈ L_2(μ)` lies in `B^s_{2,q}` iff it lies in the
real interpolation space `(L_2, H^r)_{s/r,q}` of the range couple of the Sobolev embedding of
order `r` (`InterpCouple.rangeCouple`, `ContinuousSpectralBasis.sobolevSpace`). This is
`FunctionScheme.SobolevSpace.memBesov_iff_memKMethod`. -/
theorem memBesov_iff_memKMethod_sobolev {r s : ℝ} (hs : 0 < s) (hsr : s < r) {q : ℝ≥0∞}
    (hq : q ≠ 0) {f : Lp ℂ 2 μ} :
    B.basisScheme.MemBesov 2 s q f ↔
      (InterpCouple.rangeCouple (B.sobolevSpace r (hs.trans hsr)).incl).MemKMethod (s / r) q f :=
  (B.sobolevSpace r (hs.trans hsr)).memBesov_iff_memKMethod hs hsr hq

end ContinuousSpectralBasis
