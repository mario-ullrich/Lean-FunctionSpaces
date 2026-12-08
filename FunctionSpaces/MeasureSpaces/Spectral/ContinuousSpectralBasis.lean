/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/
module

public import FunctionSpaces.MeasureSpaces.Spectral.Blocks
public import FunctionSpaces.MeasureSpaces.Sobolev.Interpolation
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Continuous spectral bases

Let `M` be a topological space with a finite Borel measure `μ`. A **continuous spectral basis**
of `L_2(μ)` (`ContinuousSpectralBasis`) is a spectral scheme in `L_2(μ)`, a Hilbert basis `(e_i)`
with a level `λ : I → ℕ` and finitely many basis elements of each level, whose elements are the
`L_2` classes of bounded continuous functions `ẽ_i` (`ContinuousSpectralBasis.basisFun`). The
model is the eigenbasis of the Laplace–Beltrami operator of a compact Riemannian manifold,
continuous by elliptic regularity, with `λ(i) = ⌊√λ_i⌋`. The Dirichlet eigenbasis of a bounded
open set, the Neumann eigenbasis of a bounded Lipschitz domain and the eigenbasis of the chart
form of a compact manifold are spectral schemes (`Rd.dirichletScheme`,
`Rd.BoundedLipschitzDomain.neumannScheme`, `Manifold.BesovAtlas.chartScheme`); the boundedness
and continuity of their elements is elliptic regularity, a later goal. The Fourier basis of the
torus is a continuous spectral basis (`Torus.fourierEigenbasis`).

The functions `ẽ_i` of level `< n` span the space `basisSpan n` of bounded continuous functions
(`ContinuousSpectralBasis.basisSpan`). These spaces form an approximation scheme of bounded
continuous functions, and their classes in `L_∞(μ)` the scheme of functions
`ContinuousSpectralBasis.basisScheme` (`FunctionScheme.ofContinuous`). Its classes in `L_2` are
the spectral scheme (`ContinuousSpectralBasis.toLp_basisScheme_eq`), so the spectral theory
applies:

* **`B^s_{2,2} = H^s`** (`ContinuousSpectralBasis.memBesov_two_two_iff`): for `s > 0`,
  `f ∈ L_2(μ)` lies in `B^s_{2,2}` iff `∑_i (1 + λ(i))^(2s) |⟨e_i, f⟩|² < ∞`;
* **Littlewood–Paley blocks** (`ContinuousSpectralBasis.memBesov_two_iff_blockNorm_lt_top`) with
  sharp cut-offs at the levels `2^k`;
* **the Sobolev space** `H^s` as a Sobolev space for the scheme in `L_2`
  (`ContinuousSpectralBasis.sobolevSpace`), with Jackson's and Bernstein's inequalities of
  constant `1`;
* **interpolation for every fine index**: for `0 < s < r` and `0 < q ≤ ∞`,
  `B^s_{2,q} = (L_2, H^r)_{s/r,q}` for the range couple of the Sobolev embedding of order `r`
  (`ContinuousSpectralBasis.memBesov_iff_memKMethod_sobolev`).

The Besov spaces `B^s_{p,q}` of the scheme are defined for every `0 < p ≤ ∞`
(`FunctionScheme.MemBesov`); their embeddings need the Nikolskii bound at the source exponent
(`FunctionScheme.HasNikolskiiAt`), which the local Weyl bound gives for `0 < p ≤ 2`
(`ContinuousSpectralBasis.hasNikolskiiAt_basisScheme`) and the torus has for every `0 < p ≤ ∞`
through its Nikolskii property (`Torus.hasNikolskii_fourierEigenbasis`,
`FunctionScheme.HasNikolskii.hasNikolskiiAt`). Together with the kernel bound
(`ContinuousSpectralBasis.KernelBound`) the local Weyl bound gives it for every `0 < p ≤ ∞`
(`FunctionSpaces.MeasureSpaces.Spectral.SpectralNikolskii`,
`ContinuousSpectralBasis.hasNikolskiiAt_basisScheme_of_kernelBound`).
-/

@[expose] public section

open MeasureTheory FunctionScheme
open scoped ENNReal BoundedContinuousFunction lp

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]

/-- A **continuous spectral basis** of `L_2(μ)`: a Hilbert basis `(e_i)` of `L_2(μ)` with a level
`λ : I → ℕ` that takes each value finitely often (a spectral scheme), together with bounded
continuous functions `ẽ_i` whose `L_2` classes are the `e_i`. The eigenfunctions of the
Laplace–Beltrami operator of a compact Riemannian manifold, with the level `⌊√λ⌋` of the
eigenvalue `λ`, are the model; their continuity is elliptic regularity. On a bounded open set of
`ℝ^d` the Dirichlet eigenbasis is a spectral scheme (`Rd.dirichletScheme`), and so are the Neumann
eigenbasis of a bounded Lipschitz domain (`Rd.BoundedLipschitzDomain.neumannScheme`) and the
eigenbasis of the chart form of a compact manifold (`Manifold.BesovAtlas.chartScheme`). The data of
the structure are the basis, its levels and its continuous representatives; it enters the
theorems as a hypothesis, and the Fourier basis of the torus is an instance
(`Torus.fourierEigenbasis`). -/
structure ContinuousSpectralBasis (ι : Type*) (μ : Measure M) [IsFiniteMeasure μ]
    extends SpectralScheme ι (Lp ℂ 2 μ) where
  /-- The continuous representatives of the basis elements. -/
  basisFun : ι → (M →ᵇ ℂ)
  /-- The `L_2` class of `ẽ_i` is the basis element `e_i`. -/
  toLp_basisFun : ∀ i, BoundedContinuousFunction.toLp (E := ℂ) 2 μ ℂ (basisFun i) = basis i

namespace ContinuousSpectralBasis

variable {ι : Type*} {μ : Measure M} [IsFiniteMeasure μ] (B : ContinuousSpectralBasis ι μ)

include B in
/-- **The zero measure has no spectral basis functions**: the basis elements have norm `1`, while
every element of `L_2` of the zero measure has norm `0` (Mathlib's
`MeasureTheory.Lp.norm_measure_zero`). -/
theorem isEmpty_of_measure_eq_zero (hμ : μ = 0) : IsEmpty ι := by
  refine ⟨fun i => ?_⟩
  have h := B.basis.orthonormal.1 i
  subst hμ
  simp at h

/-- The **span of the continuous basis functions `ẽ_i` of level `< n`**, a space of bounded
continuous functions. -/
noncomputable def basisSpan (n : ℕ) : Submodule ℂ (M →ᵇ ℂ) :=
  Submodule.span ℂ (B.basisFun '' {i | B.level i < n})

/-- No basis function has level `< 0`. -/
@[simp]
theorem basisSpan_zero : B.basisSpan 0 = ⊥ := by simp [basisSpan]

/-- The spans increase with the level. -/
theorem basisSpan_mono : Monotone B.basisSpan := fun _ _ h =>
  Submodule.span_mono (Set.image_mono fun _ hi => lt_of_lt_of_le hi h)

/-- A basis function `ẽ_i` of level `< n` lies in the span of level `< n`. -/
theorem basisFun_mem_basisSpan {n : ℕ} {i : ι} (hi : B.level i < n) :
    B.basisFun i ∈ B.basisSpan n :=
  Submodule.subset_span ⟨i, hi, rfl⟩

/-- The **scheme of the basis functions**, a scheme of functions on `(M, μ)`: the approximants
of complexity `n` are the classes in `L_∞(μ)` of the combinations of the continuous basis
functions `ẽ_i` of level `< n`. -/
noncomputable def basisScheme : FunctionScheme μ :=
  FunctionScheme.ofContinuous (ApproximationScheme.ofSubmodules
    (fun n => (B.basisSpan n).restrictScalars ℝ) (by simp) (fun _ _ h => B.basisSpan_mono h)) μ

/-- The approximants of the scheme of the basis functions are the classes of the elements of
their spans. -/
@[simp]
theorem mem_basisScheme {n : ℕ} {a : Lp ℂ ∞ μ} :
    a ∈ B.basisScheme n ↔
      ∃ g ∈ B.basisSpan n, BoundedContinuousFunction.toLp (E := ℂ) ∞ μ ℝ g = a :=
  Iff.rfl

/-- **The scheme in `L_2` is the spectral scheme**: the `L_2` classes of the combinations of
the continuous basis functions of level `< n` are the combinations of the basis elements of
level `< n`. -/
theorem toLp_basisScheme_eq : B.basisScheme.toLp 2 = B.toScheme := by
  rw [basisScheme, FunctionScheme.toLp_ofContinuous]
  ext n f
  change f ∈ (BoundedContinuousFunction.toLp (E := ℂ) 2 μ ℝ) '' (B.basisSpan n : Set _) ↔
    f ∈ (B.levelSpan n : Set _)
  have hmap : (BoundedContinuousFunction.toLp (E := ℂ) 2 μ ℝ : _ → _) '' (B.basisSpan n : Set _)
      = SetLike.coe ((B.basisSpan n).map
          (BoundedContinuousFunction.toLp (E := ℂ) 2 μ ℂ).toLinearMap) := by
    rw [Submodule.map_coe]; rfl
  rw [hmap, basisSpan, Submodule.map_span, ← Set.image_comp]
  have hset : ((BoundedContinuousFunction.toLp (E := ℂ) 2 μ ℂ).toLinearMap ∘ B.basisFun) ''
      {i | B.level i < n} = B.basis '' {i | B.level i < n} := by
    ext g
    simp only [Set.mem_image, Function.comp_apply, ContinuousLinearMap.coe_coe, B.toLp_basisFun]
  rw [hset]
  rfl

/-! ### The spectral theory in `L_2` -/

variable {s : ℝ} {q : ℝ≥0∞}

/-- **`B^s_{2,2} = H^s`** for a continuous spectral basis: for `s > 0`, `f ∈ L_2(μ)` lies in
`B^s_{2,2}` iff `∑_i (1 + λ(i))^(2s) |⟨e_i, f⟩|² < ∞`. -/
theorem memBesov_two_two_iff (hs : 0 < s) (f : Lp ℂ 2 μ) :
    B.basisScheme.MemBesov 2 s 2 f ↔
      Memℓp (fun i => ((((1 + B.level i : ℕ) : ℝ) ^ s : ℝ) : ℂ) * B.basis.repr f i) 2 := by
  rw [FunctionScheme.memBesov_iff_memApprox, toLp_basisScheme_eq]
  exact B.memApprox_two_iff_levelWeight hs f

/-- **The Littlewood–Paley characterisation of `B^s_{2,q}`** for a continuous spectral basis,
with sharp cut-offs at the levels `2^k`: for `s > 0` and `1 ≤ q ≤ ∞`, `f ∈ B^s_{2,q}` iff
`‖P_1 f‖ + ‖(2^(ks) ‖Δ_k f‖_2)_k‖_{ℓ_q} < ∞`, with
`‖Δ_k f‖_2² = ∑_{2^k ≤ λ(i) < 2^(k+1)} |⟨e_i, f⟩|²`. -/
theorem memBesov_two_iff_blockNorm_lt_top (hs : 0 < s) (hq : 1 ≤ q) (f : Lp ℂ 2 μ) :
    B.basisScheme.MemBesov 2 s q f ↔ B.spectralProjectionScheme.blockNorm s q f < ∞ := by
  rw [FunctionScheme.memBesov_iff_memApprox, toLp_basisScheme_eq]
  exact B.memApprox_iff_blockNorm_lt_top hs hq

/-- The **Sobolev space `H^s`** of a continuous spectral basis, `s > 0`, as a Sobolev space for
the scheme of the basis functions in `L_2`: the image of `ℓ²(I)` under
`c ↦ ∑_i (1 + λ(i))^(-s) c_i e_i`, with Jackson's and Bernstein's inequalities of order `s` and
constant `1`. -/
noncomputable def sobolevSpace (s : ℝ) (hs : 0 < s) : B.basisScheme.SobolevSpace 2 ℓ²(ι, ℂ) :=
  ApproximationScheme.SmoothnessSpace.congr B.toLp_basisScheme_eq.symm
    (B.toSmoothnessSpace s hs)

/-- `H^s` has order `s`. -/
@[simp]
theorem sobolevSpace_order (hs : 0 < s) : (B.sobolevSpace s hs).order = s := rfl

/-- The embedding of `H^s` is `J_s`. -/
theorem sobolevSpace_incl (hs : 0 < s) (c : ℓ²(ι, ℂ)) :
    (B.sobolevSpace s hs).incl c = B.sobolevEmbed s hs.le c := rfl

/-- **Membership in `H^s`** through the coefficients: `f ∈ L_2(μ)` lies in the range of the
Sobolev embedding iff `∑_i (1 + λ(i))^(2s) |⟨e_i, f⟩|² < ∞`. -/
theorem mem_range_sobolev_iff (hs : 0 < s) (f : Lp ℂ 2 μ) :
    f ∈ Set.range (B.sobolevSpace s hs).incl ↔
      Memℓp (fun i => ((((1 + B.level i : ℕ) : ℝ) ^ s : ℝ) : ℂ) * B.basis.repr f i) 2 :=
  B.mem_range_sobolevEmbed_iff s hs.le f

/-- **`H^s ⊆ B^s_{2,∞}`**, from Jackson's inequality. -/
theorem sobolev_memBesov_top (hs : 0 < s) (c : ℓ²(ι, ℂ)) :
    B.basisScheme.MemBesov 2 s ∞ ((B.sobolevSpace s hs).incl c) :=
  FunctionScheme.memBesov_iff_memApprox.2 ((B.sobolevSpace s hs).memApprox_top c)

/-- **`B^t_{2,q} ⊆ H^s` for `t > s > 0` and `0 < q ≤ ∞`**, from Bernstein's inequality:
`B^t_{2,q} ⊆ B^t_{2,∞}` (`FunctionScheme.MemBesov.mono`), which is the approximation space
`A^t_∞` of the scheme in `L_2` (`FunctionScheme.memBesov_iff_memApprox`), and this space lies in
`H^s` for `t > s` (`ApproximationScheme.SmoothnessSpace.exists_eq_of_lt`). -/
theorem exists_sobolev_of_memBesov (hs : 0 < s) {t : ℝ} (hst : s < t) (hq0 : q ≠ 0)
    {f : Lp ℂ 2 μ} (hf : B.basisScheme.MemBesov 2 t q f) :
    ∃ c : ℓ²(ι, ℂ), (B.sobolevSpace s hs).incl c = f :=
  (B.sobolevSpace s hs).exists_eq_of_lt hst le_top (FunctionScheme.memBesov_iff_memApprox.1
    (hf.mono hq0 (hs.trans hst).le (Or.inr ⟨rfl, le_top⟩)))

/-- **Besov spaces of a continuous spectral basis as interpolation spaces of `L_2` and `H^r`, every
fine index**: for `0 < s < r` and `0 < q ≤ ∞`, `f ∈ L_2(μ)` lies in `B^s_{2,q}` iff it lies in the
real interpolation space `(L_2, H^r)_{s/r,q}` of the range couple of the Sobolev embedding of
order `r` (`InterpCouple.rangeCouple`, `ContinuousSpectralBasis.sobolevSpace`). This is
`FunctionScheme.SobolevSpace.memBesov_iff_memKMethod`. -/
theorem memBesov_iff_memKMethod_sobolev {r : ℝ} (hr : 0 < r) (hs : 0 < s) (hsr : s < r)
    (hq : q ≠ 0) {f : Lp ℂ 2 μ} :
    B.basisScheme.MemBesov 2 s q f ↔
      (InterpCouple.rangeCouple (B.sobolevSpace r hr).incl).MemKMethod (s / r) q f :=
  (B.sobolevSpace r hr).memBesov_iff_memKMethod hs hsr hq

end ContinuousSpectralBasis
