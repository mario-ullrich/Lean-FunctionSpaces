/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/
module

public import FunctionSpaces.MeasureSpaces.Sobolev.Embeddings
public import ApproximationSpaces.Interpolation.EFunctionalJacksonBernstein

/-!
# Besov spaces as interpolation spaces of `L_p` and a Sobolev space

Let `S` be a scheme of functions on a finite measure space, `1 ≤ p ≤ ∞`, and let `ι : V → L_p(μ)`
be a Sobolev space of order `r` for `S` in `L_p` (`FunctionScheme.SobolevSpace`): Jackson's and
Bernstein's inequalities of order `r` hold for the approximants of `S` in `L_p`. For
`0 < s < r` and every fine index `0 < q ≤ ∞`,

`B^s_{p,q} = (L_p, ι(V))_{s/r,q}`

for the quasi-normed couple `(‖f‖_p, ‖f‖_p + inf {‖v‖ : ι v = f})`, the range couple of `ι`
(`InterpCouple.rangeCouple`, `FunctionScheme.SobolevSpace.memBesov_iff_memKMethod`). This is
the Jackson–Bernstein theorem for smoothness spaces
(`ApproximationScheme.SmoothnessSpace.memApprox_iff_memKMethod_rangeCouple`) together with
`B^s_{p,q} = A^s_q` for `p ≥ 1` (`FunctionScheme.memBesov_iff_memApprox`). The instances of
`FunctionScheme.SobolevSpace` give it on the torus
(`Torus.periodic_memBesov_iff_memKMethod_sobolev`), for a continuous spectral basis
(`ContinuousSpectralBasis.memBesov_iff_memKMethod_sobolev`) and for the Bessel potential spaces
of diffusion polynomials
(`ContinuousSpectralBasis.KernelBound.memBesov_iff_memKMethod_spectralBesselPotential`).
-/

@[expose] public section

open MeasureTheory ApproximationScheme
open scoped ENNReal

namespace FunctionScheme

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {S : FunctionScheme μ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- **Besov spaces as interpolation spaces of `L_p` and a Sobolev space, every fine index**: for
a Sobolev space `ι : V → L_p(μ)` of order `r` for `S` in `L_p`, `1 ≤ p ≤ ∞`, `0 < s < r` and
`0 < q ≤ ∞`, `f ∈ L_p` lies in `B^s_{p,q}` iff it lies in the real interpolation space
`(L_p, ι(V))_{s/r,q}` of the quasi-normed couple `(‖f‖_p, ‖f‖_p + inf {‖v‖ : ι v = f})`
(`InterpCouple.rangeCouple`); `B^s_{p,q}` is the approximation space `A^s_q`
(`FunctionScheme.memBesov_iff_memApprox`), to which
`ApproximationScheme.SmoothnessSpace.memApprox_iff_memKMethod_rangeCouple` applies. -/
theorem SobolevSpace.memBesov_iff_memKMethod (W : S.SobolevSpace p V) {s : ℝ} (hs : 0 < s)
    (hsr : s < W.order) {q : ℝ≥0∞} (hq : q ≠ 0) {f : Lp ℂ p μ} :
    S.MemBesov p s q f ↔ (InterpCouple.rangeCouple W.incl).MemKMethod (s / W.order) q f := by
  rw [memBesov_iff_memApprox]
  exact W.memApprox_iff_memKMethod_rangeCouple hs hsr hq

end FunctionScheme
