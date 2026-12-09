# Manifolds

**Summary.** The project defines `B^s_{p,q}(M)` on compact smooth manifolds by charts and proves
the trace theorem on manifolds with boundary for every `s > 0`. Part A lowers the smoothness to
`C^k`, since the proofs count derivatives: then `B^s_{p,q}(M)` is defined for `s < k`, with traces,
`C^k` domains and the eigenbasis of a chart form. Part B gives concrete manifolds with corners:
partial orthants, products, and the cube `[0, 1]^n`, whose Besov space by charts is the
approximation space of tensor splines, with the traces on its faces. Part C identifies the Besov
spaces and traces on the boundary of a smooth domain, defined by charts, with the Lipschitz ones.

## Setting and notation

Throughout `1 ≤ p < ∞`, `1 ≤ q ≤ ∞`, `k ≥ 1` is an integer, and `X` is a finite-dimensional real
inner product space, such as `ℝ^n` with coordinates `y_0, …, y_{n-1}`.

* **Intrinsic quasi-norms.** `ω_r(f, t, Ω)_p` is the modulus of smoothness of order `r` on a
  measurable `Ω ⊆ X`, counting only differences with all points in `Ω`, and
  `𝓑_Ω(f) = ‖f‖_{L_p(Ω)} + ‖(2^(js) ω_r(f, 2^(-j), Ω)_p)_j‖_{ℓ_q}`; `𝓑_X` describes `B^s_{p,q}(X)`.
* **Besov domains.** A closed convex `Ω ⊆ X` with nonempty interior is a Besov domain if for all
  `0 < s < r` there is `C < ∞` such that every `f` with `𝓑_Ω(f) < ∞` agrees on `Ω` with some `F`
  with `𝓑_X(F) ≤ C 𝓑_Ω(f)`: for example `X`, half-spaces, the quadrant, the closed unit cube.
* **Changes of variables with a cut-off.** On a closed convex `Ω ⊆ X` with nonempty interior, one
  of class `C^k` consists of open `U, U' ⊆ X`, a bijection `Φ : Ω ∩ U → Ω ∩ U'` with `Φ` and `Φ⁻¹`
  of class `C^k` within `Ω`, and `χ` of class `C^k` within `Ω ∩ U'` that vanishes on `Ω` outside a
  compact `S₀ ⊆ Ω ∩ U'`. It acts by `T f = 1_{Ω ∩ U} (χ f) ∘ Φ`.
* **Manifolds** are taken in Mathlib's sense: `M` is modelled on `X` with corners `I`, and an
  extended chart `κ` maps its open source into `Ω = range I`, which is `X`, the half-space
  `{y ∈ ℝ^n : y_0 ≥ 0}` or the quadrant `{y ∈ ℝ^n : y_i ≥ 0 for all i}`. `M` is of class `C^k` if
  the changes of charts `κ' ∘ κ⁻¹` are of class `C^k` within `Ω`; smooth means `C^∞`. For
  `S ⊆ {0, …, n-1}` the partial orthant is `O_S = {y ∈ ℝ^n : y_i ≥ 0 for i ∈ S}`.
* **Smooth measures.** `μ` is smooth if in every chart the image of `μ`, restricted to the source,
  is `ρ` times the Lebesgue measure on the target, with `ρ` continuous and `0 < ρ < ∞` there.
* **Besov atlases.** A Besov atlas `A` of class `C^k` consists of finitely many charts `κ_i`, a
  partition of unity `(ψ_i)` of class `C^k` with `tsupport ψ_i` in the source of `κ_i`, and
  cut-offs `θ_i` of class `C^k` with `θ_i = 1` on `tsupport ψ_i` and `tsupport θ_i` in the source.
  Its quasi-norm is `‖f‖_{A,r,s,q} = ∑_i 𝓑_Ω((ψ_i f) ∘ κ_i⁻¹)`, and `f ∈ L_p(μ)` lies in
  `B^s_{p,q}(M)` if `‖f‖_{A,⌊s⌋+1,s,q} < ∞`.
* **Boundaries.** For a manifold with boundary, `H₀ = {y : y_0 = 0}`; `g` lies in `B^s_{p,q}(∂M)`
  if the restrictions to `H₀` of its pieces `(ψ_i g) ∘ κ_i⁻¹` agree almost everywhere with
  functions of finite `𝓑_{H₀}` (order `⌊s⌋ + 1`), and `Tr_A` is the trace by the charts of `A`. For
  a bounded Lipschitz domain with boundary `Γ`, graph hyperplanes `H_j` and graph maps
  `γ_j(x') = x' + φ_j(x') e_j`, `B^t_{p,q}(Γ)`, `0 < t < 1`, is defined in the same way by the chart
  pieces `(ψ_j g) ∘ γ_j` of a resolution of unity `(ψ_j)` on `Γ`, with first differences on `H_j`.
  A bounded `C^k` domain is a bounded Lipschitz domain whose graph functions are of class `C^k`.
* **Approximation spaces.** For sets `{0} = A_0 ⊆ A_1 ⊆ ⋯` with errors of best approximation
  `E_m(f)`, `A^s_q` consists of the `f` with `(m^(s-1/q) E_{m-1}(f))_{m ≥ 1} ∈ ℓ_q`.

## What the project has

The chapter [Besov spaces on compact manifolds][ch-manifolds] works on compact manifolds whose
model range is a Besov domain, such as `X`, the half-space or the quadrant
(`Rd.BesovDomain.range_euclideanQuadrant`, [section][sec-graph-besov-domains]), with a smooth
measure. Every compact Hausdorff manifold has a Besov atlas (`Manifold.BesovAtlas.nonempty`) and a
finite smooth measure (`Manifold.exists_isSmoothMeasure`); `B^s_{p,q}(M)`, `s > 0`, depends neither
on the atlas nor on the order (`Manifold.memManifoldBesov_iff`, [section][sec-manifold-besov]); on
manifolds with boundary, `B^s_{p,q}(∂M)` is the trace space of `B^{s+1/p}_{p,q}(M)` for every
`s > 0` (`Manifold.BesovAtlas.memAtlasBoundaryBesov_iff_exists_atlasBoundaryTrace`,
[section][sec-manifold-trace]); and the eigenbasis of a chart form describes `B^θ_{2,q}(M)`,
`0 < θ < 1` (`Manifold.BesovAtlas.memApprox_chartScheme_iff`,
[section][sec-spectral-besov-manifold]). These results ask for manifolds, Besov atlases and
changes of variables of class `C^∞` (`IsManifold I ∞ M`, `Rd.CutoffDiffeo`), while the invariance
behind the atlas independence (`Rd.CutoffDiffeo.modNormOn_applyLp_le`, chapter
[Besov spaces on `ℝ^d`][ch-rd]) uses only the derivatives up to the order `r > s` of the
differences.

The closure of a bounded smooth domain (`Rd.SmoothDomain`) is a compact manifold with boundary
whose Besov spaces by charts are the intrinsic ones and the restrictions of `B^s_{p,q}(ℝ^n)`
(`Rd.SmoothDomain.memManifoldBesov_iff_modNormOn_lt_top`, [section][sec-smooth-domain-charts]).
On a bounded Lipschitz domain the trace maps `B^{t+1/p}_{p,q}(Ω)` boundedly onto `B^t_{p,q}(Γ)`,
`0 < t < 1` (`Rd.BoundedLipschitzDomain.besovTrace`, [section][sec-boundary-besov-space]). No
result relates the boundary spaces and traces of the two theories.

The closed unit cube is a Besov domain (`Rd.BesovDomain.closedUnitCube`), and for
`0 < s < r - 1 + 1/p` its intrinsic Besov spaces are the approximation spaces of the tensor splines
of order `r` (`Cube.memApprox_cubeSplineScheme_restrictEuclidean_iff`,
[section][sec-cube-euclidean]). On the half-space the trace theorem holds for every `s > 0`
(`Rd.LipschitzGraph.exists_graphTrace_eq_iff_halfSpaceGraph`, [section][sec-half-space-traces]).

[ch-manifolds]: https://mario-ullrich.github.io/Lean-FunctionSpaces/ch-manifolds.html
[ch-rd]: https://mario-ullrich.github.io/Lean-FunctionSpaces/ch-rd.html
[sec-graph-besov-domains]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-graph-besov-domains.html
[sec-manifold-besov]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-manifold-besov.html
[sec-manifold-trace]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-manifold-trace.html
[sec-spectral-besov-manifold]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-spectral-besov-manifold.html
[sec-smooth-domain-charts]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-smooth-domain-charts.html
[sec-boundary-besov-space]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-boundary-besov-space.html
[sec-cube-euclidean]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-cube-euclidean.html
[sec-half-space-traces]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-half-space-traces.html

## Targets

### Part A. Manifolds of class `C^k`

**MF-A1.** Let `Ω ⊆ X` be closed and convex with nonempty interior, and `T` a change of variables
of class `C^k` with a cut-off on `Ω`. For all integers `r` and reals `s` with `0 < s < r ≤ k` there
is `C < ∞` with `𝓑_Ω(T F) ≤ C 𝓑_X(F)` for every `F ∈ L_p(X)`, both with differences of order
`r`. If moreover `Ω` is a Besov domain and `0 < s < k`, then for every integer `r > s` there is
`C < ∞` with `𝓑_Ω(T f) ≤ C 𝓑_Ω(f)` for every `f` with `𝓑_Ω(f) < ∞`.
*Source:* Triebel 1992, Section 4.3; Scharf 2013. *Needs:* the case `k = ∞`
(`Rd.CutoffDiffeo.modNormOn_applyLp_le`, `Rd.CutoffDiffeo.modNormOn_applyLp_le_modNormOn`).
*Route:* The proof for `k = ∞` transports atoms of order `r`, differentiating `Φ`, `Φ⁻¹` and `χ`
up to order `r` only (`Rd.CutoffDiffeo.isSmoothAtom_apply`); on a Besov domain the order is free.

**MF-A2.** Let `M` be a compact Hausdorff manifold of class `C^k` modelled on `X` with corners `I`.
(a) Every finite open cover of `M` has a subordinate partition of unity of class `C^k`, and for
every compact `K` inside an open `U ⊆ M` there is `θ : M → ℝ` of class `C^k` with `θ = 1` on `K`
and `tsupport θ ⊆ U`; hence `M` has a Besov atlas of class `C^k`. (b) For every Besov atlas `A` of
class `C^k`, with chart targets `T_i`, the chart measure
`μ_A = ∑_i (κ_i⁻¹)_* ((ψ_i ∘ κ_i⁻¹) vol|_{T_i})` is a finite smooth measure on `M`.
*Source:* Lee 2013, Theorem 2.23, whose proof works in class `C^k`.
*Needs:* `Manifold.BesovAtlas.nonempty`, `Manifold.BesovAtlas.isSmoothMeasure_chartMeasure` (the
case `k = ∞`).
*Route:* Divide finitely many bump functions of `X` (Mathlib's `ContDiffBump`), composed with the
extended charts, by their sum; Mathlib's `SmoothPartitionOfUnity` needs class `C^∞`. For (b) the
Jacobians of the changes of charts are continuous since `k ≥ 1`.

**MF-A3.** Let `M` be a compact Hausdorff manifold of class `C^k` modelled on `X` with corners `I`
whose range `Ω` is a Besov domain, `μ` a smooth measure on `M` and `0 < s < k`. For all Besov
atlases `A`, `A'` of class `C^k` and all integers `r, r' > s` there is `C < ∞` with
`‖f‖_{A,r,s,q} ≤ C ‖f‖_{A',r',s,q}` for every `f ∈ L_p(μ)`. So `B^s_{p,q}(M)` depends neither on the
atlas nor on the order.
*Source:* Triebel 1992, Section 4.3, applied chart by chart.
*Needs:* MF-A1, MF-A2, `Manifold.BesovAtlas.atlasBesovNorm_le_atlasBesovNorm`.
*Route:* The pieces of two atlases are related by the changes of charts with the cut-offs
`ψ_i θ'_j` (`Manifold.BesovAtlas.pieceLp_eq_sum`), changes of variables of class `C^k` on `Ω`.

**MF-A4.** Let `Ω ⊆ ℝ^n`, `n ≥ 1`, be a bounded `C^k` domain. (a) Its closure, with the
straightenings `x ↦ A_e(x - φ(x) e)` of the graph patches (`A_e` the reflection that takes the
direction `e` of the patch to `(1, 0, …, 0)`) and translations inside `Ω` as charts, is a compact
manifold with boundary of class `C^k`, and the Lebesgue measure is a smooth measure on it. (b) For
`0 < s < k` and every integer `r > s`, `f ∈ L_p(Ω)` lies in the Besov space of this manifold iff
`𝓑_Ω(f) < ∞`, iff `f` is the restriction to `Ω` of a function of `B^s_{p,q}(ℝ^n)`. (c) The bounded
open sets that agree near each boundary point with the region above the graph of a function of
class `C^k` in some direction are exactly the carriers of bounded `C^k` domains.
*Source:* Grisvard 1985, Definition 1.2.1.1 (open sets with a `C^k` boundary).
*Needs:* MF-A1, MF-A3, `Rd.SmoothDomain.memManifoldBesov_iff_modNormOn_lt_top`,
`Rd.isBoundedSmoothDomain_iff_exists` (the case `k = ∞`).
*Route:* As for smooth domains: the straightenings and their inverses are of class `C^k` and
preserve the Lebesgue measure, and MF-A1 bounds the pieces.

**MF-A5.** Let `M` be a compact Hausdorff manifold with boundary of class `C^k`, modelled on the
half-space, `μ` a smooth measure and `s > 0` with `s + 1/p < k`. (a) Whether `g` lies in
`B^s_{p,q}(∂M)` does not depend on the Besov atlas of class `C^k`. (b) For every such atlas `A` and
every integer `r > s + 1/p` there is `C < ∞` such that for every `f ∈ B^{s+1/p}_{p,q}(M)` each
boundary piece of `Tr_A f` agrees almost everywhere with some `G` with
`𝓑_{H₀}(G) ≤ C ‖f‖_{A,r,s+1/p,q}`; so `Tr_A f ∈ B^s_{p,q}(∂M)`. Every `g ∈ B^s_{p,q}(∂M)` is
`Tr_A f` for some `f ∈ B^{s+1/p}_{p,q}(M)`, and if `f` has a continuous representative, the
boundary pieces of `Tr_A f` are almost everywhere those of its restriction to `∂M`.
*Source:* Triebel 1983, Section 2.7.2 (traces on hyperplanes), applied chart by chart.
*Needs:* MF-A1 to MF-A3, `Manifold.BesovAtlas.memAtlasBoundaryBesov_iff_exists_atlasBoundaryTrace`
(the case `k = ∞`).
*Route:* The changes of charts restrict to changes of variables of class `C^k` on `H₀`
(`Manifold.boundaryChartChange`); the proof for `k = ∞` uses the invariance only for the
smoothness `s + 1/p` on `M` and `s` on `H₀`, both below `k`.

**MF-A6.** Let `M`, `Ω` and `μ` be as in MF-A3, with `M` of dimension `n ≥ 1`, and `A` a Besov
atlas of class `C^k` with pieces `P_i f = (ψ_i f) ∘ κ_i⁻¹`. Let `H^1_A(M)` consist of the
`f ∈ L_2(μ)` whose pieces have weak first derivatives in `L_2` of the interior of `Ω`, with the
chart form
`a_A(u, w) = ∑_{i,j} ⟨∂_j P_i u, ∂_j P_i w⟩`. Then the embedding `H^1_A(M) → L_2(μ)` is compact with
dense range, and its eigenbasis `(e_l)` of `L_2(μ)`, with the eigenvalues `λ_l ≥ 0` of the chart
form, satisfies: for `0 < θ < 1`, `f ∈ L_2(μ)` lies in `B^θ_{2,q}(M)` iff `f ∈ A^θ_q` for
`A_m = span {e_l : ⌊√(1 + λ_l)⌋ < m}`.
*Source:* for the chain rule, Ziemer 1989, Theorem 2.2.2.
*Needs:* MF-A2, MF-A3, `Manifold.BesovAtlas.memApprox_chartScheme_iff` (the case `k = ∞`),
`Rd.HasWeakLineDeriv.comp_lipschitzWith`.
*Route:* Rellich's theorem uses only the pieces and the lifts `θ_i · F ∘ κ_i`
(`Manifold.BesovAtlas.isCompactOperator_chartSobolevEmbedding`). The lifts map `H^1(X)` into
`H^1_A(M)`: for `k ≥ 2` by the Besov invariance at `s = 1`, for `k = 1` by the chain rule under the
changes of charts. The project proves it for Lipschitz maps of `X` that preserve the Lebesgue
measure (`Rd.HasWeakLineDeriv.comp_lipschitzWith`); the same proof works for maps of class `C^1`
between open subsets of the interior of `Ω`, with the Jacobian bounded above and below on compact
sets in place of the measure preservation.

*Size of part A:* about 3 000 lines of Lean.

### Part B. Manifolds with corners: orthants, products and the cube

**MF-B1.** For every `n` and every `S ⊆ {0, …, n-1}`, the partial orthant `O_S` is a Besov domain;
`S = {0}` gives the half-space, `S = {0, …, n-1}` the quadrant.
*Source:* Joyce 2012, Definition 2.1 (the local models `[0, ∞)^a × ℝ^(n-a)`).
*Needs:* `Rd.LipschitzGraph.quadrant`, `Rd.BesovDomain.range_euclideanQuadrant`.
*Route:* For nonempty `S` and `e_S = |S|^(-1/2) ∑_{i ∈ S} e_i`, the interior of `O_S` is the
Lipschitz graph domain of the convex function `φ(y) = ⟨y, e_S⟩ - |S|^(1/2) min_{i ∈ S} y_i`, as
for the quadrant, and `O_S` differs from it by a null set.

**MF-B2.** Let `M`, `N` be compact Hausdorff smooth manifolds of dimensions `m`, `n` whose models
have partial orthants as ranges. (a) `M × N`, with the product model transported to
`ℝ^(m+n) = ℝ^m × ℝ^n`, is a manifold of the same kind, so for every smooth measure on it and every
`s > 0`, `B^s_{p,q}(M × N)` depends neither on the atlas nor on the order. (b) For smooth measures
`μ` on `M` and `ν` on `N`, `μ ⊗ ν` is a smooth measure on `M × N`.
*Source:* Joyce 2012, the paragraph before Proposition 2.12 (products).
*Needs:* MF-B1, `Manifold.memManifoldBesov_iff`.
*Route:* Transport Mathlib's product model (`ModelWithCorners.prod`), whose range is the product of
the ranges, along the isometry `ℝ^m × ℝ^n = ℝ^(m+n)`; `μ ⊗ ν` has the densities `ρ(y) ρ'(y')`.

**MF-B3.** Let `n ≥ 1` and `Q = [0, 1]^n ⊆ ℝ^n`. For each vertex `v ∈ {0, 1}^n` let
`U_v = {x ∈ Q : |x_i - v_i| < 1 for all i}` and `κ_v(x) = (|x_i - v_i|)_i`. (a) The maps `κ_v` are
charts onto relatively open subsets of the quadrant that make `Q` a compact smooth manifold with
corners, and the Lebesgue measure is a smooth measure on it with density `1`. (b) For every `s > 0`
and every integer `r > s`, `f ∈ L_p(Q)` lies in `B^s_{p,q}(Q)` of this manifold iff `𝓑_Q(f) < ∞`.
(c) For every integer `r ≥ 1` and `0 < s < r - 1 + 1/p` this holds iff `f` lies in the
approximation space `A^s_q` of the tensor splines of order `r` on `Q`.
*Source:* Joyce 2012, Definition 2.1.
*Needs:* `Rd.BesovDomain.closedUnitCube`, `Cube.memApprox_cubeSplineScheme_restrictEuclidean_iff`.
*Route:* The changes of charts are restrictions of the reflections `x_i ↦ 1 - x_i`. The chart
spaces agree with the intrinsic one as for smooth domains, with the extension from the closed cube
in place of the one from a bounded Lipschitz domain; (c) is the spline description.

**MF-B4.** Let `n ≥ 2`, `Q = [0, 1]^n`, `i ∈ {0, …, n-1}`, `c ∈ {0, 1}` and
`Q_{i,c} = {x ∈ Q : x_i = c}`, identified with `[0, 1]^(n-1)` by deleting `x_i`. Let `s > 0`, and
let `B^{s+1/p}_{p,q}(Q)` and `B^s_{p,q}(Q_{i,c})` be the spaces of the functions with finite `𝓑_Q`
(differences of an order `r > s + 1/p`) and finite `𝓑_{Q_{i,c}}` (an order `r' > s`), normed by
them; both are Banach spaces. (a) For `f ∈ B^{s+1/p}_{p,q}(Q)` and every `G ∈ B^{s+1/p}_{p,q}(ℝ^n)`
that agrees with `f` on `Q`, the trace of `G` on the hyperplane `{x_i = c}` from the side of `Q`,
restricted to `Q_{i,c}`, does not depend on `G` up to null sets; it is the trace `Tr_{i,c} f`.
(b) `Tr_{i,c}` is a bounded linear operator from `B^{s+1/p}_{p,q}(Q)` onto `B^s_{p,q}(Q_{i,c})`,
and there is `C < ∞` such that every `g` in the latter is `Tr_{i,c} f` for some `f` with
`𝓑_Q(f) ≤ C 𝓑_{Q_{i,c}}(g)`. (c) If `f ∈ B^{s+1/p}_{p,q}(Q)` has a representative continuous on
`Q`, then `Tr_{i,c} f` is its restriction to `Q_{i,c}`.
*Source:* Triebel 2008, Section 6.1.5; Triebel 1983, Section 2.7.2.
*Needs:* `Rd.BesovDomain.closedUnitCube` (dimensions `n`, `n - 1`),
`Rd.LipschitzGraph.exists_graphTrace_eq_iff_halfSpaceGraph`, `Rd.tendsto_modNormOn_sub_of_cauchy`,
`Rd.LipschitzGraph.graphTrace_ae_eq_of_ae_eq`, `Rd.graphTrace_ae_eq_of_continuousOn`.
*Route:* Extend `f` from the cube, take the half-space trace and restrict; the locality of the
trace near the relative interior of `Q_{i,c}` makes it independent of the extension. Conversely,
extend `g` from the closed `(n-1)`-cube and apply the half-space extension. The reflection
`x_i ↦ 1 - x_i` preserves `𝓑_Q` and handles `c = 1`. For (c), multiply by cut-offs supported near
compact parts of the relative interior of `Q_{i,c}`: the product with `f` is continuous on the
closed half-space, so its trace is its restriction (`Rd.graphTrace_ae_eq_of_continuousOn`).

*Size of part B:* about 3 000 lines of Lean.

### Part C. Smooth against Lipschitz boundaries

**MF-C1.** Let `Ω ⊆ ℝ^n`, `n ≥ 2`, be a bounded smooth domain with boundary `Γ`, let its closure
`M` carry the structure of a compact manifold with boundary given by the straightenings
(`Rd.SmoothDomain.isManifold`), so that `∂M = Γ`, and let `0 < s < 1`, the range of the Lipschitz
definition. A function `g` on `Γ` lies in `B^s_{p,q}(∂M)`, defined by a Besov atlas `A` of `M`, iff
it lies in `B^s_{p,q}(Γ)`, defined by a resolution of unity `(ψ_j)` on `Γ`. Moreover there is
`C < ∞` with `C⁻¹ ‖g‖_A ≤ ‖g‖_ψ ≤ C ‖g‖_A`, where `‖g‖_A = ∑_i 𝓑_{H₀}(G_i)` for the restrictions
`G_i` of `(ψ_i g) ∘ κ_i⁻¹` to `H₀` and `‖g‖_ψ = ∑_j 𝓑_{H_j}((ψ_j g) ∘ γ_j)`, both with first
differences.
*Source:* Schneider–Vybíral 2013, Definition 3.3 (the Lipschitz definition).
*Needs:* `Manifold.BesovAtlas.memAtlasBoundaryBesov_iff_memAtlasBoundaryBesov`,
`Rd.BoundedLipschitzDomain.memBoundaryBesov_iff_of_boundaryPartition`.
*Route:* The boundary chart of the `j`-th ball is `σ_j(x) = A_j(x - φ_j(x) e_j)`, and `σ_j ∘ γ_j`
is the restriction of the linear isometry `A_j` to `H_j`, onto `H₀`. For a global atlas with one
boundary chart `σ_j` per boundary ball and interior charts on the compact rest, the functions `ψ_j`
form a resolution of unity on `Γ`, and the boundary pieces of the two definitions differ by the
`A_j`; the independence of the atlas and of the resolution of unity gives the rest.

**MF-C2.** Let `Ω`, `Γ` and `M` be as in MF-C1, let `1/p < s < 1 + 1/p`, and let `f ∈ L_p(Ω)`
have `𝓑_Ω(f) < ∞` with differences of order `2`. Then `f ∈ B^s_{p,q}(M)`, and for every Besov
atlas `A` of `M` the trace `Tr_A f` by charts agrees almost everywhere on `Γ`, for the surface
measure, with the Lipschitz trace of `f` in `B^{s-1/p}_{p,q}(Γ)`.
*Source:* Schneider–Vybíral 2013, Theorem 4.11 (the Lipschitz trace).
*Needs:* MF-C1, `Rd.BoundedLipschitzDomain.besovTrace`,
`Manifold.BesovAtlas.boundaryPiece_atlasBoundaryTrace_of_continuous`,
`Rd.BoundedLipschitzDomain.boundaryTrace_eventuallyEq_of_continuous`.
*Route:* Both traces are bounded from `B^σ_{p,1}`, `1/p < σ < s`, into `L_p` of the boundary and
are restrictions on functions continuous on `M`; the continuous partial sums of the reproducing
formula converge in `B^σ_{p,1}`, as in the proof that the trace commutes with changes of charts.

*Size of part C:* about 750 lines of Lean.

## Order

* Parts A, B and C are independent. In part A, MF-A1 to MF-A3 come first and MF-A4 to MF-A6 build
  on them; in part B, MF-B1 precedes MF-B2, and MF-B3, MF-B4 need only existing results.
* Part C comes next: it is the smallest and needs only existing results. Then the cube (MF-B3,
  MF-B4), the products (MF-B1, MF-B2), and part A, which changes the smoothness hypothesis of every
  definition of the chapter on manifolds.

Altogether about 7 000 lines of Lean.

## Beyond this roadmap

* The trace space of `B^{s+1/p}_{p,q}([0, 1]^n)` on the whole boundary for `s ≥ 1`, described face
  by face with compatibility conditions along the edges, and traces onto the faces of a general
  compact manifold with corners (Triebel 2008, Section 6.1.5).
* Products `Ω₁ × Ω₂` of general Besov domains or bounded Lipschitz domains.
* The boundary `∂M` as a compact manifold without boundary, with `B^s_{p,q}(∂M)` as its Besov space.
* Manifolds with bi-Lipschitz changes of charts and `0 < s < 1` (Scharf 2013, Theorem 3.19).
* `p = ∞` (Hölder–Zygmund spaces), Triebel–Lizorkin spaces and `W^m_p`, `p ≠ 2`, on manifolds.
* `0 < p < 1` or `0 < q < 1` on manifolds: see [the quasi-Banach range](quasi-banach-range.md).
* The Laplace–Beltrami operator, heat kernels on manifolds and the spectral `B^s_{p,q}(M)` for
  `s ≥ 1` or `p ≠ 2`: see [eigenbases](eigenbases.md).

## Related work

* Tau Ceti, [DifferentialGeometry][tc-dg]: its section "Boundary and corners" fixes the generality
  of each layer; 5.5a defines densities over every model with corners of Mathlib, and 5.5b adds
  smooth face structures, with the half-space, the quadrant and products among the required
  constructions and the square `[0, 1]^2` among its checks; this overlaps with MF-B2 to MF-B4.
* Tau Ceti, [SobolevMapsBetweenManifolds][tc-sobolev-maps]: on manifolds of class `C^1` without
  boundary, §3.1 builds the measures with positive continuous densities in the charts (the smooth
  measures here), §2.2 the change of variables of class `C^1` for `W^{1,p}_loc`, and §4.1 the
  class `W^{1,p}_loc(M; F)` by charts; this overlaps with MF-A2 (b) and MF-A6 for `k = 1`.
* Tau Ceti, [HolderMapsBetweenManifolds][tc-holder-maps]: §2.2 builds the Hölder spaces
  `C^{k,α}(M, F)` of a compact smooth manifold with corners by finite atlases, with equivalent norms
  for any two atlases, the counterpart at `p = ∞` of the atlas independence of `B^s_{p,q}(M)`.
* Mathlib (`v4.36.0`): changes of charts of class `C^n` for every `n`
  (`ModelWithCorners.contDiffOn_extendCoordChange`), products of models (`ModelWithCorners.prod`),
  the quadrant (`modelWithCornersEuclideanQuadrant`) and the interval as a manifold with boundary;
  its partitions of unity (`SmoothPartitionOfUnity`) need a manifold of class `C^∞`.

[tc-dg]: https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/DifferentialGeometry
[tc-sobolev-maps]: https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/SobolevMapsBetweenManifolds
[tc-holder-maps]: https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/HolderMapsBetweenManifolds

## References

* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, Pitman, 1985; reprint SIAM, 2011,
  [doi:10.1137/1.9781611972030](https://doi.org/10.1137/1.9781611972030).
* D. Joyce, *On manifolds with corners*, in: S. Janeczko et al. (eds.), *Advances in Geometric
  Analysis*, Adv. Lect. Math. **21**, International Press, Boston, 2012, 225–258,
  [arXiv:0910.3518](https://arxiv.org/abs/0910.3518).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Grad. Texts in Math. **218**, Springer,
  2013, [doi:10.1007/978-1-4419-9982-5](https://doi.org/10.1007/978-1-4419-9982-5).
* B. Scharf, *Atomic representations in function spaces and applications to pointwise multipliers
  and diffeomorphisms, a new approach*, Math. Nachr. **286** (2013), 283–305,
  [doi:10.1002/mana.201100336](https://doi.org/10.1002/mana.201100336).
* C. Schneider, J. Vybíral, *Non-smooth atomic decompositions, traces on Lipschitz domains, and
  pointwise multipliers in function spaces*, J. Funct. Anal. **264** (2013), 1197–1237,
  [doi:10.1016/j.jfa.2012.12.005](https://doi.org/10.1016/j.jfa.2012.12.005).
* H. Triebel, *Theory of Function Spaces*, Birkhäuser, 1983,
  [doi:10.1007/978-3-0346-0416-1](https://doi.org/10.1007/978-3-0346-0416-1).
* H. Triebel, *Theory of Function Spaces II*, Birkhäuser, 1992,
  [doi:10.1007/978-3-0346-0419-2](https://doi.org/10.1007/978-3-0346-0419-2).
* H. Triebel, *Function Spaces and Wavelets on Domains*, EMS Tracts in Mathematics **7**, European
  Mathematical Society, 2008, [doi:10.4171/019](https://doi.org/10.4171/019).
* W. P. Ziemer, *Weakly Differentiable Functions*, Grad. Texts in Math. **120**, Springer, 1989,
  [doi:10.1007/978-1-4612-1015-3](https://doi.org/10.1007/978-1-4612-1015-3).
