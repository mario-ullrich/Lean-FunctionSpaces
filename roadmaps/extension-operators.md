# Extension operators

**Summary.** An extension operator for a domain `Ω ⊆ V` is a linear map `Ext` from functions on
`Ω` to functions on `V` with `Ext f = f` on `Ω` that keeps smoothness, from `W^m_p(Ω)` into
`W^m_p(V)`. One operator bounded on `L_p(Ω)` and on `W^m_p(Ω)` carries approximation from `V`
to `Ω`: the `K`-functional of `(L_p(Ω), W^m_p(Ω))`, the error of approximating `f` by smoother
functions, is that of `Ext f` up to constants, so interpolation and approximation spaces on `Ω`
follow from those on `V`. The project has such an operator for `W^1_p`, `1 ≤ p ≤ ∞`, and
extensions of every order for `1 < p < ∞`, function by function. Part A extends from domains of
class `C^m` by reflections of higher order, for every `1 ≤ p ≤ ∞`, with an explicit constant on
the half-space.
Part B builds Stein's universal operator: one operator for a bounded Lipschitz domain, bounded on
`W^m_p` for every `m ≥ 0` and every `1 ≤ p ≤ ∞`. Part C identifies the real interpolation spaces
of Sobolev spaces on domains with intrinsic Besov spaces.

## Setting and notation

Throughout `V` is a real inner product space of dimension `d ≥ 1` with Lebesgue measure and an
orthonormal basis `e_0, …, e_{d-1}`, `1 ≤ p ≤ ∞`, and `m`, `j` are nonnegative integers.

* **Sobolev spaces.** A word `w = (w_1, …, w_k)` with letters in `{0, …, d-1}` has length
  `|w| = k` and stands for the weak derivative `∂^w = ∂_{e_{w_1}} ⋯ ∂_{e_{w_k}}`. For an open
  `O ⊆ V`, `W^m_p(O)` consists of the `f ∈ L_p(O)` with `∂^w f ∈ L_p(O)` on `O` for every word
  with `|w| ≤ m`, normed by `‖f‖_{W^m_p(O)} = ∑_{|w| ≤ m} ‖∂^w f‖_{L_p(O)}`; `W^0_p(O) = L_p(O)`.
* **Graph domains.** For a unit vector `e` and `φ : V → ℝ` constant along `e`, the graph domain
  is `Ω = {x : φ(x) < ⟨x, e⟩}`, with the height `h(x) = ⟨x, e⟩ - φ(x)`, so that `Ω = {h > 0}`,
  and `D = {h < 0}` is the region below the graph. It is Lipschitz if `φ` is `M`-Lipschitz, and
  of class `C^m` if moreover `φ` is `m` times continuously differentiable with bounded
  derivatives of the orders `1, …, m`. For `φ = 0` it is the half-space `H_e = {⟨x, e⟩ > 0}`.
* **Bounded Lipschitz domains.** A bounded open set `Ω` whose boundary `Γ` is covered by finitely
  many open balls `B_j` centred on `Γ` with `Ω ∩ B_j = Ω_j ∩ B_j` for Lipschitz graph domains
  `Ω_j`. It is of class `C^m` if the graph functions of the `Ω_j` are `m` times continuously
  differentiable, and smooth if they are infinitely differentiable.
* **Extension operators.** An extension operator for `Ω` is a linear map `Ext` from
  `L_1(Ω) + L_∞(Ω)` to the measurable functions on `V` with `Ext f = f` almost everywhere on
  `Ω`. It is bounded on `W^m_p` if there is `C < ∞` such that every `f ∈ W^m_p(Ω)` has
  `Ext f ∈ W^m_p(V)` and `‖Ext f‖_{W^m_p(V)} ≤ C ‖f‖_{W^m_p(Ω)}`.
* **Besov spaces and interpolation.** `ω_r(f, t, Ω)_p` is the modulus of smoothness of order `r`
  that counts only differences with all points in `Ω`. For `s > 0` and `1 ≤ q ≤ ∞`,
  `f ∈ B^s_{p,q}(Ω)` if `𝓑_Ω(f) = ‖f‖_{L_p(Ω)} + ‖(2^(ks) ω_r(f, 2^(-k), Ω)_p)_k‖_{ℓ_q}` is
  finite for an integer `r > s`; `𝓑_V` is the same quasi-norm on `V`. For a couple of normed
  spaces, `(X_0, X_1)_{θ,q}` is the real interpolation space of the `K`-method.

## What the project has

The chapter [Sobolev spaces on domains][ch-sobolev-domains] extends `W^1_p` from bounded
Lipschitz domains by a bounded linear operator on jets for every `1 ≤ p ≤ ∞`
([section][sec-reflection-extension], `Rd.BoundedLipschitzDomain.sobolevExtensionL`,
`Rd.BoundedLipschitzDomain.exists_extensionL`): the even reflection across a hyperplane
(`Rd.evenReflection`, `Rd.hasWeakLineDeriv_evenReflection`), transported to each boundary patch
by the straightening of its graph (`Rd.LipschitzGraph.reflectionExtension`), and pasted with a
resolution of unity. For `1 < p < ∞`, Rychkov's local extension gives a second such operator
([section][sec-sobolev-extension], `Rd.BoundedLipschitzDomain.exists_sobolevExtensionOp`).

For every `m` and `1 < p < ∞`, every `f ∈ W^m_p(Ω)` agrees on `Ω` with some `F ∈ W^m_p(V)` with
`‖F‖_{W^m_p(V)} ≤ C ‖f‖_{W^m_p(Ω)}`, one `C` for all `f` ([section][sec-higher-sobolev-extension],
`Rd.BoundedLipschitzDomain.exists_extendsSobolevOrder`,
`Rd.BoundedLipschitzDomain.memWeakSobolev_iff_exists_memSobolevW_order`): Rychkov's local
extension of order `m + 1` on the boundary patches, a cut-off on the inner patch, which works for
every `1 ≤ p ≤ ∞` (`Rd.BoundedLipschitzDomain.exists_extendsSobolevOrder_interior`), and pasting
by the Leibniz rule (`Rd.extendsSobolevOrder_of_cover`,
`Rd.exists_hasWeakLineDeriv_mul_of_tsupport_subset`). The construction is linear in `f`; the
project records it function by function.

For `1 ≤ p < ∞`, `1 ≤ q ≤ ∞` and `0 < s < r`, Rychkov's extension describes the restrictions of
`B^s_{p,q}(V)` to graph domains ([chapter][ch-lipschitz-domains],
`Rd.LipschitzGraph.rychkovExtension`, `Rd.LipschitzGraph.exists_besov_extension_iff`); on a
bounded Lipschitz domain the extensions have `𝓑_V(F) ≤ C 𝓑_Ω(f)`, from a construction fixed
before `f` ([section][sec-bounded-lipschitz-domains],
`Rd.BoundedLipschitzDomain.exists_besov_extension_le`,
`Rd.BoundedLipschitzDomain.exists_besov_extension_iff_modulusOn_indicator`). The extension from
the boundary, the right inverse of the Besov trace, is one linear operator for all smoothness
indices ([section][sec-boundary-besov-space], `Rd.BoundedLipschitzDomain.besovExtendLp`). For
`p = 2`, `H^s(Ω)` is the orthogonal complement in `H^s(V)` of the functions that vanish on `Ω`,
which gives a linear extension of norm `1` for each real `s`
([section][sec-sobolev-restriction-spaces], `Rd.RestrictionSpace`). On a bounded Lipschitz
domain, `(L_2(Ω), W^1_2(Ω))_{θ,q}` is the intrinsic `B^θ_{2,q}(Ω)` for `0 < θ < 1` and
`1 ≤ q ≤ ∞`, through the Neumann eigenbasis ([section][sec-spectral-besov-domains],
`Rd.BoundedLipschitzDomain.memKMethod_neumann_iff`,
`Rd.BoundedLipschitzDomain.memApprox_neumannScheme_iff`).

On `V`, for `1 < p < ∞`, `0 < θ, η < 1` and `1 ≤ q ≤ ∞`, `(L_p, W^m_p)_{θ,q} = B^{θm}_{p,q}` for
`m ≥ 1` and `(W^{m_0}_p, W^{m_1}_p)_{η,q} = B^{(1-η)m_0+ηm_1}_{p,q}` for `1 ≤ m_0 < m_1`
([section][sec-sobolev-interpolation],
`Rd.memKMethod_lpSobolevCouple_iff`, `Rd.memKMethod_sobolevCouple_iff`), and retracts of couples
interpolate ([section][sec-interpolation-property], `InterpCouple.memKMethod_iff_of_retract`).
Weak derivatives obey the chain rule under measure-preserving Lipschitz maps
(`Rd.HasWeakLineDeriv.comp_lipschitzWith`). Bounded smooth domains are `Rd.SmoothDomain`
([section][sec-smooth-domains]).

[ch-sobolev-domains]: https://mario-ullrich.github.io/Lean-FunctionSpaces/ch-sobolev-domains.html
[ch-lipschitz-domains]: https://mario-ullrich.github.io/Lean-FunctionSpaces/ch-lipschitz-domains.html
[sec-reflection-extension]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-reflection-extension.html
[sec-sobolev-extension]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-sobolev-extension.html
[sec-higher-sobolev-extension]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-higher-sobolev-extension.html
[sec-bounded-lipschitz-domains]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-bounded-lipschitz-domains.html
[sec-boundary-besov-space]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-boundary-besov-space.html
[sec-sobolev-restriction-spaces]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-sobolev-restriction-spaces.html
[sec-sobolev-interpolation]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-sobolev-interpolation.html
[sec-interpolation-property]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-interpolation-property.html
[sec-smooth-domains]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-smooth-domains.html
[sec-spectral-besov-domains]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-spectral-besov-domains.html

## Targets

For `1 < p < ∞`, TL-B2 (b) of [Triebel–Lizorkin spaces](triebel-lizorkin-spaces.md) gives, with
`W^m_p = F^m_{p,2}` (`Rd.memSobolevW_iff_memTriebelLizorkin`), one formula for bounded linear
extension operators of `W^m_p(Ω)` of every order `1 ≤ m < L` on bounded Lipschitz domains. That
target is stated for `0 < s < L` and `1 < p < ∞`, so not on `L_p = F^0_{p,2}` nor for `p = 1` or
`p = ∞`. The targets below give operators bounded on `L_p` and on `W^m_p` at once, which Part C
needs for `m_0 = 0`, and they reach `p = 1` and `p = ∞`.

### Part A. Reflections of higher order

**EX-A1.** Let `m ≥ 1`, let `U, O ⊆ V` be open and `Φ : U → O` injective and `m` times
continuously differentiable, with bounded derivatives of the orders `1, …, m` and
`|det DΦ| ≥ c > 0` on `U`. There is `C < ∞`, depending only on `d`, `m`, `c` and these bounds,
such that for every `1 ≤ p ≤ ∞`, every `0 ≤ j ≤ m` and every `f ∈ W^j_p(O)`, `f ∘ Φ ∈ W^j_p(U)`,
its weak derivatives are given by the chain rule, and `‖f ∘ Φ‖_{W^j_p(U)} ≤ C ‖f‖_{W^j_p(O)}`.
*Source:* Ziemer 1989, Theorem 2.2.2 (first order, bi-Lipschitz maps). *Needs:*
`Rd.HasWeakLineDeriv.comp_lipschitzWith`, `Rd.exists_tendsto_contDiff_of_hasWeakLineDeriv`,
`Rd.exists_hasWeakLineDeriv_mul_of_tsupport_subset`,
`MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul`.
*Route:* The project's proof of the first order, by smooth approximation, works with Mathlib's
change of variables in place of the measure preservation; the general Jacobian bound serves
charts beyond the shears of this roadmap. Then `∂_v (f ∘ Φ) = ∑_i ⟨DΦ v, e_i⟩ (∂_{e_i} f) ∘ Φ`,
and induction on `j` with the Leibniz rule for factors of class `C^(m-1)` with bounded
derivatives, which is part of this target (the project has it for smooth factors with compact
support, and at first order for smooth bounded factors on `V`, `Rd.hasWeakLineDeriv_mulLp`).

**EX-A2.** Let `m ≥ 1`, let `Ω` be a graph domain of class `C^m` with height `h`, and let
`λ_k = (-1)^(k-1) k (m+1 choose k+1)` for `1 ≤ k ≤ m`, so that `∑_k λ_k (-k)^i = 1` for
`0 ≤ i < m`. Let `Ext_m f = f` on `Ω` and `Ext_m f(x) = ∑_{k=1}^m λ_k f(x - (1 + k) h(x) e)` for
`h(x) < 0`, where `x - (1 + k) h(x) e` has the height `-k h(x) > 0`. Then for every `0 ≤ j ≤ m`
and every `1 ≤ p ≤ ∞`, `Ext_m` is bounded on `W^j_p`, with `C` depending only on `d`, `m` and the
bounds of the derivatives of `φ`. For the half-space `H_{e_0}` one can take
`C = 1 + ∑_k |λ_k| k^(j - 1/p) ≤ 1 + 2^(m+1) m^(j+1)`. For `m = 1`, `Ext_1` is the reflection
of the project, on the half-space the even reflection.
*Source:* Hestenes 1941 (reflections of higher order for functions of class `C^m`); Adams–Fournier
2003, Chapter 5 (Sobolev spaces). *Needs:* EX-A1, `Rd.hasWeakLineDeriv_evenReflection`,
`Rd.LipschitzGraph.reflectionExtension` (the case `m = 1`).
*Route:* On the half-space, coefficients with `∑_k λ_k = 1` make the derivatives on both sides
weak derivatives on `V`, by the integration by parts behind `Rd.hasWeakLineDeriv_evenReflection`.
Tangential derivatives commute with `Ext_m`, and `∂_e Ext_m f` is the reflection of `∂_e f` with
the coefficients `-k λ_k`, which satisfy the conditions of order `m - 1`; induction on `j` gives the
weak derivatives and the constant. The shear `x ↦ x - φ(x) e` maps `Ω` onto the half-space and
conjugates the two reflections (EX-A1).

**EX-A3.** Let `m ≥ 1` and let `Ω` be a bounded Lipschitz domain of class `C^m`. There is an
extension operator `Ext_m` for `Ω` that is bounded on `W^j_p` for every `0 ≤ j ≤ m` and every
`1 ≤ p ≤ ∞`. In particular, on a bounded smooth domain, for every `m` and every `1 ≤ p ≤ ∞`,
`W^m_p(Ω)` is the space of restrictions to `Ω` of `W^m_p(V)`.
*Source:* Adams–Fournier 2003, Chapter 5 (domains with the uniform `C^m`-regularity property);
`p = ∞` by the route. *Needs:* EX-A2, `Rd.extendsSobolevOrder_of_cover`,
`Rd.BoundedLipschitzDomain.exists_extendsSobolevOrder_interior`, and
`Rd.BoundedLipschitzDomain.sobolevExtensionL` as the pattern for `m = 1`.
*Route:* With a smooth resolution of unity `(χ_j)` and cut-offs `ζ_j = 1` near `tsupport χ_j`,
fixed before `m` and `p`, `Ext_m f = χ_0 f + ∑_j ζ_j Ext^j_m(χ_j f)`, where `Ext^j_m` is EX-A2 for
`Ω_j`, with `φ_j` multiplied by a smooth cut-off that is constant along `e_j` and equal to `1` on
the vertical lines through `B_j`. The Leibniz rule bounds the products, and the operator on the
jets of `W^m_p(Ω)` packages the result.

*Size of part A:* about 3 000 lines of Lean.

### Part B. Stein's universal extension operator

**EX-B1.** Let `s(λ) = (λ - 1)^(1/4)/√2` for `λ ≥ 1`. Then
`c_0 = ∫_1^∞ λ^(-1) e^(-s(λ)) sin s(λ) dλ` is not zero (Stein computes `c_0 = π/e`), and
`ψ(λ) = e^(-s(λ)) sin s(λ) / (c_0 λ)` is continuous, for every `N` there is `C_N` with
`|ψ(λ)| ≤ C_N λ^(-N)` for all `λ ≥ 1`, `∫_1^∞ ψ(λ) dλ = 1` and `∫_1^∞ λ^k ψ(λ) dλ = 0` for every
integer `k ≥ 1`.
*Source:* Stein 1970, Chapter VI, §3, Lemma 1 (p. 182). *Needs:* Mathlib's
`integral_exp_mul_complex_Ioi`.
*Route:* With `λ = 1 + 4 t^4`, the moment of order `k ≥ 1` is a combination of the integrals
`Im ∫_0^∞ t^(4n+3) e^(-(1-i)t) dt = Im((4n+3)!/(1-i)^(4n+4))`, which vanish since
`(1-i)^4 = -4`; `∫ψ = 1` holds by the choice of `c_0`. Stein obtains `c_0 = π/e` from Cauchy's
theorem on `ℂ \ [1, ∞)` for `z ↦ z^(-1) exp(e^(3πi/4) (z-1)^(1/4))`, whose jump across `[1, ∞)`
is `2i e^(-s) sin s / λ` and whose residue at `0` is `e^(-1)`; Mathlib has Cauchy's theorem on
rectangles, discs and annuli but not on this contour, so the proof of `c_0 ≠ 0` is part of the
target.

**EX-B2.** Let `Ω` be a Lipschitz graph domain with constant `M` and height `h`, and
`D = {h < 0}`. There are an infinitely differentiable `δ* : D → (0, ∞)` and constants `A` and
`B_k`, `k ≥ 1`, depending only on `d`, `M` and `k`, with `-2 h(x) ≤ δ*(x) ≤ -A h(x)` and
`‖D^k δ*(x)‖ ≤ B_k (-h(x))^(1-k)` for all `x ∈ D` and `k ≥ 1`. In particular
`x + λ δ*(x) e ∈ Ω` for all `x ∈ D` and `λ ≥ 1`.
*Source:* Stein 1970, Chapter VI, Theorem 2 (p. 171), the regularized distance to a closed set,
and §3, Lemma 2 (p. 182), its comparison with the height. *Needs:*
`Rd.LipschitzGraph.graphHeight`.
*Route:* Mathlib has no Whitney decomposition into cubes, on which Stein builds; below a graph
dyadic layers suffice. The mollified graphs `φ_j = ρ_{2^(-j)} ⋆ φ`, `j ∈ ℤ`, for a smooth
probability density `ρ` supported in the unit ball and `ρ_ε = ε^(-d) ρ(·/ε)`, are constant along
`e`, with `|φ_j - φ| ≤ M 2^(-j)` and `‖D^k φ_j‖ ≤ c_k M 2^(j(k-1))`; for a smooth `η ≥ 0` with
compact support in `(M, ∞)` and a long enough interval where `η = 1`, a multiple of
`∑_j 2^(-j) η(2^j (φ_j(x) - ⟨x, e⟩))` has boundedly many nonzero terms at each point, each
comparable to `-h(x)`.

**EX-B3.** Let `Ω`, `h`, `D` and `δ*` be as in EX-B2 and `ψ` as in EX-B1. For
`f ∈ L_1(Ω) + L_∞(Ω)` let `Ext f = f` on `Ω` and `Ext f(x) = ∫_1^∞ f(x + λ δ*(x) e) ψ(λ) dλ` for
`x ∈ D`. The integral converges absolutely for almost every `x ∈ D`, and for every `m ≥ 0` there
is `C < ∞`, depending only on `d`, `M` and `m`, such that `Ext` is bounded on `W^m_p` with this
`C` for every `1 ≤ p ≤ ∞`.
*Source:* Stein 1970, Chapter VI, §3, Theorem 5 (p. 181) and its proof; the constant independent
of `p` as stated by Lamberti–Violo 2019, Theorem 1. The proofs use only the properties of `δ*` in
EX-B2. *Needs:* EX-B1, EX-B2,
`Rd.LipschitzGraph.coneMollifier`, `Rd.hasWeakLineDeriv_of_lipschitzWith`.
*Route:* With `t = λ δ*(x)`, `|Ext f(x)| ≤ C ∫_{-2h(x)}^∞ |f(x + t e)| (-h(x)) t^(-2) dt`, a kernel
bounded on `L_p` of each vertical line for every `1 ≤ p ≤ ∞` by Schur's test. For `f` smooth on
`Ω̄` with bounded derivatives, the derivatives of `Ext f` are averages of derivatives of `f` with
factors `D^k δ*`, the vanishing moments of `ψ` turn the factors `(-h)^(1-k)` into Taylor
remainders, and `Ext f` glues across the graph to a function of `W^m_p(V)`. Cone mollification
approximates every `f ∈ W^m_p(Ω)` by such functions, in `W^m_p` for `p < ∞` and in `W^m_1` on
bounded sets for `p = ∞`.

**EX-B4.** Let `Ω` be a bounded Lipschitz domain. There is an extension operator `Ext` for `Ω`
that is bounded on `W^m_p` for every `m ≥ 0` and every `1 ≤ p ≤ ∞`. In particular, for every `m`
and every `1 ≤ p ≤ ∞`, `W^m_p(Ω)` is the space of restrictions to `Ω` of `W^m_p(V)`, and `Ext` is a
bounded linear right inverse of the restriction from `W^m_p(V)` onto `W^m_p(Ω)`.
*Source:* Stein 1970, Chapter VI, §3, Theorem 5 (p. 181), for domains with minimally smooth
boundary (§3.3), which include the bounded Lipschitz domains. *Needs:* EX-B3, the pasting of
order `m` of EX-A3, `Rd.BoundedLipschitzDomain.exists_extendsSobolevOrder_interior`.
*Route:* `Ext f = χ_0 f + ∑_j ζ_j Ext_j(χ_j f)`, with the operators `Ext_j` of EX-B3 for the graph
domains `Ω_j` and the resolution of unity and cut-offs of EX-A3, fixed before `m` and `p`.

*Size of part B:* about 6 500 lines of Lean.

### Part C. Interpolation on domains

**EX-C1.** Let `Ω` be a bounded Lipschitz domain, `1 < p < ∞` and `1 ≤ q ≤ ∞`. (a) For all
integers `0 ≤ m_0 < m_1` and every `0 < η < 1`, with `s = (1 - η) m_0 + η m_1`, a function
`f ∈ L_p(Ω)` lies in `(W^{m_0}_p(Ω), W^{m_1}_p(Ω))_{η,q}` if and only if `f ∈ B^s_{p,q}(Ω)`, with
equivalent norms. (b) For every `s > 0`, every integer `r > s` and every extension operator `Ext`
for `Ω` that is bounded on `L_p` and on `W^{m_1}_p` for some integer `m_1 > s`, such as Stein's
operator of EX-B4, or `Ext_m` of EX-A3 with `m > s` when `Ω` is of class `C^m`, there is `C < ∞`
with `𝓑_V(Ext f) ≤ C 𝓑_Ω(f)` for every `f ∈ B^s_{p,q}(Ω)`. For `p = 2`, `m_0 = 0` and `m_1 = 1`
the equality of the spaces in (a) is in the project.
*Source:* Bergh–Löfström 1976, Theorem 6.4.2 (retracts). *Needs:* EX-B4, or EX-A3 with
`m ≥ m_1` when `Ω` is of class `C^m`; for `m_1 = 1` the reflection operator of the project with
its bound on `L_p(Ω)`, and for `m_0 ≥ 1` TL-B2 (b) of
[Triebel–Lizorkin spaces](triebel-lizorkin-spaces.md); `InterpCouple.memKMethod_iff_of_retract`,
`Rd.memKMethod_lpSobolevCouple_iff`, `Rd.memKMethod_sobolevCouple_iff`,
`Rd.kMethodNorm_map_le_of_bounded_lp_sobolev`, `Rd.memApprox_bandScheme_iff_modulus`,
`Rd.BoundedLipschitzDomain.exists_besov_extension_iff_modulusOn_indicator`,
`Rd.BoundedLipschitzDomain.exists_besov_extension_le`.
*Route:* The restriction to `Ω` and `Ext` make the couple `(W^{m_0}_p(Ω), W^{m_1}_p(Ω))` a retract
of `(W^{m_0}_p(V), W^{m_1}_p(V))`, whose interpolation space is `B^s_{p,q}(V)`; its restrictions to
`Ω` are `B^s_{p,q}(Ω)`, with equivalent quasi-norms. For (b), take `m_0 = 0`, `m_1 > s` and the
interpolation property of `Ext`. The case `p = 2`, `m_0 = 0`, `m_1 = 2` on bounded smooth domains,
with EX-A3, is the start of EB-G2 in [eigenbases](eigenbases.md).

*Size of part C:* about 500 lines of Lean.

## Order

* Part A needs only the project: EX-A1, EX-A2, EX-A3 in this order. It comes next: it is much
  smaller than Part B, gives `p = 1` and `p = ∞` on domains of class `C^m`, and with Part C gives
  on smooth domains what EB-G2 of [eigenbases](eigenbases.md) needs.
* In Part B, EX-B1 and EX-B2 are independent of each other and of Part A; EX-B3 needs both, and
  EX-B4 needs EX-B3 and the pasting of order `m` of EX-A3.
* Part C with `m_1 = 1`, or with `m_0 ≥ 1` through TL-B2 (b), needs no other part; otherwise it
  needs EX-A3 for domains of class `C^m` and EX-B4 for bounded Lipschitz domains.

Altogether about 10 000 lines of Lean.

## Beyond this roadmap

* Calderón's operators, one for each `m` and `1 < p < ∞` (Calderón 1961), and Rychkov's
  universal operator for Besov and Triebel–Lizorkin spaces of all real `s` and `0 < p, q ≤ ∞`,
  `p < ∞` for the latter (Rychkov 1999). Extension operators for Triebel–Lizorkin spaces of
  domains are Part B of [Triebel–Lizorkin spaces](triebel-lizorkin-spaces.md); with kernels of a
  finite order `L`, the case `1 < p < ∞`, `1 < q ≤ ∞`, `0 < s < L` is its TL-B2 (b).
* Jones's operators on `(ε, δ)` domains, one for each `m` and every `1 ≤ p ≤ ∞` (Jones 1981), and
  Rogers's single operator for all `m` on these domains (Rogers 2006).
* Besov spaces with `p < 1` on domains, which DeVore and Sharpley extend by a nonlinear operator
  (DeVore–Sharpley 1993): see [the quasi-Banach range](quasi-banach-range.md).
* Interpolation on domains for `p = 1` and `p = ∞`, and the equivalence of the `K`-functional
  `K(f, t^m)` of `(L_p(Ω), W^m_p(Ω))` with `ω_m(f, t, Ω)_p + t^m ‖f‖_{L_p(Ω)}`, `0 < t ≤ 1`, for
  `1 ≤ p ≤ ∞` on bounded Lipschitz domains (Johnen–Scherer 1977).
* Extension of differential forms on Lipschitz domains (Hiptmair–Li–Zou 2012), which applies
  Stein's averages to pullbacks of forms along `x ↦ x + λ δ*(x) e`.

## Related work

* Tau Ceti, [PDE][tc-pde]: §1.6 (A6) asks on bounded Lipschitz domains for an extension operator
  for `W^{1,p}`, `1 ≤ p ≤ ∞`, a right inverse of the restriction, citing Stein's Theorem 5; the
  Tau Ceti library has a bounded linear right inverse of the restriction on `W^{1,p}`, built from
  reflections across the graph in the charts, the spaces `W^{k,p}(Ω)` of every order with
  restriction and zero extension, and the change of variables on `W^{1,p}`, `p < ∞`, for
  injective maps with bounded derivative and Jacobian bounded below, the first order of EX-A1.
  Parts A and B give the orders `m ≥ 2`.
* Mathlib (`v4.36.0`): changes of variables for injective differentiable maps
  (`MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul`) and bounds of iterated
  derivatives of compositions (`norm_iteratedFDeriv_comp_le`) for EX-A1 and EX-B2, complex
  exponential integrals (`integral_exp_mul_complex_Ioi`) for EX-B1, and smooth bumps
  (`ContDiffBump`). Its Whitney embedding theorem concerns manifolds; a Whitney decomposition
  into cubes and a regularized distance are not in Mathlib.

[tc-pde]: https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/PDE

## References

* R. A. Adams, J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Pure and Applied Mathematics
  **140**, Academic Press, 2003.
* J. Bergh, J. Löfström, *Interpolation Spaces. An Introduction*, Springer, 1976,
  [doi:10.1007/978-3-642-66451-9](https://doi.org/10.1007/978-3-642-66451-9).
* A. P. Calderón, *Lebesgue spaces of differentiable functions and distributions*, Proc. Sympos.
  Pure Math. **4** (1961), 33–49,
  [doi:10.1090/pspum/004/0143037](https://doi.org/10.1090/pspum/004/0143037).
* R. A. DeVore, R. C. Sharpley, *Besov spaces on domains in `ℝ^d`*, Trans. Amer. Math. Soc.
  **335** (1993), 843–864,
  [doi:10.1090/S0002-9947-1993-1152321-6](https://doi.org/10.1090/S0002-9947-1993-1152321-6).
* M. R. Hestenes, *Extension of the range of a differentiable function*, Duke Math. J. **8**
  (1941), 183–192,
  [doi:10.1215/S0012-7094-41-00812-8](https://doi.org/10.1215/S0012-7094-41-00812-8).
* R. Hiptmair, J. Li, J. Zou, *Universal extension for Sobolev spaces of differential forms and
  applications*, J. Funct. Anal. **263** (2012), 364–382,
  [doi:10.1016/j.jfa.2012.04.016](https://doi.org/10.1016/j.jfa.2012.04.016).
* H. Johnen, K. Scherer, *On the equivalence of the K-functional and moduli of continuity and some
  applications*, in: *Constructive Theory of Functions of Several Variables*, Lecture Notes in
  Math. **571**, Springer, 1977, 119–140,
  [doi:10.1007/BFb0086569](https://doi.org/10.1007/BFb0086569).
* P. W. Jones, *Quasiconformal mappings and extendability of functions in Sobolev spaces*, Acta
  Math. **147** (1981), 71–88, [doi:10.1007/BF02392869](https://doi.org/10.1007/BF02392869).
* P. D. Lamberti, I. Y. Violo, *On Stein's extension operator preserving Sobolev–Morrey spaces*,
  Math. Nachr. **292** (2019), 1701–1715,
  [doi:10.1002/mana.201700480](https://doi.org/10.1002/mana.201700480).
* L. G. Rogers, *Degree-independent Sobolev extension on locally uniform domains*, J. Funct.
  Anal. **235** (2006), 619–665,
  [doi:10.1016/j.jfa.2005.11.013](https://doi.org/10.1016/j.jfa.2005.11.013).
* V. S. Rychkov, *On restrictions and extensions of the Besov and Triebel–Lizorkin spaces with
  respect to Lipschitz domains*, J. London Math. Soc. (2) **60** (1999), 237–257,
  [doi:10.1112/S0024610799007723](https://doi.org/10.1112/S0024610799007723).
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton
  University Press, 1970.
* W. P. Ziemer, *Weakly Differentiable Functions*, Grad. Texts in Math. **120**, Springer, 1989,
  [doi:10.1007/978-1-4612-1015-3](https://doi.org/10.1007/978-1-4612-1015-3).
