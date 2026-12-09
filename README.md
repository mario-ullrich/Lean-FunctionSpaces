# Characterizations of Function Spaces in Lean 4 / Mathlib

This project formalises function spaces of smooth functions in Lean 4 and Mathlib: Besov,
Triebel–Lizorkin, Sobolev and Bessel potential spaces. Each space has several classical
descriptions, and the project proves that they define the same space, on `ℝ^d`, the torus,
intervals and the cube, bounded Lipschitz domains and compact manifolds. Wherever possible, a
space is also identified with an approximation space: the functions whose error of best
approximation by a fixed scheme (band-limited functions, trigonometric polynomials, splines,
wavelets, eigenfunctions) decays at a given rate. This form makes the general methods of
approximation theory available, such as interpolation, embeddings, decompositions and traces,
and it is the form numerical analysis needs. The project has about 136 000 lines of Lean in 327
files and contains no `sorry`.

* [**Blueprint**](https://mario-ullrich.github.io/Lean-FunctionSpaces/) (the mathematics,
  with the Lean name at every statement)
* [**Blueprint as PDF**](https://mario-ullrich.github.io/Lean-FunctionSpaces/blueprint.pdf)
* [**Dependency graph**](https://mario-ullrich.github.io/Lean-FunctionSpaces/graph/flow.html)
  (own design, main results)
* [**Dependency graph**](https://mario-ullrich.github.io/Lean-FunctionSpaces/dep_graph_document.html)
  (leanblueprint)

## The setting

The project treats the classical spaces of smooth functions: the Besov spaces `B^s_{p,q}`, the
Triebel–Lizorkin spaces `F^s_{p,q}`, the Sobolev spaces `W^m_p` and the Bessel potential spaces
`H^{s,p}`. These spaces can be characterized by

* finite differences (moduli of smoothness), on `ℝ^d` or inside a domain,
* Littlewood–Paley blocks, local means and ball means,
* atomic decompositions,
* wavelet coefficients, Fourier coefficients and eigenfunction expansions,
* weak derivatives and Bessel potentials,
* best approximation by a fixed scheme,
* real interpolation,
* restrictions of spaces on `ℝ^d` and pieces in charts,

depending on the choice of parameters and the domain.

The spaces are studied in these settings:

* `ℝ^d`, with the Daubechies wavelets on `ℝ` and their tensor products on `ℝ^d`;
* the torus `𝕋^d`;
* the interval `[0, 1]` and the cube `[0, 1]^d`;
* Lipschitz graph domains, bounded Lipschitz domains and bounded smooth domains in `ℝ^d`;
* compact manifolds without boundary, with boundary or with corners.

On a domain the descriptions use the values of `f` in the domain (intrinsic differences, weak
derivatives, eigenfunction expansions) or extensions to `ℝ^d` (restrictions). A compact manifold
carries its spaces in the charts of an atlas and a smooth measure, that is, a measure with a
continuous positive density in every chart.

An approximation scheme in a normed space `X` is a sequence of sets `{0} = A_0 ⊆ A_1 ⊆ ⋯` with
`c A_n ⊆ A_n` and `A_m + A_n ⊆ A_{m+n}`. With the error of best approximation
`E_n(f) = inf { ‖f - a‖ : a ∈ A_n }`, the approximation space `A^s_q` consists of the `f` with
`(n^(s - 1/q) E_{n-1}(f))_{n ≥ 1} ∈ ℓ_q` (Pietsch 1981); for `s ≥ 0` and `0 < q ≤ ∞` it is a linear
subspace of `X`. For trigonometric polynomials, splines, band-limited functions, wavelets and
eigenfunctions these are Besov spaces. On a finite measure space, a scheme of essentially bounded
functions has Besov spaces `B^s_{p,q}` for every `0 < p ≤ ∞` and `0 < q ≤ ∞`, with the error of best
approximation in the quasi-norm `‖·‖_p`; for `p ≥ 1` they are its approximation spaces in `L_p`. The
torus and the dyadic step functions on `[0, 1)` are the concrete instances of its Nikolskii theory;
filtrations and eigenbases use its martingale and spectral parts, and the other characterisations
are proved in their settings.

## Why several descriptions

Applications use different descriptions of the same space: finite element methods use weak
derivatives, wavelet methods use coefficients, approximation theory uses best approximation and
moduli of smoothness, and harmonic analysis uses Littlewood–Paley blocks. The proof that two
descriptions agree is often long and technical. With the equivalences below, a statement proved
in one description holds in the others, in the stated ranges.

## The map of characterisations

Each table collects descriptions of one kind of space. A row names a description, and each
setting in it links to the blueprint statement that proves the description equivalent to another
one of the same space; the blueprint names the Lean declarations. Throughout `1 ≤ q ≤ ∞`, and
`1 ≤ p < ∞` unless an entry says otherwise. Ranges `0 < s < r` or `0 < s < L` refer to
differences, local means or atoms of order `r` or `L`. The modulus of smoothness of order `r` is
`ω_r(f, t)_p = sup_{|h| ≤ t} ‖Δ_h^r f‖_p`, and `ℕ = {0, 1, 2, …}`. The blueprint chapter
[The representations of Besov spaces][representations] explains what each description measures
and how they differ.

[representations]: https://mario-ullrich.github.io/Lean-FunctionSpaces/chap-representations.html

**Besov spaces `B^s_{p,q}`**

| Characterization by | Settings |
|---|---|
| differences (moduli of smoothness) | [`ℝ^d`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-rd-besov-differences.html#thm:rd-besov), [`𝕋^d`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-torus-lp-moduli.html#thm:torus-lp-moduli) (`0 < s < r`); [`[0, 1]`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-spline-jackson-coincidence.html#thm:spline-besov), [`[0, 1]^d`, isotropic or coordinate differences](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-iso-modulus.html#thm:iso-besov) (`0 ≤ s < r - 1 + 1/p`) |
| intrinsic differences | [Lipschitz graph domains](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-graph-intrinsic-differences.html#thm:graph-besov), [bounded Lipschitz domains](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-bounded-lipschitz-domains.html#thm:bounded-lipschitz-besov), [bounded smooth domains](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-smooth-domain-charts.html#thm:smooth-domain-besov) (`0 < s < r`) |
| restrictions of `B^s_{p,q}(ℝ^d)` | [Lipschitz graph domains](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-graph-intrinsic-differences.html#thm:graph-besov), [bounded Lipschitz domains](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-bounded-lipschitz-domains.html#thm:bounded-lipschitz-besov) (`0 < s < r`) |
| restrictions of tensor splines on a cube | [`[0, 1]^d`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-domain-splines.html#thm:cube-splines-restriction), [bounded Lipschitz domains in a cube `a + L [0, 1]^d`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-domain-splines.html#thm:domain-splines) (`0 < s < r - 1 + 1/p`) |
| Littlewood–Paley blocks | [`ℝ^d`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-rd-besov-differences.html#thm:rd-besov), [`𝕋^d`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-torus-lp-blocks.html#thm:torus-lp-besov) |
| dyadic blocks of Fourier coefficients | [`𝕋^d`](https://mario-ullrich.github.io/Lean-FunctionSpaces/ch-torus.html#thm:torus-coefficients) (`p = 2`) |
| local means | [`ℝ^d`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-rd-local-means.html#thm:local-means) (`0 < s < L`) |
| atoms with coefficients in `b^s_{p,q}` | [`ℝ^d`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-rd-atomic-decompositions.html#thm:atomic-characterisation) (`0 < s < L`) |
| wavelet coefficients | [`ℝ`, Daubechies D4](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-daubechies-besov-coefficients.html#thm:daub-besov-d4) (`0 < s < 2 - log₂(1 + √3)`), [`ℝ^d`, tensor Daubechies](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-daub-rd-besov.html#thm:daub-rd-besov) (`0 < s < min(θ, N)`), [`[0, 1]`, multiwavelets](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-multiwavelets.html#thm:multiwavelet-besov) (`0 < s < 1/p`) |
| the Gagliardo form, `W^{s,p} = B^s_{p,p}` | [`ℝ^d`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-sobolev-slobodeckij.html#thm:sobolev-slobodeckij-besov) (`0 < s < 1`) |
| real interpolation of two difference spaces | [`ℝ^d`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-rd-besov-interpolation.html#thm:rd-besov-interpolate) (`0 < s₀ < s₁ < r`) |
| real interpolation of `L_p` and a difference space, `(L_p, B^t_{p,∞,1})_{s/t,q} = B^s_{p,q,1}` | [`[0, 1]`, `0 < p ≤ 1`, first differences](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-steps-below-one.html#cor:steps-interpolate-below-one) (`0 < s < t ≤ 1/p`, `0 < q ≤ ∞`) |
| chart pieces | [bounded smooth domains](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-smooth-domain-charts.html#thm:smooth-domain-besov), [compact manifolds, any two Besov atlases](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-manifold-besov.html#def:manifold-besov) |
| eigenfunction expansions | [bounded Lipschitz domains, Neumann](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-spectral-besov-domains.html#thm:spectral-besov-neumann), [compact manifolds, a chart form](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-spectral-besov-manifold.html#thm:spectral-besov-manifold) (`d ≥ 1`, `p = 2`, `0 < s < 1`) |
| best approximation | the table of approximation spaces below |
| mixed differences, mixed local means, tensor Littlewood–Paley blocks | [`ℝ^d`, dominating mixed smoothness](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-mixed-lp-blocks.html#thm:mixed-lp) (`0 < s < L`) |

**Triebel–Lizorkin spaces `F^s_{p,q}`**, defined by Littlewood–Paley blocks. Here `1 < p < ∞`
and `1 < q ≤ ∞` unless an entry says otherwise.

| Characterization by | Settings |
|---|---|
| Littlewood–Paley blocks of any admissible family | [`ℝ^d`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-lp-family-independence.html#cor:lp-family-same-spaces) (`s ∈ ℝ`) |
| local means | [`ℝ^d`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-tl-local-means.html#thm:tl-local-means), [`𝕋^d`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-torus-tl-local-means.html#thm:torus-tl-local-means) (`0 < s < L`) |
| ball means of differences | [`ℝ^d`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-tl-ball-means.html#cor:tl-ball-means) (`0 < s < L`) |
| atoms with coefficients in `f^s_{p,q}` | [`ℝ^d`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-tl-atomic.html#cor:tl-atomic) (`0 < s < L`) |
| Besov spaces: `B^s_{p,min(p,q)} ⊆ F^s_{p,q} ⊆ B^s_{p,max(p,q)}`, so `F^s_{p,p} = B^s_{p,p}` | [`ℝ^d`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-tl-besov-sandwich.html#thm:tl-besov-sandwich), [`𝕋^d`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-torus-triebel-lizorkin.html#thm:torus-tl-besov-sandwich) (`1 ≤ p < ∞`, `1 ≤ q ≤ ∞`, `s > 0`) |
| real interpolation: `(F^{s₀}_{p,q₀}, F^{s₁}_{p,q₁})_{η,q} = B^{(1-η)s₀+ηs₁}_{p,q}` | [`ℝ^d`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-tl-interpolation.html#thm:tl-interpolate), [`𝕋^d`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-torus-tl-interpolation.html#thm:torus-tl-interpolate) (`1 ≤ p < ∞`, `0 < s₀ < s₁`) |

**Sobolev spaces `W^m_p`**, defined by weak derivatives. Here `1 < p < ∞`, `m ∈ ℕ` and `d ≥ 1`
unless an entry says otherwise.

| Characterization by | Settings |
|---|---|
| Littlewood–Paley blocks: `W^m_p = F^m_{p,2}`, and `L_p = F^0_{p,2}` | [`ℝ^d`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-sobolev-triebel-lizorkin.html#cor:sobolev-triebel-lizorkin), [`ℝ^d`, the square function theorem](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-square-function.html#cor:square-function-theorem), [`𝕋^d`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-torus-sobolev-triebel-lizorkin.html#cor:torus-sobolev-triebel-lizorkin) |
| Bessel potentials: `W^m_p = H^{m,p}` (Calderón) | [`ℝ^d`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-bessel-potential-lifting.html#cor:sobolev-bessel) |
| local means | [`𝕋^d`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-torus-sobolev-triebel-lizorkin.html#cor:torus-sobolev-local-means) (`1 ≤ m < L`) |
| Besov spaces: `B^m_{p,min(p,2)} ⊆ W^m_p ⊆ B^m_{p,max(p,2)}`, and `W^m_2 = B^m_{2,2}` | [`ℝ^d`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-sobolev-triebel-lizorkin.html#cor:sobolev-besov-sandwich), [`ℝ^d`, `p = 2`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-sobolev-triebel-lizorkin.html#cor:sobolev-integer-two-besov), [`𝕋^d`, `p = 2`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-torus-weak-derivatives.html#thm:weak-sobolev) (`m ≥ 1`) |
| weighted Fourier coefficients | [`𝕋^d`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-torus-weak-derivatives.html#thm:weak-sobolev) (`p = 2`) |
| real interpolation: `(L_p, W^m_p)_{θ,q} = B^{θm}_{p,q}` | [`ℝ^d`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-sobolev-interpolation.html#thm:sobolev-interpolate) (`m ≥ 1`, `0 < θ < 1`) |
| restrictions of `W^m_p(ℝ^d)` | [bounded Lipschitz domains](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-higher-sobolev-extension.html#thm:higher-sobolev-extension), with [a bounded linear extension operator for `m = 1`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-reflection-extension.html#thm:reflection-extension-operator) (`1 ≤ p ≤ ∞`); [`H^1(Ω) = W^1_2(Ω)`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-sobolev-extension.html#cor:sobolev-extension-two) (`p = 2`) |
| intrinsic differences | [`H^1(Ω)` of a bounded Lipschitz domain](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-lipschitz-domain-h1.html#thm:sobolev-lipschitz-domain-intrinsic) (`p = 2`, order `r ≥ 2`) |
| chart pieces | [compact manifolds, `H^1_A(M) = B^1_{2,2}(M)`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-chart-sobolev.html#thm:chart-sobolev-besov) (`p = 2`) |

**Bessel potential spaces `H^{s,p}`**, Mathlib's spaces of tempered distributions. Here
`1 < p < ∞` and `d ≥ 1` unless an entry says otherwise.

| Characterization by | Settings |
|---|---|
| Littlewood–Paley blocks: `H^{s,p} = F^s_{p,2}` | [`ℝ^d`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-bessel-potential-distributions.html#thm:bessel-triebel-lizorkin-distr) (`s ∈ ℝ`), [`ℝ^d`, `p = 2`, and `H^s = B^s_{2,2}` for `s > 0`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-sobolev-two-littlewood-paley.html#cor:sobolev-two-besov) (`s ≥ 0`) |
| derivatives: `u ∈ H^{s+1,p}` iff `u` and every `∂_v u` lie in `H^{s,p}` | [`ℝ^d`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-bessel-potential-multipliers.html#thm:bessel-potential-derivatives) (`s ∈ ℝ`), [`ℝ^d`, `p = 2`, with the identity `(2π)² ‖U‖²_{s+1} = (2π)² ‖U‖²_s + ∑_i ‖∂_i U‖²_s`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-sobolev-scale.html#thm:sobolev-norm-recursion) |
| differences: `‖U‖_{H^s} ≈ ‖U‖_2 + ‖(2^(ks) ω_r(U, 2^(-k))_2)_k‖_{ℓ_2}` | [`ℝ^d`, explicit constants](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-sobolev-scale.html#thm:sobolev-besov-constants) (`p = 2`, `0 < s < r`) |
| real interpolation: `(H^{s₀,p}, H^{s₁,p})_{η,q} = B^{(1-η)s₀+ηs₁}_{p,q}` | [`ℝ^d`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-bessel-potential-interpolation.html#thm:bessel-potential-interpolate) (`0 < s₀ < s₁`) |
| tensor Daubechies wavelet coefficients | [`ℝ^d`, `p = 2`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-daub-rd-besov.html#cor:daub-rd-sobolev) (`0 < s < 3 - log₂ 3` for masks of order three) |
| supports: `H̃^s(Ω)` is the set of `U ∈ H^s(ℝ^d)` vanishing outside `Ω` | [bounded Lipschitz domains](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-tilde-space-support.html#thm:tilde-space-supports-general) (`p = 2`, `s ≥ 0`) |
| restriction: `H̃^s(Ω) ≅ H^s_0(Ω)` | [open sets, isometric](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-zero-extension-bound.html#thm:tilde-zero-boundary-integer) (`p = 2`, `s ∈ ℕ`), [bounded Lipschitz domains](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-tilde-zero-boundary.html#thm:tilde-zero-boundary) (`p = 2`, `s ≥ 0`, `s - 1/2 ∉ ℕ`) |
| the kernel of the trace: `H^s_0(Ω) = ker γ_s` | [bounded Lipschitz domains](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-sobolev-trace-kernel.html#thm:sobolev-trace-kernel) (`p = 2`, `1/2 < s < 3/2`) |
| `H^s_0(Ω) = H^s(Ω)` | [bounded Lipschitz domains](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-zero-extension-small.html#thm:zero-boundary-small) (`p = 2`, `0 ≤ s < 1/2`) |

**Traces.** The trace maps `B^{s+1/p}_{p,q}` of the domain onto `B^s_{p,q}` of the boundary, and
`H^s(Ω)`, `1/2 < s < 3/2`, onto `H^{s-1/2}(Γ)` of the boundary `Γ`. The rows describe the space
on the boundary.

| Boundary space described by | Settings |
|---|---|
| the Besov space of the boundary | [`𝕋^{n+1}` to a face `𝕋^n`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-torus-traces.html#thm:trace-torus), [the half-space to its hyperplane](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-half-space-traces.html#thm:half-space-trace-space) (`s > 0`) |
| chart pieces | [bounded Lipschitz domains](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-bounded-lipschitz-traces.html#thm:boundary-trace-space) (first differences, `0 < s < 1`), [`B^{s+1/p}_{p,q}(Ω)` of a bounded Lipschitz domain, a bounded operator onto `B^s_{p,q}(Γ)`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-boundary-besov-space.html#thm:besov-trace-operator) (`1 ≤ p < ∞`, `1 ≤ q ≤ ∞`, `0 < s < 1`), [compact manifolds with boundary](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-manifold-trace.html#thm:manifold-trace) (`s > 0`), [`H^1(Ω)` of a bounded Lipschitz domain, `B^{1/2}_{2,2}(Γ)`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-lipschitz-domain-h1.html#thm:sobolev-lipschitz-domain-trace), [`H^s(Ω)` of a bounded Lipschitz domain, `H^{s-1/2}(Γ) = B^{s-1/2}_{2,2}(Γ)`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-boundary-slobodeckij.html#thm:trace-space-boundary-sobolev) (`1/2 < s < 3/2`) |
| the Gagliardo form `∫_Γ ∫_Γ \|g(x) - g(y)\|² / \|x - y\|^(d+2s-2) dσ dσ` | [`H^s(Ω)` of a bounded Lipschitz domain](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-boundary-slobodeckij.html#thm:trace-space-slobodeckij) (`1/2 < s < 3/2`, equivalent norms), [the Hilbert norm of `H^t(Γ)` by the Gagliardo forms of the chart pieces](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-boundary-slobodeckij.html#thm:boundary-sobolev-norm) (`0 < t < 1`) |
| the quotient `H^s(Ω) ⧸ H^s_0(Ω)` | [bounded Lipschitz domains](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-sobolev-trace-kernel.html#cor:sobolev-trace-kernel-quotient) (`1/2 < s < 3/2`) |

**Approximation spaces `A^s_q`.** Each row names a space and the scheme whose approximation
spaces it is.

| Space | Approximation space of |
|---|---|
| `B^s_{p,q}(ℝ^d)` | [band-limited functions](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-rd-besov-differences.html#thm:rd-besov) (`s > 0`), [tensor Daubechies scaling spaces](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-daub-rd-besov.html#thm:daub-rd-approx-modulus) (`0 < s < min(θ, N)`) |
| `B^s_{p,q}(𝕋^d)` | [trigonometric polynomials](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-torus-lp-moduli.html#thm:torus-lp-moduli) (`s > 0`) |
| `B^s_{p,q}[0, 1]` | [dyadic splines of order `r`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-spline-jackson-coincidence.html#thm:spline-besov) (`0 < s < r - 1 + 1/p`), [dyadic piecewise polynomials](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-multiwavelets.html#thm:multiwavelet-besov) (`0 < s < 1/p`) |
| `B^s_{p,q,1}[0, 1]`, `0 < p ≤ 1`, by the first modulus | [dyadic step functions](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-steps-below-one.html#thm:steps-besov-below-one) (`0 < s < 1/p`) |
| `B^θ_{τ,τ}[0, 1]`, `θ = 1/τ - 1/2` | [`n`-term combinations of Haar functions](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-haar-below-one.html#thm:haar-nterm-besov-all), a nonlinear scheme in `L_2[0, 1]` (`2/3 < τ < 2`; for `0 < τ ≤ 2/3` the space of the first modulus) |
| `B^{d(1/τ - 1/2)}_{τ,τ}(ℝ^d) ∩ L_2(ℝ^d)` | [`n`-term combinations of tensor Daubechies wavelets](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-daub-rd-basis.html#cor:daub-rd-nterm), a nonlinear scheme in `L_2(ℝ^d)` (`1 ≤ τ < 2`, `d(1/τ - 1/2) < min(θ, N)`) |
| `B^s_{p,q}([0, 1]^d)` | [tensor splines of order `r`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-iso-modulus.html#thm:iso-besov) (`0 < s < r - 1 + 1/p`) |
| `F^s_{p,p}(ℝ^d)`, `F^s_{p,p}(𝕋^d)` | band-limited functions and trigonometric polynomials, since [`F^s_{p,p}(ℝ^d) = B^s_{p,p}(ℝ^d)`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-tl-besov-sandwich.html#thm:tl-besov-sandwich) and [`F^s_{p,p}(𝕋^d) = B^s_{p,p}(𝕋^d)`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-torus-triebel-lizorkin.html#thm:torus-tl-besov-sandwich) (`s > 0`) |
| `W^{s,p}(ℝ^d)`, Sobolev–Slobodeckij | [band-limited functions, `q = p`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-sobolev-slobodeckij.html#thm:sobolev-slobodeckij-besov) (`0 < s < 1`) |
| `H^s(ℝ^d)` | [band-limited functions, `q = 2`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-sobolev-two-littlewood-paley.html#cor:sobolev-two-besov) (`s > 0`) |
| `W^m_2(ℝ^d)`, `W^m_2(𝕋^d)` | [band-limited functions](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-sobolev-triebel-lizorkin.html#cor:sobolev-integer-two-besov) (`d ≥ 1`), [trigonometric polynomials](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-torus-weak-derivatives.html#thm:weak-sobolev), `q = 2` (`m ≥ 1`) |
| `B^θ_{2,q}(Ω)` of a bounded Lipschitz domain | [Neumann eigenfunctions](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-spectral-besov-domains.html#thm:spectral-besov-neumann) (`d ≥ 1`, `0 < θ < 1`) |
| `(L_2(Ω), W^1_2(Ω))_{θ,q}` of a bounded Lipschitz domain | [Neumann eigenfunctions](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-neumann-eigenbasis.html#cor:neumann-interpolation) (`d ≥ 1`, `0 < θ < 1`) |
| `(L_2(Ω), H^1_0(Ω))_{θ,q}` of a bounded open set | [Dirichlet eigenfunctions](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-dirichlet-eigenbasis.html#cor:dirichlet-interpolation) (`0 < θ < 1`) |
| `B^θ_{2,q}(M)` of a compact manifold | [eigenfunctions of a chart form](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-spectral-besov-manifold.html#thm:spectral-besov-manifold) (`d ≥ 1`, `0 < θ < 1`) |
| `(X, Y)_{s/r,q}` for a bounded linear map `Y → X` | [every scheme in `X` with Jackson and Bernstein inequalities of order `r`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-continuous-k-method.html#cor:representation-continuous-k-method) (`0 < s < r`) |
| `(N₀, N₀ + Y)_{s/r,q}` in a quasi-normed group | [every couple whose `Y` has Jackson's and Bernstein's inequality of order `r`](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-e-spaces-interpolate.html#thm:jackson-bernstein-couple), through the E-functional (`0 < s < r`, `0 < q ≤ ∞`) |

For a general scheme the project describes `A^s_q`

* by a [modulus of smoothness](https://mario-ullrich.github.io/Lean-FunctionSpaces/ch-moduli-abstract.html#thm:modulus-coincidence), under Jackson's and an inverse
  inequality of order `θ` (`0 ≤ s < θ`), also in quasi-normed groups, through the E-functional
  (`InterpCouple.CoupleModulusData.eNormDyadic_lt_top_iff`);
* by [block decompositions](https://mario-ullrich.github.io/Lean-FunctionSpaces/ch-decompositions.html#thm:block-decomposition), in a Banach space (`s > 0`, `1 ≤ q ≤ ∞`), also
  [in quasi-normed couples](
  https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-e-block-decompositions.html#thm:e-block-decomposition)
  with a `ρ`-triangle inequality, such as the couple of a scheme of functions in `L_p` for
  `p < 1`, through the E-functional
  (`InterpCouple.eNormDyadic_lt_top_iff_eBlockDecompNorm_lt_top`), for `s > 0` and `0 < q ≤ ∞`;
* by [dyadic blocks of coefficients](https://mario-ullrich.github.io/Lean-FunctionSpaces/ch-spectral.html#thm:spectral-coefficients), for a Hilbert basis with
  levels (`s > 0`);
* by [coefficients in `ℓ_τ`](
  https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-nterm-hilbert-basis.html#thm:stechkin),
  for `n`-term approximation from a Hilbert basis (`s = 1/τ - 1/2`, `q = τ`, `0 < τ < 2`);
* by [martingale differences](https://mario-ullrich.github.io/Lean-FunctionSpaces/ch-filtrations.html#thm:martingale), in `L_p` of a filtration with dense union, and
  on `[0, 1]` by [Haar coefficients](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-haar.html#thm:haar) and
  [multiwavelet coefficients](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-multiwavelets.html#thm:multiwavelet-besov) (`s > 0`);
* by real interpolation: [two approximation spaces](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-approximation-spaces-interpolate.html#thm:approximation-spaces-reiteration)
  interpolate to a third (reiteration, `0 < s₀ < s₁`), and so do
  [two Besov spaces of a scheme](https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-besov-interpolation.html#thm:besov-interpolate) on a finite measure space,
  `0 < p ≤ ∞`; in a quasi-normed group the spaces `E_{s,q}` of the E-functional are the
  [interpolation spaces of `(N₀, E_{r,q₁})`](
  https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-e-spaces-interpolate.html#thm:e-spaces-interpolate)
  for every `0 < q, q₁ ≤ ∞`, and those of `(N₀, N₀ + Y)` for a `Y` with
  [Jackson's and Bernstein's inequality](
  https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-e-spaces-interpolate.html#thm:jackson-bernstein-couple)
  of order `r` (`0 < s < r`).

## Main results

`V` is a finite-dimensional real inner product space of dimension `d`, such as `ℝ^d`. Each item
gives the central statements of one area. The block documents listed under
[Organisation](#organisation) state every result with its Lean name.

* **Besov spaces on `ℝ^d`.** Let `1 ≤ p < ∞`, `1 ≤ q ≤ ∞` and `0 < s < r`. For `f ∈ L_p(V)` these
  are equivalent: `f ∈ A^s_q` of the band-limited functions; `‖(2^(js) ‖ψ_j ⋆ f‖_p)_j‖_{ℓ_q} < ∞`
  for the Littlewood–Paley blocks `ψ_j ⋆ f`; `‖f‖_p + ‖(2^(ks) ω_r(f, 2^(-k))_p)_k‖_{ℓ_q} < ∞`
  (`Rd.memApprox_bandScheme_iff_modulus`, `Rd.littlewoodPaleyNorm_lt_top_iff_modulus`).
* **Daubechies wavelets.** Let `1 ≤ p < ∞` and `1 ≤ q ≤ ∞`, let `φ`, `ψ` be the scaling
  function and wavelet of a mask of order `N ≥ 2` with `ω_N(φ, t)_p ≤ C' t^θ` for `0 < t ≤ 1`,
  `Φ = φ ⊗ ⋯ ⊗ φ` and, for nonempty `e ⊆ {1, …, d}`, `Ψ^e` the tensor product with `ψ` in the
  coordinates of `e` and `φ` in the others.
  - For `0 < s < min(θ, N)`, `f ∈ L_p(ℝ^d)`, with the maximum norm on `ℝ^d`, has
    `‖f‖_p + ‖(2^(ks) ω_N(f, 2^(-k))_p)_k‖_{ℓ_q} < ∞` iff
    `‖(⟨f, Φ(· - k)⟩)_k‖_{ℓ_p} + ‖(2^(j(s+d/2-d/p)) ‖(⟨f, Ψ^e_{j,k}⟩)_{e,k}‖_{ℓ_p})_j‖_{ℓ_q} < ∞`
    (`Daubechies.tensor_besov_iff_coeff`).
  - On `ℝ`, for the D4 scaling function and wavelet, `f ∈ L_p(ℝ)` has
    `‖f‖_p + ‖(2^(ks) ω_2(f, 2^(-k))_p)_k‖_{ℓ_q} < ∞` iff
    `‖(⟨f, φ(· - k)⟩)_k‖_{ℓ_p} + ‖(2^(j(s+1/2-1/p)) ‖(⟨f, ψ_{j,k}⟩)_k‖_{ℓ_p})_j‖_{ℓ_q} < ∞`, for
    `0 < s < 2 - log₂(1 + √3) ≈ 0.55` (`Daubechies.besov_iff_coeff_d4`).
  - The functions `Φ(· - k)` and `Ψ^e_{j,k}` form a Hilbert basis of `L_2(ℝ^d)`
    (`Daubechies.tensorWaveletBasis`). Let `1 ≤ τ < 2` and `0 < α = d(1/τ - 1/2) < min(θ, N)`,
    with `θ` as above for `p = τ`. Then `f ∈ L_2(ℝ^d)` lies in the approximation space
    `A^{1/τ - 1/2}_τ` of `n`-term approximation from this basis iff `f ∈ L_τ(ℝ^d)` and
    `‖f‖_τ + ‖(2^(kα) ω_N(f, 2^(-k))_τ)_k‖_{ℓ_τ} < ∞`, that is, iff `f ∈ B^α_{τ,τ}(ℝ^d)`
    (`Daubechies.memApprox_nTerm_tensorWaveletBasis_iff`).
* **Sobolev, Bessel potential and Triebel–Lizorkin spaces on `ℝ^d`.** Let `d ≥ 1` and
  `1 < p < ∞`.
  - The square function theorem, `L_p = F^0_{p,2}`: every `f ∈ L_p(V)` has
    `‖f‖_{F^0_{p,2}} ≤ C ‖f‖_p` and `‖f‖_p ≤ C' ‖f‖_{F^0_{p,2}}`, with finite constants depending
    on `V` and `p` (`Rd.triebelLizorkinNorm_zero_two_le`,
    `Rd.enorm_le_triebelLizorkinNorm_zero_two`).
  - For `m ∈ ℕ`, `f ∈ L_p(V)` lies in `W^m_p(V)` iff in `F^m_{p,2}(V)` iff in `H^{m,p}(V)`, the
    last being Calderón's theorem (`Rd.memSobolevW_iff_memTriebelLizorkin`,
    `Rd.memSobolevW_iff_memSobolev_bessel`).
  - For real `s`, a tempered distribution lies in `H^{s,p}(V)` iff it lies in `F^s_{p,2}(V)`
    (`Rd.memSobolev_bessel_iff_memTriebelLizorkinDistr`).
  - Sobolev embeddings: let `m ∈ ℕ` and `f ∈ W^m_p(V)`. If `r < ∞` and `1/r = 1/p - m/d`, then
    `f` agrees almost everywhere with a function in `L_r(V)`
    (`Rd.exists_memLp_ae_eq_of_memSobolevW_of_eq`); if `m > d/p`, with a bounded continuous
    function (`Rd.exists_boundedContinuous_ae_eq_of_memSobolevW`).
* **Bounded Lipschitz domains.** Let `Ω ⊆ V` be a bounded open set that agrees near each
  boundary point with the region above a Lipschitz graph
  (`Rd.isBoundedLipschitzDomain_iff_exists`).
  - Besov spaces: let `1 ≤ p < ∞`, `1 ≤ q ≤ ∞` and `0 < s < r`. Then `f ∈ L_p(V)` agrees on `Ω`
    with some `F` with `‖F‖_p + ‖(2^(ks) ω_r(F, 2^(-k))_p)_k‖_{ℓ_q} < ∞` iff
    `‖f‖_{L_p(Ω)} + ‖(2^(ks) ω_r(f, 2^(-k), Ω)_p)_k‖_{ℓ_q} < ∞`, with differences inside `Ω`; some
    such `F` has quasi-norm at most `C` times the intrinsic one, one `C < ∞` for all `f`
    (`Rd.BoundedLipschitzDomain.exists_besov_extension_iff_modulusOn_indicator`,
    `Rd.BoundedLipschitzDomain.exists_besov_extension_le`).
  - Sobolev spaces: for `1 < p < ∞` and every `m`, every `f ∈ L_p(Ω)` with weak derivatives of
    order at most `m` in `L_p(Ω)` agrees on `Ω` with some `F ∈ W^m_p(V)`
    (`Rd.BoundedLipschitzDomain.memWeakSobolev_iff_exists_memSobolevW_order`); for `m = 1`,
    `d ≥ 1` and `1 ≤ p ≤ ∞` a bounded linear operator does this
    (`Rd.BoundedLipschitzDomain.sobolevExtensionL`).
  - Splines: let `Ω` lie in a cube `Q = a + L [0, 1]^d`, `1 ≤ p < ∞`, `1 ≤ q ≤ ∞`, `r ≥ 1` and
    `0 < s < r - 1 + 1/p`, and let the tensor splines of order `r` on `Q` be those of
    `[0, 1]^d` moved by `x ↦ a + L x`. Then
    `‖f‖_{L_p(Ω)} + ‖(2^(ks) ω_r(f, 2^(-k), Ω)_p)_k‖_{ℓ_q} < ∞` iff `f` agrees on `Ω` with a
    function in the approximation space `A^s_q` of these splines
    (`Rd.BoundedLipschitzDomain.exists_memApprox_cubeSplineSchemeAt_iff`).
* **Traces.** Let `Ω` be a bounded Lipschitz domain, with boundary `Γ` and surface measure `σ`,
  the `(d-1)`-dimensional Hausdorff measure on `Γ`.
  - Besov spaces: for `1 ≤ p < ∞`, `1 ≤ q ≤ ∞` and `1/p < s < 1 + 1/p`, let `B^s_{p,q}(Ω)` carry
    the intrinsic quasi-norm with differences of order `2` and `B^{s-1/p}_{p,q}(Γ)` the
    quasi-norm by the chart pieces of a resolution of unity. Both are Banach spaces, and the
    trace is a bounded linear operator from `B^s_{p,q}(Ω)` onto `B^{s-1/p}_{p,q}(Γ)` with a
    bounded linear right inverse (`Rd.BoundedLipschitzDomain.besovTrace`,
    `Rd.BoundedLipschitzDomain.besovTrace_surjective`, `Rd.BoundedLipschitzDomain.besovExtend`,
    `Rd.BoundedLipschitzDomain.toLp_besovTrace_besovExtend`; Schneider–Vybíral, Mayboroda).
  - Sobolev spaces: for `0 < t < 1` let `H^t(Γ)` be `B^t_{2,2}(Γ)` with a Hilbert norm built
    from the Gagliardo forms of the chart pieces (`Rd.BoundedLipschitzDomain.BoundarySobolev`).
    Let `1/2 < s < 3/2`, `H^s(Ω)` the restrictions of `H^s(V)` and `H^s_0(Ω)` the closure of the
    restricted test functions. The trace maps `H^s(Ω)` onto `H^{s-1/2}(Γ)` with a bounded linear
    right inverse (`Rd.BoundedLipschitzDomain.sobolevTrace`,
    `Rd.BoundedLipschitzDomain.sobolevTrace_sobolevExtend`; McLean, Theorem 3.38), its kernel is
    `H^s_0(Ω)` (`Rd.BoundedLipschitzDomain.traceKer_eq_zeroBoundarySpace`; McLean, Theorem 3.40),
    and `H^s(Ω) ⧸ H^s_0(Ω)` is isomorphic to `H^{s-1/2}(Γ)`
    (`Rd.BoundedLipschitzDomain.quotientZeroBoundaryEquivBoundarySobolev`).
* **`H̃^s(Ω)`, `H^s_0(Ω)` and Gelfand triples.** Let `Ω ⊆ V` be open, `H̃^s(Ω)` the closure of
  the test functions of `Ω` in `H^s(V)` and `H^s_0(Ω)` the closure of their restrictions in
  `H^s(Ω)`.
  - For every `l ∈ ℕ`, restriction is an isometric isomorphism of `H̃^l(Ω)` onto `H^l_0(Ω)`
    (`Rd.tildeEquivZeroBoundaryNat`; Hewett–Moiola, Lemma 2.2(iii)).
  - Let `Ω` be a bounded Lipschitz domain and `s ≥ 0`. Then `H̃^s(Ω)` consists of the
    `U ∈ H^s(V)` that vanish almost everywhere outside `Ω`
    (`Rd.BoundedLipschitzDomain.mem_tildeSpace_iff_of_nonneg`); if `s - 1/2 ∉ ℕ`, restriction is
    an isomorphism of `H̃^s(Ω)` onto `H^s_0(Ω)`
    (`Rd.BoundedLipschitzDomain.tildeEquivZeroBoundaryOfNeHalf`; McLean, Theorem 3.33); and
    `H^s_0(Ω) = H^s(Ω)` for `s < 1/2`
    (`Rd.BoundedLipschitzDomain.zeroBoundarySpace_eq_top_of_lt_half`).
  - `L_2` is the pivot space between `H^s` and `H^{-s}` on `ℝ^d`, on open sets `Ω` and on the
    boundary `Γ` of a bounded Lipschitz domain. For `s ≥ 0` the embeddings `H^s(V) → L_2(V)` and
    `H̃^s(Ω) → L_2(Ω)`, and for `0 < t < 1` the embedding `H^t(Γ) → L_2(Γ)`, are injective with
    dense range, so their pivot duals `g ↦ ⟪g, ι ·⟫_{L_2}` map `L_2` injectively into the dual
    spaces (`ContinuousLinearMap.pivotDual_injective_iff`, `Rd.denseRange_sobolevToL2`,
    `Rd.denseRange_tildeToL2`, `Rd.BoundedLipschitzDomain.denseRange_boundarySobolevToL2`).
* **Compact manifolds and eigenfunction expansions.**
  - Let `M` be a compact Hausdorff smooth manifold of dimension `d ≥ 1`, without boundary, with
    boundary or with corners, with a smooth measure `μ`. For `1 ≤ p < ∞`, `s > 0` and
    `1 ≤ q ≤ ∞`, `B^s_{p,q}(M)`, defined by the chart pieces of a Besov atlas, is the same for
    every atlas (`Manifold.memManifoldBesov_iff`).
  - For an orthonormal basis of weak eigenfunctions `e_i` with eigenvalues `λ_i`, let `A_k` be
    the span of the `e_i` with `⌊√(1 + λ_i)⌋ < k`, and let `0 < θ < 1`, `1 ≤ q ≤ ∞`. On a
    bounded Lipschitz domain `Ω`, `d ≥ 1`, with the Neumann eigenbasis, `f ∈ L_2(V)` has
    `f|_Ω ∈ A^θ_q` iff `‖f‖_{L_2(Ω)} + ‖(2^(kθ) ω_r(f, 2^(-k), Ω)_2)_k‖_{ℓ_q} < ∞`, for every
    `r ≥ 1` (`Rd.BoundedLipschitzDomain.memApprox_neumannScheme_iff`). On `M`, with the
    eigenbasis of the chart form `a_A(u, w) = ∑_{k,j} ⟨∂_j P_k u, ∂_j P_k w⟩` of an atlas `A`,
    `f ∈ L_2(μ)` lies in `A^θ_q` iff `f ∈ B^θ_{2,q}(M)`
    (`Manifold.BesovAtlas.memApprox_chartScheme_iff`).
* **Diffusion polynomials in `L_p`.** Let `μ` be a finite Borel measure on a topological space `M`
  and `(e_i)` an orthonormal basis of `L_2(μ)` with bounded continuous representatives `ẽ_i` and
  levels `λ(i) ∈ ℕ`, with finitely many `i` of each level. Let the frequencies `ν_i ≥ 0` be
  comparable to the levels: `λ(i) ≤ c₀ (ν_i + 1)` and `ν_i ≤ c₀ (λ(i) + 1)` with `c₀ ≥ 1`. The
  diffusion polynomials of level `< n` form `span {ẽ_i : λ(i) < n}`, and `B^s_{p,q}` denotes the
  Besov space of this scheme in `L_p(μ)`. The *kernel bound* says that the kernels
  `κ_{h,k}(x, y) = ∑_i h(ν_i²/4^k) ẽ_i(x) conj(ẽ_i(y))` satisfy `∫ |κ_{h,k}(x, y)| dμ(y) ≤ C_h`
  for every smooth compactly supported real `h`, all `k ∈ ℕ` and `x ∈ M`.
  - Assume the kernel bound. Let `1 ≤ p ≤ ∞`, `0 < s < r` and `1 ≤ q ≤ ∞`, and let `J_r` be the
    Bessel potential on `L_p(μ)`, which multiplies the coefficients by
    `w_r(ν_i²) ≍ (1 + ν_i²)^(-r/2)`. Then `f ∈ L_p(μ)` lies in `B^s_{p,q}` iff it lies in the real
    interpolation space `(L_p(μ), J_r(L_p(μ)))_{s/r,q}`
    (`ContinuousSpectralBasis.KernelBound.memBesov_iff_memInclKMethod_spectralBesselPotential`).
  - Assume the kernel bound. Let `1 ≤ p ≤ ∞`, `s > 0`, `1 ≤ q ≤ ∞` and `c₀ ≤ 2^k₀`, let `T_{h,k}`
    multiply the coefficients by `h(ν_i²/4^k)`, let `η` be smooth with `η = 1` on `[-1, 1]` and
    `η = 0` outside `(-4, 4)`, and `φ(v) = η(v) - η(4v)`. Then `f ∈ B^s_{p,q}` iff
    `‖T_{η,k₀} f‖_p + ‖(2^(ks) ‖T_{φ,k+k₀+1} f‖_p)_k‖_{ℓ_q} < ∞`
    (`ContinuousSpectralBasis.memBesov_iff_dyadicBumpBlocks`).
  - Assume the kernel bound and the local Weyl bound `∑_{λ(i) < n} |ẽ_i(x)|² ≤ C n^D` for all
    `x ∈ M` and `n ≥ 1`, with `D ≥ 0`. Then for every `0 < p ≤ ∞` the diffusion polynomials `a`
    of level `< n` satisfy `‖a‖_∞ ≤ C_p n^(D/p) ‖a‖_p`
    (`ContinuousSpectralBasis.hasNikolskiiAt_basisScheme_of_kernelBound`), and
    `B^s_{p,q} ⊆ B^{s-α}_{p₁,q}` for `0 < p ≤ p₁ ≤ ∞`, `0 < q ≤ ∞` and `s > α = D(1/p - 1/p₁)`
    (`ContinuousSpectralBasis.memBesov_exists_inclusion_eq_of_kernelBound`).
  - Gaussian heat-kernel bounds give the kernel bound. Let the topology of `M` come from a
    pseudo-metric `ρ`, and let `μ` be doubling: `μ(B(x, 2r)) ≤ A μ(B(x, r))` for the open balls,
    all `x ∈ M` and `r > 0`. For `0 < t ≤ 1` and all `x, y ∈ M`, let the series
    `∑_i e^(-t ν_i²) |ẽ_i(x)|²` converge and let the heat kernel
    `p_t(x, y) = ∑_i e^(-t ν_i²) ẽ_i(x) conj(ẽ_i(y))` satisfy
    `|p_t(x, y)| (μ(B(x, √t)) μ(B(y, √t)))^(1/2) ≤ C e^(-c ρ(x, y)²/t)` with `c > 0`. Then the
    kernel bound holds (`ContinuousSpectralBasis.GaussianBound.kernelBound`).
    Coulhon–Kerkyacharian–Petrushev prove this for Dirichlet spaces with a Markov semigroup and a
    Hölder continuous heat kernel (Theorem 3.4 with (2.10)); the proof here follows them and
    treats complex times by the Phragmén–Lindelöf argument of Coulhon–Sikora.
  - The kernel bound also holds under Mhaskar's power bounds (Definition 1): replace doubling by
    `μ(B(x, r)) ≤ C_V r^D` for all `r > 0`, with a real `D`, and the Gaussian bound by
    `|p_t(x, y)| ≤ C t^(-D/2) e^(-c ρ(x, y)²/t)`
    (`ContinuousSpectralBasis.PowerGaussianBound.kernelBound_of_measureReal_ball_le`).
  - The Fourier basis of `𝕋^d` with `ν_m = |m|` satisfies the kernel bound
    (`Torus.kernelBound_fourierEigenbasis`), and for the sup metric and the Haar measure the
    Gaussian bound (`Torus.gaussianBound_fourierEigenbasis`).
* **Approximation spaces are interpolation spaces.** Let `ι : Y → X` be a bounded linear map
  of real normed spaces and `(A_n)` a scheme in `X` with Jackson's inequality
  `E_n(ι y) ≤ C n^(-r) ‖y‖` and Bernstein's inequality (every `a ∈ A_n` is `ι y` with
  `‖y‖ ≤ C n^r ‖a‖`), `n ≥ 1`. For `0 < s < r` and `1 ≤ q ≤ ∞`, `A^s_q = (X, Y)_{s/r,q}` for the
  continuous K-method with `K(t, f) = inf_y (‖f - ι y‖ + t ‖y‖)`
  (`ApproximationScheme.memApprox_iff_memInclKMethod_of_jacksonBound_of_liftBound`). For every
  fine index `0 < q ≤ ∞`, `A^s_q` is the real interpolation space `(X, ι(Y))_{s/r,q}` of the
  quasi-normed couple `(‖f‖, ‖f‖ + inf {‖y‖ : ι y = f})`
  (`ApproximationScheme.memApprox_iff_memKMethod_rangeCouple_of_jacksonBound_of_liftBound`).
* **Approximation in quasi-normed groups.** Let `(N₀, N₁)` be a couple of an error quasi-norm
  `N₀` and a complexity `N₁` on an abelian group `U`, both even, vanishing at `0` and satisfying
  a quasi-triangle inequality, with `N₁` subadditive; the model is the couple of a scheme of
  functions in `L_p`, `0 < p < 1`, with `N₀ = ‖·‖_p` and `N₁` the level of the approximants
  (`FunctionScheme.lpCouple`). The E-functional `E(t, u) = inf {N₀(u - b) : N₁(b) ≤ t}`
  (Bergh–Löfström, Section 7.1, with the two spaces swapped; `InterpCouple.eFunctional`) gives
  the space `E_{s,q}`, in dyadic form, of the `u` with `N₀(u) + ‖(2^(ks) E(2^k, u))_k‖_{ℓ_q} < ∞`
  (`InterpCouple.eNormDyadic`).
  - For `r > 0`, `0 < η < 1` and `0 < q, q₁ ≤ ∞`, `(N₀, E_{r,q₁})_{η,q} = E_{ηr,q}`, with the
    dyadic quasi-norm on `E_{r,q₁}` (DeVore; `InterpCouple.memKMethod_leftECouple_iff`).
  - Let `Y : U → [0, ∞]` be even with `Y^ρ` subadditive for some `ρ > 0`, and let Jackson's
    inequality `E(2^k, u) ≤ C_J 2^(-kr) Y(u)` and Bernstein's inequality
    `Y(a) ≤ C_B 2^(kr) N₀(a)` for `N₁(a) ≤ 2^k` hold with finite constants
    (`InterpCouple.JacksonBernsteinData`). Then `(N₀, N₀ + Y)_{s/r,q} = E_{s,q}` for `0 < s < r`
    and `0 < q ≤ ∞` (DeVore;
    `InterpCouple.JacksonBernsteinData.memKMethod_smoothnessCouple_iff`).
  - If `N₀^ρ` is subadditive for some `ρ > 0`, then for `s > 0` and `0 < q ≤ ∞`, `u ∈ E_{s,q}`
    iff `u` is the `N₀`-limit of the partial sums of blocks `g_k` with `N₁(g_k) ≤ 2^k` and
    `(2^(ks) N₀(g_k))_k ∈ ℓ_q` (DeVore–Popov;
    `InterpCouple.eNormDyadic_lt_top_iff_eBlockDecompNorm_lt_top`).
* **Nonlinear approximation from an orthonormal basis.** Let `(e_i)_{i ∈ I}` be a Hilbert basis
  of a complex Hilbert space `H`, and let `A_n` be the set of linear combinations of at most `n`
  of the vectors `e_i`. For `0 < τ < 2` and `θ = 1/τ - 1/2`, `f ∈ H` lies in the approximation
  space `A^θ_τ` of `(A_n)` iff `∑_i |⟨e_i, f⟩|^τ < ∞` (Stechkin for `τ = 1`; Pietsch, DeVore in
  general; `HilbertBasis.memApprox_nTerm_iff`).
  - For the Fourier basis of `L_2(𝕋^d)` the condition is `∑_{k ∈ ℤ^d} |f̂(k)|^τ < ∞`
    (`Torus.periodic_memApprox_nTerm_iff`).
  - For the Haar basis of `L_2[0, 1]`, `f ∈ A^θ_τ` iff
    `‖f‖_τ + ‖(2^(kθ) ω_1(f, 2^(-k), [0, 1])_τ)_k‖_{ℓ_τ} < ∞`
    (`Haar.memApprox_nTerm_iff_intervalModulus_of_lt_two`); for `1 ≤ τ < 2` this is the theorem
    of DeVore–Jawerth–Popov, `A^θ_τ = B^θ_{τ,τ}[0, 1]`.
* **Besov spaces of a scheme for `0 < p ≤ ∞`.** Let `μ` be a finite measure on `Ω` and `S` a
  scheme of essentially bounded functions: sets `{0} = S_0 ⊆ S_1 ⊆ ⋯` in `L_∞(μ)` with
  `c S_n ⊆ S_n` and `S_m + S_n ⊆ S_{m+n}` (`FunctionScheme`). For `0 < p ≤ ∞`, `0 < q ≤ ∞` and
  real `s`, the Besov space `B^s_{p,q}(S)` consists of the `f ∈ L_p(μ)` with
  `((n + 1)^(s - 1/q) E_n(f)_p)_{n ≥ 0} ∈ ℓ_q`, where `E_n(f)_p = inf {‖f - a‖_p : a ∈ S_n}`
  (`FunctionScheme.MemBesov`).
  - For `s ≥ 0` this holds iff `‖f‖_p + ‖(2^(ks) E_{2^k}(f)_p)_k‖_{ℓ_q} < ∞`
    (`FunctionScheme.memBesov_iff_eNormDyadic_lt_top`), and for `p ≥ 1`, `B^s_{p,q}(S)` is the
    approximation space `A^s_q` of `S` in `L_p(μ)` (`FunctionScheme.memBesov_iff_memApprox`).
  - Block decompositions: for `s > 0`, `f ∈ B^s_{p,q}(S)` iff `f = ∑_k g_k` almost everywhere
    with `g_k ∈ S_{2^k}` and `(2^(ks) ‖g_k‖_p)_k ∈ ℓ_q`, and the partial sums of every such
    series converge to `f` in `L_p` and in measure (DeVore–Popov;
    `FunctionScheme.memBesov_iff_exists_blocks`,
    `FunctionScheme.tendsto_eLpNorm_sub_sum_of_blocks`).
  - Interpolation: for `0 < s < t` and `0 < q, q₁ ≤ ∞`, `B^s_{p,q} = (L_p, B^t_{p,q₁})_{s/t,q}`
    with the dyadic quasi-norm on `B^t_{p,q₁}`
    (`FunctionScheme.memBesov_iff_memKMethod_lpBesovCouple`).
  - Embeddings: let `D ≥ 0`, and let there be `C < ∞` with `‖a‖_∞ ≤ C n^(D/p) ‖a‖_p` for all
    `n ≥ 1` and `a ∈ S_n` (`FunctionScheme.HasNikolskiiAt`). Let `p ≤ r ≤ ∞` and
    `α = D(1/p - 1/r) < s`. There is `M < ∞` such that every `f ∈ B^s_{p,q}(S)` is the class in
    `L_p(μ)` of some `g ∈ L_r(μ)` with
    `‖g‖_r + ‖(2^(k(s-α)) E_{2^k}(g)_r)_k‖_{ℓ_q} ≤ M (‖f‖_p + ‖(2^(ks) E_{2^k}(f)_p)_k‖_{ℓ_q})`,
    so `g ∈ B^{s-α}_{r,q}(S)` (`FunctionScheme.exists_uniform_inclusion_eq_of_nikolskii`). The
    embedding holds for the trigonometric polynomials on `𝕋^d` with `D = d`
    (`Torus.memBesov_exists_inclusion_eq`), and for the dyadic step functions on `[0, 1)` with
    `D = 1`, in the dyadic norms of the step couples
    (`Haar.exists_uniform_inclusion_eq_stepCouple`).
* **Besov spaces for `0 < p ≤ 1` on `[0, 1]`.** Let `0 < p ≤ 1` and `0 < q ≤ ∞`, and let
  `E_k(f)` be the error of best approximation of `f ∈ L_p[0, 1]` by step functions on the dyadic
  intervals of length `2^(-k)`.
  - For `0 ≤ s < 1/p`, `‖f‖_p + ‖(2^(ks) E_k(f))_k‖_{ℓ_q} < ∞` iff
    `‖f‖_p + ‖(2^(ks) ω_1(f, 2^(-k), [0, 1])_p)_k‖_{ℓ_q} < ∞`, that is, iff
    `f ∈ B^s_{p,q,1}[0, 1]` (`Haar.eNormDyadic_stepCouple_lt_top_iff_modulus`), and this space is
    the Besov space of the scheme of dyadic steps (`Haar.memBesov_haarScheme_iff_modulus`).
  - For `0 < s < t ≤ 1/p`, `B^s_{p,q,1}[0, 1]` is the real interpolation space
    `(L_p, B^t_{p,∞,1}[0, 1])_{s/t,q}`, where `B^t_{p,∞,1}[0, 1]` carries the quasi-norm
    `‖f‖_p + sup_k 2^(kt) ω_1(f, 2^(-k), [0, 1])_p` (`Haar.memKMethod_intervalLpModulus_iff`).
  - For `1/p - 1 < s < 1/p`, `f ∈ B^s_{p,q,1}[0, 1]` iff `f ∈ L_1[0, 1]` and
    `|∫_0^1 f| + ‖(2^(k(s+1/2-1/p)) ‖(⟨f, h_{k,m}⟩)_{m<2^k}‖_{ℓ_p})_k‖_{ℓ_q} < ∞`
    (`Haar.lqNorm_modulus_lt_top_iff_haarCoeff_of_le_one`).
  - For `s < 1` these are the Besov spaces of DeVore–Popov; for `1/p - 1 < s < 1` and `q < ∞`
    also the Fourier-analytic `B^s_{p,q}[0, 1]` (Oswald).

## Organisation

The library `ApproximationSpaces` holds the abstract theory: schemes, the spaces `A^s_q`, real
interpolation of couples and the E-functional of quasi-normed couples (`Interpolation/`) and
decompositions (`Decompositions/`). The library `FunctionSpaces` holds the function spaces in
folders by setting: `Analysis/`, `MeasureSpaces/`, `Rd/` (one folder per characterisation),
`Torus/`, `Domains/` (intervals, the cube, Lipschitz domains, traces, eigenbases, manifolds) and
`Wavelets/`. The blueprint gives the proofs. The block documents state every result with its
Lean name and list the files:

* [Besov spaces on `ℝ^d`](docs/Rd.md): Littlewood–Paley blocks, differences, local means, atoms.
* [Daubechies wavelets](docs/Daubechies.md): wavelet coefficients on `ℝ` and `ℝ^d`, `H^s` by
  tensor wavelets, the tensor wavelet basis of `L_2(ℝ^d)` and `n`-term approximation.
* [Dominating mixed smoothness](docs/MixedSmoothness.md): mixed differences, hyperbolic crosses.
* [The torus](docs/Torus.md): trigonometric approximation, moduli, traces, Sobolev spaces.
* [Intervals, the cube, splines and wavelets](docs/IntervalCube.md): splines, Haar,
  multiwavelets.
* [Triebel–Lizorkin spaces](docs/TriebelLizorkin.md): maximal inequalities, local means, atoms,
  singular integrals.
* [Sobolev spaces on `ℝ^d`](docs/SobolevRd.md): weak derivatives, `W^m_p = F^m_{p,2} = H^{m,p}`,
  embeddings.
* [Lipschitz domains and traces](docs/DomainsTraces.md): extension, splines on domains,
  `B^s_{p,q}(Ω)`, `H^s(Ω)` and their traces, `H^t(Γ)`, Green's formula.
* [Fractional Sobolev spaces on Lipschitz domains](docs/FractionalSobolev.md): `H̃^s(Ω)` and
  `H^s_0(Ω)`, the zero extension bound, the indicator as a multiplier of `B^s_{p,q}` for
  `0 < s < 1/p`, `H̃^s ≅ H^s_0 = H^s` for `0 ≤ s < 1/2`, a fractional Hardy inequality, the
  kernel of the trace, vector-valued spaces.
* [Manifolds and eigenbases](docs/Manifolds.md): compact manifolds, Dirichlet and Neumann
  eigenfunctions.
* [Besov and Sobolev spaces on measure spaces](docs/MeasureSpaces.md): spaces of a scheme for
  `0 < p ≤ ∞`, embeddings, block decompositions, interpolation, diffusion polynomials, doubling
  measures and Gaussian heat-kernel bounds.
* [Approximation spaces](docs/ApproximationSpaces.md): schemes, `A^s_q`, the E-functional of
  quasi-normed couples, interpolation, decompositions.
* [Tools from analysis](docs/Analysis.md): `L_p` tools for every `0 < p ≤ ∞`, Schur's test,
  the Phragmén–Lindelöf principle with Gaussian decay, convolution, maximal functions, Gelfand
  triples, finite `L_2` sums.

[MathlibCandidates.md](MathlibCandidates.md) lists what could be upstreamed.

## What is left to do

The [roadmaps](roadmaps/README.md) state these goals in full, with the route, the sources and
rough sizes.

* Interpolation: Lorentz spaces, real Riesz–Thorin, off-diagonal Marcinkiewicz, J- and complex
  method ([roadmap](roadmaps/interpolation.md)).
* The quasi-Banach range: moduli of smoothness on the torus, the cube and `ℝ^d` for `p < 1`,
  splines of order `r ≥ 2` for `p < 1`, Triebel–Lizorkin spaces with `p < 1`, and the
  interpolation of two Besov spaces with fine indices below `1`
  ([roadmap](roadmaps/quasi-banach-range.md)).
* Triebel–Lizorkin spaces with `p = 1` or `q = 1`, and ball means and atoms on the torus
  ([roadmap](roadmaps/triebel-lizorkin-spaces.md)).
* Triebel–Lizorkin spaces on Lipschitz domains and their traces onto `B^{s-1/p}_{p,p}(Γ)`
  ([roadmap](roadmaps/triebel-lizorkin-spaces.md)).
* Sobolev spaces: the Jawerth–Franke embeddings between Besov and Triebel–Lizorkin spaces,
  Hardy–Littlewood–Sobolev, Trudinger, Mihlin multipliers with finitely many derivatives (Riesz
  transforms) ([roadmap](roadmaps/sobolev-spaces.md)).
* Manifolds: manifolds of class `C^k` with `B^s_{p,q}(M)` for `s < k`, the cube as a manifold
  with corners, traces on faces, products of models, and the comparison of the chart-defined
  Besov spaces and traces on smooth boundaries with the Lipschitz ones
  ([roadmap](roadmaps/manifolds.md)).
* Higher smoothness: Marchaud's inequality, sharp Daubechies exponents, and spline approximation
  described intrinsically on domains made of dyadic cubes
  ([roadmap](roadmaps/higher-smoothness.md)).
* Extension operators for `W^m_p` of every order, and Stein's universal operator
  ([roadmap](roadmaps/extension-operators.md)).
* Eigenbases: elliptic regularity, the local Weyl bound, Gaussian heat-kernel bounds for the
  Dirichlet, Neumann and Laplace–Beltrami eigenbases, the identification of the spectral
  `B^s_{p,q}` with the classical spaces for `p ≠ 2` or `s ≥ 1`, the two-sided description of the
  Dirichlet approximation spaces, and the Laplace–Beltrami operator
  ([roadmap](roadmaps/eigenbases.md)).

## Building

Requires [`elan`](https://github.com/leanprover/elan); Lean and Mathlib are pinned to
`v4.36.0`. Run `lake exe cache get` and then `lake build` from inside this folder, and do not
run `lake update`, which re-resolves the dependencies. The blueprint follows
[leanblueprint](https://github.com/PatrickMassot/leanblueprint) (`leanblueprint pdf`,
`leanblueprint web`). GitHub Actions builds the project and the blueprint on every push, checks
that every `\lean{...}` of the blueprint resolves, and publishes both. The dependency graph read
off the Lean proofs comes from a separate extractor run on the compiled project: its pages and
data are committed in `blueprint/graph/` and copied into the site.

## AI assistance

The formalisation was written with Claude Code, and Lean checks every statement and proof. The
mathematical design and the choice of statements are the author's. The author has read all
statements in broad terms; a detailed check and a second opinion are pending. The column
"Human-checked" in the tables of the block documents records the detailed check.

## Citing and contact

[CITATION.cff](CITATION.cff) holds the citation data; GitHub shows it under "Cite this
repository". Questions, corrections and wishes go to the
[issue tracker](https://github.com/mario-ullrich/Lean-FunctionSpaces/issues).

## License

Apache 2.0, the same as Mathlib. See [LICENSE](LICENSE).

## References

The [blueprint's bibliography](https://mario-ullrich.github.io/Lean-FunctionSpaces/) lists all
sources. The essential ones:

* J. Bergh, J. Löfström, *Interpolation Spaces. An Introduction*, Springer-Verlag, 1976.
* A. P. Calderón, *Lebesgue spaces of differentiable functions and distributions*, Proc. Sympos.
  Pure Math. **4** (1961), 33–49.
* T. Coulhon, G. Kerkyacharian, P. Petrushev, *Heat kernel generated frames in the setting of
  Dirichlet spaces*, J. Fourier Anal. Appl. **18** (2012), 995–1066.
* T. Coulhon, A. Sikora, *Gaussian heat kernel upper bounds via the Phragmén–Lindelöf theorem*,
  Proc. Lond. Math. Soc. (3) **96** (2008), 507–544.
* I. Daubechies, *Ten Lectures on Wavelets*, SIAM, 1992.
* R. A. DeVore, *Nonlinear approximation*, Acta Numer. **7** (1998), 51–150.
* R. A. DeVore, B. Jawerth, V. A. Popov, *Compression of wavelet decompositions*, Amer. J. Math.
  **114** (1992), 737–785.
* R. A. DeVore, G. G. Lorentz, *Constructive Approximation*, Springer-Verlag, 1993.
* R. A. DeVore, V. A. Popov, *Interpolation of Besov spaces*, Trans. Amer. Math. Soc. **305**
  (1988), 397–414.
* Z. Ditzian, A. Prymak, *On Nikol'skii inequalities for domains in `ℝ^d`*, Constr. Approx.
  **44** (2016), 23–51.
* C. Fefferman, E. M. Stein, *Some maximal inequalities*, Amer. J. Math. **93** (1971), 107–115.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer, 2014.
* D. P. Hewett, A. Moiola, *A note on properties of the restriction operator on Sobolev spaces*,
  J. Appl. Anal. **23** (2017), 1–8.
* J. Johnsen, W. Sickel, *A direct proof of Sobolev embeddings for quasi-homogeneous
  Lizorkin–Triebel spaces with mixed norms*, J. Funct. Spaces Appl. **5** (2007), 183–198.
* G. Kerkyacharian, P. Petrushev, *Heat kernel based decomposition of spaces of distributions in
  the framework of Dirichlet spaces*, Trans. Amer. Math. Soc. **367** (2015), 121–189.
* S. Mayboroda, *The Poisson Problem on Lipschitz Domains*, PhD thesis, University of
  Missouri-Columbia, 2005.
* W. McLean, *Strongly Elliptic Systems and Boundary Integral Equations*, Cambridge University
  Press, 2000.
* H. N. Mhaskar, *Approximate quadrature measures on data-defined spaces*, in: J. Dick,
  F. Y. Kuo, H. Woźniakowski (eds.), *Contemporary Computational Mathematics – A Celebration of
  the 80th Birthday of Ian Sloan*, Springer, 2018,
  [arXiv:1612.02368](https://arxiv.org/abs/1612.02368).
* S. M. Nikol'skii, *Approximation of Functions of Several Variables and Imbedding Theorems*,
  Springer-Verlag, 1975.
* P. Oswald, *Haar system as Schauder basis in Besov spaces: The limiting cases for
  `0 < p ≤ 1`*, preprint, 2018, [arXiv:1808.08156](https://arxiv.org/abs/1808.08156).
* A. Pietsch, *Approximation spaces*, J. Approx. Theory **32** (1981), 115–134.
* V. S. Rychkov, *On restrictions and extensions of the Besov and Triebel–Lizorkin spaces with
  respect to Lipschitz domains*, J. London Math. Soc. (2) **60** (1999), 237–257.
* C. Schneider, J. Vybíral, *Non-smooth atomic decompositions, traces on Lipschitz domains, and
  pointwise multipliers in function spaces*, J. Funct. Anal. **264** (2013), 1197–1237.
* S. B. Stechkin, *On absolute convergence of orthogonal series* (in Russian), Dokl. Akad. Nauk
  SSSR (N.S.) **102** (1955), 37–40.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton
  University Press, 1970.
* H. Triebel, *Theory of Function Spaces*, Birkhäuser, 1983.
* H. Triebel, *Theory of Function Spaces II*, Birkhäuser, 1992.

Lean projects whose code is mirrored here, with credit:

* L. Becker et al., *Formalizing Carleson's theorem in Lean*, preprint, 2026,
  [arXiv:2609.31334](https://arxiv.org/abs/2609.31334), and its blueprint,
  [arXiv:2405.06423](https://arxiv.org/abs/2405.06423): weak and strong type, real
  interpolation, the Calderón–Zygmund decomposition and doubling measures.
* F. van Doorn, J. Portegies, M. Rothgang, L. Viana Reis, *MultilinearInterpolation*, 2026,
  [lua-vr/MultilinearInterpolation](https://github.com/lua-vr/MultilinearInterpolation): couples
  as two extended quasi-norms on one group.
* The Tau Ceti contributors, *TauCeti*, 2026,
  [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti): eigenbases of compact
  self-adjoint operators, the Japanese bracket, Mathlib's Bessel potential spaces and the
  decreasing rearrangement of null families.
