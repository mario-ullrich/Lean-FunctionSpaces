# Higher smoothness

**Summary.** Three refinements of descriptions that the project has. Part A proves Marchaud's
inequality, which bounds a modulus of smoothness by one of higher order, for every `0 < p ≤ ∞` on
`ℝ^d`, the torus and the cube; with it the Besov quasi-norms by moduli of smoothness do not depend
on the order `r > s`, for all `0 < p, q ≤ ∞`. Parts B and C compute the smoothness of a Daubechies
scaling function from its filter coefficients: the Sobolev exponent through the spectral radius
of the transfer operator, and the Hölder–Zygmund exponent through the joint spectral radius of two
matrices, with the exact values `≈ 0.5500` for D4 and `≈ 1.0878` for D6. In the approximation
view these exponents give ranges in which wavelet coefficients describe Besov spaces, and for
`H^s(ℝ^d)` the range found in Part B is exact. Part D treats splines on a domain `Ω`: restricted
to some Lipschitz domains, already a box, the splines of a cube can approximate at a rate that the
intrinsic Besov space of `Ω` does not see, and on domains made of dyadic cubes, such as an
L-shaped domain, they describe `B^s_{p,q}(Ω)` intrinsically.

## Setting and notation

Throughout `μ = min(1, p)`, so that `‖f + g‖_p^μ ≤ ‖f‖_p^μ + ‖g‖_p^μ` for `0 < p ≤ ∞`, and
`Q = [0, 1]^d`.

* **Moduli of smoothness.** `Δ_h f = f(· + h) - f`, with `r`-th power `Δ_h^r`. On a
  finite-dimensional real normed space `V` with an additive Haar measure, and on `𝕋^d` with the
  length `|h|` the largest distance of a coordinate of `h` to `ℤ`,
  `ω_r(f, t)_p = sup_{|h| ≤ t} ‖Δ_h^r f‖_p`. On a measurable `Ω ⊆ ℝ^d`, `ω_r(f, t, Ω)_p` counts
  `Δ_h^r f(x)` only where `x, x + h, …, x + rh ∈ Ω`; the isotropic modulus of `Q` does the same with
  the steps `‖h‖_∞ ≤ t`. `B^s_{p,q,r}` is the space of the `f ∈ L_p` with
  `𝓑^r_{s,q}(f) = ‖f‖_p + ‖(2^(ks) ω_r(f, 2^(-k))_p)_k‖_{ℓ_q} < ∞`. `𝓑_Ω(f)` is the same with
  `‖f‖_{L_p(Ω)}` and `ω_r(f, ·, Ω)_p` for an integer `r > s`; for `1 ≤ p < ∞` and `1 ≤ q ≤ ∞` on
  bounded Lipschitz domains it does not depend on `r`
  (`Rd.BoundedLipschitzDomain.modNormOn_order_le`), and `B^s_{p,q}(Ω)` is the space of the `f`
  with `𝓑_Ω(f) < ∞`.
* **Daubechies masks.** `P_N(y) = ∑_{k<N} C(N-1+k, k) y^k`. A mask of order `N ≥ 2` is a real
  polynomial `L` of degree `< N` with `L(1) = 1` and `|L(e^(-2πiξ))|² = P_N(sin²(πξ))`; its filter
  coefficients `c_0, …, c_{2N-1}` are those of `2((1 + z)/2)^N L(z)`. The scaling function `φ` is
  continuous, vanishes outside `[0, 2N - 1]` and solves `φ(x) = ∑_k c_k φ(2x - k)`; `Φ` is its
  Fourier transform, and `ψ(x) = ∑_k (-1)^k c_{1-k} φ(2x - k)` is the wavelet (Daubechies 1992).
  D4 and D6 are the masks of orders `2` and `3` whose `L` has no zeros in the closed unit disk;
  their first filter coefficients are `c_0 = (1 + √3)/4` and `c_0 = (1 + √10 + √(5 + 2√10))/16`.
* **Tensor wavelets.** On `ℝ^d`, `Φ_d = φ ⊗ ⋯ ⊗ φ`, and for nonempty `e ⊆ {1, …, d}`, `Ψ^e` is the
  tensor product with `ψ` in the coordinates of `e` and `φ` in the others;
  `G_{j,k}(x) = 2^(jd/2) G(2^j x - k)` for `j ∈ ℕ` and `k ∈ ℤ^d`. The coefficient condition of
  order `s` in `L_p` is
  `‖(⟨f, Φ_d(· - k)⟩)_k‖_{ℓ_p} + ‖(2^(j(s+d/2-d/p)) ‖(⟨f, Ψ^e_{j,k}⟩)_{e,k}‖_{ℓ_p})_j‖_{ℓ_q} < ∞`.
  `H^s(ℝ^d)` consists of the `f ∈ L_2(ℝ^d)` with `∫ (1 + |ξ|²)^s |f̂(ξ)|² dξ < ∞`.
* **The transfer operator** of order `N` acts on functions `g : ℝ → ℝ` by
  `(T g)(ξ) = P(ξ/2) g(ξ/2) + P((ξ + 1)/2) g((ξ + 1)/2)`, where `P(ξ) = P_N(sin²(πξ))`.
* **The matrices of the matrix method.** For a mask of order `N` let `q = 2L = ∑_{n<N} q_n z^n`,
  and let `B_0`, `B_1` be the `(N - 1) × (N - 1)` matrices `(B_0)_{ij} = q_{2i-j-1}` and
  `(B_1)_{ij} = q_{2i-j}`, `1 ≤ i, j ≤ N - 1`, with `q_n = 0` for `n ∉ [0, N - 1]`. Their joint
  spectral radius is `ρ̂ = lim_n max_{d ∈ {0,1}^n} ‖B_{d_1} ⋯ B_{d_n}‖^(1/n)`.
* **Splines.** The tensor splines of order `r ≥ 1` and level `k` on `Q` are the functions that are
  polynomials of degree `< r` in each variable on the dyadic cubes of side `2^(-k)` and of class
  `C^(r-2)` in each variable (no condition for `r = 1`). For a measurable `Ω ⊆ Q` their
  restrictions to `Ω` are the restricted splines, an approximation scheme in `L_p(Ω)`; with
  `E_k(f) = inf_S ‖f - S‖_{L_p(Ω)}` over the restricted splines `S` of level `k`, `A^s_q` is the
  space of the `f` with `‖f‖_{L_p(Ω)} + ‖(2^(ks) E_k(f))_k‖_{ℓ_q} < ∞`.

## What the project has

The moduli of smoothness are defined for every `0 < p ≤ ∞`, on normed spaces
(`Rd.smoothnessModulus`) and on sets (`Rd.modulusOn`, with `Cube.isoModulus` and
`Interval.intervalModulus`). The easy comparison `ω_{r+l} ≤ 2^l ω_r` for `p ≥ 1` is
`Rd.lpModulus_add_order_le`. The converse holds at the level of Besov quasi-norms for
`1 ≤ p < ∞` and `1 ≤ q ≤ ∞`, proved through approximation: on `ℝ^d` by band-limited functions
(`Rd.modNorm_le_modNorm_of_lt`, [section][sec-rd-besov-differences]), on the torus through
trigonometric approximation for every order `r > s` (`Torus.memBesov_iff_modNorm_lt_top_lp`,
[section][sec-torus-lp-moduli]), and on bounded Lipschitz domains through extension
(`Rd.BoundedLipschitzDomain.modNormOn_order_le`). The bound at each single scale, Marchaud's
inequality, is the subject of Part A.

The chapter [Daubechies wavelets][ch-daubechies] builds the masks of every order, the scaling
function and the transfer operator. A growth bound `T^n 1 ≤ C λ^n` (`Daubechies.TransferGrowth`)
gives `φ ∈ H^s(ℝ)` for `s < N - log₄ λ` (`Daubechies.integrable_rpow_mul_normSq`),
`ω_r(φ, t)_p ≤ C' t^s` for `p ≤ 2` (`Daubechies.smoothnessModulus_scalingFun_le_two`) and
`|Δ_h^r φ(x)| ≤ C' |h|^a` for `a < N - log₄ λ - 1/2` (`Daubechies.norm_higherDiff_scalingFun_le`).
The bounds `λ = 4` for `N = 2` and `λ = 9` for `N = 3` are proved
(`Daubechies.transferGrowth_two`, `Daubechies.transferGrowth_three`), which give the Sobolev
exponents `1` and `3 - log₂ 3 ≈ 1.415` from below. The matrix method in a scalar form gives
Hölder continuity of D4 with the exponent `2 - log₂(1 + √3)` itself (`Daubechies.holder_d4`), and
the Fourier route gives the exponent `9/10` for the masks of order three
(`Daubechies.holder_scalingFun_order_three_nine_tenths`). A modulus bound
`ω_N(φ, t)_p ≤ C' t^θ` makes the coefficient condition describe `B^s_{p,q}` for `1 ≤ p < ∞`,
`1 ≤ q ≤ ∞` and `0 < s < min(θ, N)` on `ℝ` and `ℝ^d`
([section][sec-daubechies-besov-coefficients], [section][sec-daub-rd-besov];
`Daubechies.besov_iff_coeff`, `Daubechies.tensor_besov_iff_coeff`), and `H^s(ℝ^d)` likewise
(`Daubechies.memSobolev_two_iff_tensorCoeff`).

On the cube, tensor splines of order `r` describe `B^s_{p,q}(Q)` for `0 < s < r - 1 + 1/p`
(`Cube.memApprox_cubeSplineScheme_iff_iso`, [section][sec-iso-modulus]). On a bounded Lipschitz
domain `Ω ⊆ Q` they do so in restriction form ([section][sec-domain-splines]): `𝓑_Ω(f) < ∞` iff
`f` agrees on `Ω` with an element of the approximation space of the splines on `Q`
(`Rd.BoundedLipschitzDomain.exists_memApprox_cubeSplineSchemeAt_iff`). The restricted splines
(`Rd.domainSplineScheme`) satisfy the one-sided bound
`‖f‖_{L_p(Ω)} + ‖(2^(ks) E_k(f))_k‖_{ℓ_q} ≤ C 𝓑_Ω(f)`
(`Rd.HasBesovExtension.exists_approxNormDyadic_domainSplineScheme_le`). The retract theorem
(`ApproximationScheme.memApprox_iff_exists_restrict`, chapter
[Traces and intrinsic norms][ch-traces-abstract]) turns an approximation-preserving extension
into an intrinsic description.

[sec-rd-besov-differences]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-rd-besov-differences.html
[sec-torus-lp-moduli]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-torus-lp-moduli.html
[ch-daubechies]: https://mario-ullrich.github.io/Lean-FunctionSpaces/ch-daubechies.html
[sec-daubechies-besov-coefficients]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-daubechies-besov-coefficients.html
[sec-daub-rd-besov]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-daub-rd-besov.html
[sec-iso-modulus]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-iso-modulus.html
[sec-domain-splines]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-domain-splines.html
[ch-traces-abstract]: https://mario-ullrich.github.io/Lean-FunctionSpaces/ch-traces-abstract.html

## Targets

### Part A. Marchaud's inequality

**HS-A1.** Let `X` be a finite-dimensional real normed space `V` with an additive Haar measure, or
`𝕋^d`, let `0 < p ≤ ∞`, and let `1 ≤ k < r` be integers. There is `C < ∞` such that every
`f ∈ L_p(X)` and every `j ∈ ℕ` satisfy
`ω_k(f, 2^(-j))_p ≤ C 2^(-jk) (‖f‖_p^μ + ∑_{i=0}^{j} (2^(ik) ω_r(f, 2^(-i))_p)^μ)^(1/μ)`,
and also `ω_k(f, 2^(-j))_p ≤ C 2^(-jk) (∑_{i ≤ j} (2^(ik) ω_r(f, 2^(-i))_p)^μ)^(1/μ)` for every
`j ∈ ℤ`, the sum running over all integers `i ≤ j`.
*Source:* Marchaud 1927; DeVore–Lorentz 1993, Chapter 2 (`p ≥ 1`); Kolomoitsev–Tikhonov 2020,
Property 7 and Remark 2 (every `p`, in the integral form, with the exponent `min(p, 2) ≥ μ` for
`p < ∞`). *Needs:* `Rd.smoothnessModulus`, `TranslationAlgebra.higherDiff_eq_diffAct`.
*Route:* With `τ_h f = f(· + h)`, `Δ_{2h}^k = (τ_h + 1)^k Δ_h^k`, and `(τ_h + 1)^k - 2^k` is `Δ_h`
times a sum of `k 2^(k-1)` translations, so
`‖Δ_h^k f‖_p^μ ≤ 2^(-kμ) ‖Δ_{2h}^k f‖_p^μ + C ‖Δ_h^(k+1) f‖_p^μ`. Iterated over the steps
`2^i h`, this gives the case `r = k + 1` (the first term tends to `0`), and induction on
`r`, with geometric sums, the rest.

By monotonicity of the moduli these are the integral forms
`ω_k(f, t)_p ≤ C t^k (∫_t^1 (u^(-k) ω_r(f, u)_p)^μ du/u + ‖f‖_p^μ)^(1/μ)`, `0 < t ≤ 1`.

**HS-A2.** Let `d ≥ 1`, `0 < p ≤ ∞`, `1 ≤ k < r`, and let `ω` be the isotropic modulus of `Q`.
There is `C < ∞` such that every `f ∈ L_p(Q)` and every `j ∈ ℕ` satisfy
`ω_k(f, 2^(-j))_p ≤ C 2^(-jk) (‖f‖_{L_p(Q)}^μ + ∑_{i=0}^{j} (2^(ik) ω_r(f, 2^(-i))_p)^μ)^(1/μ)`.
The same holds for the modulus `ω_r(f, t, Q)_p` with Euclidean steps, and for `d = 1` on every
compact interval.
*Source:* DeVore–Popov 1988, (2.6) and Corollary 4.9 (the unit cube, every `0 < p ≤ ∞`).
*Needs:* `Cube.exists_approxError_cubeSplineScheme_le` (Jackson's inequality, `p ≥ 1`); for
`p < 1` the Jackson inequalities of QB-D4 (`d = 1`) and of the route of QB-D6 (`d ≥ 2`).
*Route:* As DeVore–Popov: write `f` as the error of a near-best tensor spline of order `r` and
level `j` plus the differences of near-best splines of consecutive levels, whose norms Jackson's
inequality bounds by `ω_r(f, 2^(-i))_p`. Since `k ≤ r - 1` and the splines are of class `C^(r-2)`
in each variable, a spline `S` of level `i ≤ j` has `ω_k(S, 2^(-j))_p ≤ C 2^(-(j-i)k) ‖S‖_p`
(for `p < 1` with Nikolskii's inequality for polynomials on the cubes). Euclidean and isotropic
moduli differ by the factor `√d` in `t`.

**HS-A3.** Let `X` be `V`, `𝕋^d` or `Q`, let `0 < p ≤ ∞` and `0 < q ≤ ∞`, and let `k < r` be
positive integers and `0 < s < k`. There is `C < ∞` with
`𝓑^r_{s,q}(f) ≤ 2^((r-k)/μ) 𝓑^k_{s,q}(f) ≤ C 𝓑^r_{s,q}(f)` for every `f ∈ L_p(X)`. So
`B^s_{p,q,r}(X)` is one space for all orders `r > s`. For `1 ≤ p < ∞` and `1 ≤ q ≤ ∞` the second
inequality is `Rd.modNorm_le_modNorm_of_lt` on `ℝ^d`, follows from
`Torus.modNorm_le_approxNormDyadic_lp` and `Torus.approxNormDyadic_le_modNorm_lp` on `𝕋^d`, and
from `Rd.BoundedLipschitzDomain.modNormOn_order_le` on `Q` with Euclidean steps; for `p < 1` the
spaces on `ℝ^d` and `𝕋^d` agree also by QB-C5 and QB-A3 of
[the quasi-Banach range](quasi-banach-range.md).
*Source:* DeVore–Popov 1988, §2, after (2.6); Kolomoitsev–Tikhonov 2020, Property 7.
*Needs:* HS-A1, HS-A2, `Rd.lpModulus_add_order_le`, `ENNReal.lqNorm_rpow_le_of_rpow_le_sum`.
*Route:* The first inequality is `ω_r(f, t)_p ≤ 2^((r-k)/μ) ω_k(f, t)_p`. For the second, HS-A1
and HS-A2 have the form `x_j^μ ≤ c (‖f‖_p^μ 2^(-jkμ) + ∑_{i ≤ j} 2^(-(j-i)kμ) y_i^μ)`, which the
project's Hardy inequality in `μ`-th powers sums in `ℓ_q` for `s < k`.

*Size of part A:* about 1 500 lines of Lean.

### Part B. The Sobolev exponents of Daubechies scaling functions

**HS-B1.** Let `N ≥ 2` and let `E_N` be the space of the functions `ξ ↦ ∑_{k<N} a_k cos(2πkξ)`,
`a_k ∈ ℝ`. (a) `T` maps `E_N` into itself. Let `ρ_N` be the spectral radius of `T` on `E_N` (the
largest modulus of a complex eigenvalue) and `s_N = N - log₄ ρ_N`. Then
`ρ_N = lim_n (max_ξ T^n 1(ξ))^(1/n)`, and for every `λ > ρ_N` there is `C < ∞` with
`T^n 1 ≤ C λ^n` for all `n`. (b) For every mask of order `N`, `φ ∈ H^s(ℝ)` for every `s < s_N`;
for all `0 < p ≤ 2` and `0 ≤ s < s_N` with `s ≤ r` there is `C < ∞` with `ω_r(φ, t)_p ≤ C t^s`
for `0 < t ≤ 1`; and for `1 ≤ p ≤ 2`, `1 ≤ q ≤ ∞`, `d ≥ 1` and `0 < s < s_N`, `f ∈ L_p(ℝ^d)` has
`𝓑^N_{s,q}(f) < ∞` iff it satisfies the coefficient condition of order `s` in `L_p`.
*Source:* Eirola 1992; Villemoes 1992; Ojanen 2001, Theorem 3.1 of the arXiv version, states
their theorem (with the spectral radius on `C[0, π]`, which equals `ρ_N` by (a)).
*Needs:* `Daubechies.TransferGrowth`, `Daubechies.integrable_rpow_mul_normSq`,
`Daubechies.smoothnessModulus_scalingFun_le_two`, `Daubechies.tensor_besov_iff_coeff`; Mathlib's
`spectrum.gelfand_formula`.
*Route:* The product of `P` and an element of `E_N` has frequencies below `2N - 1`, and the sum
over the two preimages keeps the even frequencies, halved; so `T E_N ⊆ E_N`. Since `T` is
positive and `1 ∈ E_N`, the norm of `T^n` on `E_N` for the maximum norm is `max T^n 1`, and
Gelfand's formula on the complexification of `E_N` gives (a); (b) follows from the project's
theorems with this growth bound, and `s_N ≤ N` since `T^n 1(0) ≥ 1`.

The exponent `s_N` is `1` for `N = 2`, `3 - log₂ 3 ≈ 1.415` for `N = 3` and about `1.78` for
`N = 4` (Ojanen 2001, Table 1 of the arXiv version). For `N = 2` and `N = 3` the bounds `λ = 4`
and `λ = 9` of the project equal `ρ_N`, so (b) holds there already.

**HS-B2.** For every `N ≥ 2` and every mask of order `N`, `φ ∉ H^(s_N)(ℝ)`, that is,
`∫ (1 + |ξ|)^(2 s_N) |Φ(ξ)|² dξ = ∞`. Hence `φ ∈ H^s(ℝ)` if and only if `s < s_N`.
*Source:* Eirola 1992; Villemoes 1992; Ojanen 2001, Theorem 3.1 of the arXiv version.
*Needs:* HS-B1, `Daubechies.integral_iterate_transferOp`.
*Route:* Since `|Φ(ξ)|² = sinc(πξ)^(2N) ∏_{j ≥ 1} P(ξ/2^j)` and `P ≥ 1`, the integral identity
of `T` with the weight `sin^(2N)(πη)` gives
`∫_{|ξ| ≤ 2^(n-1)} |ξ|^(2N) |Φ(ξ)|² dξ ≥ π^(-2N) ∫_{-1/2}^{1/2} sin^(2N)(πη) T^n 1(η) dη ≥ c ρ_N^n`,
because `∫_{1/4 ≤ |η| ≤ 1/2} g ≥ c max g` for `0 ≤ g ∈ E_N` (finite dimension) and
`max T^n 1 ≥ ρ_N^n`. If `φ ∈ H^(s_N)`, the left side is `o(ρ_N^n)`, since `ρ_N = 4^(N - s_N)` and
the integrals of `|ξ|^(2 s_N) |Φ|²` over the dyadic shells tend to `0`.

**HS-B3.** Let `N ≥ 2`, take a mask of order `N`, and let `d ≥ 1` and `s > 0`. The equivalence
`f ∈ H^s(ℝ^d)` iff `∑_k |⟨f, Φ_d(· - k)⟩|² + ∑_j 4^(js) ∑_{e ≠ ∅, k} |⟨f, Ψ^e_{j,k}⟩|² < ∞` holds
for every `f ∈ L_2(ℝ^d)` if and only if `s < s_N`. So the tensor wavelets of a mask describe
`H^s(ℝ^d)` exactly for `0 < s < s_N`.
*Source:* Eirola 1992 and Villemoes 1992, with the coefficient description of the project.
*Needs:* HS-B1, HS-B2, `Daubechies.memSobolev_two_iff_tensorCoeff`.
*Route:* For `s < s_N` this is the project's theorem with the modulus bounds of HS-B1. For
`s ≥ s_N`, `Φ_d` has coefficient sum `1`, and `Φ_d ∈ H^s(ℝ^d)` would give `φ ∈ H^s(ℝ)`, since
`(1 + |ξ|²)^s ≥ (1 + ξ_1²)^s`; HS-B2 excludes this.

*Size of part B:* about 1 500 lines of Lean.

### Part C. The Hölder–Zygmund exponents

**HS-C1.** Let `N ≥ 2`, let `m` be a mask of order `N` with joint spectral radius `ρ̂` of
`B_0, B_1`, and let `0 ≤ a < N - log₂ ρ̂`. Then `φ` is `⌊a⌋` times continuously differentiable,
and for every integer `r > a` there is `C < ∞` with `|Δ_h^r φ(x)| ≤ C |h|^a` for all `x, h ∈ ℝ`.
*Source:* Daubechies–Lagarias 1992, Theorem 3.1 and §5 (the reduced matrices); Guglielmi–Protasov
2016, §6 of the arXiv version (the exponent `N - log₂ ρ̂` with these matrices). *Needs:*
`Daubechies.exists_holder_of_dyadic`, `Daubechies.holder_d4` (the case `N = 2`); Mathlib's
`Submultiplicative.tendsto_lim` for the limit defining `ρ̂`.
*Route:* With `v(x) = (φ(x + i))_{0 ≤ i ≤ 2N-2}`, the refinement equation reads
`v(x/2) = T_0 v(x)` and `v((x + 1)/2) = T_1 v(x)` on `[0, 1]`, `(T_d)_{ij} = c_{2i-j+d}`. On the
common invariant subspace of the vectors orthogonal to `(i^l)_i`, `l < N`, the `T_d` are similar
to `2^(-N) B_d`, so their products of length `n` have norm at most `C (2^(-N) (ρ̂ + ε))^n`; the
dyadic descent of the project, applied as in Daubechies–Lagarias to `φ` and its derivatives,
gives the bounds.

**HS-C2.** For D4 and D6 let `α = -log₂ c_0`, so `α = 2 - log₂(1 + √3) ≈ 0.5500` for D4 and
`α = 4 - log₂(1 + √10 + √(5 + 2√10)) ≈ 1.0878` for D6. (a) For D6, `φ` is continuously
differentiable, and for every `0 ≤ a < α` and every integer `r ≥ 2` there is `C < ∞` with
`|Δ_h^r φ(x)| ≤ C |h|^a` for all `x, h ∈ ℝ`. (b) For D4 and for D6, and for every `a > α`,
`sup_{m ∈ ℕ} 2^(ma) |Δ_{2^(-m)}^2 φ(0)| = ∞`. So `α` is the Hölder–Zygmund exponent of `φ`, and the
exponent of `Daubechies.holder_d4` is sharp.
*Source:* Daubechies–Lagarias 1992, §5, (5.8)–(5.10) and the table at the end of §5.A (their
`N = 3` and `N = 5`, the filter length minus one); Guglielmi–Protasov 2016, Table 6 of the arXiv
version. *Needs:* HS-C1.
*Route:* For D6, `B_0 = ((q_0, 0), (q_2, q_1))`, and the basis change of Daubechies–Lagarias makes
`B_0` diagonal and `B_1` symmetric with spectral radius below `q_0 = 8 c_0`; so `ρ̂ = 8 c_0` and
HS-C1 gives (a). For (b), `φ(x/2) = c_0 φ(x)` on `[0, 1]`, since `φ` vanishes on `(-∞, 0]`; so
`Δ_h^2 φ(0) = (1 - 2c_0) c_0^(m-1) φ(1)` for `h = 2^(-m)`, with `2c_0 ≠ 1` and `φ(1) ≠ 0` (the
values `φ(1), …, φ(2N - 2)` are the eigenvector of `(c_{2i-j})_{i,j}` for the eigenvalue `1` with
sum `1`; `φ(1) = (1 + √3)/2` for D4 and `φ(1) ≈ 1.286` for D6, Daubechies–Lagarias 1992, §5.A and
Fig. 2).

**HS-C3.** For D6, every `2 < p < ∞`, `1 ≤ q ≤ ∞` and `d ≥ 1`, `f ∈ L_p(ℝ^d)` has
`𝓑^3_{s,q}(f) < ∞` iff it satisfies the coefficient condition of order `s` in `L_p`, for
`0 < s < (2/p)(3 - log₂ 3) + (1 - 2/p) α`. With the case `p ≤ 2` of the project, the tensor
wavelets of D6 thus describe `B^s_{p,q}(ℝ^d)` for every `1 ≤ p < ∞` and `0 < s < α ≈ 1.0878`.
*Source:* the interpolation of the project with HS-C2. *Needs:* HS-C2,
`Daubechies.transferGrowth_three`, `Daubechies.smoothnessModulus_scalingFun_interp_of_norm_le`,
`Daubechies.tensor_besov_iff_coeff`.
*Route:* The uniform bound of HS-C2 (a) with `r = 3` and the `L_2` bound of order `3 - log₂ 3`
interpolate to `ω_3(φ, t)_p ≤ C t^θ` for every `θ` below the stated range; the project's theorem
then applies. On `ℝ` the project has the range `s < 3 - log₂ 3` for `1 ≤ p ≤ 2`
(`Daubechies.besov_iff_coeff_order_three_le_two`) and, for `p ≥ 2`, this interpolation with
`5/2 - log₂ 3` in place of `α` (`Daubechies.besov_iff_coeff_order_three_two_le`).

*Size of part C:* about 2 000 lines of Lean.

### Part D. Splines on domains

**HS-D1.** Let `d ≥ 1`, `b = ∑_{m ≥ 1} 2^(-m³)` and `Ω = (0, b) × (0, 1)^(d-1)`, a convex bounded
Lipschitz domain in `Q`. For every `1 ≤ p < ∞`, `r ≥ 1` and `s > 0` there is `f ∈ L_p(Ω)` that lies
in the approximation space `A^s_q` of the restricted splines of order `r` for every `0 < q ≤ ∞`,
while `sup_{0 < t ≤ 1} t^(-s) ω_{r'}(f, t, Ω)_p = ∞` for every integer `r' ≥ 1`. So
`f ∉ B^s_{p,q}(Ω)` for every `q`, although for `0 < s < r - 1 + 1/p` the two spaces agree on `Q`
itself (DeVore–Popov 1988, Theorem 5.1), and (taking `s < r - 1 + 1/p`) for this `Ω` the
restricted splines admit no approximation-preserving extension.
*Source:* the route below. *Needs:* `Rd.domainSplineScheme`,
`Rd.modNormOn_lt_top_of_memApprox_cubeSplineSchemeAt`,
`ApproximationScheme.memApprox_iff_exists_restrict`.
*Route:* Let `n_m = m³`, `x_m = ∑_{i ≤ m} 2^(-n_i)`, so `b - x_m < 2^(1-n_{m+1})`, and
`f(x) = ∑_m c_m (x_1 - x_m)_+^(r-1)` (for `r = 1` the indicators of `x_1 > x_m`), with `c_m` such
that the `m`-th term has norm `2^(-n_m s - m)` in `L_p(Ω)`. The partial sums are restricted splines
of level `n_m`, so `E_k(f) ≤ 2^(-n_{m+1} s - m)` for `n_m ≤ k < n_{m+1}`; for the step
`h = (b - x_m)/(2r)` only the `m`-th term contributes near `x_m`, so
`ω_r(f, h, Ω)_p ≥ c 2^(-n_m s - m)`, which is not `O(h^s)`; the step `(b - x_m)/(2r')` gives the
same for every order `r' > r`, and `ω_r ≤ 2^(r-r') ω_{r'}` for `r' < r`.

The cut cubes at the boundary cause this: a restricted spline can be small in `L_p(Ω)` and have a
large modulus there. On domains made of dyadic cubes no cube is cut.

**HS-D2.** Let `d ≥ 1`, `k_0 ∈ ℕ`, and let `Ω ⊆ Q` be a bounded Lipschitz domain that is the
interior of a finite union of closed dyadic cubes of side `2^(-k_0)`, such as an L-shaped domain.
Let `1 ≤ p < ∞`, `1 ≤ q ≤ ∞`, `r ≥ 1` and `0 < s < r - 1 + 1/p`. Then `f ∈ L_p(Ω)` lies in the
approximation space `A^s_q` of the restricted splines of order `r` iff `𝓑_Ω(f) < ∞`, with
equivalent quasi-norms. For `Ω = (0, 1)^d` this is
`Cube.memApprox_cubeSplineScheme_restrictEuclidean_iff`.
*Source:* DeVore–Popov 1988, Theorem 5.1 (`Ω = Q`), with the route below. *Needs:*
`Rd.HasBesovExtension.exists_approxNormDyadic_domainSplineScheme_le`,
`Cube.exists_inverse_cubeSplineScheme_iso`,
`ApproximationScheme.ModulusData.modNorm_le_approxNormDyadic` (its proof uses only the inverse
inequality).
*Route:* For `k ≥ k_0` every dyadic cube `D` of side `2^(-k)` lies in the closure of `Ω` or meets
`Ω` in a null set. For steps `|h| ≤ 2^(-k)/r` (larger steps by the trivial bound), on a block of
`4^d` such cubes containing `D` and its neighbours, which scales to `[0, 1]^d` with the grid of
level `2`, a linear right inverse of the restriction from the block to its cubes in the closure of
`Ω` turns a restricted spline `S` of level `k` into a spline on the block, with a norm bound from
finitely many
configurations and dilation, and the inverse inequality of the cube, moved to the block, gives
`ω_r(S, t, Ω)_p ≤ C min(1, 2^k t)^(r-1+1/p) ‖S‖_{L_p(Ω)}` (levels below `k_0` by nesting, since a
spline of level `k` is one of level `k_0`); the project's one-sided bound gives the other inclusion.

*Size of part D:* about 1 500 lines of Lean.

## Order

* The four parts are independent. In Part A, HS-A3 follows HS-A1 and HS-A2, and HS-A2 for `p < 1`
  needs the Jackson inequalities for splines of [the quasi-Banach range](quasi-banach-range.md).
  In Part B, HS-B3 follows HS-B1 and HS-B2; in Part C, HS-C2 and HS-C3 follow HS-C1.
* Part A comes next: it is elementary on `ℝ^d` and `𝕋^d`, and HS-A3 frees every description by
  moduli from the choice of the order. Then HS-B1 with the first half of HS-B3, which need only
  linear algebra on `E_N`; then Part D (HS-D2 is the case of meshes of dyadic cubes); then HS-B2
  and Part C.

Altogether about 6 500 lines of Lean.

## Beyond this roadmap

* The sharp Marchaud inequality with the exponent `min(p, 2)` for `1 < p < ∞`, the reverse
  Marchaud inequality and moduli of fractional order (Dai–Ditzian 2005; Kolomoitsev–Tikhonov 2020,
  Properties 7 and 8).
* Marchaud's inequality on bounded Lipschitz domains (Johnen–Scherer 1977 for `p ≥ 1`;
  DeVore–Sharpley 1993, §6, through extension for `p < 1`).
* The critical exponents of `φ` in `L_p` for every `1 ≤ p ≤ ∞` through `p`-norm joint spectral
  radii (Jia 1995, Theorem 6.2; Villemoes 1994), and with them the exact range of the coefficient
  descriptions of `B^s_{p,q}` for `p ≠ 2`.
* Certified values of the exponents for `N ≥ 4` (Ojanen 2001, Table 1; Guglielmi–Protasov 2016,
  Table 6), masks other than Daubechies', and multivariate refinable functions (Jia 1999).
* Intrinsic spline descriptions on every bounded Lipschitz domain by stabilised splines, such as
  the extended B-splines of Höllig–Reif–Wipper 2001 (without the weight that imposes Dirichlet
  conditions), and on domains whose dyadic cubes meet `Ω` in pieces of measure at least `c |D|`
  (the route of HS-D2 with a Remez inequality).
* Splines on domains for `p < 1`, and nonlinear spline approximation on domains (free knots,
  adaptive refinement).

## Related work

* Tau Ceti, [ClassicalApproximationSpaces][tc-ca]: CA-A05 (Marchaud's inequality on `ℝ^d` and
  `𝕋^d` for every `p`), CA-A06 (equivalent orders for all `0 < p, q ≤ ∞`) and CA-A08 (intervals and
  the cube) state HS-A1 to HS-A3.
* Tau Ceti, [SplinesAndMultiresolution][tc-sm]: §6.3 bounds the decay of `Φ` and the Hölder
  exponent of every Daubechies scaling function through `N(1 - (1/2) log₂ 3)`; Part B sharpens
  this to the exact Sobolev exponent of every order, Part C to the exact Hölder–Zygmund exponents
  of D4 and D6. Its section "Beyond this roadmap" lists the wavelet description of Besov spaces,
  which the project has.
* Mathlib (`v4.36.0`) has the spectral radius (`spectralRadius`), Gelfand's formula
  (`spectrum.gelfand_formula`) and Fekete's lemma (`Submultiplicative.tendsto_lim`), the tools of
  HS-B1 and HS-C1, and no joint spectral radius, moduli of smoothness or refinable functions.

[tc-ca]: https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/ClassicalApproximationSpaces
[tc-sm]: https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/SplinesAndMultiresolution

## References

* F. Dai, Z. Ditzian, *Littlewood–Paley theory and sharp Marchaud inequality*, Acta Sci. Math.
  (Szeged) **71** (2005), 65–90.
* I. Daubechies, *Ten Lectures on Wavelets*, CBMS-NSF Regional Conference Series in Applied
  Mathematics **61**, SIAM, 1992,
  [doi:10.1137/1.9781611970104](https://doi.org/10.1137/1.9781611970104).
* I. Daubechies, J. C. Lagarias, *Two-scale difference equations. II. Local regularity, infinite
  products of matrices and fractals*, SIAM J. Math. Anal. **23** (1992), 1031–1079,
  [doi:10.1137/0523059](https://doi.org/10.1137/0523059).
* R. A. DeVore, G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften **303**, Springer-Verlag, 1993,
  [doi:10.1007/978-3-662-02888-9](https://doi.org/10.1007/978-3-662-02888-9).
* R. A. DeVore, V. A. Popov, *Interpolation of Besov spaces*, Trans. Amer. Math. Soc. **305**
  (1988), 397–414,
  [doi:10.1090/S0002-9947-1988-0920166-3](https://doi.org/10.1090/S0002-9947-1988-0920166-3).
* R. A. DeVore, R. C. Sharpley, *Besov spaces on domains in `ℝ^d`*, Trans. Amer. Math. Soc.
  **335** (1993), 843–864,
  [doi:10.1090/S0002-9947-1993-1152321-6](https://doi.org/10.1090/S0002-9947-1993-1152321-6).
* T. Eirola, *Sobolev characterization of solutions of dilation equations*, SIAM J. Math. Anal.
  **23** (1992), 1015–1030, [doi:10.1137/0523058](https://doi.org/10.1137/0523058).
* N. Guglielmi, V. Yu. Protasov, *Invariant polytopes of sets of matrices with application to
  regularity of wavelets and subdivisions*, SIAM J. Matrix Anal. Appl. **37** (2016), 18–52,
  [doi:10.1137/15M1006945](https://doi.org/10.1137/15M1006945),
  [arXiv:1502.01192](https://arxiv.org/abs/1502.01192).
* K. Höllig, U. Reif, J. Wipper, *Weighted extended B-spline approximation of Dirichlet problems*,
  SIAM J. Numer. Anal. **39** (2001), 442–462,
  [doi:10.1137/S0036142900373208](https://doi.org/10.1137/S0036142900373208).
* R.-Q. Jia, *Subdivision schemes in `L_p` spaces*, Adv. Comput. Math. **3** (1995), 309–341,
  [doi:10.1007/BF03028366](https://doi.org/10.1007/BF03028366).
* R.-Q. Jia, *Characterization of smoothness of multivariate refinable functions in Sobolev
  spaces*, Trans. Amer. Math. Soc. **351** (1999), 4089–4112,
  [doi:10.1090/S0002-9947-99-02185-6](https://doi.org/10.1090/S0002-9947-99-02185-6).
* H. Johnen, K. Scherer, *On the equivalence of the K-functional and moduli of continuity and some
  applications*, in: Constructive Theory of Functions of Several Variables (Oberwolfach, 1976),
  Lecture Notes in Math. **571**, Springer-Verlag, 1977, 119–140.
* Yu. Kolomoitsev, S. Tikhonov, *Properties of moduli of smoothness in `L_p(ℝ^d)`*, J. Approx.
  Theory **257** (2020), 105423,
  [doi:10.1016/j.jat.2020.105423](https://doi.org/10.1016/j.jat.2020.105423).
* A. Marchaud, *Sur les dérivées et sur les différences des fonctions de variables réelles*,
  J. Math. Pures Appl. (9) **6** (1927), 337–425.
* H. Ojanen, *Orthonormal compactly supported wavelets with optimal Sobolev regularity: numerical
  results*, Appl. Comput. Harmon. Anal. **10** (2001), 93–98,
  [doi:10.1006/acha.2000.0329](https://doi.org/10.1006/acha.2000.0329),
  [arXiv:math/9807089](https://arxiv.org/abs/math/9807089).
* L. F. Villemoes, *Energy moments in time and frequency for two-scale difference equation
  solutions and wavelets*, SIAM J. Math. Anal. **23** (1992), 1519–1543,
  [doi:10.1137/0523085](https://doi.org/10.1137/0523085).
* L. F. Villemoes, *Wavelet analysis of refinement equations*, SIAM J. Math. Anal. **25** (1994),
  1433–1460, [doi:10.1137/S0036141092228179](https://doi.org/10.1137/S0036141092228179).
