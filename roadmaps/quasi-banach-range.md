# The quasi-Banach range

**Summary.** For `0 < p < 1` the space `L_p` carries only the quasi-norm `‖f‖_p`, with
`‖f + g‖_p^p ≤ ‖f‖_p^p + ‖g‖_p^p` in place of the triangle inequality, and `L_p[0, 1]` has no
nonzero continuous linear functional, so near-best approximants take the place of bounded
projections. This roadmap carries the descriptions by moduli of smoothness into this range, the
natural one for nonlinear approximation: trigonometric approximation on `𝕋^d` (Part A), steps and
Haar functions on the cube (Part B), band-limited approximation on `ℝ^d` (Part C) and splines of
every order (Part D). Part E builds the Triebel–Lizorkin spaces with `min(p, q) < 1`, and Part F
the real interpolation of two Besov spaces with fine indices below `1`.

## Setting and notation

Throughout `0 < p < 1` unless a statement says otherwise, `0 < q ≤ ∞`, `σ_p = d(1/p - 1)` on a
space of dimension `d`, and `Q = [0, 1]^d`.

* **Moduli of smoothness.** `Δ_h f = f(· + h) - f`, with `r`-th power `Δ_h^r`. On `ℝ^d` and
  `𝕋^d`, `ω_r(f, t)_p = sup_{|h| ≤ t} ‖Δ_h^r f‖_p`, where on `𝕋^d` the length `|h|` is the largest
  distance of a coordinate of `h` to `ℤ`. On an interval,
  `ω_r(f, t, [a, b])_p = sup_{0 ≤ h ≤ t} ‖Δ_h^r f‖_{L_p[a, b - rh]}`; on `Q` the isotropic modulus
  takes the steps with `‖h‖_∞ ≤ t` and `Δ_h^r f(x)` only where `x, x + rh ∈ Q`. Each satisfies
  `ω_r(f + g, t)_p^p ≤ ω_r(f, t)_p^p + ω_r(g, t)_p^p` and `ω_r(f, t)_p ≤ 2^(r/p) ‖f‖_p`.
  `B^s_{p,q,r}(Ω)` is the space of the `f ∈ L_p(Ω)` with
  `𝓑^r_{s,q}(f) = ‖f‖_p + ‖(2^(ks) ω_r(f, 2^(-k))_p)_k‖_{ℓ_q} < ∞`, and `B^s_{p,q,ω}` is defined
  in the same way for any modulus `ω`.
* **Couples.** A couple `(N₀, N₁)` of functions `U → [0, ∞]` on an abelian group is quasi-normed
  with constant `C` if `N_i(0) = 0`, `N_i(-a) = N_i(a)`, `N_i(a + b) ≤ C (N_i(a) + N_i(b))`. With
  `K(t, u) = inf_b (N₀(u - b) + t N₁(b))`, `X_{θ,q}` (or `(X₀, X₁)_{θ,q}`) is the space of the `u`
  with `‖(2^(-nθ) K(2^n, u))_{n ∈ ℤ}‖_{ℓ_q} < ∞`; with `E(t, u) = inf {N₀(u - b) : N₁(b) ≤ t}`,
  `E_{s,q}` is the space of the `u` with `N₀(u) + ‖(2^(ks) E(2^k, u))_k‖_{ℓ_q} < ∞`.
* **Approximation spaces.** For approximants `{0} = S_0 ⊆ S_1 ⊆ ⋯` in `L_p` with `c S_n ⊆ S_n`
  and `S_m + S_n ⊆ S_{m+n}`, `B^s_{p,q}(S)`, `s > 0`, is `E_{s,q}` for `N₀ = ‖·‖_p` and the
  complexity `min {n : f ∈ S_n}`. The schemes: trigonometric polynomials of coordinate degree
  `< n` on `𝕋^d`, giving `B^s_{p,q}(𝕋^d)`; and, at complexity `2^k`, the steps on the dyadic cubes
  of side `2^(-k)` in `Q`, the dyadic splines `S^r_k` of order `r` on `[0, 1]` (of degree `< r` on
  the intervals of length `2^(-k)`, of class `C^(r-2)`) and their tensor products on `Q`, and the
  classes `PW_k` of the `g ∈ L_p(ℝ^d) ∩ L_∞(ℝ^d)` whose Fourier transform vanishes outside the
  closed ball of radius `2^k`, giving `B^s_{p,q}(ℝ^d)`.
* **Littlewood–Paley blocks.** For an admissible kernel `Φ` (Schwartz, `𝓕Φ = 1` on a ball and `0`
  outside a larger one), `ψ_0 = Φ`, `𝓕ψ_j = 𝓕Φ(2^(-j) ·) - 𝓕Φ(2^(1-j) ·)` for `j ≥ 1`, and the
  block `Δ_j u = ψ_j ⋆ u` of `u ∈ 𝓢'(ℝ^d)` is smooth; on `𝕋^d` the kernels act periodised.
  `‖u‖_{F^s_{p,q}} = ‖ ‖(2^(js) |Δ_j u|)_j‖_{ℓ_q} ‖_p` for `0 < p < ∞`; Peetre's maximal function
  is `g*_{R,a}(x) = sup_y |g(x - y)| (1 + R|y|)^(-a)`; `M` is the Hardy–Littlewood maximal function.

## What the project has

The chapter [Real interpolation of couples][ch-real-interpolation] needs no norm, so its
E-functional gives the approximation spaces of `L_p`, `p < 1`; `(N₀, E_{r,q₁})_{η,q} = E_{ηr,q}`
for every fine index (`InterpCouple.memKMethod_leftECouple_iff`,
[section][sec-e-spaces-interpolate]); two E-spaces interpolate for fine indices `≥ 1`
(`InterpCouple.memKMethod_eCouple_iff`, through the [reiteration theorem][sec-reiteration]). The
[coincidence theorem for `ρ`-normed couples][sec-moduli-quasi]
(`InterpCouple.CoupleModulusData.memEMethod_iff_coupleModNorm_lt_top`) turns a Jackson inequality
at every level and an inverse inequality of order `θ` into a description of `E_{s,q}` by the
modulus for `0 < s < θ` and every fine index; its corollary
`InterpCouple.CoupleModulusData.memKMethod_leftCoupleModCouple_top_iff` gives
`(L_p, B^t_{p,∞,ω})_{s/t,q} = B^s_{p,q,ω}` for an even modulus and `0 < s < t ≤ θ`.

The chapter [Besov spaces and their embeddings][ch-besov] defines Besov spaces of schemes of
essentially bounded functions on a finite measure space for every `0 < p ≤ ∞`
(`FunctionScheme.MemBesov`), with embeddings, blocks and [interpolation][sec-besov-interpolation]
(`FunctionScheme.memKMethod_besovCouple_iff`, fine indices `≥ 1`). So `B^s_{p,q}(𝕋^d)` exists for
every `p` (`Torus.memBesov_exists_inclusion_eq`); [moduli][sec-torus-lp-moduli] describe it for
`1 ≤ p < ∞`, `1 ≤ q ≤ ∞` (`Torus.memBesov_iff_modNorm_lt_top_lp`).

On `[0, 1]`, for `0 < p ≤ 1`, [dyadic steps][sec-steps-below-one] describe `B^s_{p,q,1}[0, 1]`
for `0 ≤ s < 1/p` (`Haar.memBesov_haarScheme_iff_modulus`), with Jackson's inequality
`Haar.eFunctional_stepCouple_le` and the interpolation `Haar.memKMethod_intervalLpModulus_iff`,
and [Haar coefficients][sec-haar-below-one] describe it for `1/p - 1 < s < 1/p`
(`Haar.lqNorm_modulus_lt_top_iff_haarCoeff_of_le_one`): the case `d = 1` of Part B.

For `1 ≤ p < ∞` and `1 ≤ q ≤ ∞` moduli describe band-limited approximation on `ℝ^d`
([section][sec-rd-besov-differences], `Rd.memApprox_bandScheme_iff_modulus`, with Nikolskii's
inequality `Rd.eLpNorm_blockFun_le_nikolskii` and the embedding
`Rd.exists_memLp_ae_eq_of_memApprox`), [splines][sec-spline-jackson-coincidence] on `[0, 1]`
(`Interval.memApprox_splineScheme_iff`) and [tensor splines][sec-iso-modulus] on the cube
(`Cube.memApprox_cubeSplineScheme_iff_iso`). The moduli are defined for every exponent
(`Rd.smoothnessModulus`).

The chapter [Triebel–Lizorkin spaces][ch-triebel-lizorkin] treats `1 ≤ p < ∞`, with the Besov
sandwich (`Rd.littlewoodPaleyNorm_max_le_triebelLizorkinNorm`), and, through the
Fefferman–Stein inequality (`Rd.feffermanStein`), `1 < p < ∞`, `1 < q ≤ ∞`: the
[independence of the Littlewood–Paley family][sec-lp-family-independence]
(`Rd.LPKernel.memTriebelLizorkinDistr_iff`) and [local means][sec-tl-local-means]
(`Rd.LocalMeansBump.memTriebelLizorkin_iff_tlLocalMeans`).

[ch-real-interpolation]: https://mario-ullrich.github.io/Lean-FunctionSpaces/ch-real-interpolation.html
[sec-e-spaces-interpolate]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-e-spaces-interpolate.html
[sec-reiteration]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-reiteration.html
[sec-moduli-quasi]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-moduli-quasi.html
[ch-besov]: https://mario-ullrich.github.io/Lean-FunctionSpaces/ch-besov.html
[sec-besov-interpolation]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-besov-interpolation.html
[sec-torus-lp-moduli]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-torus-lp-moduli.html
[sec-steps-below-one]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-steps-below-one.html
[sec-haar-below-one]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-haar-below-one.html
[sec-rd-besov-differences]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-rd-besov-differences.html
[sec-spline-jackson-coincidence]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-spline-jackson-coincidence.html
[sec-iso-modulus]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-iso-modulus.html
[ch-triebel-lizorkin]: https://mario-ullrich.github.io/Lean-FunctionSpaces/ch-triebel-lizorkin.html
[sec-lp-family-independence]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-lp-family-independence.html
[sec-tl-local-means]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-tl-local-means.html

## Targets

Each description by a modulus in Parts A–D rests on a Jackson inequality and an inverse inequality
of order `θ` in the couple of the scheme in `L_p`; the coincidence theorem and its corollary then
also give `(L_p, B^t_{p,∞,r})_{s/t,q} = B^s_{p,q,r}` for `0 < s < t ≤ θ`.

### Part A. Moduli of smoothness on the torus

**QB-A1.** For every `0 < p < 1` and `r ≥ 1` there is `C < ∞` such that every trigonometric
polynomial `T` of coordinate degree `< n`, `n ≥ 1`, satisfies
`ω_r(T, t)_p ≤ C min(1, nt)^r ‖T‖_p` for all `t > 0`.
*Source:* Runovskii 1993, Theorem 3.4, with the sampling identity of his Theorem 2.1
(`‖T′‖_p ≤ C n ‖T‖_p`, `d = 1`); Storozhenko–Krotov–Oswald 1975, Theorem 3.2 and Lemma 3.1
(`d = 1`). *Needs:* none. *Route:* on lines parallel to the axes, Bernstein's inequality and
`‖Δ_t u‖_p ≤ C t ‖u′‖_p` for `t ≤ 1/n` (Lemma 3.1) give `‖Δ_{t e_i} T‖_p ≤ C nt ‖T‖_p`; then
`‖Δ_h T‖_p^p ≤ ∑_i ‖Δ_{h_i e_i} T‖_p^p`, iteration in `r`, and `ω_r ≤ 2^(r/p) ‖T‖_p` for `nt > 1`.

**QB-A2.** For every `0 < p < 1` and `r ≥ 1` there is `C < ∞` such that
`E_n(f)_p ≤ C ω_r(f, 1/n)_p` for every `f ∈ L_p(𝕋^d)` and `n ≥ 1`, where `E_n(f)_p` is the error
of best approximation by trigonometric polynomials of coordinate degree `< n`.
*Source:* Storozhenko–Krotov–Oswald 1975, Theorem 3.1 (`d = 1`, `r = 1`); Runovskii 1994,
Theorem 3.3 (`d = 1`); Storozhenko–Oswald 1978, Theorem 3 (every `d` and `r`). *Needs:* QB-D2
for `d ≥ 2` and `r ≥ 2`. *Route:* for `r = 1`, sampling on a shifted grid and a good shift; for
`d, r ≥ 2`, piecewise polynomials on a grid (QB-D2) convolved with generalised Jackson kernels.

**QB-A3.** For `0 < p < 1`, `r ≥ 1`, `0 < s < r` and `0 < q ≤ ∞`, `f ∈ L_p(𝕋^d)` lies in
`B^s_{p,q}(𝕋^d)` if and only if `𝓑^r_{s,q}(f) < ∞`, with equivalent quasi-norms (`θ = r`).
*Source:* Jackson: Storozhenko–Oswald 1978, Theorem 3; inverse: QB-A1; Kolomoitsev–Tikhonov
2020, Remark 2, states the periodic forms of Properties 12 and 13. *Needs:* QB-A1, QB-A2,
`InterpCouple.CoupleModulusData.memEMethod_iff_coupleModNorm_lt_top`.

**QB-A4.** For `0 < p < 1`, `0 < q ≤ ∞` and `s > σ_p`, `f ∈ L_p(𝕋^d)` lies in `B^s_{p,q}(𝕋^d)`
if and only if `f ∈ L_1(𝕋^d)` and `‖(2^(js) ‖Δ_j f‖_p)_j‖_{ℓ_q} < ∞` for the periodic blocks.
*Source:* Schmeisser–Triebel 1987, Chapter 3. *Needs:* QB-A3,
`Torus.memBesov_exists_inclusion_eq`. *Route:* on polynomials of degree `< 2^k`, `k ≥ j`, `Δ_j`
has norm `≤ C 2^((k-j)σ_p)` in `L_p`, and Hardy's inequality sums the near-best blocks.

*Size of part A:* about 4 500 lines of Lean.

### Part B. Steps and Haar functions on the cube

Here `d ≥ 2`; the case `d = 1` is in the project. `ω_1` is the isotropic first modulus on `Q`.

**QB-B1.** For every `0 < p < ∞`, `f ∈ L_p(Q)` and `j ≥ 0`, the error of best approximation by
steps on the dyadic cubes of side `2^(-j)` satisfies `E(2^j, f)_p ≤ 2^(d/p) ω_1(f, 2^(-j))_p`.
*Source:* DeVore–Popov 1988, Theorem 4.5 (with a constant). *Needs:*
`Haar.eFunctional_stepCouple_le` (the case `d = 1`); for `p ≥ 1` with a constant,
`Cube.exists_approxError_cubePPScheme_le` with `r = 1`. *Route:* one value `f(y_D)` per cube by
the first moment method, then `x = y + h` with `‖h‖_∞ < 2^(-j)` in the double integrals.

**QB-B2.** For every `0 < p < 1` there is `C < ∞` such that every step `g` on the dyadic cubes of
side `2^(-j)` satisfies `ω_1(g, 2^(-k))_p ≤ C 2^(-(k-j)/p) ‖g‖_p` for all `k ≥ j`.
*Source:* DeVore–Popov 1988, (4.33)–(4.37) in the proof of Theorem 4.8, with `r = 1`, where the
term (4.34) vanishes. *Needs:* `Haar.intervalLpModulus_le_of_mem_lpMeas` (the case `d = 1`),
`Cube.exists_inverse_cubePPScheme_iso` with `r = 1` (the case `p = 1`). *Route:* `Δ_h g` vanishes
inside each cube and lives on strips of width `‖h‖_∞` at the faces.

**QB-B3.** For `0 < p < 1`, `0 < s < 1/p` and `0 < q ≤ ∞`, `f ∈ L_p(Q)` lies in the
approximation space of the steps if and only if `f ∈ B^s_{p,q,1}(Q)`, with equivalent
quasi-norms (`θ = 1/p`).
*Source:* Oswald 2021, Lemma 2.1 (`q < ∞`, without proof); DeVore–Popov 1988, Theorem 5.1, for
`s < 1`. *Needs:* QB-B1, QB-B2. For `max(0, σ_p) < s < 1` this is the Fourier-analytic Besov
space of `Q` (Oswald 2021, (1.4)).

**QB-B4.** Let `0 < p ≤ 1`, `σ_p < s < 1/p` (so `p > (d - 1)/d`) and `0 < q ≤ ∞`. For the
dyadic cubes `D_{k,n}` of side `2^(-k)` in `Q` and `ε ∈ {0, 1}^d \ {0}` let
`h_{k,n,ε}(x) = 1_{D_{k,n}}(x) ∏_{i : ε_i = 1} (-1)^⌊2^(k+1) x_i⌋` and
`λ_{k,n,ε}(f) = 2^(kd) ∫_Q f h_{k,n,ε}`. Then `f ∈ L_p(Q)` lies in `B^s_{p,q,1}(Q)` if and only
if `f ∈ L_1(Q)` and `|∫_Q f| + ‖(2^(k(s - d/p)) (∑_{n,ε} |λ_{k,n,ε}(f)|^p)^(1/p))_k‖_{ℓ_q} < ∞`,
with equivalent quasi-norms.
*Source:* Oswald 2021, Theorem 3.1 (`q < ∞`) and §5.4 (`q = ∞`, without proof). *Needs:*
QB-B3, `FunctionScheme.memBesov_iff_exists_blocks`. *Route:* the cube averages `E_k f` converge
almost everywhere (Lévy); `‖E_{k+1} f - E_k f‖_p ≍ 2^(-kd/p) (∑_{n,ε} |λ_{k,n,ε}(f)|^p)^(1/p)`,
and block decompositions with Hardy's inequality for `s > σ_p` give both directions.

*Size of part B:* about 2 500 lines of Lean.

### Part C. Band-limited approximation on `ℝ^d`

**QB-C1.** For `0 < t < ∞` and `a > d/t` there is `C < ∞` such that for every `R > 0` and every
tempered distribution `g` on `ℝ^d` whose Fourier transform vanishes outside the closed ball of
radius `R` (a smooth function of polynomial growth), `g*_{R,a}(x) ≤ C (M(|g|^t)(x))^(1/t)` for all
`x ∈ ℝ^d`; hence `‖g*_{R,a}‖_p ≤ C' ‖g‖_p` for `0 < p ≤ ∞` and `a > d/p`.
*Source:* Peetre 1975; Triebel 1983, §1.3.1. *Needs:* `Rd.maximalFunction`. *Route:* `R = 1` by
dilation; `|∇g| ≤ C g*_{1,a}` from `g = Θ ⋆ g`, and the mean of `|g|^t` over small balls.

**QB-C2.** For `0 < p < 1` and `p ≤ r ≤ ∞` there is `C < ∞` such that
`‖g‖_r ≤ C R^(d(1/p - 1/r)) ‖g‖_p` for every `R > 0` and every `g` as in QB-C1. Consequently,
for `α = d(1/p - 1/r) < s` and `0 < q ≤ ∞`, every `f ∈ B^s_{p,q}(ℝ^d)` lies in `L_r(ℝ^d)` and
in `B^{s-α}_{r,q}(ℝ^d)`, with a bound of the quasi-norms.
*Source:* Triebel 1983, §1.3.2 (the inequality); DeVore–Popov 1988, Theorem 7.1, gives the
limiting embedding into `L_r` on the cube. *Needs:* QB-C1; the embedding theorem for schemes of
functions (`FunctionScheme.exists_uniform_inclusion_eq_of_nikolskii`) as the pattern. *Route:*
`‖g‖_∞ ≤ C R^d ‖g‖_1` and `‖g‖_1 ≤ ‖g‖_∞^(1-p) ‖g‖_p^p` (Ditzian–Prymak 2016, Theorem 2.1);
then the blocks of near-best approximants, Fatou's lemma and Hardy's inequality.

**QB-C3.** For every `0 < p < 1` and `r ≥ 1` there is `C < ∞` such that
`ω_r(g, t)_p ≤ C min(1, Rt)^r ‖g‖_p` for every `R > 0`, `t > 0` and `g` as in QB-C1.
*Source:* Kolomoitsev–Tikhonov 2020, Lemma 1 with Remark 3, and Corollaries 2 and 3. *Needs:*
QB-C1. *Route:* `Δ_h^r g = (Δ_h^r Θ_R) ⋆ g` gives `|Δ_h^r g(x)| ≤ C (R|h|)^r g*_{R,a}(x)` for
`R|h| ≤ 1`; then QB-C1.

**QB-C4.** For every `0 < p < 1` and `r ≥ 1` there is `C < ∞` such that
`E(2^k, f)_p ≤ C ω_r(f, 2^(-k))_p` for every `f ∈ L_p(ℝ^d)` and `k ≥ 0`.
*Source:* Kolomoitsev–Tikhonov 2020, Property 12. *Needs:* the band couple of Part C. *Route:*
for `r = 1`, cell values chosen by Markov's inequality give a step function, smoothed by a dilated
Littlewood–Paley kernel; for `r ≥ 2`, sampling series averaged over the shift, with error at most
`C ω_{2r+1}(f, 2^(-k))_p ≤ C' ω_r(f, 2^(-k))_p` (Kolomoitsev–Tikhonov 2020, Lemma 16 for `d = 1`
and pp. 25–26).

**QB-C5.** For `0 < p < 1`, `r ≥ 1`, `0 < s < r` and `0 < q ≤ ∞`, `f ∈ L_p(ℝ^d)` lies in
`B^s_{p,q}(ℝ^d)` if and only if `𝓑^r_{s,q}(f) < ∞`, with equivalent quasi-norms (`θ = r`).
*Source:* Kolomoitsev–Tikhonov 2020, Property 12 (Jackson) and Property 13 (inverse theorem).
*Needs:* QB-C3, QB-C4.

**QB-C6.** For `0 < p < 1`, `0 < q ≤ ∞` and `s > σ_p`, `f ∈ L_p(ℝ^d)` lies in `B^s_{p,q}(ℝ^d)`
if and only if `f ∈ L_1(ℝ^d)` and `‖(2^(js) ‖ψ_j ⋆ f‖_p)_j‖_{ℓ_q} < ∞`.
*Source:* Triebel 1983, §2.5.3 and §2.5.12. *Needs:* QB-C1, QB-C2. *Route:* as QB-A4, with QB-C2 at
`r = 1` for `f ∈ L_1` and QB-C1 for the blocks of functions in `PW_k`, `k ≥ j`.

*Size of part C:* about 4 500 lines of Lean.

### Part D. Whitney's inequality and splines of higher order

**QB-D1.** For every `0 < p < 1` and `r ≥ 1` there is `W < ∞` such that for every interval
`[a, b]`, `L = b - a`, and every `f ∈ L_p[a, b]` some polynomial `P` of degree `< r` satisfies
`∫_a^b |f - P|^p ≤ W (L⁻¹ ∫_0^(L/(2r+1)) I_r(y) dy + I_r(L/(2r+1)))`, where
`I_r(y) = ∫_a^(b-ry) |Δ_y^r f|^p`; in particular
`‖f - P‖_{L_p[a,b]} ≤ (2W)^(1/p) ω_r(f, L/(2r+1), [a, b])_p`.
*Source:* Storozhenko 1977, Theorem 2 and the display in its proof (p. 662), with Theorem 1 and
Lemmas 1–3. *Needs:* none. *Route:* constants for the periodic extension by a doubling recursion
of averaged differences, transfer to non-periodic differences, induction on the degree.

**QB-D2.** For every `0 < p < 1`, `r ≥ 1` and `d ≥ 1` there is `c < ∞` such that for every box
`I = ∏_i [a_i, b_i]`, every grid of `n_1 × ⋯ × n_d` congruent boxes in `I` and every
`f ∈ L_p(I)` some function `P`, a polynomial of degree `< r` on each box of the grid, satisfies
`‖f - P‖_{L_p(I)} ≤ c ω_r(f, δ, I)_p`, `δ_i = (b_i - a_i)/n_i`, with
`ω_r(f, δ, I)_p = sup ‖Δ_h^r f‖_{L_p}` over the steps `0 ≤ h_i ≤ δ_i` and the points `x` with
`x, x + rh ∈ I`. For `n_1 = ⋯ = n_d = 1` this is Whitney's inequality on boxes.
*Source:* Storozhenko–Oswald 1978, Theorems 1 and 2. *Needs:* none.

**QB-D3.** For every `0 < p < 1` and `r ≥ 1` there is `C < ∞` such that every `S ∈ S^r_j`
satisfies `ω_r(S, 2^(-k), [0, 1])_p ≤ C 2^(-(k-j)(r-1+1/p)) ‖S‖_p` for all `k ≥ j`.
*Source:* Oswald 1980; DeVore–Popov 1988, (4.33)–(4.37) in the proof of Theorem 4.8, where for
`d = 1` the term (4.34) vanishes. *Needs:* `Interval.exists_inverse_splineScheme` (the case
`p ≥ 1`). *Route:* the proof for `p ≥ 1` with Nikolskii's inequality for polynomials, which passes
from `p = 1` to `p < 1` (Ditzian–Prymak 2016, Theorem 2.1).

**QB-D4.** For every `0 < p < 1` and `r ≥ 1` there is `C < ∞` such that
`E(2^k, f)_p ≤ C ω_r(f, 2^(-k), [0, 1])_p` for every `f ∈ L_p[0, 1]` and `k ≥ 0`, the error of
best approximation by `S^r_k`.
*Source:* DeVore–Popov 1988, (4.20) and Theorem 4.5; Oswald 1980. *Needs:* QB-D1. *Route:* the
quasi-interpolant of the project applied to the piecewise polynomial of local Whitney
polynomials; the averaged form of QB-D1 adds up over the windows of `r` intervals.

**QB-D5.** For `0 < p < 1`, `r ≥ 2`, `0 < s < r - 1 + 1/p` and `0 < q ≤ ∞`, `f ∈ L_p[0, 1]` lies
in the approximation space of the splines `S^r_k` if and only if `f ∈ B^s_{p,q,r}[0, 1]`, with
equivalent quasi-norms (`θ = r - 1 + 1/p`).
*Source:* Oswald 1980; DeVore–Popov 1988, Theorem 5.1, for `s < r`. *Needs:* QB-D3, QB-D4. For
`1/p - 1 < s < r` this is the Fourier-analytic `B^s_{p,q}[0, 1]`; for `r ≤ s < r - 1 + 1/p` and
`q < ∞` it contains no function of `C^r[0, 1]` but the polynomials of degree `< r` (Oswald 2018,
§2.3).

**QB-D6.** For `d ≥ 2`, `0 < p < 1`, `r ≥ 2`, `0 < s < r` and `0 < q ≤ ∞`, `f ∈ L_p(Q)` lies in
the approximation space of the tensor splines of order `r` if and only if `f ∈ B^s_{p,q,r}(Q)`
for the isotropic modulus, with equivalent quasi-norms (`θ = r`).
*Source:* DeVore–Popov 1988, Theorem 5.1; Oswald 2021, §5.1 (the bound `s < r` is sharp).
*Needs:* QB-D1; `Cube.memApprox_cubeSplineScheme_iff_iso` (the case `p ≥ 1`). *Route:*
DeVore–Popov's Jackson inequality (Theorem 4.5) uses Whitney's inequality on cubes with the
averaged modulus, their (3.3) and Lemma 3.1, stated with a sketch of proof; a complete proof is
part of this target. The inverse inequality is their Theorem 4.8.

*Size of part D:* about 4 000 lines of Lean.

### Part E. Triebel–Lizorkin spaces with `min(p, q) < 1`

Here `F^s_{p,q}(ℝ^d)` consists of the `u ∈ 𝓢'(ℝ^d)` with `‖u‖_{F^s_{p,q}} < ∞`, for `0 < p < ∞`.

**QB-E1.** For `0 < p < ∞`, `0 < q ≤ ∞` and `a > d/min(p, q)` there is `C < ∞` such that every
sequence `(g_j)_{j ∈ ℕ}` of tempered distributions with `𝓕g_j` vanishing outside the ball of
radius `2^j` satisfies `‖ ‖((g_j)*_{2^j,a})_j‖_{ℓ_q} ‖_p ≤ C ‖ ‖(g_j)_j‖_{ℓ_q} ‖_p`.
*Source:* Peetre 1975; Triebel 1983, §1.6.2. *Needs:* QB-C1, `Rd.feffermanStein`. *Route:*
QB-C1 with `t < min(p, q)` at every point, then the Fefferman–Stein inequality for `|g_j|^t` at
the exponents `p/t > 1` and `q/t > 1`.

**QB-E2.** For `0 < p < ∞`, `0 < q ≤ ∞` with `min(p, q) < 1` and real `s`, the quasi-norms
`‖u‖_{F^s_{p,q}}` of any two admissible kernels are equivalent on `𝓢'(ℝ^d)`; for `1 ≤ p < ∞` the
space is the one of `Rd.MemTriebelLizorkinDistr`.
*Source:* Triebel 1983, §2.3.2. *Needs:* QB-E1, `Rd.LPKernel.kernelDistribBlock_eq_sum`.
*Route:* a block of one kernel is a finite sum of multipliers of blocks of the other, each
bounded pointwise by Peetre's maximal function of a block; then QB-E1.

**QB-E3.** For `0 < p < 1`, `0 < q ≤ ∞`, real `s` and every `u ∈ 𝓢'(ℝ^d)`,
`‖(2^(js) ‖Δ_j u‖_p)_j‖_{ℓ_{max(p,q)}} ≤ ‖u‖_{F^s_{p,q}} ≤ ‖(2^(js) ‖Δ_j u‖_p)_j‖_{ℓ_{min(p,q)}}`.
For `s > σ_p` every `u ∈ F^s_{p,q}(ℝ^d)` is a function in `L_1(ℝ^d) ∩ L_p(ℝ^d)`, and a tempered
distribution lies in `F^s_{p,p}(ℝ^d)` if and only if it is a function in `B^s_{p,p}(ℝ^d)`.
*Source:* Triebel 1983, §2.3.2 and §2.5.12. *Needs:* QB-E2, QB-C2, QB-C6; the case `p ≥ 1`,
`Rd.triebelLizorkinNorm_le_littlewoodPaleyNorm_min`, as the model. *Route:* Minkowski's
inequality in `ℓ_{q/p}` or `L_{p/q}`; for `s > σ_p`, `‖Δ_j u‖_1 ≤ C 2^(jσ_p) ‖Δ_j u‖_p` (QB-C2),
so `∑_j Δ_j u` converges in `L_1` and in `L_p` to the same function.

**QB-E4.** Let `k_0, k ∈ 𝓢(ℝ^d)`, `ε > 0` and `R ∈ ℕ` with `|𝓕k_0| > 0` on `{|ξ| < 2ε}`,
`|𝓕k| > 0` on `{ε/2 < |ξ| < 2ε}` and `D^α(𝓕k)(0) = 0` for `|α| ≤ R`, and let
`k_j = 2^(jd) k(2^j ·)` for `j ≥ 1`. For `0 < p < ∞`, `0 < q ≤ ∞` with `min(p, q) < 1`, real
`s < R + 1` and `u ∈ 𝓢'(ℝ^d)`, `u ∈ F^s_{p,q}(ℝ^d)` if and only if
`‖ ‖(2^(js) |k_j ⋆ u|)_{j ≥ 0}‖_{ℓ_q} ‖_p < ∞`, with equivalent quasi-norms.
*Source:* Rychkov 1999, Theorem BPT (b) and §3, Example 1; Ullrich 2012, Theorem 2.6, and
Corollary 2.11 for compactly supported kernels. *Needs:* QB-E1, QB-E2. *Route:* dual kernels
from the Tauberian conditions; Peetre's maximal functions of `k_j ⋆ u` are bounded by weighted
sums of `M(|k_i ⋆ u|^t)^(1/t)` through a variant of the argument of Strömberg and Torchinsky that
needs no a priori finiteness (Ullrich); then the Fefferman–Stein inequality.

*Size of part E:* about 5 000 lines of Lean.

### Part F. Interpolation with fine indices below `1`

Here `(N₀, N₁)` is a couple on `U`, quasi-normed with constant `C`.

**QB-F1.** Let `0 < θ₀ < θ₁ < 1`, `0 < q₀, q₁ ≤ ∞`, `λ = θ₁ - θ₀`, and let `K̄` be the
K-functional of the couple `(X_{θ₀,q₀}, X_{θ₁,q₁})`. There is `c < ∞`, depending only on `C`,
`θ₀`, `θ₁`, `q₀`, `q₁`, such that for every `m ∈ ℤ` and every `u ∈ U`
`K̄(2^(mλ), u) ≤ c (‖(2^(-nθ₀) K(2^n, u))_{n < m}‖_{ℓ_{q₀}}
+ 2^(mλ) ‖(2^(-nθ₁) K(2^n, u))_{n ≥ m}‖_{ℓ_{q₁}})`.
*Source:* Holmstedt 1970; Bergh–Löfström, Theorem 3.6.1 (normed couples, `q_i ≥ 1`) and §3.14.
*Needs:* the `ℓ_1` forms `InterpCouple.kFunctional_kCouple_le`,
`InterpCouple.kFunctional_leftKCouple_le`, `InterpCouple.kFunctional_rightKCouple_le`. *Route:*
split `u = a + b` near-optimally at `t = 2^m`; `K(2^n, a) ≤ C (K(2^n, u) + 2^(n-m+1) K(2^m, u))`
for `n < m`, `K(2^n, a) ≤ 2 K(2^m, u)` for `n ≥ m`, likewise for `b`; geometric sums in `ℓ_{q_i}`.

**QB-F2.** For `0 < θ₀ < θ₁ < 1`, `0 < η < 1` and all `0 < q₀, q₁, q ≤ ∞`,
`(X_{θ₀,q₀}, X_{θ₁,q₁})_{η,q} = X_{(1-η)θ₀+ηθ₁,q}`; likewise `(X₀, X_{θ₁,q₁})_{η,q} = X_{ηθ₁,q}`
and `(X_{θ₀,q₀}, X₁)_{η,q} = X_{(1-η)θ₀+η,q}`, where `X₀` and `X₁` carry `N₀` and `N₁`.
*Source:* Bergh–Löfström, Theorem 3.11.5; Holmstedt 1970. *Needs:* QB-F1; for fine indices
`≥ 1`, `InterpCouple.memKMethod_kCouple_iff`, `InterpCouple.memKMethod_leftKCouple_iff` and
`InterpCouple.memKMethod_rightKCouple_iff`. *Route:* the easier inclusion holds for every fine
index; the other from QB-F1 and Hardy's inequality in `q_i`-th powers
(`ENNReal.lqNorm_rpow_le_of_rpow_le_sum`).

**QB-F3.** Let `N₁` be subadditive. For `0 < s₀ < s₁`, `0 < η < 1` and all `0 < q₀, q₁, q ≤ ∞`,
`(E_{s₀,q₀}, E_{s₁,q₁})_{η,q} = E_{(1-η)s₀+ηs₁,q}` with the dyadic quasi-norms. Hence, for every
scheme of essentially bounded functions on a finite measure space and every `0 < p ≤ ∞`,
`(B^{s₀}_{p,q₀}, B^{s₁}_{p,q₁})_{η,q} = B^{(1-η)s₀+ηs₁}_{p,q}`; and for a modulus compatible with
the couple, of inverse order `θ > s₁`, the same holds for its spaces `B^s_{p,q,ω}`, so for the
spaces of a modulus in Parts A–D and on `[0, 1]`.
*Source:* DeVore–Popov 1988, Corollary 6.2 (Besov spaces of the cube defined by moduli). *Needs:*
QB-F2, `InterpCouple.memKMethod_eCouple_iff`, `FunctionScheme.memKMethod_besovCouple_iff`.
*Route:* the proof of the project for fine indices `≥ 1`, with QB-F2 in place of the reiteration
theorem.

*Size of part F:* about 750 lines of Lean.

## Order

* Parts F and B need only the project; Part F can be done at any time.
* Part A with `r = 1` (QB-A1 to QB-A3) comes next, the first quasi-Banach description in `d`
  variables; QB-A2 with `d, r ≥ 2` needs QB-D2, and QB-A4 follows QB-A3.
* Part C: QB-C1, then QB-C2 to QB-C5; QB-C6 after QB-C2. Part E after QB-C1, QB-C2, QB-C6.
* Part D: QB-D1 and QB-D3, then QB-D4 and QB-D5; QB-D2 before QB-D6.

Altogether about 21 000 lines of Lean.

## Beyond this roadmap

* Marchaud's inequality, for every `0 < p ≤ ∞`: [higher smoothness](higher-smoothness.md).
* Fine indices `0 < q < 1` for `1 ≤ p < ∞` in the descriptions by moduli: the coincidence theorem
  with exponent `1` gives them once Jackson's inequality holds at level `0`.
* The Triebel–Lizorkin endpoints `p = 1` or `q = 1` with `p, q ≥ 1`, ball means and atoms on the
  torus, and Lipschitz domains: [Triebel–Lizorkin spaces](triebel-lizorkin-spaces.md).
* Ball means and atoms of `F^s_{p,q}(ℝ^d)` with `min(p, q) < 1`, and `F^s_{p,q}(𝕋^d)` with
  `min(p, q) < 1`.
* The Haar Schauder basis of `B^s_{p,q,1}(Q)` and `s = σ_p` (Oswald 2021, Theorem 1.1); `n`-term
  approximation on `Q` and by wavelets; domains, manifolds, traces and realisations for
  `min(p, q) < 1`.
* Interpolation of Besov spaces with different integrability exponents `0 < p₀, p₁ < 1`
  (DeVore–Popov 1988, Corollary 6.3, on the cube by splines); the case `p₀, p₁ ≥ 1` and Lorentz
  spaces: [interpolation](interpolation.md).

## Related work

* Tau Ceti, [ApproximationSpaces][tc-as]: AS-B03, AS-B04 and AS-B08 (Holmstedt's formula and
  reiteration for every fine index) overlap Part F; AS-B10 is the coincidence theorem of Parts A–D.
* Tau Ceti, [ClassicalApproximationSpaces][tc-ca]: Part A overlaps CA-C03, CA-C04, CA-C06, CA-B07
  and CA-B09; Part B CA-E11 to CA-E13; Part C CA-B02, CA-B03, CA-B05 and CA-D01 to CA-D05,
  CA-D08; Part D CA-A09, CA-A10, CA-E04 to CA-E06, CA-E10; Part E uses CA-B01, CA-B03, CA-B04;
  CA-B08 interpolates Fourier-analytic Besov spaces; CA-C09 and CA-D04 are the realisations.
* Mathlib at `v4.36.0` has `MeasureTheory.Lp` for every `0 < p ≤ ∞`, a norm only for `p ≥ 1`,
  and no moduli of smoothness, Besov spaces, Peetre's maximal function or Holmstedt's formula.
* [MultilinearInterpolation][mli] (van Doorn, Portegies, Rothgang, Viana Reis) treats couples as
  two extended quasi-norms on one group, the setting of Part F.

[tc-as]: https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/ApproximationSpaces
[tc-ca]: https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/ClassicalApproximationSpaces
[mli]: https://github.com/lua-vr/MultilinearInterpolation

## References

* J. Bergh, J. Löfström, *Interpolation Spaces. An Introduction*, Springer-Verlag, 1976,
  doi:10.1007/978-3-642-66451-9.
* R. A. DeVore, V. A. Popov, *Interpolation of Besov spaces*, Trans. Amer. Math. Soc. **305**
  (1988), 397–414, doi:10.1090/S0002-9947-1988-0920166-3.
* Z. Ditzian, A. Prymak, *On Nikol'skii inequalities for domains in `ℝ^d`*, Constr. Approx.
  **44** (2016), 23–51, doi:10.1007/s00365-016-9335-5.
* T. Holmstedt, *Interpolation of quasi-normed spaces*, Math. Scand. **26** (1970), 177–199,
  doi:10.7146/math.scand.a-10976.
* Yu. Kolomoitsev, S. Tikhonov, *Properties of moduli of smoothness in `L_p(ℝ^d)`*, J. Approx.
  Theory **257** (2020), 105423, doi:10.1016/j.jat.2020.105423.
* P. Oswald, *Approximation by splines in the `L_p` metric, `0 < p < 1`* (in Russian), Math.
  Nachr. **94** (1980), 69–96, doi:10.1002/mana.19800940107.
* P. Oswald, *Haar system as Schauder basis in Besov spaces: The limiting cases for
  `0 < p ≤ 1`*, preprint, 2018, [arXiv:1808.08156](https://arxiv.org/abs/1808.08156).
* P. Oswald, *Multivariate Haar systems in Besov function spaces*, Sb. Math. **212** (2021),
  810–842, doi:10.1070/SM9398.
* J. Peetre, *On spaces of Triebel–Lizorkin type*, Ark. Mat. **13** (1975), 123–130,
  doi:10.1007/BF02386201.
* K. V. Runovskii, *On families of linear polynomial operators in `L_p`-spaces, `0 < p < 1`*,
  Mat. Sb. **184** (1993), no. 2, 33–42; English transl. in Russian Acad. Sci. Sb. Math. **78**
  (1994), 165–173, doi:10.1070/SM1994v078n01ABEH003737.
* K. V. Runovskii, *On approximation by families of linear polynomial operators in
  `L_p`-spaces, `0 < p < 1`*, Mat. Sb. **185** (1994), no. 8; English transl. in Russian Acad.
  Sci. Sb. Math. **82** (1995), 441–459, doi:10.1070/SM1995v082n02ABEH003574.
* V. S. Rychkov, *On a theorem of Bui, Paluszyński and Taibleson* (in Russian), Trudy Mat. Inst.
  Steklova **227** (1999), 286–298; English transl. in Proc. Steklov Inst. Math. **227** (1999),
  280–292.
* H.-J. Schmeisser, H. Triebel, *Topics in Fourier Analysis and Function Spaces*, Wiley, 1987.
* E. A. Storozhenko, *On the approximation by algebraic polynomials of functions of class `L^p`,
  `0 < p < 1`* (in Russian), Izv. Akad. Nauk SSSR Ser. Mat. **41** (1977), no. 3, 652–662;
  English transl. in Math. USSR-Izv. **11** (1977), 613–623,
  doi:10.1070/IM1977v011n03ABEH001738.
* E. A. Storozhenko, V. G. Krotov, P. Oswald, *Direct and converse theorems of Jackson type in
  `L^p` spaces, `0 < p < 1`*, Mat. Sb. **98(140)** (1975), 395–415; English transl. in Math.
  USSR-Sb. **27** (1975), 355–374, doi:10.1070/SM1975v027n03ABEH002519.
* E. A. Storozhenko, P. Oswald, *Jackson's theorem in the spaces `L_p(ℝ^k)`, `0 < p < 1`* (in
  Russian), Sibirsk. Mat. Zh. **19** (1978), no. 4, 888–901; English transl. in Siberian Math. J.
  **19** (1978), 630–640, doi:10.1007/BF00967736.
* H. Triebel, *Theory of Function Spaces*, Birkhäuser, 1983, doi:10.1007/978-3-0346-0416-1.
* T. Ullrich, *Continuous characterizations of Besov–Lizorkin–Triebel spaces and new
  interpretations as coorbits*, J. Funct. Spaces Appl. **2012** (2012), Art. ID 163213,
  doi:10.1155/2012/163213.
