# Triebel–Lizorkin spaces

**Summary.** The Triebel–Lizorkin quasi-norm takes the `ℓ_q` norm of the Littlewood–Paley blocks
at every point and then the `L_p` norm. For `1 < p < ∞` the scale contains `L_p = F^0_{p,2}` and
the Sobolev spaces `W^m_p = F^m_{p,2}`; for `q = p` and `s > 0` it consists of the Besov spaces
`F^s_{p,p} = B^s_{p,p}`, which are approximation spaces of band-limited functions, and for other
`q` the spaces lie between two such approximation spaces. The project describes `F^s_{p,q}` for
`1 < p < ∞` and `1 < q ≤ ∞`, where the Fefferman–Stein inequality holds. Part A reaches the
Banach endpoints `p = 1` or `q = 1` with Peetre's maximal function and the estimate of Rychkov
and Ullrich for local means, and adds ball means and atoms on the torus. Part B defines
`F^s_{p,q}(Ω)` on Lipschitz domains by restriction, with Rychkov's extension operator, and proves
that the trace maps `F^s_{p,q}(Ω)` onto `B^{s-1/p}_{p,p}(Γ)` for every `1 < q ≤ ∞`; with
`W^1_p = F^1_{p,2}` this gives Gagliardo's trace theorem for `W^1_p(Ω)`, `1 < p < ∞`. The
quasi-Banach range `min(p, q) < 1` is Part E of [the quasi-Banach range](quasi-banach-range.md).

## Setting and notation

Throughout `V` is a finite-dimensional real inner product space of dimension `d`, such as `ℝ^d`,
with Lebesgue measure, `1 ≤ p < ∞` and `1 ≤ q ≤ ∞` unless a statement says otherwise, `M` is the
Hardy–Littlewood maximal function, `B_j = B(0, 2^(-j))` and `G_c(x) = c^d G(c x)` for `c > 0`.

* **Littlewood–Paley blocks.** `Φ` is a Schwartz function with `𝓕Φ = 1` on the unit ball and
  `𝓕Φ = 0` outside the ball of radius `2`, `ψ_0 = Φ` and `ψ_j = Φ_{2^j} - Φ_{2^(j-1)}` for `j ≥ 1`.
  For `f ∈ L_p(V)`, `‖f‖_{F^s_{p,q}} = ‖ x ↦ ‖(2^(js) |(ψ_j ⋆ f)(x)|)_j‖_{ℓ_q} ‖_p`, and `F^s_{p,q}`
  consists of the `f` with finite quasi-norm. For a tempered distribution `u` the same quasi-norm
  is taken of the blocks `Δ_j u = (𝓕ψ_j)(D) u` when they are `L_p` functions, and is `∞` otherwise.
  An admissible kernel is a Schwartz function `Φ'` with `𝓕Φ' = 1` on `{|ξ| ≤ a}` and `𝓕Φ' = 0`
  on `{|ξ| ≥ b}`, `0 < a < b`; its blocks `ψ'_j` are formed in the same way.
* **Peetre's maximal function.** `g*_{R,a}(x) = sup_y |g(x - y)| (1 + R|y|)^(-a)`. For `g` with
  Fourier transform supported in the ball of radius `R` it is bounded pointwise by
  `C (M |g|^t)^(1/t)`, `a > d/t` (QB-C1), and it satisfies the vector-valued inequality QB-E1 in
  `L_p(ℓ_q)` for `a > d/min(p, q)`, both in [the quasi-Banach range](quasi-banach-range.md).
* **Local means.** A bump `g` is smooth with `∫ g = 1` and vanishes outside a ball centred at
  `0`. Its moment kernel of order `L ≥ 1` is `m = ∑_{l=1}^L (-1)^(l+1) C(L, l) g_{1/l}`, so that
  `f - m ⋆ f = (-1)^L ∫ g(z) Δ^L_{-z} f dz`. The local means kernels are `k_0 = m` and
  `k_j = m_{2^j} - m_{2^(j-1)}`, the dual kernels `η_0 = m` and `η_j = m_{2^j} + m_{2^(j-1)}`
  for `j ≥ 1`, with `∑_{j ≤ J} η_j ⋆ k_j = m_{2^J} ⋆ m_{2^J}`, and
  `‖f‖^{g,L}_{F^s_{p,q}} = ‖ x ↦ ‖(2^(js) |(k_j ⋆ f)(x)|)_j‖_{ℓ_q} ‖_p`.
* **Ball means of differences.** With `Δ_h f = f(· + h) - f` and its `L`-th power `Δ^L_h`,
  `d_j f(x) = |B_j|⁻¹ ∫_{B_j} |Δ^L_h f(x)| dh` and
  `‖f‖^L_{F^s_{p,q},Δ} = ‖f‖_p + ‖ x ↦ ‖(2^(js) d_j f(x))_j‖_{ℓ_q} ‖_p`.
* **Atoms.** The dyadic cells `P_{j,m}`, `m ∈ ℤ^d`, of level `j` are cubes of side `2^(-j)` with
  centres `c_{j,m}`. A smooth atom of level `j` and order `L` with centre `c`, radius factor `ρ`
  and constant `A` vanishes outside `B̄(c, ρ 2^(-j))`, is `L` times continuously differentiable
  and has `‖D^l a‖ ≤ A 2^(jl)` for `l ≤ L`. For coefficients `λ_{j,m}`, `λ_j(x) = |λ_{j,m}|` on
  the cell of level `j` containing `x`, and `‖λ‖_{f^s_{p,q}} = ‖ x ↦ ‖(2^(js) λ_j(x))_j‖_{ℓ_q} ‖_p`.
* **The torus.** `𝕋^d = ℝ^d/ℤ^d` with quotient map `π`; kernels on `ℝ^d` act on `f ∈ L_p(𝕋^d)` by
  `(κ ⋆ f)(t) = ∫ κ(y) f(t - π y) dy`, and `Δ_h f(t) = f(t + π h) - f(t)` for `h ∈ ℝ^d`; the
  quasi-norms above define `F^s_{p,q}(𝕋^d)`, local means and ball means on `𝕋^d`.
* **Lipschitz domains.** A Lipschitz graph domain is `Ω = {x : φ(x) < ⟨x, e⟩}` for a unit vector
  `e` and a function `φ` with Lipschitz constant `M` that is constant along `e`; its cone
  `𝒞 = {y : M ‖y - ⟨y, e⟩ e‖ < ⟨y, e⟩}` satisfies `Ω + 𝒞 ⊆ Ω`. A bounded Lipschitz domain is a
  bounded open set that agrees near each boundary point with a Lipschitz graph domain; `Γ` is its
  boundary and `σ` the surface measure. `F^s_{p,q}(Ω)` is the space of the restrictions to `Ω` of
  functions in `F^s_{p,q}(V)`, with `‖f‖_{F^s_{p,q}(Ω)} = inf ‖G‖_{F^s_{p,q}}` over all
  `G ∈ F^s_{p,q}(V)` with `G = f` almost everywhere on `Ω`.
* **Boundary spaces and traces.** For `0 < t < 1`, `g ∈ L_p(Γ)` lies in `B^t_{p,q}(Γ)` if the
  chart pieces `(ψ_j g) ∘ γ_j` of a smooth resolution of unity `(ψ_j)` on `Γ`, with the graph maps
  `γ_j` of the boundary patches, have finite `‖G‖_p + ‖(2^(kt) ω_1(G, 2^(-k))_p)_k‖_{ℓ_q}` on
  their hyperplanes. `Tr_Γ G` is the boundary trace of a `G ∈ L_p(V)` with a finite Besov
  quasi-norm of smoothness above `1/p`; it is the restriction to `Γ` when `G` is continuous.

## What the project has

The chapter [Triebel–Lizorkin spaces][ch-triebel-lizorkin] defines `F^s_{p,q}` on `L_p(V)` for
every real `s` (`Rd.triebelLizorkinNorm`, `Rd.MemTriebelLizorkin`) and for tempered distributions
([section][sec-tl-distributions], `Rd.triebelLizorkinNormDistr`). For `1 ≤ p < ∞` and
`1 ≤ q ≤ ∞` the [Besov sandwich][sec-tl-besov-sandwich] holds
(`Rd.littlewoodPaleyNorm_max_le_triebelLizorkinNorm`,
`Rd.triebelLizorkinNorm_le_littlewoodPaleyNorm_min`), with `F^s_{p,p} = B^s_{p,p}` for `s > 0`
(`Rd.memTriebelLizorkin_iff_memApprox`). Through the Fefferman–Stein inequality
(`Rd.feffermanStein`), for `1 < p < ∞` and `1 < q ≤ ∞`, the project has the
[independence of the Littlewood–Paley family][sec-lp-family-independence] for every real `s`
(`Rd.LPKernel.memTriebelLizorkinDistr_iff`), and for `0 < s < L` the descriptions by
[local means][sec-tl-local-means] of every bump
(`Rd.LocalMeansBump.memTriebelLizorkin_iff_tlLocalMeans`), by
[ball means of differences][sec-tl-ball-means] (`Rd.memTriebelLizorkin_iff_tlDiffNorm_lt_top`)
and by [atoms without moment conditions][sec-tl-atomic] (`Rd.memTriebelLizorkin_iff_atomic`).
The bound of the local means quasi-norm by the ball means quasi-norm holds for all `p, q ≥ 1` and
every bump, from a pointwise bound (`Rd.LocalMeansBump.tlLocalMeansNorm_le_tlDiffNorm`).

On the torus, `F^s_{p,q}(𝕋^d)` and its Besov sandwich hold for `1 ≤ p < ∞`
([section][sec-torus-triebel-lizorkin], `Torus.periodicTriebelLizorkinNorm`), and
[local means][sec-torus-tl-local-means] describe it for `1 < p < ∞`, `1 < q ≤ ∞`
(`Torus.memPeriodicTriebelLizorkin_iff_tlLocalMeans`): the pointwise bounds of `ℝ^d` apply to
periodic lifts (`Torus.higherDiff_comp_quotientProj`), and the Fefferman–Stein inequality holds for
them (`Torus.feffermanStein_periodic`).

On a Lipschitz graph domain, Rychkov's extension `Ext f = ∑_j η_j ⋆ (1_Ω (k_j ⋆ f))`, for a bump
vanishing outside `-𝒞` (`Rd.LipschitzGraph.coneBump`), describes the restrictions of Besov spaces
([chapter][ch-lipschitz-domains], `Rd.LipschitzGraph.rychkovExtension`,
`Rd.LipschitzGraph.exists_besov_extension_iff`). Its local form is bounded in `F^s_{p,q}(V)` by
the local means of `f` on a set, for `1 < p < ∞`, `1 < q ≤ ∞`, `s > 0`
(`Rd.LocalMeansBump.triebelLizorkinNorm_localExtension_le`); with `W^m_p = F^m_{p,2}`
(`Rd.memSobolevW_iff_memTriebelLizorkin`) this gives the
[extension of `W^1_p`][sec-sobolev-extension] and [of `W^m_p`][sec-higher-sobolev-extension] from
bounded Lipschitz domains
(`Rd.BoundedLipschitzDomain.memWeakSobolev_iff_exists_memSobolevW_order`). On a bounded Lipschitz
domain, for `1 ≤ p < ∞` and `1 ≤ q ≤ ∞`, the [trace][sec-boundary-besov-space] maps the Besov
space `B^s_{p,q}(Ω)` of intrinsic differences, `1/p < s < 1 + 1/p`, onto `B^{s-1/p}_{p,q}(Γ)`
with a bounded linear right inverse (`Rd.BoundedLipschitzDomain.besovTrace`,
`Rd.BoundedLipschitzDomain.besovExtend`); since `F^s_{p,p} = B^s_{p,p}`, this is the case `q = p`
of TL-B3. For `p = 2` the trace of `H^s(Ω)` onto `H^{s-1/2}(Γ)`
(`Rd.BoundedLipschitzDomain.sobolevTrace`) is the case `p = q = 2`, and Gagliardo's form
describes `B^t_{p,p}(Γ)` ([section][sec-boundary-slobodeckij],
`Rd.BoundedLipschitzDomain.memBoundaryBesov_iff_boundarySlobodeckijForm_lt_top`). The project has
no Triebel–Lizorkin space on a domain.

[ch-triebel-lizorkin]: https://mario-ullrich.github.io/Lean-FunctionSpaces/ch-triebel-lizorkin.html
[sec-tl-distributions]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-tl-distributions.html
[sec-tl-besov-sandwich]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-tl-besov-sandwich.html
[sec-lp-family-independence]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-lp-family-independence.html
[sec-tl-local-means]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-tl-local-means.html
[sec-tl-ball-means]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-tl-ball-means.html
[sec-tl-atomic]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-tl-atomic.html
[sec-torus-triebel-lizorkin]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-torus-triebel-lizorkin.html
[sec-torus-tl-local-means]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-torus-tl-local-means.html
[ch-lipschitz-domains]: https://mario-ullrich.github.io/Lean-FunctionSpaces/ch-lipschitz-domains.html
[sec-sobolev-extension]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-sobolev-extension.html
[sec-higher-sobolev-extension]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-higher-sobolev-extension.html
[sec-boundary-besov-space]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-boundary-besov-space.html
[sec-boundary-slobodeckij]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-boundary-slobodeckij.html

## Targets

The targets of Part A on `ℝ^d` cover `1 ≤ p < ∞`, `1 ≤ q ≤ ∞`, so they contain the endpoints
`p = 1` or `q = 1`; those on the torus and all of Part B cover `1 < p < ∞`, `1 < q ≤ ∞`.

For `q = p` the targets TL-A2 (b), TL-A3, TL-A4, TL-B1, TL-B2 (b) and TL-B3, also for `p = 1`,
follow from the Besov results of the project, since `L_p(ℓ_p) = ℓ_p(L_p)`
(`Rd.triebelLizorkinNorm_eq_littlewoodPaleyNorm`) and `F^s_{p,p} = B^s_{p,p}`
(`Rd.memTriebelLizorkin_iff_memApprox`): local means
(`Rd.LocalMeansBump.memApprox_bandScheme_iff_localMeans`), moduli
(`Rd.memApprox_bandScheme_iff_modulus`), atoms (`Rd.LocalMeansBump.besov_iff_atomic`), the
extensions from Lipschitz domains (`Rd.LipschitzGraph.exists_besov_extension_iff`,
`Rd.BoundedLipschitzDomain.exists_besov_extension_le`) and the trace
(`Rd.BoundedLipschitzDomain.besovTrace`). The new content of TL-A2 to TL-A4 is therefore
`q ≠ p` with `p = 1` or `q = 1`.

### Part A. The endpoints `p = 1` or `q = 1`, and the torus

At the endpoints the Fefferman–Stein inequality fails in `L_p(ℓ_q)`; it holds for `|g_j|^r` at the
exponents `(p/r, q/r)` for `r < 1`, and Peetre's maximal function brings the blocks to this form.

**TL-A1.** For every `1 ≤ p < ∞`, `1 ≤ q ≤ ∞` and real `s`, the quasi-norms of `F^s_{p,q}` of any
two admissible kernels are equivalent on the tempered distributions on `V` and on `L_p(V)`.
*Source:* Triebel 1983, Section 2.3.2. *Needs:* QB-E1, QB-E2 (the same proof for
`min(p, q) < 1`), `Rd.LPKernel.kernelDistribBlock_eq_sum`; the case `p, q > 1` is
`Rd.LPKernel.memTriebelLizorkinDistr_iff`.
*Route:* Each block of one kernel is a finite sum of Fourier multipliers applied to blocks of the
other; each term is bounded at every point by Peetre's maximal function of a block, and QB-E1
takes the place of the Fefferman–Stein inequality.

**TL-A2.** (a) Let `k_0, k ∈ 𝓢(V)`, `ε > 0` and `R ∈ ℕ` with `|𝓕k_0| > 0` on `{|ξ| < 2ε}`,
`|𝓕k| > 0` on `{ε/2 < |ξ| < 2ε}` and `D^α(𝓕k)(0) = 0` for `|α| ≤ R`, and let
`k_j = 2^(jd) k(2^j ·)` for `j ≥ 1`. For `1 ≤ p < ∞`, `1 ≤ q ≤ ∞`, real `s < R + 1` and every
tempered distribution `u`, `u ∈ F^s_{p,q}` if and only if
`‖ ‖(2^(js) |k_j ⋆ u|)_{j ≥ 0}‖_{ℓ_q} ‖_p < ∞`, with equivalent quasi-norms.
(b) For a bump `g ≥ 0` and every order `L ≥ 1`, the local means kernels `k_0 = m` and
`k = m - m_{1/2}` (so that `k_j = m_{2^j} - m_{2^(j-1)}`) satisfy the hypotheses of (a) with
`R = L - 1` and some `ε > 0`. Hence, for `1 ≤ p < ∞`, `1 ≤ q ≤ ∞` and `0 < s < L`, `f ∈ L_p(V)`
lies in `F^s_{p,q}` if and only if `‖f‖^{g,L}_{F^s_{p,q}} < ∞`, with equivalent quasi-norms.
*Source:* (a) Ullrich 2012, Theorem 2.6; Rychkov 1999b, Theorem BPT. (b) is (a) for the moment
kernels, whose Tauberian conditions the route verifies (Ullrich's Corollary 2.11 treats the
kernels `Δ^N k_0`).
*Needs:* QB-E4 (the same proof for `min(p, q) < 1`), `Rd.feffermanStein`,
`Rd.sum_jacksonCoeff_mul_pow`; the case `p, q > 1` of (b) is
`Rd.LocalMeansBump.memTriebelLizorkin_iff_tlLocalMeans`.
*Route:* For (a), dual kernels from the Tauberian conditions give a reproducing formula, and
Peetre's maximal functions of the `k_j ⋆ u` are bounded by weighted sums of `(M |k_i ⋆ u|^r)^(1/r)`,
`r < 1`, by the argument of Strömberg and Torchinsky, which needs no a priori finiteness (Ullrich
2012, (2.18)); the Fefferman–Stein inequality at `(p/r, q/r)` finishes. For (b), the moments of `m`
vanish in the orders `1, …, L - 1` and are `(-1)^(L+1) L!` and `(-1)^(L+1) L! L(L+1)/2` times those
of `g` in the orders `L` and `L + 1`; those of `k` are `1 - 2^n` times those of `m` in the order
`n`. For real `g` the real part of `𝓕k` involves only the moments of even order, so at `0` it is
`c ∫ ⟨x, ξ⟩^n g(x) dx + O(|ξ|^(n+2))` with `c ≠ 0` and `n` the even one of `L`, `L + 1`; for `g ≥ 0`
this has no zero in a punctured neighbourhood of `0`, `𝓕k_0(0) = 1`, and the verification does
not depend on `p` and `q`.

**TL-A3.** For every `1 ≤ p < ∞`, `1 ≤ q ≤ ∞`, order `L ≥ 1` and `0 < s < L`, `f ∈ L_p(V)` lies
in `F^s_{p,q}` if and only if `‖f‖^L_{F^s_{p,q},Δ} < ∞`, with equivalent quasi-norms.
*Source:* Triebel 1992, Theorem 3.5.3. *Needs:* QB-C1, TL-A2, `Rd.feffermanStein`,
`Rd.LocalMeansBump.tlLocalMeansNorm_le_tlDiffNorm`; the case `p, q > 1` is
`Rd.memTriebelLizorkin_iff_tlDiffNorm_lt_top`.
*Route:* Upper bound: for `|h| ≤ 2^(-j)` a block `ψ_i ⋆ f` with `i ≤ j` has
`|Δ^L_h (ψ_i ⋆ f)| ≤ C 2^((i-j)L)` times its Peetre maximal function, and for `i > j` the averages
over balls of radius `2^(-j)` are at most `C 2^((i-j)a(1-r)) (M |ψ_i ⋆ f|^r)^(1/r)`, writing
`|g| = |g|^r |g|^(1-r)` and bounding `|g|^(1-r)` on the ball by Peetre's maximal function and
QB-C1, a loss below `2^((i-j)s)` for `r < 1` close to `1`. Lower bound: the local
means of a bump `g ≥ 0` of order `L` lie below the ball means at every point, and TL-A2 (b).

**TL-A4.** For every `1 ≤ p < ∞`, `1 ≤ q ≤ ∞`, order `L ≥ 1`, `0 < s < L` and `F ∈ L_p(V)`:
`F ∈ F^s_{p,q}` if and only if `F = ∑_j f_j` in `L_p(V)` with `f_j = ∑_m λ_{j,m} a_{j,m}` almost
everywhere, for smooth atoms `a_{j,m}` of level `j` and order `L` centred at `c_{j,m}`, with a
common radius factor and constant, and `‖λ‖_{f^s_{p,q}} < ∞`. The infimum of `‖λ‖_{f^s_{p,q}}`
over these decompositions is an equivalent quasi-norm.
*Source:* Triebel 2008, Section 1.1.2; Frazier–Jawerth 1990 (atoms with moment conditions).
*Needs:* QB-C1, `Rd.feffermanStein`; the case `p, q > 1` is `Rd.memTriebelLizorkin_iff_atomic`.
*Route:* Synthesis: `|ψ_i ⋆ f_j(x)|` is at most `C 2^(-(i-j)L)` for `i > j` and `C 2^(-(j-i)d)`
for `i ≤ j` times sums `∑_m |λ_{j,m}| (1 + 2^min(i,j) |x - c_{j,m}|)^(-N)`, which the estimate of
Frazier and Jawerth bounds by `C 2^((j-i)_+ d/r) (M(λ_j^r)(x))^(1/r)`; with `d(1/r - 1) < s` the
Fefferman–Stein inequality at `(p/r, q/r)` sums. Analysis: the cell atoms of `η_j ⋆ (k_j ⋆ F)` with
the cell means of `|k_j ⋆ F|` as coefficients, as in the project, bounded as in TL-A3.

**TL-A5.** For every `1 < p < ∞`, `1 < q ≤ ∞`, order `L ≥ 1` and `0 < s < L`, `f ∈ L_p(𝕋^d)` lies
in `F^s_{p,q}(𝕋^d)` if and only if `‖f‖_p + ‖ t ↦ ‖(2^(js) d_j f(t))_j‖_{ℓ_q} ‖_p < ∞`, with the
ball means `d_j f(t) = |B_j|⁻¹ ∫_{B_j} |Δ^L_h f(t)| dh` on `𝕋^d`, and the two quasi-norms are
equivalent.
*Source:* Schmeisser–Triebel 1987, Chapter 3. *Needs:*
`Torus.memPeriodicTriebelLizorkin_iff_tlLocalMeans`, `Torus.higherDiff_comp_quotientProj`,
`Torus.feffermanStein_periodic`, `Rd.LocalMeansBump.ballMeanDiff_le_tsum_maximalFunction`,
`Rd.LocalMeansBump.enorm_localMean_le_ballMeanDiff`.
*Route:* The ball means of `f` are those of its periodic lift `f ∘ π`, so the pointwise bounds of
`ℝ^d` between ball means and local means apply to the lift; the Fefferman–Stein inequality for
periodic lifts integrates them, as for local means on the torus.

**TL-A6.** The cells of level `j` of `𝕋^d` are the `π(P_{j,m})`, `m ∈ {0, …, 2^j - 1}^d`. A
periodic smooth atom of level `j` and order `L` centred at `π(c_{j,m})` is a function `a` on
`𝕋^d` with `a ∘ π = ∑_{k ∈ ℤ^d} b(· + k)` for a smooth atom `b` of level `j` and order `L` on `ℝ^d`
centred at `c_{j,m}`. For every `1 < p < ∞`, `1 < q ≤ ∞`, order `L ≥ 1`, `0 < s < L` and
`f ∈ L_p(𝕋^d)`: `f ∈ F^s_{p,q}(𝕋^d)` if and only if `f = ∑_j f_j` in `L_p(𝕋^d)` with
`f_j = ∑_m λ_{j,m} a_{j,m}` for periodic smooth atoms `a_{j,m}` of level `j` and order `L` centred
at `π(c_{j,m})`, with a common radius factor and constant, and
`‖ t ↦ ‖(2^(js) λ_j(t))_j‖_{ℓ_q} ‖_{L_p(𝕋^d)} < ∞`, where `λ_j(t) = |λ_{j,m}|` on the cell of level
`j` containing `t`.
*Source:* Triebel 2008, Sections 1.1.2 and 1.3. *Needs:*
`Torus.memPeriodicTriebelLizorkin_iff_tlLocalMeans`, `Torus.feffermanStein_periodic`,
`Rd.memTriebelLizorkin_iff_atomic`.
*Route:* The blocks of `f_j` are those of the periodic lift, so the synthesis bounds of `ℝ^d` hold
at every point and the periodic Fefferman–Stein inequality integrates them; the analysis takes the
periodic cell atoms of `η_j ⋆ (k_j ⋆ f)`. The cells of level `j` need the dyadic grid of `ℝ^d`
with indices modulo `2^j`.

*Size of part A:* about 5 000 lines of Lean.

### Part B. Lipschitz domains and traces

**TL-B1.** Let `Ω` be a Lipschitz graph domain with cone `𝒞`, `g` a bump vanishing outside
`-𝒞 ∩ B(0, 1/2)` with kernels `k_j`, `η_j` of order `L`, `1 < p < ∞`, `1 < q ≤ ∞` and
`0 < s < L`. For `f ∈ L_p(V)` these are equivalent: (i) `f` agrees almost everywhere on `Ω` with
some `G ∈ F^s_{p,q}(V)`; (ii) `‖ x ↦ ‖(2^(js) |(k_j ⋆ f)(x)|)_j‖_{ℓ_q} ‖_{L_p(Ω)} < ∞`. Moreover
`Ext f = ∑_j η_j ⋆ (1_Ω (k_j ⋆ f))` is such a `G`, and there is `C < ∞`, independent of `f`, with
`‖Ext f‖_{F^s_{p,q}} ≤ C ‖G‖_{F^s_{p,q}}` for every `G` as in (i).
*Source:* Rychkov 1999a, Theorem 3.2 (the description by local means on `Ω`) and his extension
operator. *Needs:* `Rd.LocalMeansBump.triebelLizorkinNorm_localExtension_le`,
`Rd.LocalMeansBump.tlLocalMeansNorm_le_triebelLizorkinNorm`, `Rd.LipschitzGraph.rychkovExtension`.
*Route:* For `x ∈ Ω` the kernel `k_j` sees only values on `Ω`, so `(k_j ⋆ f)(x) = (k_j ⋆ G)(x)`,
and (ii) is at most the local means quasi-norm of `G`. Conversely the local extension with
`W = Ω` lies in `F^s_{p,q}(V)` with a bound by (ii), and it agrees with `f` on `Ω`, as for Besov
spaces.

**TL-B2.** Let `Ω` be a bounded Lipschitz domain, `1 < p < ∞`, `1 < q ≤ ∞` and `L ≥ 1`. (a) For
every smooth `χ` with bounded derivatives of all orders and every `s > 0`, `G ↦ χ G` is bounded
on `F^s_{p,q}(V)`. (b) For every `0 < s < L` there is a linear operator `Ext` from
`F^s_{p,q}(Ω)` to `F^s_{p,q}(V)`, given by one formula for all such `s`, `p` and `q`, with
`Ext f = f` almost everywhere on `Ω` and `‖Ext f‖_{F^s_{p,q}} ≤ C ‖f‖_{F^s_{p,q}(Ω)}`, where `C` is
independent of `f`.
*Source:* (a) by the route; (b) Rychkov 1999a (bounded Lipschitz domains by a resolution of
unity). *Needs:* TL-B1, `Rd.memTriebelLizorkin_iff_atomic`, `Rd.exists_pasting_le` as the
pattern.
*Route:* (a) The product of `χ` with a smooth atom of order `L > s` is a smooth atom with the
constant multiplied by a bound of the derivatives of `χ`, so the atomic description gives the
bound. (b) Paste the extensions of TL-B1 for the boundary patches and the interior one with a
smooth resolution of unity fixed before `f`, as for Besov spaces
(`Rd.BoundedLipschitzDomain.exists_besov_extension_le`). With `q = 2` and `W^m_p = F^m_{p,2}`
(`Rd.memSobolevW_iff_memTriebelLizorkin`), (b) gives bounded linear extension operators for
`W^m_p(Ω)`, `1 < p < ∞`, of every order `m < L`, one formula for all `m`.

**TL-B3.** Let `Ω` be a bounded Lipschitz domain in `V`, `d ≥ 2`, with boundary `Γ` and surface
measure `σ`, and let `1 < p < ∞`, `1 < q ≤ ∞` and `1/p < s < 1 + 1/p`. (a) For
`f ∈ F^s_{p,q}(Ω)` the traces `Tr_Γ G` of all `G ∈ F^s_{p,q}(V)` that agree with `f` on `Ω` agree
`σ`-almost everywhere, and this trace `Tr f` lies in `B^{s-1/p}_{p,p}(Γ)`. (b) `Tr` is a bounded
linear operator from `F^s_{p,q}(Ω)` onto `B^{s-1/p}_{p,p}(Γ)` with a bounded linear right inverse.
*Source:* Schneider–Vybíral 2013, Corollary 4.12 (numbering of arXiv:1201.2280; all
`0 < p < ∞`, `0 < q ≤ ∞`); Mayboroda 2005, Theorem 1.1.3 (ii) and its proof in Section 4.2.1,
with the right inverse; on hyperplanes, Triebel 1983, Section 2.7.2. *Needs:* TL-B2,
`Rd.BoundedLipschitzDomain.besovTrace`, `Rd.BoundedLipschitzDomain.besovExtend`,
`Rd.BoundedLipschitzDomain.besovExtendLp`, `Rd.memTriebelLizorkin_iff_memApprox`,
`Rd.memTriebelLizorkin_iff_atomic`, `Rd.LocalMeansBump.besov_iff_atomic`. The first claim of (a)
is `Rd.BoundedLipschitzDomain.besovTrace_ae` through `F^s_{p,q}(V) ⊆ B^s_{p,max(p,q)}(V)`; the new
content is the trace space `B^{s-1/p}_{p,p}(Γ)` for `q ≠ p`.
*Route:* For `q ≤ p`, `F^s_{p,q}(V) ⊆ B^s_{p,p}(V)` and the Besov trace applies. For `q > p`, the
atoms of a decomposition of `G` whose supports meet `Γ` have coefficients in `f^s_{p,p}` with a
bound by `‖G‖_{F^s_{p,q}}`, since parts of their cells at distance comparable to the side from `Γ`
have bounded overlap and fill a fixed fraction of the cells (Frazier–Jawerth 1990,
Proposition 2.7); their sum lies in `B^s_{p,p}(V)` and has the trace of `G`. The right inverse is
the Besov extension for `q = p`, which maps into `F^s_{p,q}(V)` for `q ≥ p` by the Besov sandwich,
and for `q < p` since its atoms of level `j` are smooth atoms in layers of width `≍ 2^(-j)` along
`Γ`, whose coefficients have an `f^s_{p,q}` quasi-norm bounded by their `b^{s-1/p}_{p,p}`
quasi-norm on `Γ` for every `q`; the derivative bounds of these extended atoms, which the project
proves only as difference bounds, are part of the target.

**TL-B4.** Let `Ω`, `Γ` and `σ` be as in TL-B3 and `1 < p < ∞`, and let `W^1_p(Ω)` consist of the
`f ∈ L_p(Ω)` with weak first derivatives in `L_p(Ω)`. The trace of TL-B3 with `s = 1` is a
bounded linear operator from `W^1_p(Ω)` onto the space of the `g ∈ L_p(Γ)` with
`∫_Γ ∫_Γ |g(x) - g(y)|^p / |x - y|^(d+p-2) dσ(x) dσ(y) < ∞`, which is `B^{1-1/p}_{p,p}(Γ)`, and it
has a bounded linear right inverse.
*Source:* Gagliardo 1957. *Needs:* TL-B3 with `s = 1` and `q = 2`,
`Rd.memSobolevW_iff_memTriebelLizorkin`,
`Rd.BoundedLipschitzDomain.memWeakSobolev_iff_exists_memSobolevW_order`,
`Rd.BoundedLipschitzDomain.sobolevExtensionL`,
`Rd.BoundedLipschitzDomain.memBoundaryBesov_iff_boundarySlobodeckijForm_lt_top`; the case `p = 2`
is `Rd.BoundedLipschitzDomain.sobolevTrace` with `s = 1`.
*Route:* `W^1_p(Ω)` is the space of the restrictions of `W^1_p(V) = F^1_{p,2}(V)`, with equivalent
norms by the extension operator, so TL-B3 applies; Gagliardo's form describes `B^t_{p,p}(Γ)` for
`0 < t < 1`. For `p ≥ 2` the bound of the trace, and for `p ≤ 2` the right inverse, follow from
the Besov sandwich alone; the other halves are the cases `q > p` and `q < p` of TL-B3.

*Size of part B:* about 4 500 lines of Lean.

## Order

* Part A starts with QB-C1 and QB-E1 of [the quasi-Banach range](quasi-banach-range.md), which
  hold for every `0 < p < ∞` and are counted there. Then TL-A1; TL-A2 before TL-A3; TL-A4 needs
  only QB-C1.
* TL-A1 and TL-A2 (a) are QB-E2 and QB-E4 for `p, q ≥ 1`, with the same proofs; whichever comes
  first is best done for all `0 < p < ∞`, `0 < q ≤ ∞`. The shared proof, above all the estimate of
  Strömberg and Torchinsky, is counted in the quasi-Banach roadmap.
* TL-A5 and TL-A6 on the torus need only the project; TL-A6 needs the dyadic grid with periodic
  indices.
* Part B needs only the project: TL-B1, TL-B2, TL-B3, TL-B4 in this order.
* TL-B1 and TL-A5 come next: they are the smallest and reuse the most.

Altogether about 9 500 lines of Lean.

## Beyond this roadmap

* `min(p, q) < 1`: Part E of [the quasi-Banach range](quasi-banach-range.md) (QB-E1 to QB-E4);
  ball means and atoms of `F^s_{p,q}(ℝ^d)`, and `F^s_{p,q}` on `𝕋^d` and on domains, with
  `min(p, q) < 1`, are listed there as further goals.
* The endpoints `p = 1` or `q = 1` on the torus, by Part A applied to periodic lifts.
* Part B for `p = 1` or `q = 1`: Rychkov's pairs of kernels supported in `-𝒞` with all moments
  vanishing (Rychkov 1999a, Theorem 4.1) and his description by Peetre's maximal functions on `Ω`
  (Theorem 2.3).
* Intrinsic descriptions of `F^s_{p,q}(Ω)` by differences inside `Ω`.
* Traces for `s ≥ 1 + 1/p`, and the kernel of the trace on `F^s_{p,q}(Ω)`.
* The trace of `W^1_1(Ω)` onto `L_1(Γ)` (Gagliardo 1957), and the spaces `F^s_{∞,q}`.
* Triebel–Lizorkin spaces on manifolds (also under "Beyond" in [manifolds](manifolds.md)).

## Related work

* Tau Ceti, [ClassicalApproximationSpaces][tc-ca]: CA-B01 (the vector-valued maximal inequality),
  CA-B03 (Peetre's maximal function, scalar and vector-valued, for every `0 < p < ∞`,
  `0 < q ≤ ∞`) and CA-B04 (Fourier multipliers on spectrally localised sequences in `L_p(ℓ_q)`) are
  the tools of TL-A1; CA-B07 carries them to the torus. That roadmap has Besov but no
  Triebel–Lizorkin spaces.
* Tau Ceti, [PDE][tc-pde]: §1.6 builds the trace `W^{1,p}(Ω) → L_p(∂Ω)` on bounded Lipschitz
  domains for `1 ≤ p < ∞`, with kernel `W^{1,p}_0(Ω)`, and an extension operator for every
  `1 ≤ p ≤ ∞`; TL-B4 identifies the range of the trace for `1 < p < ∞`.
* Tau Ceti, [BoundaryIntegralEquationsAndBoundaryElements][tc-bie]: §1.2 and §1.3 identify the
  trace space of `H^1(Ω)` with the Slobodeckij space of order one half, the case `p = 2` of TL-B4.
* Mathlib at `v4.36.0` has no maximal functions, Littlewood–Paley blocks, Triebel–Lizorkin spaces
  or traces on Lipschitz domains.

[tc-ca]: https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/ClassicalApproximationSpaces
[tc-pde]: https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/PDE
[tc-bie]: https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/BoundaryIntegralEquationsAndBoundaryElements

## References

* M. Frazier, B. Jawerth, *A discrete transform and decompositions of distribution spaces*,
  J. Funct. Anal. **93** (1990), 34–170, doi:10.1016/0022-1236(90)90137-A.
* E. Gagliardo, *Caratterizzazioni delle tracce sulla frontiera relative ad alcune classi di
  funzioni in n variabili*, Rend. Sem. Mat. Univ. Padova **27** (1957), 284–305,
  [Numdam](https://www.numdam.org/item/RSMUP_1957__27__284_0/).
* S. Mayboroda, *The Poisson Problem on Lipschitz Domains*, PhD thesis, University of
  Missouri-Columbia, 2005.
* V. S. Rychkov (1999a), *On restrictions and extensions of the Besov and Triebel–Lizorkin spaces
  with respect to Lipschitz domains*, J. London Math. Soc. (2) **60** (1999), 237–257,
  doi:10.1112/S0024610799007723.
* V. S. Rychkov (1999b), *On a theorem of Bui, Paluszyński and Taibleson* (in Russian), Trudy Mat.
  Inst. Steklova **227** (1999), 286–298; English transl. in Proc. Steklov Inst. Math. **227**
  (1999), 280–292.
* H.-J. Schmeisser, H. Triebel, *Topics in Fourier Analysis and Function Spaces*, Wiley, 1987.
* C. Schneider, J. Vybíral, *Non-smooth atomic decompositions, traces on Lipschitz domains, and
  pointwise multipliers in function spaces*, J. Funct. Anal. **264** (2013), 1197–1237,
  doi:10.1016/j.jfa.2012.12.005, [arXiv:1201.2280](https://arxiv.org/abs/1201.2280).
* H. Triebel, *Theory of Function Spaces*, Birkhäuser, 1983, doi:10.1007/978-3-0346-0416-1.
* H. Triebel, *Theory of Function Spaces II*, Birkhäuser, 1992, doi:10.1007/978-3-0346-0419-2.
* H. Triebel, *Function Spaces and Wavelets on Domains*, EMS Tracts in Mathematics **7**, European
  Mathematical Society, 2008, doi:10.4171/019.
* T. Ullrich, *Continuous characterizations of Besov–Lizorkin–Triebel spaces and new
  interpretations as coorbits*, J. Funct. Spaces Appl. **2012** (2012), Art. ID 163213,
  doi:10.1155/2012/163213.
