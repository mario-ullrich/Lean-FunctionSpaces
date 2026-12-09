# Sobolev spaces

**Summary.** The project proves Sobolev's embedding `W^m_p ↪ L_r` and Jawerth's embedding
`F^{s₀}_{p₀,∞} ↪ F^{s₁}_{p₁,q}` on `ℝ^n` directly from Littlewood–Paley blocks, and Mihlin's
multiplier theorem for symbols of order `0`, smooth at the origin. This roadmap adds the classical
tools around these results. Part A proves the sharp embeddings between Besov and Triebel–Lizorkin
spaces of Jawerth and Franke, `F^{s₀}_{p₀,q} ↪ B^{s₁}_{p₁,p₀}` and `B^{s₀}_{p₀,p₁} ↪ F^{s₁}_{p₁,q}`.
In the approximation view, the first says that for `s₁ > 0` every `f ∈ F^{s₀}_{p₀,∞}` lies in the
approximation space `A^{s₁}_{p₀}` of band-limited approximation in `L_{p₁}`. Part B treats Riesz
potentials: Hedberg's pointwise inequality, the Hardy–Littlewood–Sobolev theorem and exponential
integrability at the critical exponent. Part C derives Trudinger's inequality for `W^1_n` with every
constant below Moser's threshold. Part D extends Mihlin's theorem to symbols with finitely many
derivatives, smooth only away from the origin, with the Riesz transforms as the main example.

## Setting and notation

Throughout, `V` is a finite-dimensional real inner product space of dimension `n ≥ 1`, such as
`ℝ^n`, with Lebesgue measure `|·|`; `|B_1|` is the volume of the unit ball and `ω_{n-1} = n |B_1|`
the area of the unit sphere. Mathlib's Fourier transform is `𝓕f(ξ) = ∫ e^(-2πi⟨x, ξ⟩) f(x) dx`.

* **Blocks and quasi-norms.** `ψ_j ⋆ f`, `j ∈ ℕ`, are the Littlewood–Paley blocks of the project.
  For `1 ≤ p < ∞`, `s ∈ ℝ`, `1 ≤ q ≤ ∞` and `f ∈ L_p(V)`,
  `‖f‖_{B^s_{p,q}} = ‖(2^(js) ‖ψ_j ⋆ f‖_p)_j‖_{ℓ_q}` and
  `‖f‖_{F^s_{p,q}} = ‖ x ↦ ‖(2^(js) |ψ_j ⋆ f(x)|)_j‖_{ℓ_q} ‖_p`; `B^s_{p,q}` and `F^s_{p,q}` consist
  of the `f ∈ L_p(V)` where these are finite. For `s > 0`, `B^s_{p,q}` is the approximation space
  `A^s_q` of the band-limited functions in `L_p(V)` (`Rd.memApprox_bandScheme_iff`).
* **Sobolev and Bessel potential spaces.** For an orthonormal basis `(e_k)` of `V`, `∂_k f` is the
  weak derivative along `e_k`, `|∇f| = (∑_k |∂_k f|²)^(1/2)` and `‖∇f‖_p = ‖ |∇f| ‖_p`. `W^m_p(V)`
  consists of the `f ∈ L_p(V)` whose weak derivatives up to order `m` lie in `L_p(V)`, and
  `H^{s,p}(V)` is Mathlib's Bessel potential space of the tempered distributions `u` with
  `𝓕⁻¹((1 + ‖ξ‖²)^(s/2) 𝓕u) ∈ L_p(V)`.
* **Maximal function and rearrangement.** `M g(x) = sup_{r > 0} |B(0, r)|⁻¹ ∫_{B(x, r)} g` for
  measurable `g ≥ 0`. On a measure space `(X, μ)` the decreasing rearrangement of a measurable
  `f : X → [0, ∞]` is `f*(t) = inf {λ ≥ 0 : μ{f > λ} ≤ t}` for `t > 0`, and
  `f**(t) = t⁻¹ ∫_0^t f*`, as in the [interpolation](interpolation.md) roadmap.
* **Riesz potentials.** For `0 < α < n` and measurable `g ≥ 0`,
  `I_α g(x) = ∫ ‖x - y‖^(α-n) g(y) dy ∈ [0, ∞]`. This is Hedberg's convention, without the
  normalising constant of Stein's `I_α`.
* **Fourier multipliers.** For a bounded measurable `m : V → ℂ`, `T_m f = 𝓕⁻¹(m 𝓕f)` on `L_2(V)`.
  A function `m` that is `N` times continuously differentiable on `V ∖ {0}` satisfies Mihlin's
  condition of order `N` with constant `A` if `‖D^k m(ξ)‖ ≤ A ‖ξ‖^(-k)` for all `k ≤ N` and `ξ ≠ 0`.
  The Riesz transforms are `R_k = T_{m_k}` with `m_k(ξ) = -i ⟨ξ, e_k⟩ / ‖ξ‖`.

## What the project has

The chapter [Sobolev spaces on `ℝ^d`][ch-sobolev-rd] proves the critical embedding
`F^{n(1/p₀-1/p₁)}_{p₀,q} ↪ L_{p₁}` for `1 ≤ p₀ < p₁ < ∞` and Jawerth's embedding
`F^{s₀}_{p₀,∞} ↪ F^{s₁}_{p₁,q}` for `s₀ - s₁ = n(1/p₀ - 1/p₁)`, `s₁ ≥ 0`, with the targets
`L_{p₁}` and `F^{s₁}_{p₁,q}`, by an interpolation inequality of Brezis–Mironescu in place of
rearrangements (`Rd.exists_memLp_ae_eq_of_triebelLizorkinNorm_lt_top`,
`Rd.exists_triebelLizorkinNorm_le_of_nikolskiiExponent`, [section][sec-critical-sobolev-embedding]).
With `W^m_p = F^m_{p,2}` for `1 < p < ∞` (`Rd.memSobolevW_iff_memTriebelLizorkin`) this gives
Sobolev's inequality `W^m_p ↪ L_r`, `1/r = 1/p - m/n`
(`Rd.exists_memLp_ae_eq_of_memSobolevW_of_eq`); Mathlib's Gagliardo–Nirenberg–Sobolev inequality
adds `p = 1` (`Rd.exists_memLp_ae_eq_of_memSobolevW_one`,
[section][sec-gagliardo-nirenberg-sobolev]), and `H^{s,p} ↪ L_r` holds for `1 < p ≤ r < ∞` and
`s ≥ n(1/p - 1/r)` (`Rd.exists_memLp_eq_of_memSobolev_bessel`,
[section][sec-bessel-potential-embedding]). With `B^s_{p,min(p,q)} ⊆ F^s_{p,q} ⊆ B^s_{p,max(p,q)}`
for `s > 0` (`Rd.memTriebelLizorkin_of_memApprox`, `Rd.memApprox_of_memTriebelLizorkin`), Jawerth's
embedding gives `F^{s₀}_{p₀,∞} ⊆ B^{s₁}_{p₁,p₁}` for `s₁ > 0` and `B^{s₀}_{p₀,p₀} ⊆ F^{s₁}_{p₁,q}`,
and the critical embedding gives `B^{n(1/p-1/r)}_{p,q} ⊆ L_r` for `q ≤ p`; part A replaces the fine
indices `p₁` and `p₀` by the sharp ones, `p₀` and `p₁`. None of these proofs uses Riesz potentials,
and the project has no decreasing rearrangement of functions: `decreasingRearrangement` rearranges
sequences, and the distribution function `MeasureTheory.distribution`, mirrored from the Carleson
project, is where the rearrangement of the interpolation roadmap starts.

The chapter [Maximal functions][ch-maximal-functions] has the maximal theorem with an explicit
constant (`Rd.eLpNorm_maximalFunction_le`), the weighted weak type `(1,1)`
(`Rd.setLIntegral_maximalFunction_gt_le`), means over balls
(`Rd.setLIntegral_ball_le_mul_maximalFunction`), convolutions with kernels of Peetre type below the
maximal function (`Rd.lintegral_mul_le_maximalFunction_of_one_add_norm`), and the Fefferman–Stein
inequality.

The chapter [Fourier multipliers][ch-fourier-multipliers] shows that a symbol of order `σ`
(`Rd.HasSymbolGrowth`, Hörmander's class `S^σ_{1,0}`) maps `F^s_{p,q}` into `F^{s-σ}_{p,q}`
(`Rd.exists_triebelLizorkinNormDistr_fourierMultiplier_le`, [section][sec-tl-multipliers]); with
`L_p = F^0_{p,2}` (`Rd.enorm_le_triebelLizorkinNorm_zero_two`) this is Mihlin's theorem for symbols
of order `0` (`Rd.exists_fourierMultiplier_eq_of_hasSymbolGrowth`, the operator `Rd.symbolLp`,
[section][sec-mihlin-multipliers]). These symbols are smooth at the origin. The symbols `m_k` of the
Riesz transforms are not, so they lie outside this class and are not functions of temperate growth
in Mathlib's sense (smooth with polynomially bounded derivatives), which Mathlib's Fourier
multipliers on tempered distributions require. The vector-valued Calderón–Zygmund theory
behind the [square function theorem][sec-square-function] works for every family of kernels with
bounded Fourier overlap and a Hörmander condition (`Rd.IsCZFamily`,
`Rd.IsCZFamily.eLpNorm_sum_conv_le`), Schwartz or not. On a bounded Lipschitz domain, `W^1_p`
has a bounded linear extension operator (`Rd.BoundedLipschitzDomain.sobolevExtensionL`,
[section][sec-reflection-extension]).

[ch-sobolev-rd]: https://mario-ullrich.github.io/Lean-FunctionSpaces/ch-sobolev-rd.html
[sec-critical-sobolev-embedding]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-critical-sobolev-embedding.html
[sec-gagliardo-nirenberg-sobolev]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-gagliardo-nirenberg-sobolev.html
[sec-bessel-potential-embedding]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-bessel-potential-embedding.html
[ch-maximal-functions]: https://mario-ullrich.github.io/Lean-FunctionSpaces/ch-maximal-functions.html
[ch-fourier-multipliers]: https://mario-ullrich.github.io/Lean-FunctionSpaces/ch-fourier-multipliers.html
[sec-tl-multipliers]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-tl-multipliers.html
[sec-mihlin-multipliers]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-mihlin-multipliers.html
[sec-square-function]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-square-function.html
[sec-reflection-extension]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-reflection-extension.html

## Targets

### Part A. Embeddings between Besov and Triebel–Lizorkin spaces

Part A uses the decreasing rearrangement `f*` and its mean `f**` through facts of the
[interpolation](interpolation.md) roadmap. IN-A1 gives `|{f* > λ}| = μ{f > λ}`, hence
`‖f*‖_{L_p(0,∞)} = ‖f‖_p`, the level-set fact `μ(E ∩ {f ≤ f*(t)}) > 0` whenever `μ(E) > t > 0`, and
Hardy's inequality `‖f**‖_{L_r(0,∞)} ≤ r/(r - 1) ‖f*‖_{L_r(0,∞)}` for `1 < r < ∞`; IN-A2 is the
Hardy–Littlewood inequality `∫ f g dμ ≤ ∫_0^∞ f* g*` on σ-finite measure spaces.

**SO-A1.** (Jawerth's embedding.) Let `1 < p₀ < p₁ < ∞`, `s₁ ≥ 0` and
`s₀ - s₁ = n(1/p₀ - 1/p₁)`. There is `C < ∞` such that every `f ∈ L_{p₀}(V)` with
`‖f‖_{F^{s₀}_{p₀,∞}} < ∞` agrees almost everywhere with some `g ∈ L_{p₁}(V)` with
`‖g‖_{B^{s₁}_{p₁,p₀}} ≤ C ‖f‖_{F^{s₀}_{p₀,∞}}`. Hence `F^{s₀}_{p₀,q} ⊆ B^{s₁}_{p₁,p₀}` for every
`1 ≤ q ≤ ∞`.
*Source:* Jawerth 1977, Theorem 2.1 (iii), for the homogeneous spaces; Vybíral 2008, Theorem 0.2
(i); Seeger–Trebels 2019, Theorem 5.2. *Needs:* IN-A1,
`Rd.exists_memLp_ae_eq_of_triebelLizorkinNorm_lt_top`, `Rd.conv_dilatedBandKernel_blockFun`,
`Rd.eLpNorm_maximalFunction_le`, `Rd.lintegral_mul_le_maximalFunction_of_one_add_norm`.
*Route:* With `G = sup_k 2^(ks₀) |ψ_k ⋆ f|` and `H = M G`, the identity
`ψ_j ⋆ f = Θ_j ⋆ (ψ_j ⋆ f)` with the dilated band-limiting kernel `Θ_j` of the project gives
`2^(js₀) |ψ_j ⋆ f(x)| ≤ C H(z)` for `‖x - z‖ ≤ 2^(-j)`; since the ball `B(x, 2^(-j))` contains
points `z` with `H(z) ≤ H*(c 2^(-jn))` for `c < |B_1|`, this is `≤ C min(H(x), H*(c 2^(-jn)))`.
Integrated in the power `p₁`, raised to `p₀/p₁` and summed over the levels with the weights
`2^(-jn(1 - p₀/p₁))`, these bounds give at most `C ∫ H^{p₀}` by equimeasurability, and the maximal
theorem finishes: the proof of Seeger–Trebels with balls in place of dyadic cubes and the
Hardy–Littlewood maximal function in place of Peetre's.

**SO-A2.** (Franke's embedding.) Let `1 < p₀ < p₁ < ∞`, `s₁ ≥ 0` and
`s₀ - s₁ = n(1/p₀ - 1/p₁)`. There is `C < ∞` such that every `f ∈ L_{p₀}(V)` with
`‖f‖_{B^{s₀}_{p₀,p₁}} < ∞` agrees almost everywhere with some `g ∈ L_{p₁}(V)` with
`‖g‖_{F^{s₁}_{p₁,q}} ≤ C ‖f‖_{B^{s₀}_{p₀,p₁}}` for every `1 ≤ q ≤ ∞`. Hence
`B^{s₀}_{p₀,p₁} ⊆ F^{s₁}_{p₁,q}`.
*Source:* Franke 1986; Vybíral 2008, Theorem 0.2 (ii); Seeger–Trebels 2019, Theorem 5.3.
*Needs:* IN-A1, IN-A2, `Rd.conv_dilatedBandKernel_blockFun`, `Rd.eLpNorm_maximalFunction_le`,
`Rd.lintegral_mul_le_maximalFunction_of_one_add_norm`.
*Route:* It suffices to take `q = 1`. Bound `2^(js₁) |ψ_j ⋆ f|` by functions `h_j` constant on the
dyadic cubes of side `2^(-j)`, with value `C 2^(js₁)` times the infimum over the cube of
`M(ψ_j ⋆ f)`; pair `∑_j h_j` with `g ∈ L_{p₁/(p₁-1)}` and use the Hardy–Littlewood inequality
level by level, Hölder's inequality over the levels and Hardy's inequality for `g**`
(Seeger–Trebels, proof of Theorem 5.3; Vybíral, proof of Theorem 2.2). The representative in
`L_{p₁}` comes from the case `s₁ = 0` and the almost everywhere convergence of the blocks, as in the
critical embedding.

**SO-A3.** Let `1 < p < r < ∞` and `α = n(1/p - 1/r)`. (a) For every integer `m ≥ α`, every
`f ∈ W^m_p(V)` agrees almost everywhere with some `g ∈ L_r(V)` with `‖g‖_{B^{m-α}_{r,p}} < ∞`; for
every real `s ≥ α` the same holds for the elements of `H^{s,p}(V)`, which are `L_p` functions, with
`B^{s-α}_{r,p}`. (b) For every real `s ≥ α`, every `f ∈ L_p(V)` with `‖f‖_{B^s_{p,r}} < ∞` agrees
almost everywhere with a function `g ∈ L_r(V)` that lies in `H^{s-α,r}(V)`. In particular
`B^α_{p,r} ⊆ L_r`, with `‖g‖_r ≤ C ‖f‖_{B^α_{p,r}}` for one `C < ∞`.
*Source:* Vybíral 2008, Theorem 0.2, with `W^m_p = F^m_{p,2}`, `H^{s,p} = F^s_{p,2}` and
`L_r = F^0_{r,2}`. *Needs:* SO-A1, SO-A2, `Rd.memSobolevW_iff_memTriebelLizorkin`,
`Rd.exists_memTriebelLizorkin_of_besselPotential_eq`,
`Rd.memTriebelLizorkin_iff_memSobolev_bessel`, `Rd.enorm_le_triebelLizorkinNorm_zero_two`.
*Route:* SO-A1 with `p₀ = p`, `p₁ = r` and `F^s_{p,2} ⊆ F^s_{p,∞}` gives (a); SO-A2 with `q = 2`
gives (b).

*Size of part A:* about 1 500 lines of Lean.

### Part B. Riesz potentials

**SO-B1.** (Hedberg's inequality.) Let `0 < α < n` and `1 ≤ p < n/α`. There is `C < ∞` such that
for every measurable `g : V → [0, ∞]` with `‖g‖_p < ∞`, every `x ∈ V` and every `δ > 0`,
`∫_{B(x,δ)} ‖x - y‖^(α-n) g(y) dy ≤ C δ^α M g(x)` and
`I_α g(x) ≤ C (M g(x))^(1 - αp/n) ‖g‖_p^(αp/n)`.
*Source:* Hedberg 1972, Lemma (a) and inequality (3). *Needs:*
`Rd.setLIntegral_ball_le_mul_maximalFunction`.
*Route:* Dyadic shells around `x` give the first bound. Outside `B(x, δ)`, Hölder's inequality on
the same shells gives a geometric series, convergent since `αp < n`, with sum
`C δ^(α - n/p) ‖g‖_p`; take `δ = (M g(x) / ‖g‖_p)^(-p/n)`, and treat `M g(x) ∈ {0, ∞}` separately.

**SO-B2.** (Hardy–Littlewood–Sobolev.) Let `0 < α < n`. (a) For `1 < p < n/α` and
`1/q = 1/p - α/n` there is `C < ∞` with `‖I_α g‖_q ≤ C ‖g‖_p` for every measurable `g ≥ 0`.
(b) For `q = n/(n - α)` there is `C < ∞` with `λ^q |{I_α g > λ}| ≤ C ‖g‖_1^q` for every measurable
`g ≥ 0` and every `λ > 0`.
*Source:* Hedberg 1972, Theorem 1 and inequality (3), for (a); Stein 1970, Chapter V, §1.2, for
(a) and (b). *Needs:* SO-B1,
`Rd.eLpNorm_maximalFunction_le`, `Rd.setLIntegral_maximalFunction_gt_le`.
*Route:* (a) Raise SO-B1 to the power `q`: `(1 - αp/n) q = p`, and the maximal theorem bounds
`∫ (M g)^p`. (b) SO-B1 with `p = 1` and the weak type `(1,1)` of `M`.

**SO-B3.** (Exponential integrability.) Let `0 < α < n` with `p = n/α > 1`, `p' = p/(p - 1)` and
`β < n/ω_{n-1}`. There is `A < ∞` such that for every ball `B ⊆ V` of diameter `R` and every
measurable `g ≥ 0` with `g = 0` outside `B` and `0 < ‖g‖_p < ∞`,
`∫_B exp(β (I_α g(x) / ‖g‖_p)^{p'}) dx ≤ A R^n`.
*Source:* Hedberg 1972, Theorem 2 and the remark after it. *Needs:* SO-B1,
`MeasureTheory.integral_fun_norm_addHaar`, `Rd.eLpNorm_maximalFunction_le`.
*Route:* For `x ∈ B` and `0 < δ ≤ R`, Hölder's inequality with the radial integral
`∫_{δ < ‖y‖ < R} ‖y‖^(-n) dy = ω_{n-1} log(R/δ)` bounds the part of `I_α g(x)` outside `B(x, δ)` by
`(ω_{n-1} log(R/δ))^{1/p'} ‖g‖_p`. With `δ^α = min(ε ‖g‖_p / (C M g(x)), R^α)` and SO-B1 this gives
`exp((n/ω_{n-1}) (I_α g(x)/‖g‖_p - ε)_+^{p'}) ≤ max(1, C' ε^(-p) R^n (M g(x)/‖g‖_p)^p)`, and the
maximal theorem integrates the right side over `B`; for `β < n/ω_{n-1}` choose `ε` small.

*Size of part B:* about 1 000 lines of Lean.

### Part C. Trudinger's inequality

**SO-C1.** Let `n ≥ 2` and `f ∈ L_1(V)` vanish outside a bounded set, with weak derivatives
`∂_k f ∈ L_1(V)` along an orthonormal basis. Then `|f(x)| ≤ ω_{n-1}⁻¹ I_1 |∇f|(x)` for almost
every `x ∈ V`.
*Source:* Trudinger 1967, inequality (10). *Needs:* `Rd.HasWeakLineDeriv`,
`Rd.exists_tendsto_contDiff_of_hasWeakLineDeriv`, `MeasureTheory.Measure.toSphere`.
*Route:* For `f` of class `C^1` with compact support, `f(x) = -∫_0^∞ ⟨∇f(x + rθ), θ⟩ dr` for every
unit vector `θ`; averaging over the unit sphere is Mathlib's polar decomposition of Lebesgue
measure. Mollify, and pass to an almost everywhere convergent subsequence; `I_1` maps `L_1`
functions with support in a fixed ball continuously into `L_1` of every ball.

**SO-C2.** (Trudinger's inequality.) Let `n ≥ 2` and `β < n ω_{n-1}^(1/(n-1))`, Moser's threshold.
(a) There is `A < ∞` such that for every ball `B ⊆ V` of diameter `R` and every `f ∈ W^1_n(V)` with
`f = 0` almost everywhere outside `B` and `f ≠ 0`,
`∫_B exp(β (|f(x)| / ‖∇f‖_n)^{n/(n-1)}) dx ≤ A R^n`.
(b) For every `f ∈ W^1_n(V)`, every bounded measurable `K ⊆ V` and every `γ > 0`,
`∫_K exp(γ |f|^{n/(n-1)}) < ∞`.
*Source:* Hedberg 1972, the remark after Theorem 2, for (a); Trudinger 1967, Theorem 2, and Moser
1971, §1, for (b). *Needs:* SO-B3, SO-C1, `Rd.realCutoff`.
*Route:* (a) By SO-C1, `|f| / ‖∇f‖_n ≤ ω_{n-1}⁻¹ I_1 h / ‖h‖_n` with `h = |∇f|`, which vanishes
outside `B`, and SO-B3 with `α = 1`, `p = n` applies since `β ω_{n-1}^(-n/(n-1)) < n/ω_{n-1}`.
(b) Multiply `f` by a cut-off equal to `1` on `K`, split the product into a mollified part, smooth
with compact support, and a remainder with small `‖∇·‖_n`, and apply (a) to the remainder, with the
convexity of `t ↦ t^{n/(n-1)}`.

**SO-C3.** Let `n ≥ 2` and `Ω ⊆ V` a bounded Lipschitz domain. There are `β > 0` and `A < ∞` such
that every `f ∈ W^1_n(Ω)` with `f ≠ 0` satisfies
`∫_Ω exp(β (|f(x)| / ‖f‖_{W^1_n(Ω)})^{n/(n-1)}) dx ≤ A`, where
`‖f‖_{W^1_n(Ω)} = ‖f‖_{L_n(Ω)} + ‖∇f‖_{L_n(Ω)}`.
*Source:* Trudinger 1967, Theorem 2, for bounded domains with the cone condition, which bounded
Lipschitz domains satisfy. *Needs:* SO-C2,
`Rd.BoundedLipschitzDomain.sobolevExtensionL`.
*Route:* Extend `f` by the bounded linear extension operator, multiply by a smooth cut-off equal to
`1` on the closure of `Ω` that vanishes outside a fixed ball, and apply SO-C2 (a).

*Size of part C:* about 1 000 lines of Lean.

### Part D. Mihlin multipliers with finitely many derivatives

**SO-D1.** (Mihlin–Hörmander.) Let `1 < p < ∞` and `N = ⌊n/2⌋ + 1`. There is `C < ∞` such that for
every `A ≥ 0` and every `m : V → ℂ` that satisfies Mihlin's condition of order `N` with constant
`A`, `‖T_m f‖_p ≤ C A ‖f‖_p` for every `f ∈ L_2(V) ∩ L_p(V)`. Hence `T_m` extends to a bounded
operator on `L_p(V)`.
*Source:* Mihlin 1956; Hörmander 1960, Theorem 2.5; Grafakos 2014, Theorem 6.2.7. *Needs:*
`Rd.IsCZFamily`, `Rd.IsCZFamily.eLpNorm_sum_conv_le`; the symbols of order `0` are the case
`Rd.exists_fourierMultiplier_eq_of_hasSymbolGrowth`.
*Route:* Cut `m` into the pieces `m χ(2^(-j) ·)`, `j ∈ ℤ`, of a smooth partition of unity of
`V ∖ {0}` by annuli, and write `T_m f = ∑_j θ_j ⋆ (η_j ⋆ f)` with the kernels `θ_j` of the pieces
and reproducing blocks `η_j`, `𝓕η_j = 1` on the support of the `j`-th piece, each split into
`j ≥ 0` and `j < 0` to be indexed by `ℕ`. Weighted Plancherel bounds with `N > n/2` derivatives
make `(θ_j)` a Calderón–Zygmund family with overlap at most `C A²` and Hörmander constant at most
`C A`, the same theory bounds the square function of `(η_j ⋆ f)` by `C ‖f‖_p`, and so the partial
sums are bounded on `L_p(V)` uniformly; they converge to `T_m f` in `L_2(V)`, and Fatou's lemma
passes the bound to the limit.

**SO-D2.** (Riesz transforms.) Let `(e_k)` be an orthonormal basis of `V` and `1 < p < ∞`. (a) Each
`R_k` extends to a bounded operator on `L_p(V)`, and `∑_k R_k R_k f = -f` for every `f ∈ L_p(V)`.
(b) There is `C < ∞` with `‖∂_j ∂_k f‖_p ≤ C ‖Δf‖_p` for every `f ∈ W^2_p(V)` and all `j, k`, where
`Δf = ∑_k ∂_k ∂_k f`; in fact `∂_j ∂_k f = -R_j R_k Δf`.
*Source:* Grafakos 2014, Proposition 5.1.17 (the identity for Schwartz functions); Stein 1970,
Chapter III, §1. *Needs:* SO-D1, `Rd.memSobolevW_iff_memSobolev_bessel`.
*Route:* `m_k` is smooth on `V ∖ {0}` and homogeneous of degree `0`, so scaling gives Mihlin's
condition of every order, and `∑_k m_k² = -1`. For (b), the identity holds for Schwartz functions,
and passes to `W^2_p(V) = H^{2,p}(V)` by duality, since `R_j R_k` is symmetric.

*Size of part D:* about 2 500 lines of Lean.

## Order

* Parts A, B and D are independent of each other; part C needs SO-B3. Part A needs the decreasing
  rearrangement of the [interpolation](interpolation.md) roadmap (IN-A1, IN-A2).
* Part B comes next: it needs only the maximal theorem and Mathlib's polar coordinates, and part C
  follows from it directly. Then part A, and part D, the largest.

Altogether about 6 000 lines of Lean.

## Beyond this roadmap

* Moser's endpoint `β = n ω_{n-1}^(1/(n-1))` in SO-C2 (Moser 1971, Theorem 1), by symmetrisation,
  and the analogues for `W^m_{n/m}`.
* Jawerth–Franke embeddings for `p₀ = 1`, for `p₁ = ∞` in Jawerth's case, and for `p₀ < 1` or
  fine indices below `1`, all covered by Vybíral 2008, Theorem 0.2.
* The necessity of the fine indices: `F^{s₀}_{p₀,q₀} ↪ B^{s₁}_{p₁,q₁}` forces `q₁ ≥ p₀`, and
  `B^{s₀}_{p₀,q₀} ↪ F^{s₁}_{p₁,q₁}` forces `q₀ ≤ p₁` (Sickel–Triebel 1995; Vybíral 2008,
  Theorem 2.3 and Remark 2.4).
* Embeddings into Lorentz spaces and between Besov and Triebel–Lizorkin spaces over Lorentz spaces
  (Seeger–Trebels 2019); Lorentz spaces themselves: [interpolation](interpolation.md).
* Homogeneous Besov and Triebel–Lizorkin spaces, on which the Riesz potentials act as lifts
  (Jawerth 1977, (1.8)).
* Morrey's embedding of `W^1_p` into Hölder continuous functions for `p > n`.
* Fourier multipliers with finitely many derivatives on `F^s_{p,q}` and `H^{s,p}`, Hörmander's
  `L_2` form of the condition, vector-valued multipliers, and Calderón–Zygmund operators that are
  not convolutions.

## Related work

Tau Ceti roadmaps:

* [PDE][t1] §2.3 (B10): Calderón–Zygmund operators, the Mihlin–Hörmander theorem with
  `⌊n/2⌋ + 1` derivatives and the Riesz transforms (SO-D1, SO-D2); §5.7 (E26): second derivatives of
  the Newtonian potential as `R_i R_j f` (SO-D2 (b)); §1.4 (A4): Trudinger's exponential
  integrability for `W^{1,n}_0(Ω)` with some constant (SO-C2); §2.1 (B8): the maximal function and
  the Fefferman–Stein inequality; §1.3 (A3): Calderón's `W^{k,p} = H^{k,p}`, which the project has.
* [DispersiveHarmonicAnalysis][t2] §1.1–§1.2: Riesz derivatives `D^s` with symbol `(2π|ξ|)^s` and
  `‖J^s f‖_p ≈ ‖f‖_p + ‖D^s f‖_p` through the Mihlin–Hörmander theorem (parts B and D).
* [PseudodifferentialOperators][t3] §5.3 (P5): `H^{s+δ,p} ↪ H^{s,q}` through Bessel kernels and the
  Hardy–Littlewood–Sobolev estimate (SO-B2; the project proves `H^{s,p} ↪ L_r` without it).
* [NonlinearSchrodingerEquations][t4] §11.4 uses Trudinger's inequality in dimension two.

Tau Ceti's library proves the Mihlin–Hörmander theorem for symbols smooth on `V ∖ {0}` with
Mihlin's condition of an order `N > n/2`, with values in a Hilbert space, and Mihlin's condition of
every order for symbols homogeneous of degree `0` (file `Analysis/Fourier/MihlinHormander.lean`),
which together give the `L_p` bounds of the Riesz transforms in SO-D2 (a). Part D adds symbols
with only `N` derivatives and the estimate on `W^2_p` in the project's setting. Tau Ceti also
proves Trudinger's inequality `∫_Ω exp((|u| / (c ‖∇u‖_n))^{n/(n-1)}) ≤ e (n^n + 5) |Ω|` for
`u ∈ W^{1,n}_0(Ω)`, `n ≥ 2` and any open `Ω`, with `c = (2e)^(1-1/n) n⁻¹ |B_1|^(-1/n)` (file
`Analysis/Sobolev/Trudinger.lean`); its exponent is `(2e)⁻¹` times Moser's threshold, and SO-C2 (a)
reaches every exponent below the threshold. The Carleson project has distribution functions,
Lorentz spaces, real interpolation and a decreasing rearrangement with equimeasurability and the
`L_p` norms (part of IN-A1).

Mathlib (`v4.36.0`) has the Gagliardo–Nirenberg–Sobolev inequality for compactly supported `C^1`
functions (`MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq_inner`), polar coordinates for integrals
of radial functions (`MeasureTheory.integral_fun_norm_addHaar`) and Fourier multipliers with
symbols of temperate growth, but no Riesz potentials, no Hardy–Littlewood–Sobolev inequality and no
decreasing rearrangement of functions. Open pull requests add polar coordinates for lower integrals
([#43904][m1]) and Morrey's inequality for `C^1` functions, which uses #43904 ([#43905][m2]).

[t1]: https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/PDE
[t2]: https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/DispersiveHarmonicAnalysis
[t3]: https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/PseudodifferentialOperators
[t4]: https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/NonlinearSchrodingerEquations
[m1]: https://github.com/leanprover-community/mathlib4/pull/43904
[m2]: https://github.com/leanprover-community/mathlib4/pull/43905

## References

* J. Franke, *On the spaces `F^s_{pq}` of Triebel–Lizorkin type: pointwise multipliers and spaces on
  domains*, Math. Nachr. **125** (1986), 29–68,
  [doi:10.1002/mana.19861250104](https://doi.org/10.1002/mana.19861250104).
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Grad. Texts in Math. **249**, Springer, 2014,
  [doi:10.1007/978-1-4939-1194-3](https://doi.org/10.1007/978-1-4939-1194-3).
* L. I. Hedberg, *On certain convolution inequalities*, Proc. Amer. Math. Soc. **36** (1972),
  505–510,
  [doi:10.1090/S0002-9939-1972-0312232-4](https://doi.org/10.1090/S0002-9939-1972-0312232-4).
* L. Hörmander, *Estimates for translation invariant operators in `L^p` spaces*, Acta Math. **104**
  (1960), 93–140, [doi:10.1007/BF02547187](https://doi.org/10.1007/BF02547187).
* B. Jawerth, *Some observations on Besov and Lizorkin–Triebel spaces*, Math. Scand. **40** (1977),
  94–104, [doi:10.7146/math.scand.a-11678](https://doi.org/10.7146/math.scand.a-11678).
* S. G. Mihlin, *On the multipliers of Fourier integrals* (Russian), Dokl. Akad. Nauk SSSR (N.S.)
  **109** (1956), 701–703.
* J. Moser, *A sharp form of an inequality by N. Trudinger*, Indiana Univ. Math. J. **20** (1971),
  1077–1092, [doi:10.1512/iumj.1971.20.20101](https://doi.org/10.1512/iumj.1971.20.20101).
* A. Seeger, W. Trebels, *Embeddings for spaces of Lorentz–Sobolev type*, Math. Ann. **373** (2019),
  1017–1056, [doi:10.1007/s00208-018-1730-8](https://doi.org/10.1007/s00208-018-1730-8),
  [arXiv:1801.10570](https://arxiv.org/abs/1801.10570) (theorem numbers of arXiv v2).
* W. Sickel, H. Triebel, *Hölder inequalities and sharp embeddings in function spaces of `B^s_{pq}`
  and `F^s_{pq}` type*, Z. Anal. Anwendungen **14** (1995), 105–140,
  [doi:10.4171/ZAA/666](https://doi.org/10.4171/ZAA/666).
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton
  University Press, 1970.
* N. S. Trudinger, *On imbeddings into Orlicz spaces and some applications*, J. Math. Mech. **17**
  (1967), 473–483, [doi:10.1512/iumj.1968.17.17028](https://doi.org/10.1512/iumj.1968.17.17028).
* J. Vybíral, *A new proof of the Jawerth–Franke embedding*, Rev. Mat. Complut. **21** (2008),
  75–82,
  [doi:10.5209/rev_REMA.2008.v21.n1.16435](https://doi.org/10.5209/rev_REMA.2008.v21.n1.16435).
