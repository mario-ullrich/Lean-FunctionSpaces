# Interpolation

**Summary.** The project interpolates through the K-method of couples of quasi-norms, the
abstract form behind its approximation spaces, and through Marcinkiewicz's theorem between weak
type `(1,1)` and strong type `(2,2)`. This roadmap adds the concrete interpolation theory of
`L_p`. Part A builds decreasing rearrangements, with the Hardy–Littlewood inequality, and Lorentz
spaces, with `K(t, f; L_1, L_∞) = ∫_0^t f*` and `(L_{p₀,q₀}, L_{p₁,q₁})_{η,q} = L_{p,q}`; it
embeds Besov and Sobolev spaces into Lorentz spaces and describes `n`-term approximation from a
Hilbert basis by Lorentz sequence spaces for every fine index. Part B proves the power theorem
and the Riesz–Thorin theorem by the real method, valid for real scalars and all positive
exponents with `p ≤ q`, and interpolates Besov spaces with different integrability. Part C gives
the off-diagonal Marcinkiewicz theorem. Part D adds the J-method, which writes every element of
an interpolation space as a sum of blocks, the abstract form of a block decomposition. Part E
adds the complex method, with the Riesz–Thorin theorem for complex scalars and the complex
interpolation of Bessel potential spaces.

## Setting and notation

Throughout `(Ω, μ)` and `(Ω', ν)` are measure spaces, functions are real or complex valued
(complex in Part E), and functions that agree almost everywhere are identified. `L_p(μ)`,
`0 < p ≤ ∞`, carries the quasi-norm `‖f‖_p`. For `0 < θ < 1` and exponents `p₀, p₁`, the
interpolated exponent is given by `1/p = (1-θ)/p₀ + θ/p₁`, and likewise `q` from `q₀, q₁`.

* **Rearrangements and Lorentz spaces.** The decreasing rearrangement of a measurable `f` is
  `f*(t) = inf {s ≥ 0 : μ{|f| > s} ≤ t}`, `t > 0`. For `0 < p < ∞` and `0 < q ≤ ∞`,
  `‖f‖_{p,q} = (∫_0^∞ (t^(1/p) f*(t))^q dt/t)^(1/q)`, with `sup_{t>0} t^(1/p) f*(t)` for `q = ∞`;
  `L_{p,q}(μ)` consists of the measurable `f` with `‖f‖_{p,q} < ∞`, and `L_{∞,∞} = L_∞`. For the
  counting measure on a set `I` these are the Lorentz sequence spaces `ℓ_{p,q}`, and `‖γ‖_{p,q}`
  is comparable to `‖((n+1)^(1/p-1/q) γ*_n)_{n ≥ 0}‖_{ℓ_q}` for the decreasing rearrangement `γ*`
  of `(|γ_i|)_i`.
* **Operators.** `T` has weak type `(p, q)` with constant `C` if `‖Tf‖_{q,∞} ≤ C ‖f‖_p` for every
  `f ∈ L_p(μ)`, and strong type if `‖Tf‖_q ≤ C ‖f‖_p`. It is subadditive with constant `A` on a
  class of functions if `|T(f + g)| ≤ A (|Tf| + |Tg|)` `ν`-almost everywhere for `f, g` in the
  class.
* **Couples.** A couple `(N₀, N₁)` consists of two functions `N_i : U → [0, ∞]` on an abelian
  group `U`; it is quasi-normed with constant `C < ∞` if `N_i(0) = 0`, `N_i(-a) = N_i(a)` and
  `N_i(a + b) ≤ C (N_i(a) + N_i(b))`. Its spaces are `X_i = {N_i < ∞}`, its K-functional is
  `K(t, u) = inf_b (N₀(u - b) + t N₁(b))`, and for real `θ` and `0 < q ≤ ∞` the space
  `(X₀, X₁)_{θ,q}` consists of the `u` with `‖u‖_{θ,q} = (∫_0^∞ (t^(-θ) K(t, u))^q dt/t)^(1/q)`
  finite. Two normed spaces continuously embedded in a Hausdorff topological vector space form a
  couple on their sum `X₀ + X₁`, normed by `K(1, ·)`; `X₀ ∩ X₁` carries `max(N₀, N₁)`. Couples of
  `L_p` and Lorentz spaces live on the measurable functions. For `ρ > 0`, `(X)^ρ` is `X` with its
  quasi-norm raised to the power `ρ`.
* **The J-functional** is `J(t, u) = max(N₀(u), t N₁(u))`, finite on `X₀ ∩ X₁`.
* **The complex method.** For a couple of complex Banach spaces, `𝓕(X₀, X₁)` consists of the
  bounded continuous `F : {0 ≤ Re z ≤ 1} → X₀ + X₁`, analytic in the open strip, such that
  `t ↦ F(j + it)` is continuous into `X_j` and tends to `0` as `|t| → ∞` (`j = 0, 1`), normed by
  `‖F‖ = max_j sup_t ‖F(j + it)‖_{X_j}`. For `0 < θ < 1`, `[X₀, X₁]_θ` consists of the values
  `F(θ)`, normed by `‖u‖_{[θ]} = inf {‖F‖ : F(θ) = u}`.
* **Function spaces on `ℝ^d`.** For `1 ≤ p < ∞` and `s > 0`, `B^s_{p,q}(ℝ^d)` carries
  `‖f‖_p + ‖(2^(ks) ω_l(f, 2^(-k))_p)_k‖_{ℓ_q}` for an integer `l > s`. `W^m_p(ℝ^d)` is the
  Sobolev space, and `H^{s,p}(ℝ^d)` the space of tempered distributions `u` with
  `⟨D⟩^s u ∈ L_p`, where `⟨D⟩^s` is the Fourier multiplier with symbol `(1 + |ξ|²)^(s/2)`.

## What the project has

The chapter [Interpolation of operators][ch-operator-interpolation] takes over the weak `L_p`
quasi-norms and the operators of weak and strong type of the Carleson project
(`MeasureTheory.wnorm`, `MeasureTheory.HasWeakType`, `MeasureTheory.HasStrongType`,
[section][sec-weak-type-operators]). It proves Marcinkiewicz's theorem for operators on an
s-finite measure space that are subadditive with constant `A`, of weak type `(1,1)` with constant
`C₁` and of strong type `(2,2)` with constant `C₂`: they have strong type `(p,p)` for `1 < p < 2`,
with constant `(p (2AC₁/(p - 1) + 4A²C₂²/(2 - p)))^(1/p)`
(`MeasureTheory.hasStrongType_of_hasWeakType_one_of_hasStrongType_two`,
[section][sec-marcinkiewicz]). It also computes `L_p` norms by duality
([section][sec-lp-norm-duality]).

The chapter [Real interpolation of couples][ch-real-interpolation] has the continuous and the
discrete K-method of a couple for every `0 < q ≤ ∞` ([section][sec-couples]), exactness with the
constant `M₀^(1-θ) M₁^θ` for additive maps (`InterpCouple.kMethodNorm_map_le`), comparable couples
and retracts ([section][sec-interpolation-property]), and the reiteration theorem with its
endpoint forms for fine indices `≥ 1` (`InterpCouple.memKMethod_kCouple_iff`,
[section][sec-reiteration]). Through the E-functional, approximation spaces are interpolation
spaces for every fine index (`InterpCouple.memKMethod_leftECouple_iff`) and have block
decompositions ([section][sec-e-block-decompositions]). On `ℝ^d`, for `1 ≤ p < ∞`, `0 < s₀ < s₁`
and `1 ≤ q₀, q₁, q ≤ ∞`, `(B^{s₀}_{p,q₀}, B^{s₁}_{p,q₁})_{η,q} = B^{(1-η)s₀+ηs₁}_{p,q}`
(`Rd.memKMethod_bandModCouple_iff`, [section][sec-rd-besov-interpolation]), and `L_p`, `W^m_p`
and `H^{s,p}` interpolate to Besov spaces in the same way.

The decreasing rearrangement exists for families of numbers (`decreasingRearrangement`), and
`n`-term approximation from a Hilbert basis is described by coefficients in `ℓ_τ`, `0 < τ < 2`
(`HilbertBasis.memApprox_nTerm_iff`, [section][sec-nterm-hilbert-basis]). On `ℝ^d` the project
has the critical embedding `F^α_{p,∞} ⊆ L_r`, `α = d(1/p - 1/r)`
(`Rd.exists_memLp_ae_eq_of_memTriebelLizorkin`), and Mihlin's theorem for symbols of order `0`
with an existential constant (`Rd.exists_fourierMultiplier_eq_of_hasSymbolGrowth`). No result
treats rearrangements of functions, Lorentz spaces, the J-functional or the complex method.

[ch-operator-interpolation]: https://mario-ullrich.github.io/Lean-FunctionSpaces/ch-operator-interpolation.html
[ch-real-interpolation]: https://mario-ullrich.github.io/Lean-FunctionSpaces/ch-real-interpolation.html
[sec-weak-type-operators]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-weak-type-operators.html
[sec-marcinkiewicz]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-marcinkiewicz.html
[sec-lp-norm-duality]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-lp-norm-duality.html
[sec-couples]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-couples.html
[sec-interpolation-property]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-interpolation-property.html
[sec-reiteration]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-reiteration.html
[sec-e-block-decompositions]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-e-block-decompositions.html
[sec-rd-besov-interpolation]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-rd-besov-interpolation.html
[sec-nterm-hilbert-basis]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-nterm-hilbert-basis.html

## Targets

### Part A. Rearrangements and Lorentz spaces

**IN-A1.** Let `f` and `g` be measurable functions on `Ω`. (a) `f*` is decreasing and
right-continuous, the Lebesgue measure of `{t > 0 : f*(t) > s}` is `μ{|f| > s}` for every
`s ≥ 0`, and `∫_Ω |f|^p dμ = ∫_0^∞ f*(t)^p dt` for every `0 < p < ∞`; so `‖f‖_{p,p} = ‖f‖_p`.
(b) For `0 < p < ∞`, `‖f‖_{p,∞} = sup_{s>0} s μ{|f| > s}^(1/p)`, the weak `L_p` quasi-norm.
(c) `(f + g)*(t + s) ≤ f*(t) + g*(s)` for all `s, t > 0`; hence, for `0 < p < ∞` and
`0 < q ≤ ∞`, `‖f + g‖_{p,q} ≤ 2^(1/p) max(1, 2^(1/q-1)) (‖f‖_{p,q} + ‖g‖_{p,q})`.
(d) If `E ⊆ Ω` is measurable and `μ(E) > t > 0`, then `μ(E ∩ {|f| ≤ f*(t)}) > 0`.
(e) With `f**(t) = t⁻¹ ∫_0^t f*`, `‖f**‖_{L_r(0,∞)} ≤ r/(r - 1) ‖f*‖_{L_r(0,∞)}` for every
`1 < r < ∞`.
*Source:* Bergh–Löfström 1976, §1.3 and the proof of Theorem 5.2.1; Bennett–Sharpley 1988,
Chapter 2; for (e) Hardy's inequality, Hardy–Littlewood–Pólya 1952, Theorem 327.
*Needs:* `MeasureTheory.distribution`, `MeasureTheory.wnorm`, the layer cake formula
`MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul_ennreal`.
*Route:* Tau Ceti's library and the Carleson project prove (a) and the sum rule for their
rearrangements, built on the distribution function the project already uses. For (c),
`μ{|f| > f*(t)} ≤ t` by right-continuity; then `(f + g)*(t) ≤ f*(t/2) + g*(t/2)` and the
quasi-triangle inequality of `L_q(dt/t)`. For (d), `μ{|f| > f*(t)} ≤ t < μ(E)`, so `E` is not
contained in `{|f| > f*(t)}` up to a null set. For (e), `f**(t) = ∫_0^1 f*(ts) ds`, and
Minkowski's integral inequality gives the factor `∫_0^1 s^(-1/r) ds = r/(r - 1)`.

**IN-A2.** (The Hardy–Littlewood inequality.) Let `μ` be σ-finite. For all measurable `f` and
`g` on `Ω`, `∫_Ω |f g| dμ ≤ ∫_0^∞ f*(t) g*(t) dt`.
*Source:* Bennett–Sharpley 1988, Chapter 2. *Needs:* IN-A1.
*Route:* By the layer cake formula and Tonelli's theorem the left side is
`∫_0^∞ ∫_0^∞ μ({|f| > s} ∩ {|g| > σ}) ds dσ`. By IN-A1 (a), `{f* > s}` and `{g* > σ}` are
intervals starting at `0` of lengths `μ{|f| > s}` and `μ{|g| > σ}`, so the measure of their
intersection is the minimum of the two, which bounds the integrand; Tonelli again gives the right
side.

**IN-A3.** Let `0 < r < ∞`. There is `c_r ≥ 1` such that for every measurable `f` on `Ω` and
every `t > 0` the K-functional of the couple `(L_r(μ), L_∞(μ))` satisfies
`c_r⁻¹ (∫_0^{t^r} f*(s)^r ds)^(1/r) ≤ K(t, f) ≤ c_r (∫_0^{t^r} f*(s)^r ds)^(1/r)`; for `r = 1`,
`K(t, f; L_1, L_∞) = ∫_0^t f*(s) ds`.
*Source:* Bergh–Löfström 1976, Theorem 5.2.1, formula (1). *Needs:* IN-A1.
*Route:* For the upper bound, truncate `f` at the level `f*(t^r)`: the part above it lives on a
set of measure at most `t^r`. For the lower bound, `f*(s) ≤ f₀*((1 - ε)s) + ‖f₁‖_∞` for every
decomposition `f = f₀ + f₁` (IN-A1 (c)).

**IN-A4.** Let `0 < r < ∞`, `0 < θ < 1`, `1/p = (1-θ)/r` and `0 < q ≤ ∞`. Then
`(L_r(μ), L_∞(μ))_{θ,q} = L_{p,q}(μ)` with equivalent quasi-norms, with constants depending only
on `r`, `θ` and `q`. In particular `‖f‖_{p,q₁} ≤ c ‖f‖_{p,q₀}` for `0 < q₀ ≤ q₁ ≤ ∞`.
*Source:* Bergh–Löfström 1976, Theorem 5.2.1, formula (2) with `p₁ = ∞`; §1.3 and §1.6 for the
inclusion.
*Needs:* IN-A3, `InterpCouple.memKMethod_iff_discreteKMethodNorm_lt_top`, Hardy's inequality
(`ENNReal.hardy_sum_le`, `ENNReal.lqNorm_rpow_le_of_rpow_le_sum`).
*Route:* On the grid `t = 2^k`, split `∫_0^{2^(kr)} (f*)^r` over the intervals
`(2^((j-1)r), 2^(jr)]`, bound each piece by the values of the decreasing `f*` at the endpoints,
and compare with `‖((2^(jr))^(1/p) f*(2^(jr)))_j‖_{ℓ_q}` by Hardy's inequality for `q > r` and by
the `q/r`-triangle inequality for `q ≤ r`. The inclusion is that of the fine indices of the
discrete K-method.

**IN-A5.** Let `0 < p₀ < p₁ ≤ ∞` and `0 < q₀, q₁, q ≤ ∞`, with `q₁ = ∞` if `p₁ = ∞`, let
`0 < η < 1` and `1/p = (1-η)/p₀ + η/p₁`. Then `(L_{p₀,q₀}(μ), L_{p₁,q₁}(μ))_{η,q} = L_{p,q}(μ)`
with equivalent quasi-norms. In particular `(L_{p₀}, L_{p₁})_{η,q} = L_{p,q}` and
`(L_{p₀}, L_{p₁})_{η,p} = L_p`.
*Source:* Bergh–Löfström 1976, Theorems 5.2.1 and 5.3.1. *Needs:* IN-A4,
`InterpCouple.memKMethod_congr`; the reiteration theorem `InterpCouple.memKMethod_kCouple_iff`
with its endpoint forms `InterpCouple.memKMethod_leftKCouple_iff` and
`InterpCouple.memKMethod_rightKCouple_iff` if `q₀, q₁, q ≥ 1`; otherwise QB-F2 of
[the quasi-Banach range](quasi-banach-range.md).
*Route:* Choose `0 < r < p₀`; by IN-A4, `L_{p_i,q_i}` is
`(L_r, L_∞)_{θ_i,q_i}` with `1/p_i = (1-θ_i)/r` (the endpoint `L_∞` if `p₁ = ∞`), and reiteration
gives the space `(L_r, L_∞)_{θ,q} = L_{p,q}`.

**IN-A6.** Let `d ≥ 1` and `1 ≤ p < ∞`. (a) For `1 ≤ q ≤ ∞`, `0 < s < d/p` and
`1/r = 1/p - s/d` there is `C < ∞` such that every `f ∈ B^s_{p,q}(ℝ^d)` lies in `L_{r,q}(ℝ^d)`
with `‖f‖_{r,q} ≤ C ‖f‖_{B^s_{p,q}}`. (b) For integers `m ≥ 1` with `1 < p < d/m` and
`1/r = 1/p - m/d`, `W^m_p(ℝ^d) ⊆ L_{r,p}(ℝ^d)` continuously.
*Source:* Peetre 1966, Theorems 8.1 and 7.1, and §10 for the route of (b). *Needs:* IN-A5,
`Rd.exists_memLp_ae_eq_of_memTriebelLizorkin`, `Rd.memKMethod_bandModCouple_iff`,
[the sandwich `B^s_{p,min(p,q)} ⊆ F^s_{p,q}`][tl-sandwich],
`Rd.exists_triebelLizorkinNorm_le_of_besselPotential_eq`, `InterpCouple.memKMethod_iff_of_retract`,
`Rd.memSobolevW_iff_memSobolev_bessel`.
*Route:* For `0 < s₀ < s < s₁ < d/p`, `B^{s_i}_{p,1} ⊆ B^{s_i}_{p,p} ⊆ F^{s_i}_{p,∞} ⊆ L_{r_i}`
with `1/r_i = 1/p - s_i/d` by the critical embedding; the identity maps
`(B^{s₀}_{p,1}, B^{s₁}_{p,1})_{η,q} = B^s_{p,q}` into `(L_{r₀}, L_{r₁})_{η,q} = L_{r,q}`. For (b),
take `1 < p₀ < p < p₁ < d/m`: `W^m_{p_i} = H^{m,p_i} ⊆ L_{r_i}` by Calderón's theorem and the
critical Sobolev embedding, and `⟨D⟩^m` carries `(H^{m,p₀}, H^{m,p₁})_{θ,p}` onto
`(L_{p₀}, L_{p₁})_{θ,p} = L_p`, so `W^m_p ⊆ (L_{r₀}, L_{r₁})_{θ,p} = L_{r,p}`.

[tl-sandwich]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-tl-besov-sandwich.html

**IN-A7.** Let `(e_i)_{i ∈ I}` be a Hilbert basis of a complex Hilbert space `H`, `A_n` the set
of linear combinations of at most `n` of the `e_i`, `s > 0`, `0 < q ≤ ∞` and `1/τ = s + 1/2`.
Then `f ∈ H` lies in the approximation space `A^s_q` of `(A_n)` if and only if
`(⟨e_i, f⟩)_{i ∈ I} ∈ ℓ_{τ,q}`, with equivalent quasi-norms.
*Source:* DeVore 1998, Theorem 4. *Needs:* IN-A5 for the counting measure,
`InterpCouple.memKMethod_leftECouple_iff`, `ApproximationScheme.eFunctional_complexityCouple`.
*Route:* The error of best `n`-term approximation is `(∑_{k ≥ n} (γ*_k)²)^(1/2)`, so for every
`r > 0`, `A^r_∞` is weak `ℓ_{τ_r}`, `1/τ_r = r + 1/2`. For `r > s`, `A^s_q = (H, A^r_∞)_{s/r,q}`
through the E-functional, and the coefficient map carries it onto
`(ℓ_2, ℓ_{τ_r,∞})_{s/r,q} = ℓ_{τ,q}` (IN-A5 for the swapped couple). For `q = τ` this is
`HilbertBasis.memApprox_nTerm_iff`, and `ℓ_τ ⊆ A^s_∞` is `HilbertBasis.approxError_nTerm_le`.

*Size of part A:* about 3 000 lines of Lean.

### Part B. The power theorem and Riesz–Thorin by the real method

**IN-B1.** Let `(N₀, N₁)` be a couple on `U` quasi-normed with constant `C`, let `p₀, p₁ > 0`,
`0 < η < 1` and `0 < r ≤ ∞`, and put `p = (1-η)p₀ + ηp₁`, `θ = ηp₁/p` and `q = pr`. Then
`((X₀)^{p₀}, (X₁)^{p₁})_{η,r} = ((X₀, X₁)_{θ,q})^p`: `u` lies in one space if and only if it lies
in the other, and `c⁻¹ ‖u‖_{θ,q}^p ≤ ‖u‖_{η,r} ≤ c ‖u‖_{θ,q}^p` with `c` depending only on `C`,
`p₀`, `p₁`, `η` and `r`.
*Source:* Bergh–Löfström 1976, Theorem 3.11.6 and Lemma 3.11.7.
*Needs:* `InterpCouple.memKMethod_iff_discreteKMethodNorm_lt_top`.
*Route:* Replace `K` by the equivalent `K_∞(t, u) = inf_b max(N₀(u - b), t N₁(b))`; the
functional `K_∞` of the powered couple is a power of `K_∞` of `(N₀, N₁)` at a rescaled argument,
and a change of variables in `∫ t^(-ηr) K_∞(t, u)^r dt/t` gives the claim.

**IN-B2.** Let `0 < p₀ < p₁ < ∞`, `0 < η < 1` and `p = (1-η)p₀ + ηp₁`, and let `L(t, f)` be the
K-functional of the couple `(‖·‖_{p₀}^{p₀}, ‖·‖_{p₁}^{p₁})` on the measurable functions on `Ω`.
Then `∫_0^∞ t^(-η) L(t, f) dt/t = c ‖f‖_p^p` for every measurable `f`, with
`c = ∫_0^∞ s^(-η) F(s) ds/s ∈ (0, ∞)` and `F(s) = min_{0 ≤ λ ≤ 1} (λ^{p₀} + s (1 - λ)^{p₁})`.
*Source:* Bergh–Löfström 1976, Theorem 5.2.2.
*Needs:* `ApproximationScheme.measurePreserving_mul_left_kMethodMeasure`.
*Route:* The optimal splitting is pointwise, `f₀ = λ f` and `f₁ = (1 - λ) f` with `λ` a
measurable function of `t |f|^{p₁-p₀}`, so `L(t, f) = ∫ |f|^{p₀} F(t |f|^{p₁-p₀}) dμ`; Tonelli's
theorem and the dilation invariance of `dt/t` finish.

**IN-B3.** Let `0 < p₀, p₁, q₀, q₁ ≤ ∞`, `0 < θ < 1` with interpolated `p`, `q` and `p ≤ q`. Let
`T` be an additive map from `L_{p₀}(μ) + L_{p₁}(μ)` to the measurable functions on `Ω'` with
`‖Tf‖_{q_i} ≤ M_i ‖f‖_{p_i}` for every `f ∈ L_{p_i}(μ)`, `0 < M_i < ∞`, `i = 0, 1`. Then
`‖Tf‖_q ≤ c M₀^(1-θ) M₁^θ ‖f‖_p` for every `f ∈ L_p(μ)`, with `c` depending only on `p₀`, `p₁`,
`q₀`, `q₁` and `θ`; if `p₀ = q₀ < ∞` and `p₁ = q₁ < ∞`, then `c = 1`.
*Source:* Bergh–Löfström 1976, Theorem 5.2.3. *Needs:* IN-A4, IN-A5, IN-B2,
`InterpCouple.kMethodNorm_map_le`.
*Route:* `‖Tf‖_q ≤ c ‖Tf‖_{(L_{q₀}, L_{q₁})_{θ,q}}`, exactness, and
`‖f‖_{(L_{p₀}, L_{p₁})_{θ,q}} ≤ c ‖f‖_{(L_{p₀}, L_{p₁})_{θ,p}} ≤ c' ‖f‖_p` since `p ≤ q`; a couple
with equal exponents is trivial. For `p_i = q_i` apply exactness to the couples of IN-B2, with
constants `M_i^{p_i}`, and take `p`-th roots.

**IN-B4.** Let `d ≥ 1`, `1 ≤ p₀, p₁ < ∞`, `s₀, s₁ > 0`, `0 < θ < 1` with interpolated `p`, and
`s = (1-θ)s₀ + θs₁`. Then `(B^{s₀}_{p₀,p₀}(ℝ^d), B^{s₁}_{p₁,p₁}(ℝ^d))_{θ,p} = B^s_{p,p}(ℝ^d)`
with equivalent norms.
*Source:* Bergh–Löfström 1976, Theorem 6.4.5, formula (3); DeVore–Popov 1988, Corollary 6.3 (on
the cube).
*Needs:* IN-B1, IN-B2, `Rd.littlewoodPaleyNorm_lt_top_iff_modulus`,
`InterpCouple.memKMethod_iff_of_retract`.
*Route:* The Littlewood–Paley blocks make `B^s_{p,p}` a retract of the space of sequences
`(g_j)_{j ≥ 0}` with `‖(2^(js) ‖g_j‖_p)_j‖_{ℓ_p} < ∞`. For the couple of these sequence spaces
raised to the powers `p₀`, `p₁`, the K-functional splits over `j` and IN-B2 applies to each term
(Bergh–Löfström, Theorem 5.6.2); IN-B1 removes the powers. For `p₀ = p₁` this is the case
`q₀ = q₁ = q = p` of `Rd.memKMethod_bandModCouple_iff`.

*Size of part B:* about 1 500 lines of Lean.

### Part C. The off-diagonal Marcinkiewicz theorem

**IN-C1.** Let `0 < p₀ ≤ q₀ ≤ ∞` and `0 < p₁ ≤ q₁ ≤ ∞` with `q₀ ≠ q₁`, `0 < θ < 1` with
interpolated `p`, `q`, and let `T` map measurable functions on `Ω` to measurable functions on
`Ω'`. Let `T` be subadditive with constant `A ≥ 1` on `L_{p₀}(μ) ∪ L_{p₁}(μ)`, of weak type
`(p_i, q_i)` with constant `C_i ∈ (0, ∞)` for `i = 0, 1`, and let `Tf` be almost everywhere
strongly measurable for `f ∈ L_p(μ)`. Then `T` has strong type `(p, q)` with constant
`c A C₀^(1-θ) C₁^θ`, where `c` depends only on `p₀`, `p₁`, `q₀`, `q₁` and `θ`.
*Source:* Stein–Weiss 1971, Chapter V, §2; Becker et al. 2026, Theorem 4.2.1 (the Carleson
project's theorem, in this generality). *Needs:* `MeasureTheory.HasWeakType`,
`MeasureTheory.AESubadditiveOn`, the case `(1,1)`, `(2,2)`:
`MeasureTheory.hasStrongType_of_hasWeakType_one_of_hasStrongType_two`.
*Route:* Generalize the project's layer cake proof of the case `(1,1)`, `(2,2)`, with the
Carleson project's proof as the model: split `f` at a height depending on the level, bound the
two parts by the two weak types and integrate over the levels. For `p₀ = p₁` the claim is the
bound `‖g‖_q ≤ c ‖g‖_{q₀,∞}^(1-θ) ‖g‖_{q₁,∞}^θ` for `g = Tf`.

**IN-C2.** Let `0 < p₀, p₁, q₀, q₁ ≤ ∞` with `p₀ ≠ p₁` and `q₀ ≠ q₁`, `0 < r₀, r₁, s₀, s₁ ≤ ∞`
with `r_i = ∞` if `p_i = ∞` and `s_i = ∞` if `q_i = ∞`, and `0 < θ < 1` with interpolated `p`,
`q`. Let `T` be an additive map from `L_{p₀,r₀}(μ) + L_{p₁,r₁}(μ)` to the measurable functions on
`Ω'` with `‖Tf‖_{q_i,s_i} ≤ M_i ‖f‖_{p_i,r_i}`, `0 < M_i < ∞`. Then for every `0 < r ≤ ∞`,
`‖Tf‖_{q,r} ≤ c M₀^(1-θ) M₁^θ ‖f‖_{p,r}` for `f ∈ L_{p,r}(μ)`, with `c` depending only on the
exponents. In particular weak types `(p_i, q_i)` give `T : L_p → L_{q,p}`, and `T : L_p → L_q`
if `p ≤ q`.
*Source:* Bergh–Löfström 1976, Theorem 5.3.2. *Needs:* IN-A4, IN-A5,
`InterpCouple.kMethodNorm_map_le`.
*Route:* Exactness for the Lorentz couples on both sides, identified by IN-A5; for `p ≤ q`,
`L_{q,p} ⊆ L_{q,q} = L_q` by IN-A4.

*Size of part C:* about 2 000 lines of Lean.

### Part D. The J-method

**IN-D1.** Let `(N₀, N₁)` be a couple on `U` quasi-normed with constant `C`, `0 < θ < 1` and
`0 < q ≤ ∞`. For `u ∈ U` let `‖u‖_{θ,q;J}` be the infimum of
`‖(2^(-νθ) J(2^ν, u_ν))_{ν ∈ ℤ}‖_{ℓ_q}` over the families `(u_ν)_{ν ∈ ℤ}` in `X₀ ∩ X₁` whose
partial sums `∑_{|ν| ≤ n} u_ν` converge to `u` in `K(1, ·)`. Then `u ∈ (X₀, X₁)_{θ,q}` if and
only if `‖u‖_{θ,q;J} < ∞`, and `c⁻¹ ‖u‖_{θ,q;J} ≤ ‖u‖_{θ,q} ≤ c ‖u‖_{θ,q;J}` with `c` depending
only on `C`, `θ` and `q`. Every `u ∈ (X₀, X₁)_{θ,q}` has such a family with
`J(2^ν, u_ν) ≤ γ K(2^ν, u)` for every `ν`, where `γ` depends only on `C`.
*Source:* Bergh–Löfström 1976, Theorem 3.11.3; Theorem 3.3.1 and Lemma 3.3.2 (the fundamental
lemma, `γ ≤ 3 + ε`) for normed couples. *Needs:*
`InterpCouple.memKMethod_iff_discreteKMethodNorm_lt_top`, `ENNReal.lqNorm_tsum_geom_sub_le`.
*Route:* Fundamental lemma: take near-optimal splittings `u = a_{0,ν} + a_{1,ν}` at `t = 2^ν` and
`u_ν = a_{0,ν} - a_{0,ν-1}`. Conversely, `K(2^μ, u) ≤ c ‖(min(1, 2^(μ-ν)) J(2^ν, u_ν))_ν‖_{ℓ_ρ}`
for a power `ρ` with `(2C)^ρ = 2` (the Aoki–Rolewicz form of the quasi-triangle inequality), and
a geometric convolution in `ℓ_q`.

**IN-D2.** Let `0 < θ < 1`. (a) For every couple quasi-normed with constant `C`, every
`0 < q ≤ ∞`, every `t > 0` and every `u ∈ X₀ ∩ X₁`, `‖u‖_{θ,q} ≤ c_{θ,q} t^(-θ) J(t, u)` with
`c_{θ,q} = (1/(θq) + 1/((1-θ)q))^(1/q)` (`c_{θ,∞} = 1`). (b) Let `(X₀, X₁)` be a couple of Banach
spaces and `X` a Banach space with `X₀ ∩ X₁ ⊆ X ⊆ X₀ + X₁` continuously and
`‖u‖_X ≤ B t^(-θ) J(t, u)` for all `t > 0` and `u ∈ X₀ ∩ X₁`. Then `(X₀, X₁)_{θ,1} ⊆ X` with
`‖u‖_X ≤ c B ‖u‖_{θ,1}`, `c` depending only on `θ`.
*Source:* Bergh–Löfström 1976, Lemma 3.2.1 (2) and Theorem 3.5.2 (b); Theorem 3.11.2 (4) for
the J-norm of quasi-normed couples. *Needs:* IN-D1.
*Route:* (a) `K(τ, u) ≤ min(1, τ/t) J(t, u)` and the dilation invariance of `dt/t`. (b) For a
family of IN-D1, `∑_ν ‖u_ν‖_X ≤ B ∑_ν 2^(-νθ) J(2^ν, u_ν)`; the series converges in `X` and in
`X₀ + X₁` to the same limit.

*Size of part D:* about 1 000 lines of Lean.

### Part E. The complex method

**IN-E1.** Let `(X₀, X₁)` be a couple of complex Banach spaces and `0 < θ < 1`. Then
`𝓕(X₀, X₁)` and `[X₀, X₁]_θ` are Banach spaces, `X₀ ∩ X₁ ⊆ [X₀, X₁]_θ ⊆ X₀ + X₁` continuously,
and the method is exact of exponent `θ`: for a second couple `(Y₀, Y₁)` and a linear
`T : X₀ + X₁ → Y₀ + Y₁` with `‖Tu‖_{Y_j} ≤ M_j ‖u‖_{X_j}`, `0 < M_j < ∞`, `j = 0, 1`,
`‖Tu‖_{[θ]} ≤ M₀^(1-θ) M₁^θ ‖u‖_{[θ]}`. In particular `‖u‖_{[θ]} ≤ ‖u‖_{X₀}^(1-θ) ‖u‖_{X₁}^θ` for
`u ∈ X₀ ∩ X₁`.
*Source:* Bergh–Löfström 1976, Lemma 4.1.1, Theorem 4.1.2 and Theorem 4.2.1 (c); Calderón 1964.
*Needs:* Mathlib's three-lines theorem
`Complex.HadamardThreeLines.norm_le_interpStrip_of_mem_verticalClosedStrip`.
*Route:* `[X₀, X₁]_θ` is the quotient of `𝓕(X₀, X₁)` by the kernel of evaluation at `θ`; for `T`
use `z ↦ M₀^(z-1) M₁^(-z) T F(z)`; `u ↦ e^(δ(z-θ)²) u` places `X₀ ∩ X₁` inside. The last bound is
exactness for `λ ↦ λ u` from the couple `(ℂ, ℂ)`, for which `[ℂ, ℂ]_θ = ℂ` by the three-lines
theorem.

**IN-E2.** Let `(Ω, μ)` be σ-finite, `1 ≤ p₀, p₁ ≤ ∞` and `0 < θ < 1` with interpolated `p`.
Then `[L_{p₀}(μ), L_{p₁}(μ)]_θ = L_p(μ)` with equal norms. Consequently (Riesz–Thorin), if
`(Ω', ν)` is σ-finite, `1 ≤ q₀, q₁ ≤ ∞` with interpolated `q`, and `T` is linear from
`L_{p₀}(μ) + L_{p₁}(μ)` to the measurable functions on `Ω'` with `‖Tf‖_{q_j} ≤ M_j ‖f‖_{p_j}`,
`0 < M_j < ∞`, then `‖Tf‖_q ≤ M₀^(1-θ) M₁^θ ‖f‖_p` for every `f ∈ L_p(μ)`.
*Source:* Bergh–Löfström 1976, Theorem 5.1.1 and Theorem 1.1.1. *Needs:* IN-E1,
`MeasureTheory.eLpNorm_le_of_forall_enorm_integral_mul_conj_le`.
*Route:* For simple `a` with `‖a‖_p = 1`, `F(z) = e^(δ(z²-θ²)) |a|^(p/p(z)) a/|a|`,
`1/p(z) = (1-z)/p₀ + z/p₁`, gives `‖a‖_{[θ]} ≤ e^δ`; density for `p < ∞`. The converse pairs `F`
with the analogous family for a simple `b` in the dual exponent and applies the three-lines
theorem; the duality bound is applied to the truncations `a 1_{|a| ≤ n} 1_{E_n}` along sets `E_n`
of finite measure. For `p₀ = p₁ = ∞` both sides are `L_∞`, since `[X, X]_θ = X` isometrically.

**IN-E3.** Let `(X₀, X₁)` be a couple of complex Banach spaces and `0 < θ < 1`. Then
`(X₀, X₁)_{θ,1} ⊆ [X₀, X₁]_θ ⊆ (X₀, X₁)_{θ,∞}` continuously. Hence for `0 < θ₀ < θ₁ < 1`,
`0 < η < 1` and `1 ≤ q ≤ ∞`, `([X₀, X₁]_{θ₀}, [X₀, X₁]_{θ₁})_{η,q} = (X₀, X₁)_{(1-η)θ₀+ηθ₁,q}`
with equivalent norms.
*Source:* Bergh–Löfström 1976, Theorems 4.7.1 and 4.7.2. *Needs:* IN-D2, IN-E1,
`InterpCouple.memKMethod_kCouple_iff`, `InterpCouple.memKMethod_congr`.
*Route:* The first inclusion is IN-D2 (b) with the last bound of IN-E1. The second is the
three-lines theorem for the norm `K(t, ·)` of `X₀ + X₁`, with `K(t, F(j + is)) ≤ t^j ‖F(j + is)‖`
on the boundary. The couple of complex spaces lies between the couples of the spaces with fine
indices `1` and `∞`, and reiteration identifies both.

**IN-E4.** Let `d ≥ 1`, `1 < p < ∞`, `s₀ ≠ s₁` real, `0 < θ < 1` and `s = (1-θ)s₀ + θs₁`. Then
`[H^{s₀,p}(ℝ^d), H^{s₁,p}(ℝ^d)]_θ = H^{s,p}(ℝ^d)` with equivalent norms. In particular
`[L_p(ℝ^d), W^m_p(ℝ^d)]_θ = H^{θm,p}(ℝ^d)` for every integer `m ≥ 1`.
*Source:* Bergh–Löfström 1976, Theorem 6.4.5, formula (7). *Needs:* IN-E1, SO-D1 of
[Sobolev spaces](sobolev-spaces.md), `Rd.memSobolevW_iff_memSobolev_bessel`.
*Route:* The Bessel potentials reduce to `s₀ = 0`. The imaginary powers `⟨D⟩^(iτ)` satisfy
Mihlin's condition with constant `c (1 + |τ|)^N`, so by SO-D1 they are bounded on `L_p` with norm
at most `c' (1 + |τ|)^N`; then `F(z) = e^(δ(z-θ)²) ⟨D⟩^((θ-z)s₁) u` gives one inclusion, and the
same family with the three-lines theorem on pairings with Schwartz functions the other.

*Size of part E:* about 3 500 lines of Lean.

## Order

* Part A first: IN-A1 to IN-A4 need only the project, IN-A5 follows (for fine indices below `1`
  after QB-F2), and IN-A6 and IN-A7 build on IN-A5.
* Part B: IN-B1 and IN-B2 need only the project; IN-B3 needs IN-A5 and IN-B2, IN-B4 needs IN-B1
  and IN-B2.
* Part C: IN-C1 needs only the project; IN-C2 needs IN-A5.
* Part D needs only the project. In Part E, IN-E1 and IN-E2 need only Mathlib and the project,
  IN-E3 needs IN-D2, and IN-E4 needs IN-E1 and SO-D1 of [Sobolev spaces](sobolev-spaces.md).
* IN-A1 to IN-A5 come next: IN-B3 and IN-C2 rest on them, and IN-A1 and IN-A2 also serve
  [Sobolev spaces](sobolev-spaces.md).

Altogether about 11 000 lines of Lean.

## Beyond this roadmap

* The Lorentz form of IN-C1 for subadditive operators, restricted weak type, and Calderón's
  interpolation theorem (Bergh–Löfström, Theorem 5.3.4).
* IN-B4 for `0 < p₀, p₁ < 1` (DeVore–Popov 1988, Corollary 6.3, on the cube by splines); it lies
  beyond the quasi-Banach range as well.
* The duality theorems of the real and the complex method (Bergh–Löfström, Theorems 3.7.1 and
  4.5.1), Calderón's upper method and the reiteration theorem of the complex method.
* Interpolation of `L_p` with change of measure (Stein–Weiss; Bergh–Löfström, §5.4 and §5.5),
  vector-valued `L_p`, and multilinear interpolation.
* The complex method for quasi-Banach spaces, and complex interpolation of Besov and
  Triebel–Lizorkin spaces and of `H^{s,p}` with different `p`.

## Related work

* The Carleson project ([carleson]) has the rearrangement and Lorentz quasi-norms, restricted weak
  type, and the off-diagonal Marcinkiewicz theorem for subadditive operators (Becker et al. 2026,
  Theorem 4.2.1; IN-A1, IN-C1); its Lorentz form of the theorem is under construction.
* Tau Ceti's library ([tauceti]) has couples of normed spaces with the K-method for
  `1 ≤ q ≤ ∞` and the complex method; the decreasing rearrangement and Lorentz quasi-norms on
  every measure space, with `‖f‖_{p,p} = ‖f‖_p` and `L_{p,q₀} ⊆ L_{p,q₁}`;
  `K(t, f; L_1, L_∞) = ∫_0^t f*` and `(L_1, L_∞)_{θ,q} = L_{p,q}` for `1 ≤ q ≤ ∞`; the inclusion
  `L_{p,q} ⊆ (L_{p₀}, L_{p₁})_{θ,q}`; the off-diagonal Marcinkiewicz theorem for finite exponents
  with `p₀ ≠ p₁`; `[L_{p₀}, L_{p₁}]_θ = L_p` with equal norms for σ-finite measures; the
  Riesz–Thorin theorem for complex scalars; and `[H^{s₀,2}, H^{s₁,2}]_θ = H^{s,2}`. This overlaps
  IN-A1, IN-A3 to IN-A5, IN-C1, IN-E1, IN-E2 and the case `p = 2` of IN-E4; its upper method,
  half of Calderón's duality theorem and the complex interpolation of Bochner spaces touch the
  goals beyond this roadmap.
* Tau Ceti, [PDE][tc-pde]: §2.2 (B9) asks for the Riesz–Thorin theorem with complex scalars and
  the off-diagonal Marcinkiewicz theorem for subadditive operators (IN-C1, IN-E2).
* Tau Ceti, [NoncommutativeIntegration][tc-ni]: §2.2 to §2.5 specify couples, the complex
  method with its reiteration and duality, the real method, `(L_1, L_∞)_{θ,q} = L_{p,q}` and
  `[L_{p₀}, L_{p₁}]_θ = L_p` (IN-A4, IN-A5, IN-E1 to IN-E3).
* Tau Ceti, [MarcinkiewiczSpaces][tc-ms]: §1.1 to §1.3 build distribution functions and
  rearrangements and the formula `∫_0^t f* = inf_c (∫ (|f| - c)₊ dμ + tc)`, the K-functional of
  `(L_1, L_∞)` (IN-A1, IN-A3).
* Tau Ceti, [PseudodifferentialOperators][tc-psdo] §5.3 asks for the complex method and
  `[H^{s₀,p₀}, H^{s₁,p₁}]_θ = H^{s,p}` (IN-E1, IN-E4); [OperatorsOnBochnerSpaces][tc-bochner]
  §3.1 to §3.3 interpolate Bochner spaces by both methods, §4.1 quantifies Marcinkiewicz's theorem.
* [MultilinearInterpolation][mli] (van Doorn, Portegies, Rothgang, Viana Reis) treats the K- and
  the J-method for couples of extended quasi-norms and states the J-method and
  `(L_{p₀,q₀}, L_{p₁,q₁})_{θ,q} = L_{p,q}`, both under construction (IN-A5, IN-D1).
* Mathlib (`v4.36.0` and current master) has the three-lines theorem and the layer cake formula,
  and no weak `L_p`, Lorentz spaces, rearrangements of functions, interpolation spaces or
  Riesz–Thorin theorem.

[carleson]: https://github.com/fpvandoorn/carleson
[tauceti]: https://github.com/TauCetiProject/TauCeti
[tc-pde]: https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/PDE
[tc-ni]: https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/NoncommutativeIntegration
[tc-ms]: https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/MarcinkiewiczSpaces
[tc-psdo]: https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/PseudodifferentialOperators
[tc-bochner]: https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/OperatorsOnBochnerSpaces
[mli]: https://github.com/lua-vr/MultilinearInterpolation

## References

* L. Becker et al., *Formalizing Carleson's theorem in Lean*, preprint, 2026,
  [arXiv:2609.31334](https://arxiv.org/abs/2609.31334).
* C. Bennett, R. Sharpley, *Interpolation of Operators*, Pure and Applied Mathematics **129**,
  Academic Press, 1988.
* J. Bergh, J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren der mathematischen
  Wissenschaften **223**, Springer-Verlag, 1976,
  [doi:10.1007/978-3-642-66451-9](https://doi.org/10.1007/978-3-642-66451-9).
* A. P. Calderón, *Intermediate spaces and interpolation, the complex method*, Studia Math.
  **24** (1964), 113–190, [doi:10.4064/sm-24-2-113-190](https://doi.org/10.4064/sm-24-2-113-190).
* R. A. DeVore, *Nonlinear approximation*, Acta Numer. **7** (1998), 51–150,
  [doi:10.1017/S0962492900002816](https://doi.org/10.1017/S0962492900002816).
* R. A. DeVore, V. A. Popov, *Interpolation of Besov spaces*, Trans. Amer. Math. Soc. **305**
  (1988), 397–414,
  [doi:10.1090/S0002-9947-1988-0920166-3](https://doi.org/10.1090/S0002-9947-1988-0920166-3).
* G. H. Hardy, J. E. Littlewood, G. Pólya, *Inequalities*, 2nd ed., Cambridge University Press,
  1952.
* J. Peetre, *Espaces d'interpolation et théorème de Soboleff*, Ann. Inst. Fourier **16** (1966),
  279–317, [doi:10.5802/aif.232](https://doi.org/10.5802/aif.232).
* E. M. Stein, G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton
  University Press, 1971, [doi:10.1515/9781400883899](https://doi.org/10.1515/9781400883899).
