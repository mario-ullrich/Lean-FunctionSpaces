# Besov and Sobolev spaces on measure spaces

Part of [Characterizations of Function Spaces](../README.md). Blueprint: part *Approximation
spaces*, chapters *Besov spaces and their embeddings*, *Sobolev spaces and their embeddings* and
*Spectral schemes*; part *Besov spaces*, the opening of chapter *Filtrations and martingale
differences*; part *Tools from analysis*, the section *Doubling measures and Gaussian integrals*
of chapter *Convolution and the Fourier transform on `ℝ^d`*.

For a finite measure space `(Ω, μ)` and a scheme of functions `S`, an approximation scheme in
`L_∞(μ)` (`FunctionScheme μ`), the Besov space `B^s_{p,q}(Ω, S)` is defined for every
`0 < p ≤ ∞` and `0 < q ≤ ∞` through the couple `(‖·‖_p, complexity)` of `S` in `L_p(μ)`, with
Pietsch's quasi-norm `‖((n + 1)^(s - 1/q) E_n(f)_p)_n‖_{ℓ_q}` (`FunctionScheme.besovNorm`). For
`1 ≤ p ≤ ∞` it is the approximation space `A^s_q(L_p(μ), S^(p))`, where `S^(p)` is the image of
`S` under the inclusion `L_∞(μ) ↪ L_p(μ)`. The Besov embeddings hold for every
`0 < p ≤ r ≤ ∞` under a Nikolskii inequality for the scheme: the Nikolskii inequality bounds the
blocks of near-best approximants of `f` in `L_r`, the approximants converge to `f` in measure,
and Fatou's lemma bounds the error in `L_r` (the transfer of near-best sequences of [Tools from
analysis](Analysis.md)); Hardy's inequality for tails of [Approximation
spaces](ApproximationSpaces.md) sums the bounds. The blocks of near-best approximants decompose
every element of `B^s_{p,q}`, and the E-spaces of the couple of `S` in `L_p` give the real
interpolation spaces of the Besov spaces, for every `0 < p ≤ ∞`. Spectral schemes in a Hilbert
space give the Sobolev spaces `H^s` with Jackson and Bernstein constants `1`, and their dyadic
Fourier blocks characterise `A^s_q` (`SpectralScheme.memApprox_iff_blockNorm_lt_top`). A compact
dense embedding `J : V → H` of Hilbert spaces gives such a scheme, from the eigenvectors of
`J J†` (`CompactDenseEmbedding.spectralScheme`). Orthonormal bases of continuous functions with
levels (continuous spectral bases), modelled on the eigenfunctions of the Laplacian on a compact
manifold, enter as a hypothesis; their smooth spectral multipliers are bounded on every `L_p`,
`1 ≤ p ≤ ∞`, under a uniform `L_1` bound of their kernels, also a hypothesis, and give a Bessel
potential of every order `r > 0` on `L_p`, which for `p = 2` has the range `H^r`. Its range is a
Sobolev space with Jackson's and Bernstein's inequalities, so the Besov spaces of the basis are the
real interpolation spaces between `L_p` and this range. Under the same bound and the local Weyl
bound the diffusion polynomials satisfy the Nikolskii inequality for every `0 < p ≤ ∞`, and smooth
dyadic blocks describe their Besov spaces for every `1 ≤ p ≤ ∞`. The frequencies of the basis
define a heat semigroup and its heat kernel. A Gaussian upper bound of the heat kernel on a
doubling space, or a power Gaussian bound for power volumes, gives two `L_2` estimates, the
Davies–Gaffney estimate and a tail bound, and these give the kernel bound. The trigonometric
polynomials on the torus and the dyadic step functions on `[0, 1)` are the concrete instances of
the Nikolskii theory ([The torus](Torus.md),
[Intervals, the cube, splines and wavelets](IntervalCube.md)), and the Fourier basis of the torus is
the concrete continuous spectral basis, with the kernel bound. The compact dense embeddings have
the Dirichlet, Neumann and chart-form eigenbases as instances
([Manifolds and eigenbases](Manifolds.md)). A filtration gives a projection scheme, whose
approximation spaces are described by martingale differences. On pseudo-metric spaces, doubling
measures bound Gaussian integrals by the volume of one ball (folder `MeasureSpaces/Metric`).
The `L_p` tools are in [Tools from analysis](Analysis.md).

## Main results

* **Besov spaces of a scheme for `0 < p ≤ ∞`.** Let `μ` be a finite measure on `Ω`, `S` a scheme
  of functions and `0 < p ≤ ∞`. The couple of `S` in `L_p` consists of the quasi-norm
  `N₀(f) = ‖f‖_p` and the complexity `N₁(f) = inf {n : f ∈ ι_{∞,p}(S_n)}`, and `∞` if there is
  none, with the inclusion `ι_{∞,p} : L_∞ ↪ L_p` (`FunctionScheme.lpCouple`); it is quasi-normed
  with Mathlib's constant `LpAddConst p` (`FunctionScheme.isQuasiNormed_lpCouple`), satisfies
  `N₀(f + g)^ρ ≤ N₀(f)^ρ + N₀(g)^ρ` with `ρ = min(1, p)`
  (`FunctionScheme.lpCouple_norm0_add_rpow_min_le`), and for every `f ∈ L_p` and real `s` there are
  near-best approximants `b_k ∈ S_{2^k}` with `‖f - b_k‖_p ≤ E_{2^k}(f)_p + ‖f‖_p 2^(-k(s+1))`
  (`FunctionScheme.exists_nearBest_lpCouple`). For `0 < q ≤ ∞` and real `s`, `f ∈ B^s_{p,q}` iff
  Pietsch's quasi-norm `‖((n + 1)^(s - 1/q) E_n(f)_p)_n‖_{ℓ_q}` is finite
  (`FunctionScheme.MemBesov`, `FunctionScheme.besovNorm`). For `s ≥ 0` this holds iff the dyadic
  norm `‖f‖_p + ‖(2^(ks) E_{2^k}(f)_p)_k‖_{ℓ_q}` is finite
  (`FunctionScheme.memBesov_iff_eNormDyadic_lt_top`), so for `s > 0`, and for `s = 0` with `q = ∞`,
  `B^s_{p,q}` is the space `E_{s,q}` of the couple (`FunctionScheme.memBesov_iff_memEMethod`), and
  for `s ≥ 0` it is a real subspace of `L_p` (`FunctionScheme.besovSpace`). For `1 ≤ p ≤ ∞` it is
  the approximation space `A^s_q(L_p(μ), S^(p))` (`FunctionScheme.memBesov_iff_memApprox`). The
  spaces decrease in the smoothness and the fine index: `B^s_{p,q} ⊆ B^t_{p,q'}` for `0 ≤ t < s`,
  and for `t = s ≥ 0` with `q ≤ q'` (`FunctionScheme.MemBesov.mono`). For `0 < p ≤ r ≤ ∞` the
  inclusion `ι_{r,p} : L_r ↪ L_p` maps `B^s_{r,q}` into `B^s_{p,q}` with
  `‖ι_{r,p} f‖_{B^s_{p,q}} ≤ μ(Ω)^(1/p - 1/r) ‖f‖_{B^s_{r,q}}`
  (`FunctionScheme.besovNorm_inclusion_le`, `FunctionScheme.MemBesov.inclusion`). For a scheme `T`
  of bounded continuous functions on a topological space `Ω` with its Borel σ-algebra, the classes
  of the elements of its approximation space `A^s_q` in the sup norm lie in `B^s_{p,q}` of the
  scheme of `T` (`FunctionScheme.MemBesov.of_sup`).
* **Besov embeddings.** Let `μ` be a finite measure on `Ω` and `S` a scheme of functions with the
  Nikolskii property of dimension `D ≥ 0`: for every `1 ≤ p ≤ ∞` there is `C` with
  `‖a‖_∞ ≤ C n^(D/p) ‖a‖_p` for all `a ∈ S_n`, `n ≥ 1` (the hypothesis
  `FunctionScheme.HasNikolskii`, proved for the trigonometric polynomials on the torus,
  `Torus.trigScheme_hasNikolskii`, and for the dyadic step functions on `[0, 1)` with `D = 1`,
  `Haar.hasNikolskii_haarScheme`). Then such a bound holds for every `0 < p ≤ ∞`, and
  `‖a‖_r ≤ C' n^(D(1/p - 1/r)) ‖a‖_p` for `0 < p ≤ r ≤ ∞` (Ditzian–Prymak;
  `FunctionScheme.HasNikolskii.exists_eLpNorm_top_le`,
  `FunctionScheme.HasNikolskii.exists_eLpNorm_le_of_le`). The embeddings use only the bound at
  the source exponent `p`, the Nikolskii bound at `p` (`FunctionScheme.HasNikolskiiAt`, given by
  the property through `FunctionScheme.HasNikolskii.hasNikolskiiAt`), from which the inequality
  from `L_p` to every `L_r`, `p ≤ r ≤ ∞`, follows by interpolation
  (`FunctionScheme.HasNikolskiiAt.exists_eLpNorm_le_mul`); the theorems below take this bound as
  their hypothesis. Let `0 < p ≤ r ≤ ∞`, `0 < q ≤ ∞` and `α = D (1/p - 1/r) < s`, and write
  `‖f‖^(p)_{s,q} = ‖f‖_p + ‖(2^(ks) E_{2^k}(f)_p)_k‖_{ℓ_q}` for the dyadic norm of the couple of
  `S` in `L_p`. There is `M < ∞` such that every `f ∈ L_p` with `‖f‖^(p)_{s,q} < ∞` is the
  inclusion of some `g ∈ L_r` with
  `‖g‖^(r)_{s-α,q} ≤ M ‖f‖^(p)_{s,q}` (the method of DeVore–Popov, and Kerkyacharian–Petrushev
  for Dirichlet spaces; `FunctionScheme.exists_uniform_inclusion_eq_of_nikolskii`). Hence every
  `f ∈ B^s_{p,q}` belongs to `L_r` and to `B^{s-α}_{r,q}`
  (`FunctionScheme.MemBesov.exists_inclusion_eq_of_nikolskii`), and for `s > D/p` to `L_∞` and
  to `B^{s-D/p}_{∞,q}`
  (`FunctionScheme.MemBesov.exists_inclusion_eq_top`). For schemes with continuous approximants
  (`FunctionScheme.HasContinuousApproximants`), such as the scheme of a scheme of bounded
  continuous functions (`FunctionScheme.ofContinuous`), on a topological space `Ω` with its Borel
  σ-algebra, with `μ` charging every nonempty open set and for `s > D/p`, every `f ∈ B^s_{p,q}`
  has a bounded continuous representative
  (`FunctionScheme.MemBesov.exists_boundedContinuous_of_nikolskii`).
* **Besov spaces interpolate.** For every scheme of functions `S`, `0 < p ≤ ∞` and `0 < η < 1`,
  the real interpolation spaces of the continuous K-method of the couples of dyadic quasi-norms
  are `(L_p, B^{s₁}_{p,q₁})_{η,q} = B^{ηs₁}_{p,q}` for `s₁ > 0` and `0 < q₁, q ≤ ∞`, and
  `(B^{s₀}_{p,q₀}, B^{s₁}_{p,q₁})_{η,q} = B^{(1-η)s₀+ηs₁}_{p,q}` for `0 < s₀ < s₁` and
  `1 ≤ q₀, q₁, q ≤ ∞` (`FunctionScheme.memKMethod_lpBesovCouple_iff`,
  `FunctionScheme.memKMethod_besovCouple_iff`). In particular
  `B^s_{p,q} = (L_p, B^r_{p,q₁})_{s/r,q}` for `0 < s < r` and `0 < q, q₁ ≤ ∞` (DeVore, Acta
  Numer. 7 (1998), (4.32), for the classical spaces;
  `FunctionScheme.memBesov_iff_memKMethod_lpBesovCouple`). The couples are
  couples of E-spaces of the couple of `S` in `L_p`, so these are the representation and the
  reiteration theorem for E-spaces of [Approximation spaces](ApproximationSpaces.md); for
  `p ≥ 1` they are couples of approximation spaces
  (`FunctionScheme.besovCouple_eq_approxCouple`,
  `FunctionScheme.lpBesovCouple_eq_leftApproxCouple`). The couples of Pietsch's quasi-norms
  `FunctionScheme.besovNorm` have the same interpolation spaces
  (`FunctionScheme.memKMethod_besovNormCouple_iff`,
  `FunctionScheme.memKMethod_lpBesovNormCouple_iff`).
* **Block decompositions.** For every scheme of functions `S`, `0 < p ≤ ∞`, `s > 0` and
  `0 < q ≤ ∞`, `f ∈ B^s_{p,q}` iff `f = ∑_k g_k` almost everywhere with approximants
  `g_k ∈ S_{2^k}` and `(2^(ks) ‖g_k‖_p)_k ∈ ℓ_q`, with equivalent quasi-norms (DeVore–Popov for
  dyadic splines; `FunctionScheme.memBesov_iff_exists_blocks`,
  `FunctionScheme.eNormDyadic_le_of_blocks`, `FunctionScheme.exists_blocks_of_memBesov`). The
  partial sums of every series of essentially bounded functions with almost everywhere sum `f`
  and `(2^(ks) ‖g_k‖_p)_k ∈ ℓ_q`, `s > 0`, converge to `f` in `L_p` and in measure
  (`FunctionScheme.tendsto_eLpNorm_sub_sum_of_blocks`). This is the block decomposition of the
  spaces `E_{s,q}` of a `ρ`-normed couple of [Approximation spaces](ApproximationSpaces.md) for
  the couple of `S` in `L_p`, with `ρ = min(1, p)`.
* **Sobolev embeddings.** Call a normed space `V` with an injective bounded map into `L_p(μ)` a
  Sobolev space of order `s` for `S` (the hypothesis structure `FunctionScheme.SobolevSpace`) if it
  satisfies Jackson's inequality `E_n(f)_p ≤ C n^(-s) ‖f‖_V` and Bernstein's inequality (every
  `a ∈ S_n` lies in `V` with `‖a‖_V ≤ C n^s ‖a‖_p`). For `S` with the Nikolskii property of
  dimension `D ≥ 0`, `1 ≤ p ≤ r ≤ ∞`, Sobolev spaces `V` of order `s` in `L_p` and `V'` of order
  `t` in `L_r`, with `V'` complete, and `t - D/r < s - D/p`, every element of `V` lies in `V'`
  (`FunctionScheme.SobolevSpace.exists_eq_inclusion'`); for schemes with continuous approximants
  and `s > D/p` every element of `V` has a bounded continuous representative
  (`FunctionScheme.SobolevSpace.exists_boundedContinuous`). The
  instances of the structure are the spaces `H^s`, `p = 2`, on the torus and for a continuous
  spectral basis (`Torus.periodicSobolevSpace`, `ContinuousSpectralBasis.sobolevSpace`), and the
  Bessel potential spaces `J_r(L_p)` of diffusion polynomials for every `1 ≤ p ≤ ∞` under the
  kernel bound (`ContinuousSpectralBasis.KernelBound.lpSobolevSpace`). Both conditions are strict:
  the passage from `V` to `B^s_{p,∞}` and back from `B^t_{r,1}` to `V'` loses the fine index at
  both ends. Interpolation keeps it: for a Sobolev space `ι : V → L_p` of order `r`, `0 < s < r`
  and `0 < q ≤ ∞`, `B^s_{p,q} = (L_p, ι(V))_{s/r,q}` with the range couple
  `(‖f‖_p, ‖f‖_p + inf {‖v‖ : ι v = f})` (`FunctionScheme.SobolevSpace.memBesov_iff_memKMethod`;
  on the torus `Torus.periodic_memBesov_iff_memKMethod_sobolev`, for a continuous spectral basis
  `ContinuousSpectralBasis.memBesov_iff_memKMethod_sobolev`).
* **Spectral schemes of compact dense embeddings.** An injective compact self-adjoint operator on
  a Hilbert space has a Hilbert basis of eigenvectors with nonzero eigenvalues
  (`ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero`, statement from
  TauCeti; the basis `ContinuousLinearMap.eigenHilbertBasis`). Let `J : V → H` be a compact
  injective bounded linear map with dense range between complex Hilbert spaces
  (`CompactDenseEmbedding`). Then `H` has a Hilbert basis `(e_i)` of eigenvectors of `J J†` with
  eigenvalues `σ_i²`, `σ_i = ‖J† e_i‖ > 0`, and `v_i = σ_i⁻¹ J† e_i` is a Hilbert basis of `V`
  (`CompactDenseEmbedding.eigenBasis`, `CompactDenseEmbedding.singularBasis`); for every `ε > 0`
  only finitely many `σ_i` are at least `ε` (`CompactDenseEmbedding.finite_setOf_le_singularValue`).
  With the levels `⌊σ_i⁻¹⌋` the basis is a spectral scheme (`CompactDenseEmbedding.spectralScheme`),
  and for `0 < θ < 1` and `1 ≤ q ≤ ∞`, `(H, J(V))_{θ,q} = A^θ_q`
  (`CompactDenseEmbedding.memKMethod_iff_memApprox`); for `s > 0`, `f ∈ A^s_2` iff
  `∑_i σ_i^(-2s) |⟨e_i, f⟩|² < ∞` (`CompactDenseEmbedding.memApprox_two_iff`). The Dirichlet and
  Neumann Laplacians and the chart forms of compact manifolds are instances
  ([Manifolds and eigenbases](Manifolds.md)).
* **Spaces with a continuous spectral basis.** Let `μ` be a finite Borel measure on a
  topological space `M`, and `(e_i)` an orthonormal basis of `L_2(μ)` of bounded continuous
  functions with levels `λ(i) ∈ ℕ`, finitely many of each level (`ContinuousSpectralBasis`). The
  model is the eigenbasis of the Laplacian on a compact Riemannian manifold with
  `λ(i) = ⌊√λ_i⌋`; the structure consists of the basis, its levels and its continuous
  representatives, and the torus is an instance (`Torus.fourierEigenbasis`). For the scheme of
  the spans of `{e_i : λ(i) < n}` and `s > 0`, `f ∈ B^s_{2,2}` iff
  `∑_i (1 + λ(i))^(2s) |⟨e_i, f⟩|² < ∞` (`ContinuousSpectralBasis.memBesov_two_two_iff`). If
  moreover `∑_{λ(i) < n} |e_i(x)|² ≤ C n^D` for all `x` and `n ≥ 1` (the local Weyl bound, the
  hypothesis `ContinuousSpectralBasis.LocalWeylBound`, proved on the torus), then
  `‖a‖_∞^p ≤ C n^D ‖a‖_p^p` for `0 < p ≤ 2` and `a` in the span of level `< n`
  (`ContinuousSpectralBasis.norm_rpow_le_of_localWeyl`), so the scheme of the basis satisfies
  the Nikolskii bound at every `0 < p ≤ 2` (`ContinuousSpectralBasis.hasNikolskiiAt_basisScheme`).
  Hence, if `D ≥ 0`, for `0 < p ≤ 2`, `p ≤ r ≤ ∞`, `0 < q ≤ ∞` and `s > D(1/p - 1/r)`,
  `B^s_{p,q} ⊆ B^{s-D(1/p-1/r)}_{r,q}`, and, if moreover `μ` charges every nonempty open set, for
  `s > D/p` every element of `B^s_{p,q}` has a bounded continuous representative
  (`ContinuousSpectralBasis.memBesov_exists_inclusion_eq_of_localWeyl`,
  `ContinuousSpectralBasis.memBesov_exists_boundedContinuous_of_localWeyl`). For `s > 0` with
  `2s > D` every `f` with `∑_i (1 + λ(i))^(2s) |⟨e_i, f⟩|² < ∞` has a bounded continuous
  representative (`ContinuousSpectralBasis.exists_continuous_of_localWeyl`).
* **Spectral multipliers of a continuous spectral basis on `L_p`.** Let `(e_i)` be a continuous
  spectral basis with representatives `ẽ_i`, and `ν_i ≥ 0` frequencies comparable to the levels,
  `λ(i) ≤ c (ν_i + 1)` and `ν_i ≤ c (λ(i) + 1)` with `c ≥ 1`
  (`ContinuousSpectralBasis.FrequencyBound`; for a Laplacian `ν_i = √λ_i`). For `1 ≤ p ≤ ∞`,
  `f ∈ L_p` has the coefficients `⟨ẽ_i, f⟩ = ∫ conj(ẽ_i) f dμ`
  (`ContinuousSpectralBasis.spectralCoeff`), and for a compactly supported real `h` and `k ∈ ℕ`
  the multiplier `T_{h,k} f = ∑_i h(ν_i²/4^k) ⟨ẽ_i, f⟩ ẽ_i` (`ContinuousSpectralBasis.multiplier`)
  is the integral operator of the kernel `κ_{h,k}(x, y) = ∑_i h(ν_i²/4^k) ẽ_i(x) conj(ẽ_i(y))`,
  with `|κ(x, y)| = |κ(y, x)|` (`ContinuousSpectralBasis.multiplierBCF_apply`,
  `ContinuousSpectralBasis.norm_multiplierKernel_symm`); it multiplies the coefficients by
  `h(ν_i²/4^k)`, its values are diffusion polynomials, and the multipliers at different exponents
  agree (`ContinuousSpectralBasis.spectralCoeff_multiplier`,
  `ContinuousSpectralBasis.multiplier_mem_basisScheme`,
  `ContinuousSpectralBasis.multiplier_inclusion`). Assume the kernel bound: for every smooth
  compactly supported real `h` there is `C_h < ∞` with `∫ |κ_{h,k}(x, y)| dμ(y) ≤ C_h` for all `k`
  and `x` (the hypothesis `ContinuousSpectralBasis.KernelBound`, under geometric hypotheses a
  theorem of Coulhon–Kerkyacharian–Petrushev 2012, Theorem 3.4 with the estimate (2.10), and of
  Maggioni–Mhaskar 2008, stated in Mhaskar, arXiv:1612.02368, Theorem 6 and Proposition 4(b);
  proved on the torus, `Torus.kernelBound_fourierEigenbasis`).
  Then, by Schur's test, one constant `C_h` bounds `‖T_{h,k}‖_{L_p → L_p}` for every `k` and every
  `1 ≤ p ≤ ∞` (`ContinuousSpectralBasis.KernelBound.exists_norm_multiplier_le`); on `L_2`,
  `‖T_{h,k}‖ ≤ sup |h|` without the kernel bound
  (`ContinuousSpectralBasis.norm_multiplier_two_le`). For the smooth cut-off `η`
  equal to `1` on `[-1, 1]` and `0` outside `(-4, 4)` (`ContinuousSpectralBasis.spectralCutoff`),
  `T_{η,k} f → f` in `L_p` for `1 ≤ p < ∞`
  (`ContinuousSpectralBasis.KernelBound.tendsto_multiplier_spectralCutoff`), so the diffusion
  polynomials are dense in `L_p` (`ContinuousSpectralBasis.KernelBound.dense_basisScheme`); and for
  every `1 ≤ p ≤ ∞` an element of `L_p` is determined by its coefficients
  (`ContinuousSpectralBasis.KernelBound.spectralCoeff_injective`), for `2 ≤ p ≤ ∞` without the
  kernel bound (`ContinuousSpectralBasis.spectralCoeff_injective_of_two_le`).
* **The Bessel potential of a continuous spectral basis on `L_p`.** With the cut-off `η` and the
  dyadic bump `φ(v) = η(v) - η(4v)`, `η(u) + ∑_{k=1}^N φ(u/4^k) = η(u/4^N)`, which is `1` for
  `|u| ≤ 4^N` (`ContinuousSpectralBasis.dyadicBump`,
  `ContinuousSpectralBasis.spectralCutoff_add_sum_dyadicBump`). The weight
  `w_r(u) = η(u) + (1 - η(u)) |u|^(-r/2)` (`ContinuousSpectralBasis.potentialWeight`) is smooth and
  positive, with `(1 + u)^(-r/2) ≤ w_r(u) ≤ 5^(r/2) (1 + u)^(-r/2)` for `u ≥ 0`, `r ≥ 0`, and with
  the smooth compactly supported functions `h_r(v) = φ(v) |v|^(-r/2)`, `g_r(v) = φ(v) |v|^(r/2)`
  (`ContinuousSpectralBasis.rpowBump`) and `g_0(u) = η(u/4) / w_r(u)`
  (`ContinuousSpectralBasis.lowInvWeight`), `w_r(u) = η(u) + ∑_{k ≥ 1} 2^(-kr) h_r(u/4^k)` and
  `w_r(u)⁻¹ = g_0(u) + ∑_{k ≥ 2} 2^(kr) g_r(u/4^k)`, sums with finitely many nonzero terms
  (`ContinuousSpectralBasis.hasSum_potentialWeight`,
  `ContinuousSpectralBasis.hasSum_inv_potentialWeight`). The Bessel potential
  `J_r = T_{η,0} + ∑_{k ≥ 1} 2^(-kr) T_{h_r,k}` on `L_p`, `1 ≤ p ≤ ∞`
  (`ContinuousSpectralBasis.spectralBesselPotential`), uses only these fixed multipliers. Under the
  kernel bound and for `r > 0` the series converges in operator norm, `J_r` multiplies the
  coefficients by `w_r(ν_i²)`, it is injective, and `f ∈ J_r(L_p)` iff some `g ∈ L_p` has the
  coefficients `w_r(ν_i²)⁻¹ ⟨ẽ_i, f⟩`
  (`ContinuousSpectralBasis.KernelBound.spectralCoeff_spectralBesselPotential`,
  `ContinuousSpectralBasis.KernelBound.spectralBesselPotential_injective`,
  `ContinuousSpectralBasis.KernelBound.mem_range_spectralBesselPotential_iff`). For `p = 2` the
  series converges without the kernel bound, and the range of `J_r` is the Sobolev space `H^r` of
  the spectral scheme, since `w_r(ν_i²)⁻¹ ≍ (1 + λ(i))^r`
  (`ContinuousSpectralBasis.range_spectralBesselPotential_two`).
* **Jackson's and Bernstein's inequalities for diffusion polynomials in `L_p`.** Under the kernel
  bound, for `r > 0` and `1 ≤ p ≤ ∞`, the Bessel potential `J_r` satisfies Jackson's inequality
  `E_n(J_r g)_p ≤ C n^(-r) ‖g‖_p` and Bernstein's inequality: every diffusion polynomial `a` of
  level `< n` is `J_r y` with `‖y‖_p ≤ C n^r ‖a‖_p`
  (`ContinuousSpectralBasis.KernelBound.exists_jacksonBound_spectralBesselPotential`,
  `ContinuousSpectralBasis.KernelBound.exists_liftBound_spectralBesselPotential`). Jackson's
  inequality rests on `J_r - T_{η,N} J_r = ∑_{k ≥ N + 1} 2^(-kr) T_{h_r,k}` for `N ≥ 1`, Bernstein's
  on the partial inverse `P_N = T_{g_0,0} + ∑_{k=2}^{N+1} 2^(kr) T_{g_r,k}`, which inverts `J_r` on
  the elements without coefficients at frequencies above `2^(N+1)`
  (`ContinuousSpectralBasis.KernelBound.hasSum_sub_multiplier_comp_spectralBesselPotential`,
  `ContinuousSpectralBasis.spectralBesselPartialInv`). So `J_r(L_p)` is a Sobolev space of order
  `r` for the scheme of the basis in `L_p` (`ContinuousSpectralBasis.KernelBound.lpSobolevSpace`),
  and for `0 < s < r` and `1 ≤ q ≤ ∞`, `B^s_{p,q} = (L_p, J_r(L_p))_{s/r,q}` for the continuous
  K-method
  (`ContinuousSpectralBasis.KernelBound.memBesov_iff_memInclKMethod_spectralBesselPotential`); for
  `0 < q ≤ ∞` the same holds with the range couple `(‖f‖_p, ‖f‖_p + Y_r(f))`,
  `Y_r(f) = inf {‖g‖_p : J_r g = f}`
  (`ContinuousSpectralBasis.KernelBound.memBesov_iff_memKMethod_spectralBesselPotential`).
  Moreover `J_r(L_p) ⊆ B^r_{p,∞}`, and `B^t_{p,q} ⊆ J_s(L_p)` for `0 < s < t` and `0 < q ≤ ∞`
  (`ContinuousSpectralBasis.KernelBound.memBesov_top_spectralBesselPotential`,
  `ContinuousSpectralBasis.KernelBound.exists_spectralBesselPotential_eq_of_memBesov`). These
  mirror Coulhon–Kerkyacharian–Petrushev 2012, Theorems 3.13 (Bernstein), 3.15 (Jackson) and
  3.16 (interpolation; there for their approximation spaces `A^s_{p,q}`, which they identify with
  Besov spaces in their Section 6), and Mhaskar, arXiv:1612.02368, Proposition 5(b), (c), proved
  in Maggioni–Mhaskar, Appl. Comput. Harmon. Anal. 24 (2008), Theorem 6.1, with `J_r` in place of
  the powers of the operator.
* **The Nikolskii inequality of diffusion polynomials for every `p`.** Under the local Weyl bound
  of dimension `D ≥ 0`, frequencies comparable to the levels and the kernel bound, the kernel of
  the cut-off multiplier is bounded by the local Weyl bound,
  `|κ_{η,k}(x, y)| ≤ C (6 c²)^D n^D` for `2^k ≤ 2 c n`
  (`ContinuousSpectralBasis.norm_multiplierKernel_spectralCutoff_le`), and every `a` in the span of
  level `< n` reproduces itself, `a(x) = ∫ κ_{η,k}(x, y) a(y) dμ(y)` at every point for
  `c n ≤ 2^k` (`ContinuousSpectralBasis.apply_eq_integral_multiplierKernel`). Schur's test at one
  point gives `|a(x)| ≤ C' n^(D/p) ‖a‖_p` for `1 ≤ p ≤ ∞` and `n ≥ 1`
  (`ContinuousSpectralBasis.enorm_apply_le_of_lintegral_multiplierKernel_le`; the argument of
  Coulhon–Kerkyacharian–Petrushev 2012, Proposition 3.12), so the scheme of the basis has the
  Nikolskii property of dimension `D` and the Nikolskii bound at every `0 < p ≤ ∞`
  (`ContinuousSpectralBasis.hasNikolskii_basisScheme_of_kernelBound`,
  `ContinuousSpectralBasis.hasNikolskiiAt_basisScheme_of_kernelBound`). Hence the Besov embeddings
  `B^s_{p,q} ⊆ B^{s-D(1/p-1/r)}_{r,q}` for `0 < p ≤ r ≤ ∞` and, if `μ` charges every nonempty
  open set, the continuity of `B^s_{p,q}` for `s > D/p` hold for every `0 < p ≤ ∞`
  (`ContinuousSpectralBasis.memBesov_exists_inclusion_eq_of_kernelBound`,
  `ContinuousSpectralBasis.memBesov_exists_boundedContinuous_of_kernelBound`).
* **Smooth dyadic blocks of diffusion polynomials.** Under the kernel bound, with frequencies
  comparable to the levels with constant `c ≤ 2^k₀`, the cut-off multipliers `T_{η,k+k₀}` fix
  the diffusion polynomials of level `< 2^k` and take values in those of level `< 2^(k+2k₀+2)`
  (`ContinuousSpectralBasis.cutoffProjectionScheme`). For every `1 ≤ p ≤ ∞`, `s > 0` and
  `1 ≤ q ≤ ∞`, `f ∈ B^s_{p,q}` iff
  `‖T_{η,k₀} f‖_p + ‖(2^(ks) ‖T_{η,k+k₀+1} f - T_{η,k+k₀} f‖_p)_k‖_{ℓ_q} < ∞`
  (`ContinuousSpectralBasis.memBesov_iff_dyadicBlocks`), the identification of
  Coulhon–Kerkyacharian–Petrushev 2012, Definition 6.1 and Proposition 6.2, for `1 ≤ q ≤ ∞`. A
  finite block quasi-norm makes `T_{η,k+k₀} f` converge, and the coefficients identify the limit
  with `f` (`ContinuousSpectralBasis.KernelBound.eq_of_tendsto_multiplier_spectralCutoff`), so the
  case `p = ∞` needs no density hypothesis. With the dyadic bump `φ(v) = η(v) - η(4v)` the block
  is one multiplier, `T_{η,k+1} - T_{η,k} = T_{φ,k+1}`
  (`ContinuousSpectralBasis.multiplier_dyadicBump`,
  `ContinuousSpectralBasis.memBesov_iff_dyadicBumpBlocks`).
* **Doubling measures and Gaussian integrals.** On a pseudo-metric space, a measure `μ` is
  doubling with constant `A` if `μ(B(x, 2r)) ≤ A μ(B(x, r))` for all `x` and `r`, with `B(x, r)`
  the open ball (`MeasureTheory.Measure.BallDoubling`, the condition of the Carleson project's
  `IsDoubling`). For `A ≤ 2^n` and `γ ≥ 1`, `μ(B(x, γr)) ≤ (2γ)^n μ(B(x, r))` and
  `μ(B(x, r)) ≤ (2(1 + ρ(x, y)/r))^n μ(B(y, r))`
  (`MeasureTheory.Measure.BallDoubling.measure_ball_mul_le`,
  `MeasureTheory.Measure.BallDoubling.measure_ball_le_of_dist`; Coulhon–Kerkyacharian–Petrushev
  2012, (2.1), (2.2)). A finite doubling measure `μ ≠ 0` has `A ≥ 1`, lives on a bounded space,
  and satisfies `μ(B(x, r)) ≥ c₁ r^(log₂ A)` for `0 < r ≤ 1`
  (`MeasureTheory.Measure.BallDoubling.exists_forall_dist_lt`,
  `MeasureTheory.Measure.BallDoubling.exists_mul_rpow_le_measureReal_ball`; their
  Proposition 2.1(a) and (2.5)). For every measure the shells `j R ≤ ρ(x, y) < (j + 1) R` give
  `∫ f dμ ≤ ∑_j b_j μ(B(x, (j + 1) R))` when `f ≤ b_j` on the `j`-th shell
  (`MeasureTheory.lintegral_le_tsum_mul_measure_ball`). Hence, if
  `μ(B(x, (j + 1) r)) ≤ W (j + 1)^m` for all `j`, then
  `∫ e^(-c ρ(x, y)²/r²) dμ(y) ≤ S(m, c) W` with `S(m, c) = ∑_j (j + 1)^m e^(-c j²)`, and the
  integral over `ρ(x, y) ≥ R` is at most `e^(-c' R²/r²) S(m, c - c') W` for `0 ≤ c' < c` and
  `R ≥ 0` (`MeasureTheory.lintegral_exp_neg_sq_dist_le_of_ball_le`,
  `MeasureTheory.setLIntegral_compl_ball_exp_neg_sq_dist_le_of_ball_le`); under doubling with
  `A ≤ 2^n` this holds with `m = n` and `W = 2^n μ(B(x, r))`, a bound by the volume of one ball
  (`MeasureTheory.Measure.BallDoubling.lintegral_exp_neg_sq_dist_le`,
  `MeasureTheory.Measure.BallDoubling.setLIntegral_compl_ball_exp_neg_sq_dist_le`).
* **The heat semigroup and the heat kernel of a continuous spectral basis.** For frequencies
  `ν_i` and `Re z ≥ 0`, the heat semigroup `e^(-zL) f = ∑_i e^(-z ν_i²) ⟨e_i, f⟩ e_i` is a
  diagonal operator of norm at most `1` with `e^(-(z+w)L) = e^(-zL) e^(-wL)` and adjoint
  `e^(-conj(z) L)` (`ContinuousSpectralBasis.heatSemigroup`, `SpectralScheme.diagOp`,
  `ContinuousSpectralBasis.heatSemigroup_add`, `ContinuousSpectralBasis.adjoint_heatSemigroup`).
  The heat form `⟨g, e^(-zL) f⟩ = ∑_i e^(-z ν_i²) ⟨e_i, f⟩ conj(⟨e_i, g⟩)` is bounded by
  `‖f‖ ‖g‖` and holomorphic on `Re z > 0` (`ContinuousSpectralBasis.norm_heatForm_le`,
  `ContinuousSpectralBasis.differentiableOn_heatForm`). Under the local Weyl bound of dimension
  `D` there are at most `C n^D μ(M)` indices of level `< n`, `‖ẽ_i‖_∞² ≤ C (λ(i) + 1)^D`, and with
  frequencies comparable to the levels `∑_i e^(-t ν_i²) ‖ẽ_i‖_∞² < ∞` for `t > 0`
  (`ContinuousSpectralBasis.card_spectralLevelSet_le`,
  `ContinuousSpectralBasis.norm_basisFun_sq_le`,
  `ContinuousSpectralBasis.summable_exp_neg_mul_norm_basisFun_sq`). Under this heat trace bound
  the heat kernel `p_t(x, y) = ∑_i e^(-t ν_i²) ẽ_i(x) conj(ẽ_i(y))` is Hermitian and measurable,
  its section `p_t(·, x)` lies in `L_2` with `‖p_t(·, x)‖_2² = p_{2t}(x, x)` and
  `e^(-sL) p_t(·, x) = p_{s+t}(·, x)`, and `e^(-tL)` is the integral operator of `p_t`
  (`ContinuousSpectralBasis.heatKernel`, `ContinuousSpectralBasis.measurable_heatKernel`,
  `ContinuousSpectralBasis.ofReal_norm_sq_heatSection`,
  `ContinuousSpectralBasis.heatSemigroup_heatSection`,
  `ContinuousSpectralBasis.heatSemigroup_apply_ae`). The three kinds of series (pointwise, in
  `C_b(M)`, in `L_2`) meet in `ContinuousSpectralBasis.toLp_tsum_smul_basisFun`.
* **Davies–Gaffney estimates and the `L_1` bound at complex times.** On a pseudo-metric space,
  two estimates for `0 < t ≤ 1` are named hypotheses: the Davies–Gaffney estimate
  `|⟨1_V g, e^(-tL) 1_U f⟩| ≤ C e^(-c r²/t) ‖f‖ ‖g‖` for sets `U`, `V` at distance at least `r`,
  and the tail bound `μ(B(x, γ√t)) ‖1_{B(x, r)ᶜ} p_t(·, x)‖_2² ≤ C γ^n e^(-c r²/t)` for `γ ≥ 1`
  (`ContinuousSpectralBasis.DaviesGaffney`, `ContinuousSpectralBasis.HeatTailBound`). The
  Phragmén–Lindelöf principle carries the first one to every `Re z > 0` with the decay
  `e^(-c r² Re(1/z))` and the constant `1`
  (`ContinuousSpectralBasis.DaviesGaffney.norm_heatForm_le_exp`;
  Coulhon–Sikora 2008, Proposition 2.2). On the shells of width `|w|/√σ` around `x` the two
  estimates combine, and summing over the shells gives
  `∫ |e^(-wL) p_σ(·, x)| dμ ≤ C' (|w|/σ)^n` for `Re w = σ ∈ (0, 1]`
  (`ContinuousSpectralBasis.lintegral_enorm_heatSemigroup_heatSection_le`).
* **The heat integral representation and the kernel bound.** Let `h` be smooth, real and
  compactly supported, `G(τ) = h(τ) e^τ`, let the frequencies be comparable to the levels, let
  `k ∈ ℕ`, and let the heat trace bound `∑_i e^(-σ ν_i²) ‖ẽ_i‖_∞² < ∞` hold at
  `σ = 4^(-k)/2`. Then for every bounded continuous `φ` and every `x`, the multiplier at the
  scale `k` is
  `T_{h,k} φ(x) = ∫ 𝓕G(ξ) ⟨p_σ(·, x), e^(-w(ξ)L) φ⟩ dξ` with
  `w(ξ) = σ (1 - 4πiξ)` (`ContinuousSpectralBasis.multiplierBCF_toLp_apply_eq_integral`;
  Coulhon–Kerkyacharian–Petrushev 2012, (3.6)). With the `L_1` bound this gives
  `|T_{h,k} φ(x)| ≤ C_h ‖φ‖_∞`, and by duality the kernel bound: frequencies comparable to the
  levels, the local Weyl bound (or the heat trace bound for `0 < t ≤ 1`), the Davies–Gaffney
  estimate and the tail bound imply `ContinuousSpectralBasis.KernelBound`
  (`ContinuousSpectralBasis.kernelBound_of_daviesGaffney_of_heatTailBound`,
  `ContinuousSpectralBasis.kernelBound_of_summable_of_daviesGaffney_of_heatTailBound`).
* **Gaussian heat-kernel bounds give the kernel bound.** Let `μ` be doubling,
  `μ(B(x, 2r)) ≤ A μ(B(x, r))`, and let the heat kernel satisfy the Gaussian upper bound
  `|p_t(x, y)| (μ(B(x, √t)) μ(B(y, √t)))^(1/2) ≤ C e^(-c ρ(x, y)²/t)` for `0 < t ≤ 1`, with
  convergent diagonal series (`ContinuousSpectralBasis.GaussianBound`). With frequencies
  comparable to the levels this gives the local Weyl bound of dimension `log₂ A`, the tail bound
  and the Davies–Gaffney estimate, hence the kernel bound
  (`ContinuousSpectralBasis.GaussianBound.exists_localWeylBound`,
  `ContinuousSpectralBasis.GaussianBound.heatTailBound`,
  `ContinuousSpectralBasis.GaussianBound.daviesGaffney`,
  `ContinuousSpectralBasis.GaussianBound.kernelBound`; Coulhon–Kerkyacharian–Petrushev 2012,
  Theorem 3.4 with (2.10), for Dirichlet spaces with a Markov semigroup and a Hölder continuous
  heat kernel). For power volumes `μ(B(x, r)) ≤ C_V r^q` with a real `q` in place of doubling,
  the power form `|p_t(x, y)| t^(q/2) ≤ C e^(-c ρ(x, y)²/t)` (Mhaskar, arXiv:1612.02368,
  Definition 1) gives the local Weyl bound of dimension `q` and the kernel bound
  (`ContinuousSpectralBasis.PowerGaussianBound.localWeylBound`,
  `ContinuousSpectralBasis.PowerGaussianBound.kernelBound_of_measureReal_ball_le`). So the uniform
  `L_p` bounds of the multipliers, the Nikolskii property and the two descriptions of the Besov
  spaces hold under these hypotheses
  (`ContinuousSpectralBasis.GaussianBound.exists_norm_multiplier_le_of_ballDoubling`,
  `ContinuousSpectralBasis.GaussianBound.hasNikolskii_basisScheme_of_ballDoubling`,
  `ContinuousSpectralBasis.GaussianBound.memBesov_iff_memInclKMethod_of_ballDoubling`,
  `ContinuousSpectralBasis.GaussianBound.memBesov_iff_dyadicBumpBlocks_of_ballDoubling`).
* **Martingale differences.** For a filtration `ℱ_0 ≤ ℱ_1 ≤ ⋯` on a finite measure space,
  let `A_n ⊆ L_p` be the `ℱ_⌊log₂ n⌋`-measurable functions (for the dyadic filtration of
  `[0, 1)`, the step functions of the Haar system). If these are dense in `L_p`, then for
  `s > 0`, `f ∈ A^s_q` iff
  `‖𝔼[f | ℱ_0]‖_p + ‖(2^(ks) ‖𝔼[f | ℱ_{k+1}] - 𝔼[f | ℱ_k]‖_p)_k‖_{ℓ_q} < ∞`
  (`MeasureTheory.Filtration.memApprox_iff_martingale`), using the conditional expectation
  as a contraction of `L_p` (`MeasureTheory.Lp.condExpLp`).

## What is formalised

Paths are relative to `FunctionSpaces/`, without `.lean`.

| Result | Lean | Human-checked | Files |
|---|---|---|---|
| Schemes of functions and their approximants in every `L_p`, Besov spaces and their elementary embeddings for `0 < p ≤ ∞`, the identity with the spaces `E_{s,q}` of the couples for `s > 0` or `q = ∞` and, for `p ≥ 1`, with the approximation spaces | ✅ | ✗ | `MeasureSpaces/Scheme`, `MeasureSpaces/Besov/Basic`, `MeasureSpaces/Besov/ElementaryEmbeddings` |
| The couple of a scheme of essentially bounded functions in `L_p`, `0 < p ≤ ∞`: quasi-triangle and `ρ`-triangle inequality, homogeneity, errors of best approximation, near-best approximants, the inclusions `L_r ↪ L_p` and membership in `L_r` along approximants, the complexity couple of the image scheme for `p ≥ 1` | ✅ | ✗ | `MeasureSpaces/SchemeLpCouple` |
| Nikolskii property, from bounds in `[0, ∞]` and from the sup norm, the Nikolskii bound at one exponent, the Nikolskii inequality for `0 < p ≤ r ≤ ∞` and on dyadic blocks, the sign of the Nikolskii exponent, Besov embeddings, for `0 < p ≤ r ≤ ∞` in the dyadic norms of the couples through near-best sequences, and into `L_r` | ✅ | ✗ | `MeasureSpaces/Besov/Nikolskii`, `MeasureSpaces/Besov/Embeddings` |
| Besov spaces as interpolation spaces, `0 < p ≤ ∞` | ✅ | ✗ | `MeasureSpaces/Besov/Interpolation` |
| Block decompositions of Besov spaces for `0 < p ≤ ∞`, with series converging almost everywhere, in `L_p` and in measure | ✅ | ✗ | `MeasureSpaces/Besov/BlockDecomposition` |
| Sobolev spaces as a hypothesis structure, Sobolev embeddings | ✅ | ✗ | `MeasureSpaces/Sobolev/Embeddings` |
| Besov spaces as real interpolation spaces of `L_p` and a Sobolev space, every fine index | ✅ | ✗ | `MeasureSpaces/Sobolev/Interpolation` |
| Spectral schemes and `L_2` Sobolev spaces, diagonal operators on `ℓ²`, Jackson and Bernstein | ✅ | ✗ | `MeasureSpaces/Spectral/Basic` |
| Coefficient characterisations of spectral schemes, `H^s = B^s_{2,2}` | ✅ | ✗ | `MeasureSpaces/Spectral/Blocks` |
| Hilbert bases of eigenvectors of compact self-adjoint operators | ✅ | ✗ | `MeasureSpaces/Spectral/CompactEigenbasis` |
| Compact dense embeddings: singular basis, eigenvalues of `J J†` and the singular value `1`, spectral scheme, Jackson and Bernstein, `(H, J(V))_{θ,q} = A^θ_q`, `A^s_2` by the singular values | ✅ | ✗ | `MeasureSpaces/Spectral/CompactEmbedding` |
| Continuous spectral bases (hypothesis), the empty index set for the zero measure, `B^s_{2,2} = H^s`, local Weyl bound, Nikolskii for `0 < p ≤ 2`, Besov embeddings for `0 < p ≤ 2`, continuity of `H^s` for `s > D/2` | ✅ | ✗ | `MeasureSpaces/Spectral/ContinuousSpectralBasis`, `MeasureSpaces/Spectral/LocalWeyl` |
| Spectral multipliers of a continuous spectral basis on `L_p`, `1 ≤ p ≤ ∞`: coefficients, kernels, the kernel bound (hypothesis, a theorem under Gaussian heat-kernel bounds), uniform bounds by Schur's test, bounds on `L_2` by Parseval's identity, convergence of the cut-off multipliers, density of diffusion polynomials, uniqueness of coefficients | ✅ | ✗ | `MeasureSpaces/Spectral/SpectralMultipliers` |
| The Bessel potential of a continuous spectral basis on `L_p`, `1 ≤ p ≤ ∞`: dyadic partition of unity, the potential weight and its dyadic expansions, convergence under the kernel bound and for `p = 2`, coefficients, injectivity, range, the range `H^r` for `p = 2` without the kernel bound | ✅ | ✗ | `MeasureSpaces/Spectral/SpectralBesselPotential` |
| Jackson's and Bernstein's inequalities for diffusion polynomials in `L_p`, `1 ≤ p ≤ ∞`, under the kernel bound: the Sobolev space `J_r(L_p)`, Besov spaces as real interpolation spaces between `L_p` and `J_r(L_p)` for every fine index, `J_r(L_p) ⊆ B^r_{p,∞}` and `B^t_{p,q} ⊆ J_s(L_p)` for `s < t` | ✅ | ✗ | `MeasureSpaces/Spectral/SpectralJacksonBernstein` |
| Nikolskii inequality of diffusion polynomials for every `0 < p ≤ ∞` under the kernel bound: pointwise kernel bound from the local Weyl bound, reproducing formula, Nikolskii property, Besov embeddings and continuity for every `p` | ✅ | ✗ | `MeasureSpaces/Spectral/SpectralNikolskii` |
| Besov spaces of diffusion polynomials by smooth dyadic blocks for every `1 ≤ p ≤ ∞` under the kernel bound: the cut-off multipliers as a delayed projection scheme, identification of their limit, one multiplier of the dyadic bump per block | ✅ | ✗ | `MeasureSpaces/Spectral/SpectralBlocksLp` |
| The heat semigroup of a continuous spectral basis: countable index sets, Parseval's identity in coefficients, diagonal operators, the heat semigroup and its semigroup law and adjoint, the heat form (bounded, holomorphic on `Re z > 0`), counting indices and sup norms under the local Weyl bound, the heat trace bound, the local Weyl bound from the heat trace on the diagonal, series of basis functions pointwise, in `C_b(M)` and in `L_2`, the heat kernel (Hermitian, measurable, real on the diagonal), its sections in `L_2` (coefficients, norm, time shift, pairing), the semigroup at real times as the integral operator of the kernel | ✅ | ✗ | `MeasureSpaces/Spectral/HeatSemigroup` |
| Davies–Gaffney estimates and the tail bound of the heat kernel (hypotheses), Davies–Gaffney estimates at complex times, the semigroup applied to a section of the heat kernel on one shell, the `L_1` bound at complex times | ✅ | ✗ | `MeasureSpaces/Spectral/DaviesGaffney` |
| The heat integral representation of the spectral multipliers, uniform bounds on bounded continuous functions, the kernel bound from the Davies–Gaffney estimate, the tail bound and the heat trace bound | ✅ | ✗ | `MeasureSpaces/Spectral/HeatIntegralRepresentation` |
| Gaussian upper bounds of the heat kernel (hypothesis): the local Weyl bound from the diagonal, the one-sided bound, the tail bound and the Davies–Gaffney estimate by Schur's test, the kernel bound under doubling; power Gaussian bounds and the kernel bound for power volumes of real dimension; the theorems on diffusion polynomials under doubling and Gaussian bounds | ✅ | ✗ | `MeasureSpaces/Spectral/GaussianBound` |
| Doubling measures on pseudo-metric spaces: volumes of dilated balls and of balls with other centres, positivity of balls, boundedness of the space and the volume lower bound for finite measures; integrals over shells, the Gaussian series, Gaussian integrals and their tails by the volume of one ball, from volume growth and under doubling | ✅ | ✗ | `MeasureSpaces/Metric/BallDoubling` |
| Conditional expectations on `L_p`, filtration schemes (Haar), martingale-difference characterisation | ✅ | ✗ | `MeasureSpaces/Martingales/Filtration` |
| The conditional expectation onto a countable partition as the average over the cells | ✅ | ✗ | `MeasureSpaces/Martingales/Partition` |

Lean: ✅ proved without `sorry` · 🟡 stated, proof still `sorry` · ⬜ planned, not yet stated.
Human-checked: ✅ mathematics and documentation both reviewed by the author · 🧮 mathematics
reviewed · 📝 documentation reviewed · ✗ not yet reviewed. A change to a file resets its row
to ✗.
