# Eigenbases

**Summary.** The project describes Besov spaces on domains and compact manifolds by eigenfunction
expansions for `p = 2` and `0 < s < 1`, and proves the `L_p` theory of diffusion polynomials under
Gaussian heat-kernel bounds, with the torus as the only instance. This roadmap joins the two: it
counts eigenvalues, describes the Dirichlet approximation spaces from both sides, builds the
Laplace–Beltrami operator, proves elliptic regularity and heat-kernel bounds for concrete
eigenbases, and identifies the spectral `B^s_{p,q}` with the classical spaces for `s ≥ 1` and for
`p ≠ 2`, so that best approximation by eigenfunctions measures classical smoothness in the ranges
below.

## Setting and notation

`V` is a real inner product space of dimension `d ≥ 1`, `Ω ⊆ V` a bounded open set or a bounded
Lipschitz domain with boundary `Γ` and surface measure `σ`, and `1_Ω g` the zero extension of `g`.
`H^s(Ω)` are the restrictions of `H^s(V)`, `H̃^s(Ω)` and `H^s_0(Ω)` the closures of the test
functions in `H^s(V)` and in `H^s(Ω)`, `W^1_2(Ω)` the functions with weak gradient in `L_2(Ω)`,
`B^t_{p,q}(Γ)` the Besov spaces of `Γ` in charts, and, on a Lipschitz domain, `f ∈ B^s_{p,q}(Ω)`
means `‖f‖_{L_p(Ω)} + ‖(2^(ks) ω_r(f, 2^(-k), Ω)_p)_k‖_{ℓ_q} < ∞` for any order `r > s`.

The Dirichlet eigenbasis of a bounded open set, the Neumann eigenbasis of a bounded Lipschitz
domain and the chart eigenbasis of a compact manifold with a smooth measure are Hilbert bases
`(e_i)` of weak eigenfunctions with eigenvalues `λ_i ≥ 0` and levels `⌊√(1 + λ_i)⌋` (Dirichlet:
`⌊√(1 + λ_i/(4π²))⌋`); `A^θ_q` are their approximation spaces in `L_2`, `N(Λ) = #{i : λ_i ≤ Λ}`.

A continuous spectral basis ([Continuous spectral bases][csb]) of `L_2(μ)` has bounded continuous
representatives `ẽ_i`, levels `ℓ(i)` and frequencies with `ℓ(i) ≤ c₀ (ν_i + 1)` and
`ν_i ≤ c₀ (ℓ(i) + 1)`. For `L e_i = ν_i² e_i`, `p_z(x, y) = ∑_i e^(-z ν_i²) ẽ_i(x) conj(ẽ_i(y))` is
the heat kernel, `κ_{h,k}` the kernel of `h(L/4^k)`, and `B^s_{p,q}` the spectral Besov space of
best approximation in `L_p(μ)` by diffusion polynomials (spans of the `ẽ_i` with `ℓ(i) < n`). On a
pseudo-metric space with balls `B(x, r)` and `v_t(x) = μ(B(x, √t))`, with (G), (H) for `0 < t ≤ 1`:

* (D) `μ(B(x, 2r)) ≤ A μ(B(x, r))` for all `x` and `r > 0`;
* (G) `p_t(x, x)` converges and `|p_t(x, y)| (v_t(x) v_t(y))^(1/2) ≤ C e^(-c ρ(x, y)²/t)`, `c > 0`;
* (H) `|p_t(x, y) - p_t(x, y')| ≤ C (ρ(y, y')/√t)^α (v_t(x) v_t(y))^(-1/2) e^(-c ρ(x, y)²/t)` for
  `ρ(y, y') ≤ √t`, with some `0 < α ≤ 1`;
* (S) `∫ p_t(x, y) dμ(y) = 1` for all `x` and all `t > 0`.

## What the project has

Compact dense embeddings give spectral schemes ([Spectral schemes][spec],
`CompactDenseEmbedding.spectralScheme`), hence the Dirichlet and Neumann eigenbases
([Eigenbases of the Laplacian][lap]). The Neumann approximation spaces are the intrinsic
`B^θ_{2,q}(Ω)`, `0 < θ < 1`, on bounded Lipschitz (in particular smooth) domains
(`Rd.BoundedLipschitzDomain.memApprox_neumannScheme_iff`), zero extension maps the Dirichlet
`A^θ_q` into `B^θ_{2,q}(V)`, and the chart form gives `B^θ_{2,q}(M)`
(`Manifold.BesovAtlas.memApprox_chartScheme_iff`, [Eigenfunction expansions][meig]). On Lipschitz
domains `1_Ω` multiplies `B^s_{p,q}(V)` (`1 ≤ p < ∞`, `0 < s < 1/p`), `H̃^s(Ω) ≅ H^s_0(Ω)` (`s ≥ 0`,
`s - 1/2 ∉ ℕ`), `H^s_0(Ω)` is the trace kernel (`1/2 < s < 3/2`), and the Besov trace onto
`B^{s-1/p}_{p,q}(Γ)` has one right inverse for all indices ([Fractional Sobolev spaces][frac]).

For continuous spectral bases ([Diffusion polynomials][dpl], [Gaussian heat-kernel bounds][ghk])
the kernel bound `∫ |κ_{h,k}(x, y)| dμ(y) ≤ C_h` gives uniform bounds of `h(L/4^k)` on `L_p`,
`1 ≤ p ≤ ∞`, Jackson's and Bernstein's inequalities, interpolation and smooth dyadic blocks
(`ContinuousSpectralBasis.memBesov_iff_dyadicBumpBlocks`); with the local Weyl bound
`∑_{ℓ(i) < n} |ẽ_i(x)|² ≤ C n^D` it gives Nikolskii's inequality for every `0 < p ≤ ∞`
(`ContinuousSpectralBasis.hasNikolskiiAt_basisScheme_of_kernelBound`). (D) and (G) give the kernel
bound, the Davies–Gaffney estimate and the local Weyl bound
(`ContinuousSpectralBasis.GaussianBound.kernelBound`,
`ContinuousSpectralBasis.GaussianBound.daviesGaffney`), so does a diagonal bound of the heat kernel
for the last (`ContinuousSpectralBasis.localWeylBound_of_tsum_le`), and the torus is an instance
([The heat kernel of the torus][thk]) whose spectral `B^s_{p,q}` is `B^s_{p,q}(𝕋^d)` for `p < ∞`
(`Torus.memBesov_iff_modNorm_lt_top_lp`).

[spec]: https://mario-ullrich.github.io/Lean-FunctionSpaces/ch-spectral.html
[lap]: https://mario-ullrich.github.io/Lean-FunctionSpaces/ch-laplacian-eigenbases.html
[meig]: https://mario-ullrich.github.io/Lean-FunctionSpaces/ch-manifold-eigenbases.html
[frac]: https://mario-ullrich.github.io/Lean-FunctionSpaces/ch-fractional-sobolev-domains.html
[csb]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-continuous-spectral-bases.html
[dpl]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-diffusion-polynomials-lp.html
[ghk]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-gaussian-heat-kernel.html
[thk]: https://mario-ullrich.github.io/Lean-FunctionSpaces/sec-torus-heat-kernel.html
[man]: https://mario-ullrich.github.io/Lean-FunctionSpaces/ch-manifolds.html
[mod]: https://mario-ullrich.github.io/Lean-FunctionSpaces/ch-moduli-abstract.html

## Targets

### Part A. Counting eigenvalues and Weyl's law

**EB-A1.** Let `J : V → H` be an injective compact operator with dense range between complex
Hilbert spaces, with singular values `σ_i` (with multiplicity), `ε > 0` and `m ∈ ℕ`. (a) If
`‖J w‖ ≥ ε ‖w‖` on an `m`-dimensional subspace, then `#{i : σ_i ≥ ε} ≥ m`. (b) If
`‖J u - P u‖ ≤ ε ‖u‖` for all `u` and a linear `P` of rank `≤ m`, then `#{i : σ_i > ε} ≤ m`.
(c) If `‖·‖'` are equivalent Hilbert norms on `V` and on `H` with `‖v‖' ≤ a ‖v‖` and
`‖h‖ ≤ b ‖h‖'`, the singular values `σ'_i` of `J` for these norms satisfy
`#{i : σ'_i ≥ ε/(ab)} ≥ #{i : σ_i ≥ ε}`.
*Source:* Courant–Hilbert 1953, Chapter VI, §1. *Needs:* `CompactDenseEmbedding.spectralScheme`.
*Route:* a dimension count against the singular vectors with `σ_i ≥ ε` (resp. `> ε`).

**EB-A2.** For the Dirichlet eigenbasis of every nonempty bounded open set, the Neumann eigenbasis
of every bounded Lipschitz domain and the chart eigenbasis of every compact `d`-dimensional
manifold with a smooth measure there are `0 < c ≤ C` with `c Λ^(d/2) ≤ N(Λ) ≤ C Λ^(d/2)` for large
`Λ`. Hence, for the span `S_n` of the `e_i` with `N(λ_i) ≤ n`, `θ > 0` and `1 ≤ q ≤ ∞`, the
approximation space `A^{θ/d}_q` of `(S_n)` is `A^θ_q`.
*Source:* Courant–Hilbert 1953, Chapter VI, §4; Netrusov–Safarov 2005.
*Needs:* EB-A1, `Rd.lpModulus_toL2_le`, `Manifold.BesovAtlas.chartSobolevEmbedding_eq_sum`.
*Route:* the upper bound by EB-A1(b) with averages over grid cells of side `h` (rank `≲ h^(-d)`,
error `≤ C h ‖U‖_{H^1}`), the lower bound by EB-A1(a) with `≍ h^(-d)` disjoint scaled bumps.

**EB-A3.** For every bounded open `Ω` with Lebesgue null boundary (Dirichlet) and every bounded
Lipschitz domain (Neumann), `N(Λ) Λ^(-d/2) → (2π)^(-d) ω_d |Ω|` as `Λ → ∞`, `ω_d` the volume of the
unit ball.
*Source:* Courant–Hilbert 1953, Chapter VI, §4; Netrusov–Safarov 2005.
*Needs:* EB-A2, EB-F1, `ZLattice.covolume.tendsto_card_le_div`.
*Route:* lattice-point counts for boxes and Dirichlet–Neumann bracketing over grid cubes; for
Neumann, the cells meeting `Γ` through the extension operator and the averages of EB-A2.

*Size of part A:* about 4 500 lines of Lean.

### Part B. The Dirichlet approximation spaces

Here `Ω` is a bounded Lipschitz domain and `A^θ_q = (L_2(Ω), H^1_0(Ω))_{θ,q}` (Dirichlet).

**EB-B1.** For every `0 < θ < 1`, `1 ≤ q ≤ ∞` and `g ∈ L_2(Ω)`: `g ∈ A^θ_q` iff
`1_Ω g ∈ B^θ_{2,q}(V)`. For `q = 2`: iff `∑_i (1 + λ_i)^θ |⟨e_i, g⟩|² < ∞`, iff `1_Ω g ∈ H^θ(V)`.
*Source:* Lions–Magenes 1972, Chapter 1, Theorems 11.6 and 11.7 (`q = 2`, smooth `Ω`);
Chandler-Wilde–Hewett–Moiola 2015, Corollary 4.10 and Lemma 4.11 (`q = 2`, Lipschitz `Ω`); general
`q` by the route. *Needs:* `Rd.memApprox_bandScheme_extendByZero_of_memApprox_dirichletScheme`.
*Route:* `K(t, g; L_2(Ω), H^1_0(Ω)) ≤ C (ω_1(1_Ω g, t)_2 + t ‖g‖_2)` for `0 < t ≤ 1`, by cone
mollifiers of scale `t` on the boundary charts that move the supports into `Ω`.

**EB-B2.** Let `1 ≤ q ≤ ∞`, `f ∈ L_2(V)` and `g ∈ L_2(Ω)`. (a) For `0 < θ < 1/2`: `f|_Ω ∈ A^θ_q`
iff `f|_Ω ∈ B^θ_{2,q}(Ω)`. (b) For `1/2 < θ < 1`: `f|_Ω ∈ A^θ_q` iff `f|_Ω ∈ B^θ_{2,q}(Ω)` and its
trace in `B^{θ-1/2}_{2,q}(Γ)` vanishes `σ`-almost everywhere; for `q = 2` this is `H^θ_0(Ω)`.
(c) `g ∈ A^{1/2}_2` iff `g ∈ H^{1/2}(Ω)` and `∫_Ω |g(x)|² dist(x, Γ)^(-1) dx < ∞`.
*Source:* Lions–Magenes 1972, Chapter 1, Theorems 11.6 (`θ ≠ 1/2`) and 11.7 (`θ = 1/2`), smooth
`Ω`; Lipschitz `Ω` and general `q` by the route.
*Needs:* EB-B1, `Rd.BoundedLipschitzDomain.exists_modNorm_indicatorLp_le`,
`Rd.BoundedLipschitzDomain.besovExtendLp`,
`Rd.BoundedLipschitzDomain.mem_traceKer_iff_exists_sobolevToL2_eq_indicatorLp`.
*Route:* (a) `1_Ω` multiplies `B^θ_{2,q}(V)`, and the Besov extension from `Ω`; (b) the trace
kernel for `q = 2`, then reiteration between `1/2 < θ₀ < θ < θ₁ < 1` with the projection
`f ↦ f - Ext(Tr f)`, `Ext` the right inverse that serves every index; (c) the exterior has
positive density at `Γ`, so the Gagliardo form of `1_Ω g` is that of `g` plus
`≍ ∫_Ω |g|² dist(·, Γ)^(-1)`.

*Size of part B:* about 3 000 lines of Lean.

### Part C. The Laplace–Beltrami operator

`M` is a compact Hausdorff smooth manifold of dimension `d ≥ 1` as in
[Besov spaces on compact manifolds][man], with a Besov atlas and a smooth Riemannian metric `g`
(`ContMDiffRiemannianMetric`); in a chart `G` is the matrix of `g`, `g^{ij}` its inverse, and
repeated indices are summed.

**EB-C1.** (a) There is a unique Borel measure `vol_g` whose image under each chart has the density
`(det G)^(1/2)`; it is a finite smooth measure (`Manifold.IsSmoothMeasure`). (b) Let
`a_g(u, w) = ∫ g^{ij} conj(∂_i u) ∂_j w (det G)^(1/2) dy`, pasted from the charts. On the chart
Sobolev space `H^1(M)` with the norm `(a_g(u, u) + ‖u‖²_{L_2(vol_g)})^(1/2)`, the embedding `J` into
`L_2(vol_g)` is compact and dense, and its spectral scheme is a Hilbert basis `e_i = J φ_i` with
`a_g(φ_i, w) = λ_i ⟨e_i, J w⟩` for all `w` (the Laplace–Beltrami eigenbasis, Neumann condition on
`∂M`); its approximation spaces are `B^θ_{2,q}(M)`, `0 < θ < 1`, `1 ≤ q ≤ ∞`, and
`c Λ^(d/2) ≤ N(Λ) ≤ C Λ^(d/2)` for large `Λ`. (c) For smooth `u`, `w` with `w` supported in the
interior of a chart, `a_g(u, w) = ∫ conj(Δ_g u) w d vol_g`,
`Δ_g u = -(det G)^(-1/2) ∂_i((det G)^(1/2) g^{ij} ∂_j u)`.
*Source:* Grigor'yan 2009, Chapters 3, 4 and 10.
*Needs:* EB-A1(c), EB-A2, `Manifold.BesovAtlas.chartMeasure`, `InterpCouple.memKMethod_congr`,
`Manifold.BesovAtlas.memApprox_chartScheme_iff`.
*Route:* paste the chart densities with the partition of unity; `G` is uniformly positive on the
chart pieces, so the norms of `a_g` and of the chart form are equivalent.

*Size of part C:* about 3 500 lines of Lean.

### Part D. Elliptic regularity

**EB-D1.** Let `Ω ⊆ V` be open, `k ∈ ℕ`, `L u = -∂_i(a^{ij} ∂_j u) + b^j ∂_j u + c u` with smooth
coefficients and `a^{ij} = a^{ji}` real, uniformly elliptic on compact subsets. If `u ∈ H^1_loc(Ω)`
solves `L u = f` weakly with `f ∈ H^k_loc(Ω)`, then `u ∈ H^{k+2}_loc(Ω)`. Hence the Dirichlet,
Neumann and Laplace–Beltrami eigenfunctions, and the chart eigenfunctions for a measure with smooth
chart densities, are smooth in the interior.
*Source:* Evans 2010, §6.3.1, Theorems 1 to 3. *Needs:* EB-C1.
*Route:* for `-Δ`, `(1 - Δ)(χ u) = χ (f + u) - 2 ∇χ · ∇u - (Δχ) u` for cut-offs `χ`; in general,
Nirenberg's difference quotients, with `sup_h ‖Δ_h v‖_2/|h| < ∞ ⇒ v ∈ H^1` on the Fourier side.

**EB-D2.** Let `Ω` be a bounded smooth domain (`Rd.SmoothDomain`), `k ∈ ℕ`, `f ∈ H^k(Ω)`. (a) If
`u ∈ H^1_0(Ω)` and `∫ ∇u · ∇conj(w) = ∫ f conj(w)` for all `w ∈ H^1_0(Ω)`, then `u ∈ H^{k+2}(Ω)`
and `‖u‖_{H^{k+2}(Ω)} ≤ C (‖f‖_{H^k(Ω)} + ‖u‖_{L_2(Ω)})`. (b) The same holds for `u ∈ W^1_2(Ω)` and
all `w ∈ W^1_2(Ω)`, and then `∂_ν u = 0` on `Γ`. So the Dirichlet and Neumann Laplacians have the
domains `H^2(Ω) ∩ H^1_0(Ω)` and `{u ∈ H^2(Ω) : ∂_ν u = 0 on Γ}`.
*Source:* (a) Evans 2010, §6.3.2, Theorems 4 and 5; (b) Grisvard 1985, §2.4.2. *Needs:* EB-D1.
*Route:* flatten the boundary; tangential difference quotients, and the equation for the second
normal derivative.

**EB-D3.** Let `Ω ⊆ V` be bounded, open and convex, and `f ∈ L_2(Ω)`. The solution `u ∈ H^1_0(Ω)`
of `-Δu = f` lies in `H^2(Ω)` with `∑_{i,j} ‖∂_i ∂_j u‖²_{L_2(Ω)} ≤ ‖f‖²_{L_2(Ω)}`, and the solution
`u ∈ W^1_2(Ω)` of `-Δu + u = f` with the natural boundary condition lies in `H^2(Ω)`.
*Source:* Grisvard 1985, Theorems 3.2.1.2 and 3.2.1.3. *Needs:* EB-D2.
*Route:* exhaust `Ω` by smooth convex domains, where `∫ |D²u|² ≤ ∫ |Δu|²` (signed curvature).

*Size of part D:* about 10 500 lines of Lean.

### Part E. Heat semigroups and the local Weyl bound

Here `L` is the Dirichlet Laplacian of a bounded open set, the Neumann Laplacian of a bounded
Lipschitz domain, or the Laplace–Beltrami operator of a compact manifold without boundary.

**EB-E1.** For real `u ∈ H^1(V)` the functions `max(u, 0)`, `|u|` and `min(u, 1)` lie in `H^1(V)`,
with `∇ max(u, 0) = 1_{u > 0} ∇u`, and likewise in `H^1_0(Ω)` and `W^1_2(Ω)` for open `Ω` and in
`H^1(M)`. Hence `0 ≤ f ≤ 1` implies `0 ≤ e^(-tL) f ≤ 1` for `t ≥ 0`, and `‖e^(-tL) f‖_p ≤ ‖f‖_p`
for `1 ≤ p ≤ ∞` and `f ∈ L_2 ∩ L_p`.
*Source:* Gilbarg–Trudinger 2001, Lemma 7.6; Davies 1989, §1.3; Ouhabaz 2005, Chapters 2 and 4.
*Needs:* `Rd.HasWeakLineDeriv`, `CompactDenseEmbedding.gramOperator`.
*Route:* `(1 + L)^(-1) f` minimises `a(v, v) + ‖v‖² - 2 Re⟨f, v⟩`, which `|v|` and `min(v, 1)` do
not increase; `e^(-tL) = lim_n (1 + tL/n)^(-n)`; Jensen's inequality for the `L_p` bounds.

**EB-E2.** There is `C` with `‖u‖_2^(2 + 4/d) ≤ C (‖∇u‖_2² + ‖u‖_2²) ‖u‖_1^(4/d)` on `H^1_0(Ω)`, on
`W^1_2(Ω)` for bounded Lipschitz `Ω` and on `H^1(M)`. Hence `‖e^(-tL) f‖_∞ ≤ C' t^(-d/4) ‖f‖_2` for
`0 < t ≤ 1`, `‖e_i‖_∞ ≤ C' (1 + λ_i)^(d/4)`, and `∑_{λ_i ≤ Λ} |e_i(x)|² ≤ C' (1 + Λ)^(d/2)` for
`Λ ≥ 0` and almost every `x`.
*Source:* Davies 1989, §2.4. *Needs:* EB-E1, `Rd.BoundedLipschitzDomain.sobolevExtensionL`.
*Route:* Nash's inequality on `V` by splitting the Fourier transform, then extension and charts;
Nash's differential inequality for `‖e^(-tL) f‖_2²`, duality, and `t = 1/(1 + Λ)`.

**EB-E3.** For the Dirichlet and Neumann eigenbases on `Ω`, with the Euclidean metric and the
Lebesgue measure, and for the Laplace–Beltrami eigenbasis of a compact manifold without boundary,
the eigenfunctions have bounded continuous representatives `ẽ_i`, and with their levels they form a
continuous spectral basis with `∑_{ℓ(i) < n} |ẽ_i(x)|² ≤ C n^d` for all `x` and `n ≥ 1`.
*Source:* Davies 1989, Chapter 2.
*Needs:* EB-D1, EB-E2, `ContinuousSpectralBasis.localWeylBound_of_tsum_le`.
*Route:* the smooth representatives of EB-D1 obey the bounds of EB-E2 at every point.

*Size of part E:* about 4 000 lines of Lean.

### Part F. Gaussian heat-kernel bounds for concrete eigenbases

Each target gives (G), or `|p_t(x, y)| ≤ C t^(-D/2) e^(-c ρ(x, y)²/t)` with `μ(B(x, r)) ≤ C_V r^D`,
for a continuous spectral basis with frequencies comparable to its levels; the project then gives
the kernel bound and the `L_p` theory of diffusion polynomials.

**EB-F1.** On `[0, 1]^d` with the Lebesgue measure and the sup metric, the products
`∏_j √2 cos(π k_j x_j)`, `k ∈ ℕ^d` (the factor `√2` omitted for `k_j = 0`), and
`∏_j √2 sin(π k_j x_j)`, `k ∈ {1, 2, …}^d`, are continuous spectral bases (levels `max_j k_j`,
frequencies `π |k|`) of weak Neumann, respectively Dirichlet, eigenfunctions with eigenvalues
`π² |k|²`, which are therefore the eigenvalues of the two eigenbases of the cube (of boxes, by
affine maps). Their heat kernels are products of `½ (Θ_t(x_j - y_j) ± Θ_t(x_j + y_j))`,
`Θ_t(u) = ∑_{m ∈ ℤ} e^(-π² m² t) e^(iπ m u)`, and satisfy the power bound with `D = d`.
*Source:* separation of variables and the method of images (Courant–Hilbert 1953, Chapter V).
*Needs:* `Torus.norm_circleHeatKernel_le`, `Torus.gaussianBound_fourierEigenbasis` (the pattern).
*Route:* completeness by even and odd extension to `ℝ/2ℤ`; the circle bound at `x - y` and
`x + y`, since `(x + y)/2` has distance at least `|x - y|/2` to `ℤ`.

**EB-F2.** Let a continuous spectral basis, on a pseudo-metric space with a finite measure
satisfying (D) and with frequencies comparable to its levels, satisfy the Davies–Gaffney estimate
(`ContinuousSpectralBasis.DaviesGaffney`) and, for `0 < t ≤ 1`, the diagonal bound
`p_t(x, x) v_t(x) ≤ C'`. Then (G) holds, and for `0 < Re z ≤ 1`
`|p_z(x, y)| (μ(B(x, √Re z)) μ(B(y, √Re z)))^(1/2) ≤ C'' (|z|/Re z)^(D/2) e^(-c'' Re(ρ(x, y)²/z))`
with `D = log₂ A`.
*Source:* Coulhon–Sikora 2008, Proposition 2.3, Lemmas 3.1, 3.2 and Theorem 4.3;
Coulhon–Kerkyacharian–Petrushev 2012, (1.5).
*Needs:* `MeasureTheory.Measure.BallDoubling`, `Complex.norm_le_mul_exp_neg_re_inv`.
*Route:* the space is bounded, so for `L + 1` both hypotheses hold for all `t > 0` (Davies–Gaffney
with the constant `e^(c (diam M)²)`, the diagonal decreasing in `t`); then the Phragmén–Lindelöf
argument of Coulhon–Sikora with a volume function continuous in `x`.

**EB-F3.** With `ν_i = √λ_i`: (a) for every bounded open `Ω` the Dirichlet heat kernel satisfies
`0 ≤ p_t(x, y) ≤ (4πt)^(-d/2) e^(-|x - y|²/(4t))` for `t > 0` (power form, `D = d`); (b) for every
bounded Lipschitz domain the Neumann heat kernel satisfies (G) for the Euclidean distance and the
Lebesgue measure on `Ω`; (c) for a compact manifold without boundary the Laplace–Beltrami heat
kernel satisfies (G) for `vol_g` and a distance comparable in charts with the Euclidean one (for
instance the Riemannian distance), and `vol_g(B(x, r)) ≍ r^d` for `0 < r ≤ diam M`.
*Source:* (a) Ouhabaz 2005, §2.3; (b) Gyrya–Saloff-Coste 2011, for the inner distance
`d_Ω ≥ |x - y|`, and `d_Ω ≤ C |x - y|` on a Lipschitz domain; (c) Grigor'yan 2009, Chapters 14
and 15. *Needs:* EB-C1, EB-E1, EB-E3, EB-F2.
*Route:* (a) domination by `e^(tΔ)`, `H^1_0(Ω)` being an ideal in `H^1(V)`; (b), (c) the diagonal
from EB-E2, Davies–Gaffney by exponential perturbation with 1-Lipschitz weights, then EB-F2.

**EB-F4.** Let `α, β > -1`, `μ = (1 - x)^α (1 + x)^β dx` on `[-1, 1]` and
`ρ(x, y) = |arccos x - arccos y|`. The orthonormal Jacobi polynomials form a continuous spectral
basis with levels `k` and frequencies `(k (k + α + β + 1))^(1/2)`, `μ` is doubling for `ρ`, and
(G) holds.
*Source:* Coulhon–Kerkyacharian–Petrushev 2012, §7 and Theorem 7.2. *Needs:* EB-F2.
*Route:* orthogonality and completeness; `μ(B(x, r)) ≍ r (1 - x + r²)^(α + 1/2)
(1 + x + r²)^(β + 1/2)`; the diagonal from two-sided bounds of the Christoffel function;
Davies–Gaffney from `∫ (1 - x²) conj(f') g' dμ`; then EB-F2.

**EB-F5.** On `S^d ⊆ ℝ^(d+1)`, `d ≥ 1`, with the normalised surface measure and the geodesic
distance, an orthonormal basis of spherical harmonics, with the degree `k` as level and
frequencies `(k (k + d - 1))^(1/2)`, is a continuous spectral basis with the power bound `D = d`.
*Source:* Nowak–Sjögren–Szarek 2019. *Needs:* EB-F4 with `α = β = (d - 2)/2`.
*Route:* completeness by Stone–Weierstrass; by the addition theorem the heat kernel is the Jacobi
heat kernel at `(⟨x, y⟩, 1)`, and Jacobi balls have measure `≥ c r^d` for `α = β ≥ -1/2`.

*Size of part F:* about 10 000 lines of Lean.

### Part G. Spectral B^s_{2,q} for s ≥ 1

**EB-G1.** For the Laplace–Beltrami eigenbasis of a compact manifold without boundary, every
`s ≥ 1`, `1 ≤ q ≤ ∞` and `f ∈ L_2(vol_g)`: `f ∈ A^s_q` iff `f ∈ B^s_{2,q}(M)`, and
`∑_i (1 + λ_i)^s |⟨e_i, f⟩|² < ∞` iff `f ∈ B^s_{2,2}(M)`.
*Source:* Geller–Pesenson 2011, Theorem 7.5 with `p = 2` (`q < ∞`; its Section 7 treats every
compact manifold without boundary); `q = ∞` by the route.
*Needs:* EB-D1, `ApproximationScheme.memApprox_iff_memInclKMethod_of_jacksonBound_of_liftBound`.
*Route:* `A^s_q = (L_2, D(L^k))_{s/(2k),q}` for every `q`; `D(L^k) = B^{2k}_{2,2}(M)` by the
estimates of EB-D1 in charts; interpolation of `B^{2k}_{2,2}(M)` in charts.

**EB-G2.** Let `Ω` be a bounded smooth domain, `1 ≤ q ≤ ∞` and `f ∈ L_2(V)`. (a) Neumann: for
`1 ≤ s < 3/2`, `f|_Ω ∈ A^s_q` iff `f|_Ω ∈ B^s_{2,q}(Ω)`; for `3/2 < s < 2`, iff moreover
`∂_ν (f|_Ω) = 0` on `Γ`. (b) Dirichlet: for `1 ≤ s < 2`, `f|_Ω ∈ A^s_q` iff `f|_Ω ∈ B^s_{2,q}(Ω)`
and the trace of `f|_Ω` on `Γ` vanishes.
*Source:* Seeley 1972; Triebel 1978, §4.3.3.
*Needs:* EB-D2, `Manifold.BesovAtlas.atlasBoundaryTrace`, EX-A3 with `m = 2` (one extension
operator bounded on `L_2` and on `H^2` at once) and EX-C1 (a) with `p = 2`, `m_0 = 0`, `m_1 = 2`
([extension operators](extension-operators.md)).
*Route:* `A^s_q = (L_2(Ω), D(L))_{s/2,q}`, EB-D2 identifies `D(L)`, and `H^2(Ω)` with the boundary
condition interpolates through a linear extension in the boundary charts.

*Size of part G:* about 7 000 lines of Lean.

### Part H. Localised kernels and the spectral B^s_{p,q} for p ≠ 2

Here (D) and (G) hold and the frequencies are comparable to the levels.

**EB-H1.** For every smooth compactly supported real `h` and `N > 0` there is `C` with
`|κ_{h,k}(x, y)| ≤ C W_k(x, y)` for all `k ∈ ℕ` and `x, y`, where
`W_k(x, y) = (μ(B(x, 2^(-k))) μ(B(y, 2^(-k))))^(-1/2) (1 + 2^k ρ(x, y))^(-N)`; under (H) moreover
`|κ_{h,k}(x, y) - κ_{h,k}(x, y')| ≤ C (2^k ρ(y, y'))^α W_k(x, y)` whenever `ρ(y, y') ≤ 2^(-k)`.
*Source:* Coulhon–Kerkyacharian–Petrushev 2012, Theorems 3.1 and 3.4.
*Needs:* EB-F2, `ContinuousSpectralBasis.multiplierBCF_toLp_apply_eq_integral`.
*Route:* `h(δ² L) = ∫ 𝓕G(ξ) e^(-δ² (1 - 2πiξ) L) dξ`, `G(τ) = h(τ) e^τ`, with the complex-time
bound of EB-F2; for the Hölder bound, factor through the heat semigroup at time `4^(-k)/2`.

**EB-H2.** Assume (H). There are `γ > 0` and `C` such that for every `n ≥ 1`, every maximal
`(γ/n)`-separated set `X ⊆ M` and every measurable partition `(A_ξ)` of `M` with
`B(ξ, γ/(2n)) ⊆ A_ξ ⊆ B(ξ, γ/n)`, every diffusion polynomial `a` of level `< n` satisfies
`½ ‖a‖_p ≤ (∑_ξ μ(A_ξ) |a(ξ)|^p)^(1/p) ≤ 2 ‖a‖_p` for `1 ≤ p < ∞` and
`½ ‖a‖_∞ ≤ max_ξ |a(ξ)| ≤ ‖a‖_∞`, and there are weights `C^(-1) μ(A_ξ) ≤ w_ξ ≤ C μ(A_ξ)` with
`∫ a dμ = ∑_ξ w_ξ a(ξ)` for all such `a`.
*Source:* Coulhon–Kerkyacharian–Petrushev 2012, Proposition 4.1, Theorems 4.2 and 4.4.
*Needs:* EB-H1. *Route:* the Hölder bound of the reproducing kernel controls the oscillation of
`a` on each `A_ξ`; positive weights by a Hahn–Banach argument for ordered spaces.

**EB-H3.** Assume (H) with exponent `α`, (S), and `c r^D ≤ μ(B(x, r)) ≤ C r^D` for every `x`
and `0 < r ≤ diam M`. Let `m_p(f, t) = (∫ ⨍_{B(x, t)} |f(x) - f(y)|^p dμ(y) dμ(x))^(1/p)`. For
`1 < p < ∞`, `0 < s < α`, `1 ≤ q ≤ ∞` and `f ∈ L_p(μ)`: `f ∈ B^s_{p,q}` iff
`‖f‖_p + ‖(2^(ks) m_p(f, 2^(-k)))_k‖_{ℓ_q} < ∞`. For `0 < s < α` and `f ∈ L_∞(μ)`,
`f ∈ B^s_{∞,∞}` iff `f` has a
representative with `|f(x) - f(y)| ≤ C ρ(x, y)^s` for all `x, y`.
*Source:* Grigor'yan–Liu 2015, Theorem 1.5(a) with `m = 0`, for heat-semigroup Besov spaces, which
are the spectral ones by Coulhon–Kerkyacharian–Petrushev 2012, Proposition 6.2 and Corollary 6.3;
`p = q = ∞`: Coulhon–Kerkyacharian–Petrushev 2012, Proposition 6.4.
*Needs:* EB-H1, the modulus theorem of [Moduli of smoothness and approximation][mod].
*Route:* Jackson `‖f - T_k f‖_p ≤ C ∑_{j ≥ 0} 2^(-jN) m_p(f, 2^(j-k))` from EB-H1 and (S),
Bernstein `m_p(a, t) ≤ C (nt)^α ‖a‖_p` (level `< n`, `t ≤ 1/n`) from EB-H1 and Schur's test, and
the modulus theorem for `sup_{j ≥ 0} 2^(-jM) m_p(f, 2^j t)`, `α ≤ M < N`.

**EB-H4.** (a) For every bounded Lipschitz domain the Neumann heat kernel satisfies (H) with some
`α_Ω ∈ (0, 1]`; hence for `1 < p < ∞`, `0 < s < α_Ω`, `1 ≤ q ≤ ∞` and `f ∈ L_p(V)`, `f|_Ω` lies in
the spectral `B^s_{p,q}` of the Neumann eigenbasis iff `f|_Ω ∈ B^s_{p,q}(Ω)`. (b) For the
Laplace–Beltrami eigenbasis of a compact manifold without boundary, `s > 0`, `1 ≤ p < ∞`,
`1 ≤ q < ∞` and `f ∈ L_p(vol_g)`: `f` lies in the spectral `B^s_{p,q}` iff `f ∈ B^s_{p,q}(M)`.
*Source:* (a) Gyrya–Saloff-Coste 2011 (Hölder continuity by the parabolic Harnack inequality) and
EB-H3; (b) Geller–Pesenson 2011, Theorem 7.5; Seeger–Sogge 1989.
*Needs:* (a) EB-F3, EB-H3; (b) EB-F3, `ContinuousSpectralBasis.memBesov_iff_dyadicBumpBlocks`.
*Route:* (a) Moser's parabolic Harnack inequality in the domain, and `m_p` against
`ω_1(·, ·, Ω)_p` for `s < 1`; (b) the dyadic blocks reduce the claim to the characterisation by
spectral cut-offs of Seeger and Sogge.

**EB-H5.** For `1 ≤ p < ∞`, `1 ≤ q ≤ ∞` and `f ∈ L_p([0, 1]^d)`: for `0 < s < 1 + 1/p`, `f` lies in
the spectral `B^s_{p,q}` of the cosine basis of EB-F1 iff `f ∈ B^s_{p,q}([0, 1]^d)`; for
`0 < s < 1/p` the same holds for the sine basis.
*Source:* reflection to the torus of side `2`.
*Needs:* EB-F1, `Torus.memBesov_iff_modNorm_lt_top_lp`.
*Route:* best approximation by cosine polynomials is that of the even extension by trigonometric
polynomials; even reflection preserves `B^s_{p,q}` for `s < 1 + 1/p`, odd reflection for `s < 1/p`.

*Size of part H:* about 14 000 lines of Lean.

## Order

* A1, A2 and B1 first, then B2. F1 and H5 are small and independent; A3 follows F1.
* F2 is abstract; it feeds F3(b), F3(c), F4 and H1. D1 with E gives continuous eigenbases.
* C, then the manifold cases of D1 and E, then F3 and G1. D2, with EX-A3 and EX-C1 (a) of
  [extension operators](extension-operators.md), before G2; D3 after D2.
* F4 before F5; H1 to H3 after F2; H4 after F3 and H3.

The next part is A, with B1 and F1. Altogether about 56 500 lines of Lean.

## Beyond this roadmap

* Weyl's law with a remainder, the asymptotic local Weyl law (Avakumović–Levitan–Hörmander), and
  Weyl's law for variable coefficients or for boundaries of positive measure.
* Heat-kernel bounds and `p ≠ 2` for the chart-form eigenbases, whose lower-order terms break the
  sub-Markov property; the Laplace–Beltrami eigenbasis takes their place.
* Open extensions not covered by the cited sources: EB-H3 for `p = 1` and for `p = ∞` with
  `q < ∞`, and EB-H4(b) for `q = ∞`.
* Gaussian lower bounds, sub-Gaussian heat kernels, Robin and mixed boundary conditions,
  regularity up to the boundary on manifolds with boundary or corners, and the spectral
  `B^s_{p,q}` of the Dirichlet eigenbasis for `p ≠ 2` or for `s ≥ 2` on smooth domains.
* Frames from localised kernels; `p < 1` ([quasi-banach-range.md](quasi-banach-range.md));
  Triebel–Lizorkin spaces of eigenbases, built from spectral Littlewood–Paley blocks;
  manifolds of class `C^k` ([manifolds.md](manifolds.md)).

## Related work

Tau Ceti roadmaps:

* [PDE][t1] §4.4 (D19): Dirichlet spectrum, products of sines on boxes, Weyl's law not a target;
  §4.6 (D21): min–max for every `k` (EB-A1); §5.1 (E20): regularity (EB-D1, EB-D2).
* [VariationalMethods][t2] §4.4: Courant–Fischer with the counting function (EB-A1).
* [EigenvalueApproximationAndAdaptiveFiniteElements][t3] §3.2 assumes `H^2` regularity (EB-D3).
* [MarkovDiffusionOperators][t4] §2.3: Beurling–Deny criteria for Dirichlet forms (EB-E1).
* [RiemannianGeometry][t5] R5c: Schrödinger operators on compact manifolds (EB-C1, EB-D1); R8.2:
  spherical harmonics as Laplace–Beltrami eigenfunctions (EB-F5).
* [ComplexKahlerGeometry][t6] K5a (§5.7) and [PseudodifferentialOperators][t7] P6, P7 (§6.2,
  §7.1): elliptic theory on closed manifolds (EB-G1, EB-H4(b)).
* [SpectralManifolds][t8] §7.6: Weyl's law on closed manifolds (beyond this roadmap).
* [LaguerreJacobi][t9] §4.4 and [SpecialFunctionsHigherSpheres][t10] §4.1: Jacobi bases and the
  addition theorem (EB-F4, EB-F5).

Tau Ceti's library has a Riemannian volume, a pointwise Laplace–Beltrami operator, interior `H^2`
regularity and eigenbases of coercive forms on its own Sobolev layer. EllipticPDE
([arXiv:2609.32561](https://arxiv.org/abs/2609.32561)) formalises interior regularity for
divergence-form operators, and Armstrong and Kempe
([arXiv:2604.05984](https://arxiv.org/abs/2604.05984)) the elliptic De Giorgi–Nash–Moser
theory. Mathlib at the pinned version
has lattice-point counts (`ZLattice.covolume.tendsto_card_le_div`), the half-plane
Phragmén–Lindelöf theorem and `ContMDiffRiemannianMetric`, but no min–max principle for compact
operators, no semigroups or heat kernels, no Riemannian volume and no Laplace–Beltrami operator.

[t1]: https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/PDE
[t2]: https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/VariationalMethods
[t3]: https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/EigenvalueApproximationAndAdaptiveFiniteElements
[t4]: https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/MarkovDiffusionOperators
[t5]: https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/RiemannianGeometry
[t6]: https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/ComplexKahlerGeometry
[t7]: https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/PseudodifferentialOperators
[t8]: https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/SpectralManifolds
[t9]: https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/LaguerreJacobi
[t10]: https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/SpecialFunctionsHigherSpheres

## References

* S. N. Chandler-Wilde, D. P. Hewett, A. Moiola, *Interpolation of Hilbert and Sobolev spaces:
  quantitative estimates and counterexamples*, Mathematika **61** (2015), 414–443,
  [doi:10.1112/S0025579314000278](https://doi.org/10.1112/S0025579314000278).
* T. Coulhon, G. Kerkyacharian, P. Petrushev, *Heat kernel generated frames in the setting of
  Dirichlet spaces*, J. Fourier Anal. Appl. **18** (2012), 995–1066,
  [doi:10.1007/s00041-012-9232-7](https://doi.org/10.1007/s00041-012-9232-7).
* T. Coulhon, A. Sikora, *Gaussian heat kernel upper bounds via the Phragmén–Lindelöf theorem*,
  Proc. Lond. Math. Soc. (3) **96** (2008), 507–544,
  [doi:10.1112/plms/pdm050](https://doi.org/10.1112/plms/pdm050).
* R. Courant, D. Hilbert, *Methods of Mathematical Physics*, Vol. I, Interscience, 1953.
* E. B. Davies, *Heat Kernels and Spectral Theory*, Cambridge University Press, 1989.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society, 2010.
* D. Geller, I. Z. Pesenson, *Band-limited localized Parseval frames and Besov spaces on compact
  homogeneous manifolds*, J. Geom. Anal. **21** (2011), 334–371,
  [arXiv:1002.3841](https://arxiv.org/abs/1002.3841).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001.
* A. Grigor'yan, *Heat Kernel and Analysis on Manifolds*, AMS and International Press, 2009.
* A. Grigor'yan, L. Liu, *Heat kernel and Lipschitz–Besov spaces*, Forum Math. **27** (2015),
  no. 6, 3567–3614, [doi:10.1515/forum-2014-0034](https://doi.org/10.1515/forum-2014-0034).
* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, Pitman, 1985.
* P. Gyrya, L. Saloff-Coste, *Neumann and Dirichlet Heat Kernels in Inner Uniform Domains*,
  Astérisque **336** (2011).
* J.-L. Lions, E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*, Vol. I,
  Springer-Verlag, 1972.
* Yu. Netrusov, Yu. Safarov, *Weyl asymptotic formula for the Laplacian on domains with rough
  boundaries*, Comm. Math. Phys. **253** (2005), 481–509,
  [doi:10.1007/s00220-004-1158-8](https://doi.org/10.1007/s00220-004-1158-8).
* A. Nowak, P. Sjögren, T. Szarek, *Sharp estimates of the spherical heat kernel*, J. Math. Pures
  Appl. **129** (2019), 23–33,
  [doi:10.1016/j.matpur.2018.10.002](https://doi.org/10.1016/j.matpur.2018.10.002).
* E. M. Ouhabaz, *Analysis of Heat Equations on Domains*, Princeton University Press, 2005.
* A. Seeger, C. D. Sogge, *On the boundedness of functions of (pseudo-) differential operators on
  compact manifolds*, Duke Math. J. **59** (1989), 709–736.
* R. Seeley, *Interpolation in `L^p` with boundary conditions*, Studia Math. **44** (1972), 47–60.
* H. Triebel, *Interpolation Theory, Function Spaces, Differential Operators*, North-Holland, 1978.
