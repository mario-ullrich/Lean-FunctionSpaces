# The torus

Part of [Characterizations of Function Spaces](../README.md). Blueprint: part *Besov spaces*,
chapters *The torus* and *Classical definitions on the torus*; part *Sobolev and Bessel
potential spaces*, chapter *Sobolev spaces on the torus*.

On `𝕋^d` with its normalised Haar measure, the scheme consists of the trigonometric polynomials of
degree `< n`. They satisfy the Nikolskii inequality, so all the embeddings of [Besov and Sobolev
spaces on measure spaces](MeasureSpaces.md) hold on `𝕋^d`, the Besov embeddings for every
`0 < p ≤ r ≤ ∞`. For `p = 2` the Fourier coefficients describe `B^s_{2,q}`, `H^s` and the
Sobolev spaces `W^m_2` of weak derivatives, defined by Fourier multipliers; for `0 < τ < 2` the
`ℓ_τ` norm of the Fourier coefficients describes best `n`-term approximation in `L_2`. For every
`1 ≤ p < ∞` the Besov spaces are described by moduli of smoothness of every order: the kernels
of `ℝ^d` act on `𝕋^d` by convolution with their periodisations, using Young's inequality on
measurable groups of [Tools from analysis](Analysis.md) and the band-limited approximation of
[Besov spaces on `ℝ^d`](Rd.md); the same kernels give smooth Littlewood–Paley blocks, which
describe the Besov spaces for every `1 ≤ p < ∞`. Weak derivatives in `L_p`, `1 ≤ p ≤ ∞`,
defined by Fourier coefficients, are the distributional derivatives of the periodic lifts on
`ℝ^d`; for `1 < p < ∞` they give `W^m_p(𝕋^d) = F^m_{p,2}(𝕋^d)`, with the Besov sandwich and the
Sobolev embeddings. The restriction to a face of `𝕋^(n+1)` is the model case of the trace
theorem.

## Main results

* **Besov spaces through moduli of smoothness.** For `f ∈ L_2(𝕋^d)` let
  `ω(f, t)_2 = sup_{‖h‖ ≤ t} ‖f(· + h) - f‖_2`. Jackson's theorem
  `E_n(f)_2² ≤ d ω(f, 1/n)_2²` holds (`Torus.approxError_sq_le_card_mul_periodicModulus_sq`), and
  for `0 < s < 1` and `1 ≤ q ≤ ∞`, `f ∈ B^s_{2,q}(𝕋^d)` iff
  `‖f‖_2 + ‖(2^(js) ω(f, 2^(-j))_2)_j‖_{ℓ_q} < ∞`, with equivalent norms
  (`Torus.memBesov_iff_modulusNorm_lt_top`, `Torus.approxNormDyadic_le_modulusNorm`,
  `Torus.modulusNorm_le_approxNormDyadic`): the modulus is compatible with the trigonometric
  scheme with inverse order `1` (`Torus.trigModulusData`). For every `1 ≤ p < ∞`, `0 < s < r`
  and `1 ≤ q ≤ ∞`, `f ∈ B^s_{p,q}(𝕋^d)` iff `‖f‖_p + ‖(2^(ks) ω_r(f, 2^(-k))_p)_k‖_{ℓ_q} < ∞`
  for the modulus `ω_r` of order `r` (`Torus.memBesov_iff_modNorm_lt_top_lp`). The kernels of
  `ℝ^d` act on `𝕋^d` by `(Φ ⋆ f)(t) = ∫ Φ(y) f(t - π y) dy` (`Torus.periodicEconvLp`), with their
  Fourier transforms at the lattice points as multipliers (`Torus.periodicEconv_mFourier`); this
  transfers Jackson's inequality (`Torus.approxError_trigScheme_le`) and Bernstein's inequality
  (`Torus.lpModulus_le_of_mem_trigPolyLp`) from band-limited approximation on `ℝ^d`.
* **Besov spaces on the torus as interpolation spaces.** With `p` and `ω_r` as above, let
  `𝓑_{s,q}(f) = ‖f‖_p + ‖(2^(ks) ω_r(f, 2^(-k))_p)_k‖_{ℓ_q}`, `0 < s₀ < s₁ < r`, `0 < η < 1` and
  `1 ≤ q₀, q₁, q ≤ ∞`. The real interpolation space `(𝓑_{s₀,q₀}, 𝓑_{s₁,q₁})_{η,q}` of the
  continuous K-method consists of the `f ∈ L_p(𝕋^d)` with `𝓑_{(1-η)s₀+ηs₁,q}(f) < ∞`, and
  `(‖·‖_p, 𝓑_{s₁,q₁})_{η,q}` of the `f` with `𝓑_{ηs₁,q}(f) < ∞`
  (`Torus.periodic_memKMethod_modCouple_iff`, `Torus.periodic_memKMethod_leftModCouple_iff`).
  For `0 < s < r` and every `0 < q ≤ ∞`, `B^s_{2,q}(𝕋^d) = (L_2, H^r(𝕋^d))_{s/r,q}` for the range
  couple of the Sobolev embedding (`Torus.periodic_memBesov_iff_memKMethod_sobolev`).
* **Besov spaces on the torus through Littlewood–Paley blocks.** Let `ψ_j` be the
  Littlewood–Paley kernels on `ℝ^d` of [Besov spaces on `ℝ^d`](Rd.md), acting on `𝕋^d` by
  convolution, and `Δ_j f = ψ_j ⋆ f` (`Torus.periodicLpBlock`). For every `1 ≤ p < ∞`, `s > 0` and
  `1 ≤ q ≤ ∞`, `f ∈ B^s_{p,q}(𝕋^d)` iff `‖(2^(js) ‖Δ_j f‖_p)_j‖_{ℓ_q} < ∞`
  (`Torus.memBesov_iff_periodicLittlewoodPaleyNorm_lt_top`), with explicit constants in both
  directions (`Torus.approxNormDyadic_trigScheme_le`,
  `Torus.periodicLittlewoodPaleyNorm_le_approxNormDyadic_trigScheme`). The identities between the
  convolution operators follow from their Fourier multipliers and the density of the
  trigonometric polynomials (`Torus.periodicEconvLp_comp_periodicEconvLp`,
  `Torus.tendsto_periodicEconvLp_of_fourier`).
* **Traces on the torus.** For `1 ≤ p < ∞`, `1 ≤ q ≤ ∞` and `s > 0`, the restriction
  `f ↦ f(0, ·)` to the face `{x_0 = 0}` of `𝕋^(n+1)` extends from trigonometric polynomials to
  a map from `B^{s+1/p}_{p,q}(𝕋^(n+1))` into `B^s_{p,q}(𝕋^n)`, and every element of
  `B^s_{p,q}(𝕋^n)` is a trace (`Torus.trace_besov`). The proof uses the trace inequality
  `‖a(0, ·)‖_p ≤ (2⌈p/2⌉ m)^(1/p) ‖a‖_p` for polynomials of degree `< m`
  (`Torus.eLpNorm_restrictFace_le`) and an extension by the normalised Fejér kernel. For
  continuous `f ∈ B^{1/p}_{p,1}(𝕋^(n+1))`, in particular for continuous
  `f ∈ B^{s+1/p}_{p,q}(𝕋^(n+1))` with `s > 0` and `0 < q ≤ ∞`, the trace is `f(0, ·)`
  (`Torus.periodicTraceBound_limitTrace_eq_restrictFace`, `Torus.trace_besov_eq_restrictFace`); for
  `s > n/p` and `0 < q ≤ ∞` every `f ∈ B^{s+1/p}_{p,q}(𝕋^(n+1))` has a continuous representative
  whose restriction is its trace (`Torus.exists_trace_eq_restrictFace`). The approximants in this
  proof are the de la Vallée Poussin means `V_k f = Θ_{k+n+1} ⋆ f`, near-best both in `L_p` and
  in the sup norm.
* **Sobolev spaces through weak derivatives.** For `1 ≤ p ≤ ∞` call `g ∈ L_p(𝕋^d)` the weak
  derivative `∂^α f` of `f ∈ L_p(𝕋^d)` if `ĝ(k) = (2πi k)^α f̂(k)` for all `k ∈ ℤ^d`
  (`Torus.HasPeriodicWeakDeriv`), and let `W^m_p(𝕋^d)` consist of the `f` all of whose weak
  derivatives of order `|α| ≤ m` lie in `L_p` (`Torus.MemPeriodicSobolev`). Then `f ∈ W^m_2(𝕋^d)`
  iff `∑_k (1 + max_i |k_i|)^(2m) |f̂(k)|² < ∞` (`Torus.memPeriodicSobolev_iff`), and for `m ≥ 1`,
  `W^m_2(𝕋^d) = B^m_{2,2}(𝕋^d)` (`Torus.memPeriodicSobolev_iff_memBesov`). In every `L_p(𝕋^d)`,
  `1 ≤ p ≤ ∞`, the same rule `ĝ(m) = σ_v(m) f̂(m)` with `σ_v(m) = ∏_l 2πi ⟪m, v_l⟫` defines
  weak derivatives `∂^v` along directions `v ∈ (ℝ^d)^k`, tested against trigonometric
  polynomials (`Torus.HasPeriodicWeakLineDeriv`). These are the distributional derivatives of the
  periodic lifts: `g = ∂^v f` iff `g ∘ π = ∂^v (f ∘ π)` in Mathlib's `𝓓'(ℝ^d)` for the quotient map
  `π : ℝ^d → 𝕋^d` (`Torus.hasPeriodicWeakLineDeriv_iff_comp_quotientProj`,
  `Torus.hasPeriodicWeakDeriv_iff_comp_quotientProj`,
  `Torus.memPeriodicSobolev_iff_comp_quotientProj`), through the pairing `h ↦ ∫ φ(x) h(π x) dx` with
  test functions (`Torus.periodicPairing`); classical derivatives of `C^1` lifts are weak
  derivatives (`Torus.hasPeriodicWeakLineDeriv_of_contDiff`,
  `Torus.hasPeriodicWeakLineDeriv_of_contDiff_chain`). An element of `L_p(𝕋^d)` is determined by its
  Fourier coefficients (`Torus.eq_of_mFourierCoeff_eq`), so the weak derivative is unique; it is
  linear and passes to limits, for `p < ∞` it commutes with convolution by Schwartz kernels
  (`Torus.periodicEconvLp_iteratedLineDerivOp`), and `f ∈ W^m_p(𝕋^d)` iff `∂^v f ∈ L_p` for all
  directions of order `≤ m` (`Torus.memPeriodicSobolev_iff_exists_hasPeriodicWeakLineDeriv`). For
  `d ≥ 1` and `1 < p < ∞`, `W^m_p(𝕋^d) = F^m_{p,2}(𝕋^d)` for every `m ∈ ℕ`
  (`Torus.memPeriodicSobolev_iff_memPeriodicTriebelLizorkin`), with named constants in both
  directions (`Torus.periodicTriebelLizorkinNorm_le_of_hasPeriodicWeakLineDeriv`,
  `Torus.periodicSobolevToTLConst`,
  `Torus.exists_hasPeriodicWeakLineDeriv_of_memPeriodicTriebelLizorkin`,
  `Torus.periodicTLToSobolevConst`): the vector-valued singular integrals on the torus act on the
  derivative kernels of `ℝ^d`. Hence `B^m_{p,min(p,2)}(𝕋^d) ⊆ W^m_p(𝕋^d) ⊆ B^m_{p,max(p,2)}(𝕋^d)`
  for `m ≥ 1` (`Torus.memPeriodicSobolev_of_memBesov`, `Torus.memBesov_of_memPeriodicSobolev`),
  `W^m_p(𝕋^d)` is described by local means (`Torus.memPeriodicSobolev_iff_tlLocalMeans`), and with
  `α = d (1/p - 1/r)` every `f ∈ W^m_p(𝕋^d)` lies in `L_r(𝕋^d)` for `p ≤ r ≤ ∞` and `m > α`, has a
  continuous representative for `m > d/p`, and lies in `W^k_r(𝕋^d)` for `p ≤ r < ∞` and `k < m - α`
  (`Torus.memPeriodicSobolev_exists_inclusion_eq`, `Torus.memPeriodicSobolev_exists_continuous`,
  `Torus.memPeriodicSobolev_of_memPeriodicSobolev_of_lt`).
* **The Nikolskii inequality and the Besov embeddings.** For a trigonometric polynomial `T` of
  degree `< n` on `𝕋^d`, `n ≥ 1`, and `1 ≤ p < ∞`, `‖T‖_∞ ≤ (2⌈p/2⌉)^(d/p) n^(d/p) ‖T‖_p`
  (`Torus.norm_le_rpow_mul_eLpNorm`). Hence the trigonometric polynomials have the
  Nikolskii property of dimension `d` (`Torus.trigScheme_hasNikolskii`), and all the Besov
  embeddings of [Besov and Sobolev spaces on measure spaces](MeasureSpaces.md) hold on `𝕋^d`,
  for `0 < p ≤ r ≤ ∞`, `0 < q ≤ ∞` and `α = d (1/p - 1/r)`: every `f ∈ B^s_{p,q}(𝕋^d)` with
  `s > α` lies in `L_r(𝕋^d)` and in `B^{s-α}_{r,q}(𝕋^d)`, and for `s > d/p` it has a continuous
  representative (`Torus.memBesov_exists_inclusion_eq`, `Torus.memBesov_exists_continuous`). For
  every `0 < p ≤ ∞`, `B^s_{p,q}(𝕋^d)` is the Besov space of the trigonometric polynomials,
  defined by best approximation in `L_p(𝕋^d)`; for `1 ≤ p < ∞`, `1 ≤ q ≤ ∞` and `s > 0` moduli
  of smoothness describe it as well.
* **The Sobolev embedding on the torus.** Let `s > d/2` and `f ∈ L_2(𝕋^d)` with
  `∑_{k ∈ ℤ^d} (1 + max_i |k_i|)^(2s) |f̂(k)|² < ∞`. Then `f` has a continuous representative
  (`Torus.sobolev_exists_continuous`). The space `H^s(𝕋^d)` of these functions satisfies
  Jackson's and Bernstein's inequalities with constant `1` (`Torus.periodicSobolevSpace`), so
  `H^s(𝕋^d) ⊆ B^s_{2,∞}(𝕋^d)`, `B^t_{2,q}(𝕋^d) ⊆ H^s(𝕋^d)` for `t > s` and `0 < q ≤ ∞`, and
  `H^s(𝕋^d) ⊆ L_r(𝕋^d)` for `2 ≤ r ≤ ∞` and `s > d(1/2 - 1/r)`
  (`Torus.periodic_sobolev_memBesov_top`, `Torus.periodic_exists_sobolev_of_memBesov`,
  `Torus.sobolev_exists_inclusion_eq`).
* **Fourier coefficients and dyadic blocks on the torus.** For the Fourier basis on `𝕋^d` the
  dyadic blocks of the abstract theory give the Littlewood–Paley characterisation of
  `B^s_{2,q}(𝕋^d)` (`Torus.periodic_memBesov_two_iff_blockNorm_lt_top`), and for `q = 2`
  `B^s_{2,2}(𝕋^d) = H^s(𝕋^d)` (`Torus.periodic_memBesov_two_two_iff`). The Fourier basis, an
  eigenbasis of the Laplacian, is a continuous spectral basis with the local Weyl bound of dimension
  `d` (`Torus.fourierEigenbasis`, `Torus.localWeylBound_fourierEigenbasis`).
* **Smooth radial Fourier multipliers in `L_p(𝕋^d)`.** For a smooth compactly supported real `h`
  and `k ∈ ℕ` let `T_{h,k} f = ∑_m h(|m|²/4^k) f̂(m) e_m`, the spectral multiplier of the Fourier
  basis with the frequencies `|m|` (`Torus.frequencyBound_fourierEigenbasis`). Then
  `‖T_{h,k}‖_{L_p → L_p} ≤ ‖Φ‖_{L_1(ℝ^d)}` for every `k` and every `1 ≤ p ≤ ∞`, with
  `Φ = 𝓕⁻¹[h(|·|²)]` (`Torus.norm_multiplier_fourierEigenbasis_le`), and `T_{η,k} f → f` in
  `L_p(𝕋^d)` for `1 ≤ p < ∞` and the spectral cut-off `η`
  (`Torus.tendsto_multiplier_spectralCutoff_fourierEigenbasis`). The kernel of `T_{h,k}` is
  `ψ_{h,k}(x - y)` with `ψ_{h,k} = ∑_m h(|m|²/4^k) e_m`
  (`Torus.multiplierKernel_fourierEigenbasis`), `T_{h,k} f = Φ_{2^k} ⋆ f` for the dilation
  `Φ_{2^k}(y) = 2^(kd) Φ(2^k y)` (`Torus.multiplier_fourierEigenbasis_eq_periodicEconvLp`), and
  by duality with continuous functions `∫ |ψ_{h,k}(x - y)| dy ≤ ‖Φ‖_1`: the torus satisfies the
  kernel bound of the theory of
  diffusion polynomials in `L_p` of [Besov and Sobolev spaces on measure spaces](MeasureSpaces.md)
  (`Torus.kernelBound_fourierEigenbasis`).
* **Smooth radial blocks.** For every `1 ≤ p ≤ ∞`, `s > 0` and `1 ≤ q ≤ ∞`,
  `f ∈ B^s_{p,q}(𝕋^d)` iff
  `‖T_{η,d} f‖_p + ‖(2^(ks) ‖T_{η,k+d+1} f - T_{η,k+d} f‖_p)_k‖_{ℓ_q} < ∞`, where `T_{η,k}`
  multiplies `f̂(m)` by `η(|m|²/4^k)` (`Torus.memBesov_iff_spectralCutoffBlocks`). The blocks
  multiply `f̂(m)` by a smooth function of `|m|²`, and the case `p = ∞` is included.
* **Besov spaces as interpolation spaces of `L_p` and `J_r(L_p)`.** Let `J_r`, `r > 0`, be the
  Bessel potential of the Fourier basis with the frequencies `|m|` on `L_p(𝕋^d)`, which multiplies
  `f̂(m)` by `w_r(|m|²) ≍ (1 + |m|²)^(-r/2)`. For every `1 ≤ p ≤ ∞` and `0 < s < r`,
  `B^s_{p,q}(𝕋^d) = (L_p, J_r(L_p))_{s/r,q}`: for `1 ≤ q ≤ ∞` by the continuous K-method of `J_r`
  (`Torus.periodic_memBesov_iff_memInclKMethod_spectralBesselPotential`), and for `0 < q ≤ ∞` by
  the range couple of `J_r` (`Torus.periodic_memBesov_iff_memKMethod_spectralBesselPotential`). On
  `L_2` the range of `J_r` is `H^r(𝕋^d)`
  (`Torus.range_spectralBesselPotential_fourierEigenbasis_two`), so for `p = 2` the couple is
  `(L_2, H^r(𝕋^d))` of `Torus.periodic_memBesov_iff_memKMethod_sobolev`, with an equivalent norm
  on `H^r(𝕋^d)`.
* **The heat kernel of the torus.** The heat kernel of the circle
  `θ_t(z) = ∑_{n ∈ ℤ} e^(-t n²) e^(2πinz)` (`Torus.circleHeatKernel`) satisfies, for `t > 0`,
  `θ_t(u) = (π/t)^(1/2) ∑_n e^(-π² (u + n)²/t)` for real `u` by Mathlib's theta identity
  (`Torus.circleHeatKernel_coe_eq_tsum`), so `θ_t ≥ 0`, and
  `|θ_t(z)| ≤ 5 (π/t)^(1/2) e^(-π² ‖z‖²/t)` for `0 < t ≤ 1`, with `‖z‖` the distance to `0`
  (`Torus.norm_circleHeatKernel_le`). For `t > 0` the heat-kernel series of the Fourier basis
  with the frequencies `|m|` is the product
  `∑_{m ∈ ℤ^d} e^(-t |m|²) e_m(x) conj(e_m(y)) = ∏_j θ_t(x_j - y_j)`
  (`Torus.tsum_exp_mul_mFourier_mul_conj_eq_prod`), and for `0 < t ≤ 1` the product is bounded
  by `(5 (π/t)^(1/2))^d e^(-π² ρ(x, y)²/t)` for the sup metric `ρ`
  (`Torus.norm_prod_circleHeatKernel_sub_le`). Balls of the sup metric have the volume
  `μ(B(x, r)) = min(1, 2r)^d` for `r > 0` (`Torus.volume_ball_eq_pow`), so
  `μ(B(x, 2r)) ≤ 2^d μ(B(x, r))` (`Torus.volume_ball_two_mul_le`).
* **Gaussian heat-kernel bounds of the torus.** The heat kernel of the Fourier basis with the
  frequencies `|m|` is `p_t(x, y) = ∏_j θ_t(x_j - y_j)` for `t > 0`
  (`Torus.heatKernel_fourierEigenbasis`).
  The Haar measure is doubling with constant `2^d` (`Torus.ballDoubling_volume`), and for
  `0 < t ≤ 1` the heat kernel satisfies the Gaussian upper bound
  `|p_t(x, y)| (μ(B(x, √t)) μ(B(y, √t)))^(1/2) ≤ (10√π)^d e^(-π² ρ(x, y)²/t)`
  (`Torus.gaussianBound_fourierEigenbasis`) and the power Gaussian bound
  `|p_t(x, y)| t^(d/2) ≤ (5√π)^d e^(-π² ρ(x, y)²/t)`, with the volume bound
  `μ(B(x, r)) ≤ 2^d r^d` for `r ≥ 0`
  (`Torus.powerGaussianBound_fourierEigenbasis`, `Torus.measureReal_ball_le_two_pow_mul_pow`).
  So both general theorems of [Besov and Sobolev spaces on measure spaces](MeasureSpaces.md), the
  one under doubling and the one for power volumes, give the kernel bound of the torus
  (`Torus.kernelBound_fourierEigenbasis_of_gaussianBound`,
  `Torus.kernelBound_fourierEigenbasis_of_powerGaussianBound`). The direct proof
  `Torus.kernelBound_fourierEigenbasis` gives the explicit constant
  `‖𝓕⁻¹[h(|·|²)]‖_{L_1(ℝ^d)}`.
* **`n`-term trigonometric approximation.** For `0 < τ < 2` and `θ = 1/τ - 1/2`, `f ∈ L_2(𝕋^d)`
  lies in the approximation space `A^θ_τ` of `n`-term approximation from the multiples `c e_k`
  of the trigonometric monomials iff `∑_{k ∈ ℤ^d} |f̂(k)|^τ < ∞`
  (`Torus.periodic_memApprox_nTerm_iff`): the theorem of Stechkin and DeVore of
  [Approximation spaces](ApproximationSpaces.md) for Mathlib's Fourier basis. For `τ = 1` the
  condition is the absolute convergence of the Fourier series.

## What is formalised

Paths are relative to `FunctionSpaces/`, without `.lean`.

| Result | Lean | Human-checked | Files |
|---|---|---|---|
| The torus: trigonometric polynomials and their uniform density, Nikolskii inequality | ✅ | ✗ | `Torus/HaarMeasure`, `Torus/TrigPolynomials`, `Torus/Nikolskii` |
| The torus: `H^s(𝕋^d)`, Besov embeddings for `0 < p ≤ r ≤ ∞`, Sobolev embeddings, `H^s(𝕋^d) ↪ C(𝕋^d)` | ✅ | ✗ | `Torus/Sobolev`, `Torus/Embeddings` |
| Fourier-coefficient characterisations, `H^s(𝕋^d) = B^s_{2,2}(𝕋^d)` | ✅ | ✗ | `Torus/Coefficients` |
| The Fourier basis as a continuous spectral basis with the local Weyl bound | ✅ | ✗ | `Torus/FourierSpectralBasis` |
| Moduli of smoothness in `L_2(𝕋^d)`, Jackson's theorem, coincidence for `0 < s < 1` | ✅ | ✗ | `Torus/Translation`, `Torus/Modulus`, `Torus/BesovModuli` |
| Convolution on the torus with kernels on `ℝ^d`: Young's inequality, Fourier multipliers, differences, convolution of bounded continuous functions | ✅ | ✗ | `Torus/EuclideanConvolution` |
| Jackson's and Bernstein's inequalities in `L_p(𝕋^d)`, moduli of every order | ✅ | ✗ | `Torus/LpJackson` |
| Convolution identities, approximate identities | ✅ | ✗ | `Torus/EuclideanConvolutionIdentities` |
| The kernel bound of the Fourier basis, smooth radial Fourier multipliers on `L_p(𝕋^d)`, Besov spaces by smooth radial blocks and as interpolation spaces of `L_p` and `J_r(L_p)`, `1 ≤ p ≤ ∞` | ✅ | ✗ | `Torus/FourierMultiplierKernels` |
| The heat kernel of the circle: Poisson summation, nonnegativity, the Gaussian bound for `0 < t ≤ 1`; the heat-kernel series of the Fourier basis as a product of heat kernels of the circle and its Gaussian bound in the sup metric; volumes of balls `min(1, 2r)^d` and their doubling | ✅ | ✗ | `Torus/PeriodicHeatKernel` |
| Gaussian heat-kernel bounds of the Fourier basis: the heat kernel as a product of heat kernels of the circle, the doubling of the Haar measure with constant `2^d`, the Gaussian and the power Gaussian bound, the kernel bound of the torus from both general theorems | ✅ | ✗ | `Torus/FourierHeatKernelBounds` |
| Littlewood–Paley blocks, Besov spaces by them for `1 ≤ p < ∞` | ✅ | ✗ | `Torus/LittlewoodPaley` |
| Besov spaces on the torus by moduli of smoothness for all `1 ≤ p < ∞` | ✅ | ✗ | `Torus/LpBesovModuli` |
| Besov spaces on the torus by moduli of smoothness as interpolation spaces, `B^s_{2,q} = (L_2, H^r)_{s/r,q}` for every fine index | ✅ | ✗ | `Torus/BesovInterpolation` |
| Traces on the torus: trace inequality, Fejér extension, `B^{s+1/p}_{p,q}(𝕋^(n+1)) → B^s_{p,q}(𝕋^n)` onto | ✅ | ✗ | `Torus/Trace` |
| The trace of a continuous function is its restriction; de la Vallée Poussin operators | ✅ | ✗ | `Torus/TraceContinuous` |
| Weak derivatives on the torus, `W^m_2(𝕋^d) = H^m(𝕋^d) = B^m_{2,2}(𝕋^d)` | ✅ | ✗ | `Torus/WeakDerivatives` |
| Fourier coefficients in `L_p(𝕋^d)`: convolutions, uniqueness | ✅ | ✗ | `Torus/LpFourierCoefficients` |
| Weak derivatives along directions in `L_p(𝕋^d)`, `W^m_p(𝕋^d)` by them | ✅ | ✗ | `Torus/LpWeakDerivatives` |
| `W^m_p(𝕋^d) = F^m_{p,2}(𝕋^d)` for `1 < p < ∞`, the Besov sandwich, local means | ✅ | ✗ | `Torus/SobolevTriebelLizorkin` |
| Embeddings of `W^m_p(𝕋^d)` into `L_r`, `C(𝕋^d)`, `W^k_r(𝕋^d)` | ✅ | ✗ | `Torus/SobolevEmbedding` |
| Weak and classical derivatives of periodic lifts | ✅ | ✗ | `Torus/PeriodicDistributions` |
| `n`-term trigonometric approximation, coefficients in `ℓ_τ` | ✅ | ✗ | `Torus/NTermFourier` |

Lean: ✅ proved without `sorry` · 🟡 stated, proof still `sorry` · ⬜ planned, not yet stated.
Human-checked: ✅ mathematics and documentation both reviewed by the author · 🧮 mathematics
reviewed · 📝 documentation reviewed · ✗ not yet reviewed. A change to a file resets its row
to ✗.
