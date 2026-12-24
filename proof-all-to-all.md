# Theorem B: the exponent (1+α)/2 in the all-to-all model of Granet and Levin

**Status.** Theorem B and Proposition C are superseded by [proof-sharp.md](proof-sharp.md), which proves the exact leading constant and needs no gap hypothesis. The remark on α = 1 in Section 6 is not covered there. This file is kept because that proof uses Sections 1 to 5 and 7.1.

## 0. Statements

Model of arXiv:2512.02809, Eq. (2.1), on a ring of L spins, L even:

H = −Σ_j Z_j Z_{j+1} + (κ/L) M², M = Σ_j X_j, κ = λL^(1−α)/4, S = ∏_j X_j, δ = E_− − E_+,

where E_± is the lowest energy in the sector S = ±1. Granet and Levin, for L a multiple of 4, obtain −ln|δ| ≃ L/√κ = 2L^((1+α)/2)/√λ with an instanton calculation. They present it as
asymptotically exact, without a rigorous proof. This model is not an instance of PC-3774: up to a constant its coupling is λ/(4L^α) between every pair of spins, independent of distance and dependent on L.

**Theorem B.** For every λ > 0 and 0 < α < 1 there is L₀(α, λ) such that for all even L ≥ L₀

|δ| ≤ exp(−c·L^((1+α)/2)/√λ), with an absolute constant c > 0.

No assumption is made on the gap, on order, or on the size of λ.

**Proposition C (conditional).** There are absolute constants C, C' such that the following holds. For every λ > 0 and 0 < α < 1 there is L₁(α, λ) such that, for every even L ≥ L₁ at which the gap of the
reduced Hamiltonian h (Section 1) in the sector S = (−1)^(L/2) is at least Cκ/L,

(−1)^(L/2) δ > 0 and |δ| ≥ exp(−C'·L^((1+α)/2)/√λ).

**Scope.** The constants are poor: c = c₀ ≈ 10⁻⁹, against 2 in the instanton formula, and C ≈ 1.6·10¹⁶. For α = 0.5 and λ = 0.3 the explicit bound at the end
of Section 6 is below 1 only for L ≳ 10²². The theorem fixes the exponent of the upper bound on |δ|, not the constant. The gap hypothesis of Proposition C reads gap ≥ A·λ·L^(−α) with A = C/4 ≈ 4·10¹⁵. It allows the gap to close, but it is
not proved here, and with these constants the statement applies only at astronomically large L (beyond 10⁶⁰ for α = 0.5, λ = 0.3).

## 1. Exact reduction to about L/2 pseudo-spins

Let L ≥ 4. Apply Jordan–Wigner with occupations (1+X_j)/2, and let ν_k be the occupation of momentum k. The fermion parity is ∏(−X_j) = S, so the boundary condition is antiperiodic for S = +1 and periodic for S = −1. In Fourier space
−ΣZ_jZ_{j+1} = −2Σ_k cos k·ν_k + (pairing terms for (k,−k), proportional to sin k). For each 0 < k < π let τ_k be the Pauli matrices on {(k,−k) both filled, both empty}. On the
paired subspace (ν_k = ν_{−k} for 0 < k < π; also ν_0 = 1 and ν_π = 0 when S = −1), with n_k = (sin k, 0, cos k) and T = Σ_k τᶻ_k,

M = 2T, H + L = h_± := Σ_{k∈K_±} 2(1 − n_k·τ_k) + (4κ/L)T²,

K_+ = {(2j−1)π/L : 1 ≤ j ≤ L/2}, K_− = {2πj/L : 1 ≤ j ≤ L/2−1}.

**The ground state of each sector lies in the paired subspace.** In the X basis the off-diagonal elements of H are −1 (flip two neighbours) and connect the whole sector. By Perron–Frobenius the
ground state is unique and positive. It overlaps the fermion vacuum (S = +1) or Σ_j|j⟩, the k = 0 one-fermion state (S = −1). Both are paired. The operators ν_k − ν_{−k}, and ν_0, ν_π for S = −1,
commute with H, so the projection of the ground state on the paired subspace is a nonzero eigenvector with the same energy. By uniqueness it is the ground state.

From here on E_± denotes min h_± ≥ 0; the difference is unchanged. We use Σ_{K_±} sin²k = L/4 and the invariance of K_± under k → π−k.

## 2. Path integral

This is the Hubbard–Stratonovich representation of Section II C of the source, written with Brownian paths. Let θ_s = √(2κ/L)·B_s with B Brownian motion, θ_0 = 0. Since E[e^{2i(Δθ)T}] = e^{−(4κ/L)T²Δs}, the Trotter formula (or Itô) gives e^{−th} = E[W_t(θ)], with

W_t = ⊗_{k∈K_±} W^(k), W^(k) = e^{2iθ_tτᶻ}v_t, dv/ds = −A_k(θ_s)v, v_0 = 1, A_k(θ) = 2(1 − n_k(θ)·τ),

where n_k(θ) is n_k rotated by the angle 4θ about the z axis. W depends only on the increments of θ. It is multiplicative under concatenation of paths, reversing the path in time gives W†, and ‖W‖ ≤ 1.

Cut time into blocks of length 1. A block is **good** if osc θ := max θ − min θ ≤ ε, with **ε = 10⁻³**. Write

e^{−h_±} = G_± + B_±, G_± = E[W·1_good], B_± = E[W·1_bad].

Both are Hermitian, because the oscillation is invariant under time reversal.

## 3. Good blocks do not distinguish the sectors

**Proposition 1.** For L ≥ 10 the spectral radii satisfy |ln ρ(G_+) − ln ρ(G_−)| ≤ 5.5·L·e^{−L/10}.

Take N good blocks. For complex z let t_z = tr(W_N⋯W_1), with n_z = (sin z, 0, cos z), and A_± = ∏_{k∈K_±} t_k.

**(a) One block is close to a projector.** Let |Im z| ≤ w = 0.1. Since (n_z·τ)² = 1, P_z = (1+n_z·τ)/2 is an (oblique) projector. Since n_z·τ = e^{−izτʸ}·diag(1,−1), its norm is at most e^w and
‖P_z‖, ‖1−P_z‖ ≤ a := (1+e^w)/2 < 1.053. With A_z(0) = 4(1−P_z), ‖e^{−sA_z(0)}‖ ≤ 2a. Also ‖A_z(θ) − A_z(0)‖ = 4|sin z||sin 2θ| ≤ 8ε cosh w. Duhamel and Gronwall give

‖W_i − P_z‖ ≤ a·e^{−4} + (2a)²·8ε cosh w·e^{0.02} + 2ε·2.15 < 0.060.

Use the basis of unit eigenvectors of P_z. It is the same for all blocks and has condition number a+√(a²−1) < 1.382. There W_i = diag(1,0) + E_i with entries |E_i| < 1/12.

**(b) t_z ≠ 0.** Let Q = W_N⋯W_1 in that basis. If |y| ≤ |x|/2 then the image (x',y') under one block satisfies 0.875|x| ≤ |x'| ≤ 1.125|x| and |y'| ≤ 0.125|x| ≤ |x'|/2. Hence 0.875^N ≤ |Q₁₁| ≤ 1.125^N and
|Q₂₁| ≤ |Q₁₁|/2. The same argument for Qᵀ gives |Q₁₂| ≤ |Q₁₁|/2. Moreover |det Q| ≤ (14/144)^N. From Q₂₂ = (det Q + Q₁₂Q₂₁)/Q₁₁ we get |Q₂₂| ≤ 0.38|Q₁₁|. So t_z ≠ 0 and |ln|t_z|| ≤ N.

**(c) Momentum sums.** t_z is entire, 2π-periodic and even (conjugate with τᶻ). By (b), F = ln t_z is analytic in the strip |Im z| ≤ w. F(−z) − F(z) is constant and vanishes at z = 0, so F is even. F(z+2π) − F(z) is constant and
vanishes at z = −π by evenness, so F is periodic. Let F̂_m be the m-th Fourier coefficient of F on the real line and u_m(y) that of Re F(·+iy). Then |u_m| ≤ N and e^{mw}u_m(−w) − e^{−mw}u_m(w) = F̂_m sinh(2mw), so |F̂_m| ≤ N/sinh(|m|w). By Poisson summation, for L ≥ 10,

|Σ_{e^{ikL}=−1} F(k) − Σ_{e^{ikL}=1} F(k)| ≤ 2LΣ_{n odd}|F̂_{nL}| ≤ 11·L·N·e^{−L/10}.

The first sum is 2Σ_{K_+}F. The second is 2Σ_{K_−}F + F(0) + F(π), and t_0t_π = |1+e^{−4N−4iΘ}|², with Θ the final angle. Therefore

|ln|A_+/A_−|| ≤ 5.5·L·N·e^{−L/10} + 2e^{−4N}.  (3.1)

**(d) Sign.** The antiunitary map τˣ·(complex conjugation) sends W^(k) to W^(π−k), so t_{π−k} is the complex conjugate of t_k and A_± are real. Along the family sθ, 0 ≤ s ≤ 1, all blocks remain good and A_± do not vanish. At s = 0 they are positive. Hence **A_± > 0**, and likewise t_{π/2} > 0.

**End of proof.** By independence of the increments Tr G_±^N = E[A_±·1_{all blocks good}]. By (b), A_± ≥ e^{−N|K_±|} on good paths, so ρ(G_±) ≥ e^{−|K_±|}·P(one block is good) > 0. By (3.1) and (d) |ln(Tr G_+^N/Tr G_−^N)| ≤ 5.5·L·N·e^{−L/10} + 2e^{−4N}. Divide by N and let N → ∞ through even values, with L fixed. G_± is Hermitian, so (Tr G_±^N)^{1/N} → ρ(G_±). ∎

## 4. Bad blocks have small weight

**Proposition 2.** If κ ≥ 1 then ‖B_±‖ ≤ b := 5√κ·exp(−c₀L/√κ), with **c₀ = ε²/1024**.

The mechanism appears as a heuristic argument in Appendix B of arXiv:2512.02809: leaving the piecewise-constant paths for a time Δτ is expected to cost action of order L·Δτ, summed over the modes k, so that a transition cannot last
longer than about L^((α−1)/2). Here this becomes a bound, with time intervals of that length.

Split the block into q = ⌈√κ⌉ ≤ 2√κ intervals of length ℓ = 1/q.

**Case 1: some interval has osc ≥ ε/8.** Then θ moves by at least ε/16 from its value at the start of that interval. By the reflection principle and the variance 2κℓ/L, the probability is at most
2q·exp(−(ε/16)²L/(4κℓ)) ≤ 4√κ·e^{−c₀L/√κ}. Use ‖W‖ ≤ 1.

**Case 2: no such interval, but osc > ε.** By continuity there are s₁, s₂ with |θ_{s₁} − θ_{s₂}| = ε, in two different intervals I₁, I₂. For s ∈ I₁, s' ∈ I₂, |θ_s − θ_{s'}| lies in [3ε/4, 5ε/4], and
|n_k(θ_s) − n_k(θ_{s'})| = 2 sin k·|sin 2(θ_s−θ_{s'})| ≥ 2.9 ε sin k.

Let ψ evolve with v, let r be its Bloch vector (|r| = 1) and g(s) = |n_k(θ_s) − r_s|, so g² = 2(1 − n_k·r). Then

d‖ψ‖²/ds = −4(1 − n_k·r)‖ψ‖² = −2g²‖ψ‖², dr/ds = 4(n_k − (n_k·r)r), |dr/ds| ≤ 4g.

So the norm decays exactly by e^{−I_k}, I_k = ∫₀¹g². For every initial state, 2.9 ε sin k ≤ g(s) + g(s') + 4∫₀¹g. Average over I₁×I₂ and use Cauchy–Schwarz:

2.9 ε sin k ≤ (√(2/ℓ) + 4)√I_k, hence I_k ≥ (2.9 ε sin k)²/(√(2q)+4)² ≥ 0.23·ε² sin²k/√κ,

where the last step uses q ≤ √κ + 1 and κ ≥ 1. Therefore ‖W‖ = ∏_k‖W^(k)‖ ≤ exp(−0.23·ε²(L/4)/√κ) ≤ exp(−0.057·ε²L/√κ), which is smaller than e^{−c₀L/√κ}. Adding both cases gives 5√κ·e^{−c₀L/√κ}. ∎

## 5. Energy bound

**Proposition 3.** If L ≥ 4 and κ ≤ L² then 0 ≤ E_± ≤ 28√κ·ln L. (The constant is not optimized.)

Trial state in the X basis, restricted to the sector: g = e^{−u}, u = μM²/(2L), μ = √κ/7 ≤ L/7.

- **Bonds.** ⟨1−Z_jZ_{j+1}⟩ = ½Σ_σ(g_σ − g_σ')²/Σ_σ g_σ², where σ' has the two spins flipped, so M' − M ∈ {0, ±4}. Use |g−g'| ≤ |u−u'|·max(g,g') and (u−u')² ≤ (μ/L)²(32M²+128), which also holds with M' in place of M. Summing over the L bonds,
  ⟨Σ_j(1−Z_jZ_{j+1})⟩ ≤ (μ²/L)(32⟨M²⟩+128). This holds for all M; no smallness of μM/L is used.
- **⟨M²⟩.** Let y(μ) = −ln E[e^{−μM²/L}] with the uniform measure on the sector. It is concave, y(0) = 0 and ⟨M²⟩ = L·y'(μ) ≤ L·y(μ)/μ.
- **y(μ) ≤ ln L.** If the sector contains M = 0, then P(M=0) ≥ L^(−1/2) and y ≤ ½ln L. Otherwise P(|M|=2) ≥ L^(−1/2) and y ≤ ½ln L + 4μ/L ≤ ½ln L + 4/7. Both are ≤ ln L for L ≥ 4.

Then E_± ≤ 32μ ln L + 128μ²/L + (κ/μ) ln L ≤ 11.6√κ ln L + 2.7√κ ≤ 28√κ ln L. ∎

## 6. Proof of Theorem B

Let L be large enough that 1 ≤ κ ≤ L², L ≥ 10 and b ≤ e^{−E_±}/4. The last condition holds for large L because √κ ln L = o(L/√κ) when α > 0.

Since G_± is Hermitian, ρ(G_±) = ‖G_±‖, hence |ρ(G_±) − e^{−E_±}| ≤ ‖B_±‖ ≤ b, and |E_± + ln ρ(G_±)| ≤ 2b·e^{E_±}. With Proposition 1,

|δ| ≤ 2b(e^{E_+} + e^{E_−}) + 5.5·L·e^{−L/10} ≤ 20√κ·exp(28√κ ln L − c₀L/√κ) + 5.5·L·e^{−L/10}.

Here L/√κ = 2L^((1+α)/2)/√λ, √κ ln L is of lower order, and L is of higher order than L^((1+α)/2). So every c < 2c₀ works for L ≥ L₀(α, λ, c); we take c = c₀. ∎

**Remark (α = 1).** Here κ = λ/4 does not depend on L, and the same proof gives |δ| ≤ e^{−c(λ)L} with c(λ) > 0, for every λ > 0 and large even L. In place of Proposition 2, which needs κ ≥ 1, use the reflection principle on the whole block:
osc θ > ε forces max|θ| > ε/2, so ‖B_±‖ ≤ 2·exp(−ε²L/(16κ)). The energy bound is of order ln L, and the rest is unchanged.

**Remark (α = 0).** The argument as written does not close: the bound of Proposition 3, of order √κ·ln L ~ √L·ln L, exceeds L/√κ ~ √L.

## 7. Proof of Proposition C

Let L/2 be even. (If L/2 is odd, π/2 belongs to K_+ and not to K_−: exchange + and − throughout and use the gap of h_−.) Then K_+ does not contain π/2, and by (3d)

A_+ = ∏_{k∈K_+, k<π/2} |t_k|² ≥ 0 **for every path**, A_− = t_{π/2}·∏_{k∈K_−, k<π/2} |t_k|², t_{π/2} real.

Let Z_±(N) = Tr e^{−Nh_±} = E[A_±] and S₀ = L/√κ = o(L). Absolute constants: ε' = 1.5·10⁻⁵, τ₀ = 2·10⁻⁴, ι = 4·10⁻¹⁵. Take

N = max(⌈L/gap⌉, ⌈L/8⌉).

If gap ≥ Cκ/L with C = 65/ι, then N ≤ ιL²/(64κ) for large L.

**7.1 Regular paths.** Extend θ to all times with N-periodic increments; the trace is cyclic, so this is consistent. The window J_m = [m, m+2], m mod N, is **regular** if there is θ⋆_m such that θ is within ε' of θ⋆_m + (π/2)ℤ except on a set of measure ≤ τ₀.
If all windows are regular, then

|ln(A_+/|A_−|)| ≤ η := 5.5·L·N·e^{−L/10} + 2e^{−4N}, so |A_−| ≤ (1+2η)A_+ once η ≤ 1, which holds for large L.  (7.1)

- Consecutive windows overlap in length 1 > 2τ₀, so θ⋆_m and θ⋆_{m+1} differ by at most 2ε' modulo π/2.
- Choose cuts s_j ∈ [2j+½, 2j+3/2], 0 ≤ j < ⌊N/2⌋, at times outside the exceptional set of J_{2j}; the last block ends at s_0+N. The cuts do not depend on k. Blocks have length between 1 and 4 and are covered by at most 4 windows. Relative to θ(s_j), θ is within
  8ε' of (π/2)ℤ except on a set of measure ≤ 4τ₀, and also at the end of the block.
- Write θ(s_{j+1}) − θ(s_j) = n_jπ/2 + δ_j with n_j an integer and |δ_j| ≤ 8ε'. Since A_z(θ) is π/2-periodic in θ and e^{iπτᶻ} = −1, block j equals (−1)^{n_j}W̃_j, where W̃_j = e^{2iδ_jτᶻ}v_j and n_j does not depend on k.
  These signs cancel in t_0t_π and in |A_±|. For |Im z| ≤ 0.1, ∫‖A_z(θ_s − θ_{s_j}) − A_z(0)‖ds ≤ 8cosh w·8ε'·4 + 4cosh w·4τ₀ ≤ 0.0071, and
  ‖W̃_j − P_z‖ ≤ (2a)²·0.0071·e^{0.016} + a·e^{−4} + 2·8ε'·2.15 ≤ 0.032 + 0.0193 + 0.0006 < 0.060. Parts (b) and (c) of Section 3 apply to the W̃_j (at most N blocks), which gives (7.1).
- Sign. In the basis {(1,1), i(1,−1)} of eigenvectors of P_{π/2} all matrices W̃_j^(π/2) are real, by the antiunitary symmetry. The cone argument gives Q₁₁ > 0 and trace > 0. So A_− = (−1)^n|A_−| with n = Σ_j n_j.

The windows must be cyclic. If θ jumps to π/4 at the start and stays there, all non-cyclic windows are regular, but t_{π/2} = 0 and A_+ > 0.

**7.2 Irregular windows.** For a window J let ‖W_J^(k)‖ = e^{−I_k}, with I_k = ∫_J g² for the maximizing initial state. Suppose I_k ≤ ι for some k with sin k ≥ ½. Then ∫_J g ≤ √(2ι), and g ≤ ε'/π except on a set of measure ≤ ι(π/ε')² < τ₀. For two times outside that set,
|sin 2Δθ| ≤ 2ε'/π + 4√(2ι), so Δθ is within ε' of (π/2)ℤ and J is regular. For L ≥ 36 at least L/4+1 modes have sin k ≥ ½. Hence an irregular window has ‖W_J‖ ≤ e^{−ιL/4}, even without the mode π/2.

*From norms to traces.* Let R = E[W_J·1_{J irregular}]. By cyclicity and independence of increments, and because e^{−(N−2)h_+} ≥ 0,

E[A_+·1_{J irregular}] = Tr(R·e^{−(N−2)h_+}) ≤ ‖R‖·Z_+(N−2) ≤ e^{−ιL/4}Z_+(N−2).

No dimension factor appears. By Hölder, and since N ≥ L/8, Z_±(N−2) ≤ Z_±(N)·exp(2E_± + (L/N)·ln 2) ≤ Z_±(N)·e^{O(√κ ln L)}.

*For Z_−.* |t_{π/2}| ≤ 1+e^{−4N} ≤ 2, since the singular values of W^(π/2) are ≤ 1 and its determinant is e^{−4N}. So |A_−| ≤ 2A_♭, where A_♭ ≥ 0 belongs to the model h_♭ without the mode π/2. The partial expectation of h_− in the state τˣ = +1 of the mode π/2 is h_♭ + 4κ/L.
By the Berezin (Peierls–Bogoliubov) inequality Z_♭(N−2) ≤ e^{4κN/L}Z_−(N−2), and 4κN/L ≤ ιL/16. The argument above, applied to h_♭, gives E[A_♭·1_{J irregular}] ≤ e^{−ιL/4}Z_♭(N−2). Hence, by Berezin and then Hölder for h_−,

E[|A_−|·1_{J irregular}] ≤ 2·exp(−ιL/4 + 4κN/L + 2E_− + (L/N)·ln 2)·Z_−(N).

Summing over N windows, for large L,

E[|A_−|·1_irregular] ≤ e^{−ιL/8}Z_−.  (7.2)

**7.3 Paths with one slip.** Let Ω₁ be the set of paths θ̂+φ, where all blocks of θ̂ are good and φ is a linear ramp from 0 to π/2 at a fixed place inside one block, of duration ℓ' = 1/(2√κ).

- Cost. By Cameron–Martin the density is exp(−(L/2κ)∫φ̇dθ̂ − (L/4κ)∫φ̇²) ≥ exp(−(π²/8+πε/2)S₀).
- Modulus. In the ramp block W' = −W + R' with ‖R'‖ ≤ 4ℓ'. Let Q' be the product of the other N−1 blocks. For real k the eigenbasis of P_k is orthonormal, and in it (3b) gives trace norm ‖Q'‖₁ ≤ 2.38|Q'₁₁| and
  |t_k(θ̂) − Q'₁₁| ≤ 2.38|Q'₁₁|/12, so ‖Q'‖₁ ≤ 3|t_k(θ̂)|. Hence |t_k(θ̂+φ) + t_k(θ̂)| ≤ 12ℓ'|t_k(θ̂)| uniformly in k, and A_+(θ̂+φ) ≥ (1−12ℓ')^{L/2}A_+(θ̂) = e^{−(3+o(1))S₀}A_+(θ̂).
- Sign. t_{π/2}(θ̂) > 0 by (3d), so A_− < 0 on Ω₁.

**7.4 Good paths carry at least half of Z_+.** Since A_+ ≥ 0 and e^{−(N−1)h_+} ≥ 0,

E[A_+·1_{block m bad}] = Tr(B_+e^{−(N−1)h_+}) ≤ b·Z_+(N−1) ≤ b·e^{O(√κ ln L)}Z_+(N).

The sum over the N blocks is at most 80N√κ·exp(28√κ ln L − c₀S₀) → 0, because N is bounded by a power of L. With 7.3, p := E[A_+·1_{Ω₁}]/Z_+ ≥ ½e^{−C₅S₀} with C₅ = 5, since π²/8 + πε/2 + 3 < 4.3.

**7.5 Sum.** On Ω₁, A_+ − A_− ≥ A_+. Outside Ω₁, A_+ − A_− ≥ −2ηA_+ if all windows are regular and ≥ −|A_−| otherwise. So Z_+ − Z_− ≥ (p−2η)Z_+ − e^{−ιL/8}Z_−. Since S₀ = o(L), η and e^{−ιL/8} are negligible compared with p, and

Z_− ≤ (1 − p/2)Z_+.

**7.6 From traces to energies.** Z_− ≥ e^{−NE_−} and Z_+ ≤ e^{−NE_+}(1 + 2^{L/2}e^{−N·gap}). Since N·gap ≥ L, the last term is ≤ p/4 for large L. Hence N(E_− − E_+) ≥ p/2 − p/4 and

δ ≥ e^{−C₅S₀}/(8N).

N is bounded by a power of L, so the prefactor is absorbed in C'. Since S₀ = 2L^((1+α)/2)/√λ, C' = 11 works. ∎

## 8. Checks

None of these replaces a step of the proof. `scripts/certify.py` certifies the numerical constants of this file and of `proof-chain.md` with interval and rational arithmetic (80 checks). It covers the constants, not the analytic steps. Separate lemmas are checked in Lean (`lean/README.md`).

| Claim | Script | Result |
|---|---|---|
| Section 1 against the full chain, L = 6–12 | `red.py` | agreement to 10 decimals |
| e^{−h} = E[W], L = 6 and 8 | `mc.py n` | the difference halves when the number of time steps doubles (0.020 to 0.0013) |
| (3a), random paths | `lem.py` | maximum 0.019, bound used 0.060 |
| (3c), (3d) | `lem.py` | A_+/(A_−\|t_0\|) = 1 to 4·10⁻⁸ or better; no negative values |
| Norm bound of Section 4 | `lem.py` | no violation in 400 paths with 5 modes each |
| Section 7.1 with jumps and short excursions, and the non-cyclic counterexample | `reg.py` | 180 paths, L = 32–64: sign (−1)^n always, no violation |
| Irregular windows and Berezin inequality (7.2) | `irr.py` | no violation in 1466 windows, with much larger ε', τ₀ and ι than in the proof; 12 of 12 cases |

Exact −ln|δ| from the reduction (`esc.py α λ`) against the instanton formula with its next terms (Eq. (P) of `prediction.md`, with m = v = 1):

| α, λ | L = 20 | L = 32 | L = 40 |
|---|---|---|---|
| 0.2, 6 | 0.265 / 0.030 | 1.417 / 1.291 | 2.151 / 2.063 |
| 0.5, 20 | −0.447 / −0.704 | 0.885 / 0.760 | 1.786 / 1.700 |
| 0.8, 40 | 0.020 / −0.220 | 2.058 / 1.927 | 3.460 / 3.356 |

(exact / formula). In these three cases the gap of h is between 1.6 and 3.0 for L = 12, 16, …, 40. For stronger coupling at fixed L it can be smaller: 0.79 at κ = 300, L = 32.
