# A lower bound on the splitting for power-law rings with chord distance, 0 < α ≤ 1

## 1. Statement

Ring of even length L ≥ 4, n = L/2, sites mod L,

H = −Σ_j Z_jZ_{j+1} + λ Σ_{i≠k} f(i−k) X_iX_k (ordered pairs), λ > 0, f(r) = f(L−r) for 1 ≤ r ≤ L−1.

S = ∏_j X_j, M = Σ_j X_j, E_± is the lowest energy in the sector S = ±1, E₀ = min(E_+, E_−), δ = E_− − E_+, s = (−1)^n, Z(N) = Tr e^{−NH}, ⟨A⟩_N = Tr(A e^{−NH})/Z(N). Hypotheses:

- **(K)** The n×n matrix K_ik = f(i+k+1), 0 ≤ i,k < n, is positive semidefinite.
- **(g)** The third eigenvalue of H, counted with multiplicity, is at least g > 0 above E₀. This follows from the hypothesis of PC-3774, a bulk gap above the low-energy doublet.

Put **x = 2λ Σ_{r odd} f(r)**, r over the odd numbers in 1..L−1. Each term is a diagonal entry of K, so (K) gives x ≥ 0.

**Theorem 1.** Assume (K) and x ≥ 57. For every N ≥ 1/20, s⟨S⟩_N ≥ q := exp(−6.67·L/√x). No gap is needed.

**Theorem 2.** Assume (K), (g) and x ≥ 57. With N = max(1, (L ln 2 + ln(2/q))/g), s·δ ≥ q/(2N).

**Corollary (chord distance).** Let f(r) = ((L/π) sin(πr/L))^(−α), 0 < α ≤ 1, and assume (g) with g independent of L. Then for all even L ≥ L₀(α, λ, g), (−1)^(L/2)·δ > 0 and

| | Lower bound on \|δ\| |
|---|---|
| 0 < α < 1 | exp(−7·L^((1+α)/2)/√λ) |
| α = 1 | exp(−7·L/√(λ ln L)) |

For 0 < α < 1 the exponent is the one conjectured in PC-3774. For α = 1 the form L/√(ln L) is the one given by the non-rigorous formula of prediction.md. Both are one-sided bounds.

**What (g) leaves open.** We do not prove (g) with g independent of L for any λ > 0; the Corollary says something only where it holds. Also, (g) does not say that the two lowest levels lie in different sectors. At weak coupling, the regime of the problem, they do in the rings we diagonalized (6, 8 and 10 spins, α = 0.5 and 1, λ ≤ 0.5). For λ ≥ 1 both lie in the sector S = (−1)^(L/2) in those rings; then |δ| is not a small splitting, and the bounds hold but are far from sharp.

**These statements are checked in Lean 4**, in `lean/TheoremR.lean`: `theoremR_trace` (Theorem 1), `theoremR_finite` (Theorem 2), `theoremR_powerLaw` and `theoremR_alphaOne` (Corollary). The proof below is the one formalized, with small differences of presentation in Section 5.

**Not covered: the profile of PC-3774.** There the distance is min(r, L−r), and f(r) = min(r, L−r)^(−α) does not satisfy (K) in general: K has a negative eigenvalue for L = 6, 10 and 12 at α = 0.2, 0.5, 0.75 and 1. The chord distance agrees with min(r, L−r) for r ≪ L, is never larger, and is at least 2/π times it. We do not know how to remove (K).

**The other side.** Suppose the third eigenvalue is at least g above the *second* one, which is stronger than (g), and λ(2 − 2^(−α))(4/g + 1/2) < 1. Then for all large even L, |δ| ≤ exp(−c·L^(α/2)) for α < 1 and |δ| ≤ exp(−c·√(L/ln L)) for α = 1. Theorem A of proof-chain.md is stated for profiles that do not depend on L, but Propositions 1 and 2 there can be applied for each L: only f(1), …, f(n) enter, on 1..n the chord profile is nonincreasing, convex and at most (π/2)^α r^(−α), and 2f(1) − f(2) → 2 − 2^(−α), so the strict inequality holds with a margin for all large L. This is also checked in Lean (`chord_upper_powerLaw` and `chord_upper_alphaOne` in `lean/TheoremA.lean`). The two sides do not meet.

*Proof of the Corollary from Theorem 2.* (K): put y_i = π/4 − π(2i+1)/(2L), 0 ≤ i < n. Then |y_i| < π/4 and π(i+k+1)/L = π/2 − (y_i + y_k), so

f(i+k+1) = (L/π)^(−α) (cos y_i)^(−α) (cos y_k)^(−α) (1 − t_i t_k)^(−α), t_i = tan y_i ∈ (−1, 1).

The binomial series of (1 − u)^(−α) has nonnegative coefficients, so (1 − t_i t_k)^(−α) is a sum of matrices c_m t_i^m t_k^m ≥ 0. Size of x: sin u ≤ u gives f(r) ≥ r^(−α). For α < 1 each of the n terms is at least L^(−α), so x ≥ λL^(1−α). For α = 1, x ≥ 2λ Σ_{k<n} 1/(2k+1) ≥ λ Σ_{r≤L} 1/r ≥ λ ln L. Finally ln(2N) = O(ln L) is absorbed by the difference between 6.67 and 7. ∎

## 2. Reflection positivity with rotations and a field

**The field.** Put f(0) := −Σ_{r=1}^{L−1} (−1)^r f(r) and, for h ∈ ℝ^L,

H(h) = −Σ_j Z_jZ_{j+1} + λ Σ_{i,k} f(i−k)(X_i + h_i)(X_k + h_k), diagonal terms included.

As X_i² = 1, H(0) = H + λf(0)L, and the constant plays no role below. For T, T′ ≥ 0 and θ, h, η ∈ ℝ^L let

𝒵(θ, h, η) = Tr e^{iΣθ_jX_j} exp(−T(H(h) + iΣη_jX_j)) e^{−T′H(0)}.

**Kernels.** Let 𝓗 be a finite-dimensional space with a basis, and I a finite set. Call a family G_st, s,t ∈ I, of operators on 𝓗⊗𝓗 *positive* if the kernel ((s,a,a′),(t,b,b′)) ↦ ⟨a,b|G_st|a′,b′⟩ is positive semidefinite. B_s ⊗ B̄_t is positive (rank one). Sums, products G_stG′_st and limits of positive families are positive; for the product, sum over the intermediate state in the Schur product. So exp(G_st) is positive if G_st is. More generally, for any A_s and any positive P_st,

G_st = exp(A_s⊗1 + 1⊗Ā_t + P_st) is positive, (2.0)

because c(1 + A_s/c)⊗(1 + Ā_t/c) = c + A_s⊗1 + 1⊗Ā_t + O(1/c) is positive for c > 0, so exp(c(1 + A_s/c)⊗(1 + Ā_t/c) + P_st) is positive, and e^{−c} times it tends to G_st as c → ∞. Finally, if G_st is positive so is the matrix Tr G_st. In particular Tr G_ss ≥ 0 and |Tr G_st|² ≤ Tr G_ss·Tr G_tt.

**The ring.** Work in the basis where the X_j are diagonal and the Z_j flip spins. Cut the ring at two opposite bonds. Λ = {0, …, n−1} is one half and R(k) = −1−k the reflection. Describe a configuration by (a, b), where a is its restriction to Λ and b_k = −(value at R(k)). Then X_k acts as X_k⊗1 and X_{R(k)} as −1⊗X_k. With h̃_k = −h_{R(k)},

−H(h) = A(h_Λ)⊗1 + 1⊗A(h̃) + Σ_{l∈{0,n−1}} Z_l⊗Z_l + 2λ Σ_{i,k∈Λ} K_ik (X_i + h_i)⊗(X_k + h̃_k),

with A(h) the terms inside a half. By (K) the last two sums are positive when h_Λ and h̃ run over a finite set of fields. Moreover −iη_{R(k)}X_{R(k)} = 1⊗(iη_{R(k)}X_k), the complex conjugate of −iη_{R(k)}X_k, and the same holds for θ. Let s stand for the data (θ_j, h_j, η_j) on Λ and t for (θ_{R(j)}, −h_{R(j)}, η_{R(j)}), j ∈ Λ. By (2.0) each of the three factors of 𝒵 is a positive family in (s, t), and so is their product G_st, with 𝒵 = Tr G_st. In terms of the data d = (θ_j, (−1)^j h_j, η_j)_j this says

|𝒵(d)|² ≤ 𝒵(d_Λ doubled)·𝒵(d_{Λᶜ} doubled), both factors ≥ 0. (2.1)

Here "doubled" means that one half is replaced by the mirror image of the other; j and R(j) have opposite parity, which gives the change of sign of h. A translation of θ, h and η together does not change 𝒵, and it changes the second component of d at most by a global sign, which commutes with doubling. So (2.1) holds for each of the n cuts through opposite bonds.

**Lemma (chessboard).** Let F ≥ 0 be a function of σ ∈ {0,1}^L with F(σ)² ≤ F(σ_Λ doubled)·F(σ_{Λᶜ} doubled) for each of the n cuts through opposite bonds. Then F(σ) ≤ max(F(0…0), F(1…1)).

*Proof.* Among the maximizers of F take one with the fewest walls, that is, pairs of neighbours with σ_j ≠ σ_{j+1}. If max F = 0 there is nothing to prove. If there is a wall, cut through it: both doubled configurations are again maximizers, and their walls add up to at most 2·(walls of σ) − 2, so one of them has fewer. This is a contradiction. ∎

**Gaussian domination.** Let θ and η be uniform and let the field be uniform, h_j = h. Apply the Lemma to F(σ) = |𝒵| with fields (−1)^j(−1)^{σ_j}h. At the constant configurations the field is ±(−1)^j h, and then the terms of H(h) linear and quadratic in h are proportional to Σ_{r mod L} (−1)^r f(r) = 0. So

|𝒵(θ, h, η)| ≤ 𝒵(θ, 0, η) for uniform θ, h, η. (2.2)

Reflection positivity, Gaussian domination and the wall-counting argument are standard; see M. Biskup, arXiv:math-ph/0610025, for a review. What is used here is that they survive the insertion of uniform rotations about X.

## 3. An entire function

Assume (K) and x > 0. Fix 0 < T < 1/4, N ≥ T, T′ = N − T and a = π/(2T). From now on H stands for H(0), which only multiplies all traces by the same constant. For z ∈ ℂ let

Ψ(z) = Tr e^{iπM/2} exp(−T(H + izaM)) e^{−T′H}.

Since e^{iπX/2} = iX, e^{iπM/2} = i^L S = sS. So **Ψ(0) = s Tr S e^{−NH}**, the quantity to be bounded below. At z = 1 the rotation is spread over the time T.

**(3a)** 0 ≤ Ψ(z) ≤ Z(N) for real z. The lower bound is (2.1) with d uniform and h = 0. For the upper bound, −H has nonnegative entries off the diagonal, and imaginary terms on the diagonal can only decrease the modulus of the entries of the exponential.

**(3b)** |Ψ(z+iv)| ≤ e^{κv²} Ψ(z) for real z, v, with **κ = π²L/(16xT)**. For a uniform field, H(h) = H + 2xhM + xh²L, because Σ_{r mod L} f(r) = Σ_r (1 − (−1)^r) f(r) = x/λ. So H + i(z+iv)aM = H(h) − xh²L + izaM with 2xh = −va. By (2.2) the factor is e^{TLxh²} = e^{TLa²v²/(4x)} = e^{κv²}.

**(3c)** Ψ(1) ≥ (1 − 4T)^L Z(N).

*One site.* For A ⊂ ℤ_L let W(A) = 𝒵(θ, 0, η) with θ_j = π/2, η_j = a on A and θ_j = η_j = 0 elsewhere. So W(∅) = Z(N) and W(all) = Ψ(1). Claim: |W({0})| ≥ (1 − 4T)Z(N). Write −H = P + C, where C = Z_{−1}Z_0 + Z_0Z_1. P commutes with X_0 and Ta = π/2, so without C the rotation cancels: e^{iπX_0/2} e^{TP − iTaX_0} = e^{TP}. Put C back. All off-diagonal entries are nonnegative, so entry by entry

|e^{T(P+C) − iTaX_0} − e^{TP − iTaX_0}| ≤ e^{T(P+C)} − e^{TP} =: Δ, 0 ≤ Δ ≤ ∫₀^T e^{−uH} C e^{−(T−u)H} du.

Hence |W({0})| ≥ Tr e^{TP}e^{−T′H} − Tr Δe^{−T′H} = Z(N) − 2 Tr Δe^{−T′H}, and Tr Δe^{−T′H} ≤ T·Tr C e^{−NH} ≤ 2T·Z(N), as C ≤ 2.

*All sites.* Let 0 < ρ < 1 − 4T and F(A) = |W(A)| ρ^{−|A|}. By (2.1) with h = 0, and because the two doubled sets have 2|A| elements in total, F satisfies the hypothesis of the Lemma. So F(∅) < F({0}) ≤ max(F(∅), F(all)), which gives F(all) > F(∅), that is, |Ψ(1)| ≥ ρ^L Z(N). Let ρ → 1 − 4T, and recall that Ψ(1) ≥ 0 by (3a). ∎

## 4. Proof of Theorem 1

Let Φ(z) = Ψ(z)e^{κz²}. By (3b), |Φ(z+iv)| ≤ Ψ(z)e^{κz²} for real z, v. So Φ is bounded on the strip 0 ≤ Re z ≤ 2, by Ψ(0) on the line Re z = 0 and by Z(N)e^{4κ} on the line Re z = 2. The three-lines theorem gives |Φ(1)|² ≤ Ψ(0)·Z(N)e^{4κ}. With (3c), (1 − 4T)^{2L} Z(N)² e^{2κ} ≤ Ψ(0) Z(N) e^{4κ}, that is,

s⟨S⟩_N ≥ (1 − 4T)^{2L} e^{−2κ} = (1 − 4T)^{2L} exp(−π²L/(8xT)), 0 < T < 1/4, N ≥ T. (4.1)

Take T = π/√(72x). For x ≥ 57, T ≤ 0.0492 < 1/20 ≤ N, and there 1 − 4T ≥ e^{−4.5T}. Also κ = 4.5TL. So the right side of (4.1) is at least e^{−18TL}, and 18T = 3π/√(2x) < 6.67/√x. ∎

## 5. Proof of Theorem 2

By the choice of N, 2^L e^{−Ng} ≤ q/2 and q/(2N) ≤ g. Let e be the sector S = s, o the other one, and Z_e, Z_o their traces. By Theorem 1, Z_e − Z_o ≥ qZ(N) ≥ qe^{−NE₀}. Consider how many of the two lowest levels, counted with multiplicity, lie in e.

- None: Z_e ≤ 2^L e^{−N(E₀+g)} ≤ (q/2)e^{−NE₀}, which is impossible.
- Two: the sector o lies above E₀ + g, so s·δ ≥ g ≥ q/(2N).
- One: Z_e ≤ e^{−NE_e} + 2^L e^{−N(E₀+g)} and Z_o ≥ e^{−NE_o}, so e^{−NE_e} − e^{−NE_o} ≥ (q/2)e^{−NE₀}. Hence E_e = E₀ and s·δ = E_o − E_e ≥ q/(2N). ∎

(The Lean proof avoids choosing a joint eigenbasis of H and S, and treats the last two cases together.)

## 6. Remarks

- The constant 6.67 is not sharp. The formula of prediction.md has L√(m/x), with x = λΣ_{r=1}^{L−1} f(r) for the posed profile and m = lim ⟨Σ_j(Z_jZ_{j+1} − Y_jY_{j+1})⟩/L in the ground state of the chain without its uniform mode, a number of order 1 at weak coupling.
- For λ = 0.1 the condition x ≥ 57 is met from L ≈ 4·10⁴ at α = 0.5. At α = 1, x ≈ 2λ(ln L + 0.82), so it needs L ≈ 10^123. For smaller x > 0, (4.1) with T = 1/20 still gives a bound of the form e^{−cL}.
- For the posed profile the argument would go through if (3b) and (3c) held with other constants for this one function Ψ. We could not prove them. `scripts/ring.py` tests (2.1), (2.2), (3c) and (4.1) on rings of 4, 6 and 8 spins at λ ≤ 5, with random data, for the chord profile and for the posed one, and finds no violation. For the posed profile this proves nothing, and (2.1) need not hold for all data; L = 6, and L = 8 with α ≤ 0.5, are informative there, since at L = 4, and at L = 8 with α = 1, it satisfies (K). The script also tests Theorems 1 and 2 for the chord profile at λ up to 400, where small rings have x ≥ 57.
- The gap enters only in Section 5 and only through ln N, so any g ≥ exp(−o(L/√x)) gives the same law.
