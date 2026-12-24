# The splitting in the all-to-all model: −ln|δ| ≃ 2L^((1+α)/2)/√λ

**Model.** Eq. (2.1) of E. Granet and M. Levin, arXiv:2512.02809, on a ring of L spins, L even:

H = −Σ_j Z_jZ_{j+1} + (κ/L)(Σ_j X_j)², κ = λL^(1−α)/4, S = ∏_j X_j, δ = E_− − E_+,

with E_± the lowest energy in the sector S = ±1. This is not an instance of PC-3774: every pair of spins has the same coupling, and it depends on L.

**Theorem.** For every λ > 0 and 0 < α < 1, (−1)^(L/2) δ > 0 for all large even L, and

−ln|δ| / S0 → 1 as L → ∞, L even, with S0 = L/√κ = 2L^((1+α)/2)/√λ.

No assumption is made on the gap, on order or on the size of λ. The sizes from which the estimates hold are not explicit and are far beyond any simulation.

**What was known.** Granet and Levin obtain this formula, for L a multiple of 4, with an instanton calculation (their Eq. (2.55)), which they call asymptotically exact, and note the sign in their footnote 20. The path integral below is theirs. What is added here is a proof.

**Plan.** Part I (Theorem S) proves |δ| ≤ e^{−(1−ε)S0}. Part II (Theorem S′) proves (−1)^(L/2) δ ≥ e^{−(1+ε)S0}. Together they give the theorem.

- *Representation.* Jordan–Wigner reduces H to about L/2 spins that all follow one Brownian angle θ. The energy cost of a path is Σ_k 4sin²k·sin²2θ = L sin²2θ, and the kinetic cost is (L/4κ)∫θ′². A slip of θ by π/2 costs at least 2√(L/4κ)·√L·∫_0^{π/2} sin 2θ dθ = L/√κ = S0.
- *Upper bound.* Paths that stay near multiples of π/2 give the same weight to both sectors up to the sign (−1)^(number of slips). An exponential supermartingale shows that a slip costs (1−ε)S0.
- *Lower bound.* Over a time e^{(1+ε)S0} there are many places where a slip can be inserted at cost (1+ε/2)S0. Each slip changes the sign of the weight in the sector whose momenta include π/2 and not in the other, so the trace of that sector becomes much smaller.

**Notation and facts used.** "PA" is [proof-all-to-all.md](proof-all-to-all.md). From its Sections 1 to 3: the reduced Hamiltonians h_±, the momentum sets K_±, θ_s = √(2κ/L)·B_s, the propagators W_t = ⊗_k W^(k), A_k(θ) = 2(1 − n_k(θ)·τ), and e^{−t h_±} = E[W_t].

| Used from PA | Statement |
|---|---|
| Section 1 | E_± = min h_±; Σ_{K_±} sin²k = L/4; \|K_±\| ≤ L/2 |
| 3(b), 3(c) | L ≥ 10. A product of m blocks W̃_j with ‖W̃_j − P_z‖ < 0.060 for \|Im z\| ≤ 0.1 and total duration t has t_z ≠ 0 there, and the sums of ln\|t_k\| over the two momentum sets differ by at most 5.5·L·m·e^{−L/10} + 2e^{−4t} (stated there for blocks of length 1, m = t) |
| 3(d) | t_{π−k} is the complex conjugate of t_k. Hence the product over the sector without k = π/2 is ≥ 0 on every path: its momenta pair up as k, π−k |
| Section 4 | Decay of one mode: ‖ψ‖ falls exactly by e^{−∫g²}, g = \|n_k(θ) − r\|, \|r′\| ≤ 4g |
| Proposition 2 | Unit blocks in which θ oscillates by more than 10⁻³ have small weight, for κ ≥ 1. II.7 needs a smaller threshold and repeats the proof with it |
| Proposition 3 | 0 ≤ E_± ≤ 28√κ·ln L for κ ≤ L² |
| 7.1 | The estimates 3(a) to 3(c) for blocks between cuts of a path whose windows are regular with tolerances ρ ≤ 1.5·10⁻⁵ and τ0 ≤ 2·10⁻⁴ (called ε' and τ₀ there), and the sign (−1)^n of the factor k = π/2 |

---

# Part I. Upper bound
**Theorem S.** For every λ > 0, 0 < α < 1 and ε in (0,1) there is L_0 such that for all even L ≥ L_0

|δ| ≤ exp(−(1−ε) S0),  S0 = L/sqrt(κ) = 2 L^{(1+α)/2}/sqrt(λ).

No assumption on the gap. L_0 is not explicit.

We write L/2 even. For L/2 odd, π/2 belongs to K_+ instead of K_−: exchange + and − in I.2 and I.4 (I.1 and I.3 are symmetric).

## I.0. Notation and constants

E_± = min spec h_± ≥ 0, D_± = dim ≤ 2^{L/2}, Z_±(t) = Tr e^{−t h_±}. We have
 (0.1) E_± ≤ 28 sqrt(κ) ln L = o(S0) (PA Prop. 3; κ ≤ L², and κ ln L / L -> 0);
 (0.2) e^{−t E_±} ≤ Z_±(t) ≤ D_± e^{−t E_±};
 (0.3) S0 = o(L) because κ -> ∞ (this uses α < 1); and sqrt(κ) = o(S0) because κ/L -> 0.

Constants, chosen in this order; none depends on L.
- ζ in (0, 1/16] so small that sqrt(c_*) cos 4ζ ≥ 1 − ε/8, where c_* := (1 − 1.5ζ)(1+4ζ⁴)^{−2}(1−8ζ)².
- α0 = ζ², e0 = ζ α0 = ζ³, e1 = e0/4, b = the least integer ≥ (1/4) ln(2/e1) (so b ≥ 3 and e^{−4b} ≤ e1/2).
- ρ = min{ e1/(64(b+1)(2b+17)), α0²/(2b+17), 1.5·10⁻⁵ }, ρ1 = (2b+17)ρ.
- τ0 = min{ e1/(32(b+8)), α0²/(b+8), 2·10⁻⁴ }, τ1 = (b+8)τ0.
- ι = ρ² τ0 / 10.
Hence ρ1 ≤ e1/(64(b+1)), τ1 ≤ e1/32, ρ1, τ1 ≤ α0² = ζ⁴.

Time length: N = 2⌈e^{(1−ε/2)S0}/2⌉, an even integer. On [0,N] let θ be the Brownian path and extend it to all times with N-periodic increments. Put A_± = tr W_N. Then E[A_±] = Z_±(N), and tr W over any time interval of length N has the same value (cyclicity). Increments on arcs of the circle R/NZ with disjoint interiors are independent Brownian increments.

**Windows.** J_m = [m, m+2], m in Z mod N. For ψ in the circle R/(π/2)Z let f_m(ψ) = Leb{ s in J_m : dist(θ_s − θ_m − ψ, (π/2)Z) > ρ }. J_m is *regular* if f_m(ψ) ≤ τ0 for some ψ. The function f_m is lower semicontinuous in ψ (Fatou), so the admissible set is compact; let ψ_m be its least point in [0, π/2) and θ*_m = θ_m + ψ_m. These are measurable and depend only on the increments in J_m. Let Γ = {all N windows are regular}.

Two consecutive regular windows overlap in length 1 > 2τ0, so there is a time good for both and dist(θ*_m − θ*_{m+1}, (π/2)Z) ≤ 2ρ.

**Cuts.** If J_{2j} is regular, let s_j be the first time s ≥ 2j + 1/2 with dist(θ_s − θ*_{2j}, (π/2)Z) ≤ ρ. Then s_j ≤ 2j + 1/2 + τ0. By periodicity of the increments, s_{j+N/2} = s_j + N. If J_{2j} and J_{2j+2} are regular let n_j be the integer nearest to (θ(s_{j+1}) − θ(s_j))/(π/2) and δ_j = θ(s_{j+1}) − θ(s_j) − n_j π/2. Both are measurable and depend only on increments in [2j, 2j+4].

## I.1. Irregular windows have no weight

**Lemma 0.** If L ≥ 36 and J_m is irregular then ||W_{J_m}|| ≤ e^{−ιL/4} (for h_+ and for h_−).

Proof. ||W_J|| = Π_k ||W_J^(k)|| ≤ 1. Take k with sin k ≥ 1/2, a unit initial state maximizing the norm, r_s its Bloch vector, g_s = |n_k(θ_s − θ_m) − r_s|. Then ||W_J^(k)|| = e^{−I}, I = ∫_J g², and |dr/ds| ≤ 4g (PA Section 4). Suppose I ≤ ι. Then ∫_J g ≤ sqrt(2ι), and g ≤ ρ/π outside a set of measure ≤ ι π²/ρ² ≤ τ0. For s, s' outside that set, 2 sin k |sin 2(θ_s − θ_{s'})| ≤ g_s + g_{s'} + 4 sqrt(2ι), so |sin 2(θ_s−θ_{s'})| ≤ 2ρ/π + 4 sqrt(2ι). Since sin 2d ≥ 4d/π for d in [0,π/4], dist(θ_s − θ_{s'}, (π/2)Z) ≤ ρ/2 + π sqrt(2ι) ≤ ρ (as π sqrt(2ι) = π ρ sqrt(τ0/5) < ρ/2). Fixing s' gives a ψ with f_m(ψ) ≤ τ0: contradiction. So I > ι for every such k. There are at least L/4+1 of them in K_±. QED

**Proposition I.1.** With q = exp(−ιL/8 + 2E_± + L ln2/N),
|E[A_± 1_Γ] − Z_±(N)| ≤ ((1+q)^N − 1) Z_±(N).
Consequently E[A_± 1_Γ] = (1 + o(1)) Z_±(N).

Proof. Drop the index ±. 1_Γ = Π_m (1 − 1_{irr,m}), so E[A 1_Γ] − Z(N) = Σ_{S nonempty} (−1)^{|S|} E[A 1_{irr,S}], where S ⊂ Z/N and irr,S means that J_m is irregular for all m in S. Decompose the union of the J_m, m in S, into connected components (clusters) U_1..U_r (touching windows are in the same cluster). Let n_i be the number of m in S belonging to U_i.

Each cluster contains at least n_i/2 windows of S with disjoint interiors: in every run of consecutive integers of length l in S take every second one, ⌈l/2⌉ in all (if S = Z/N take the even m; N is even). By Lemma 0, multiplicativity and ||W|| ≤ 1, on irr,S we have ||W_{U_i}|| ≤ e^{−ιL n_i/8}. (If the cluster is the whole circle, take W_U over [c, c+N] with c the initial point of one of the chosen windows, such that no chosen window straddles c.) Put R_i = E[W_{U_i} 1_{irr, S∩U_i}]; then ||R_i|| ≤ e^{−ιL n_i/8}.

If the union is not the whole circle, let g_1..g_r ≥ 1 be the lengths of the gaps and G = Σ g_i. The clusters and gaps are disjoint arcs, so by independence and cyclicity E[A 1_{irr,S}] = tr(R_r e^{−g_r h} ··· R_1 e^{−g_1 h}). Hölder's inequality for Schatten norms (any operators; exponents ∞ for R_i and G/g_i for e^{−g_i h}) gives |tr| ≤ Π||R_i|| · Z(G). If the union is the circle, G = 0 and |tr R_1| ≤ D ||R_1|| = Z(0)||R_1||.

For 0 ≤ G ≤ N, Hölder gives Z(G) ≤ Z(N)^{G/N} D^{1−G/N}; with Z(N) ≥ e^{−NE} this is ≤ Z(N) exp((N−G)(E + ln D/N)). Here N − G = total length of clusters ≤ 2|S|. Therefore |E[A 1_{irr,S}]| ≤ q^{|S|} Z(N). Summing over S gives the bound.

Finally N q ≤ exp((1−ε/2)S0 − ιL/8 + o(L)) -> 0 by (0.1), (0.3), since N ≤ e^{(1−ε/2)S0} + 2. QED

## I.2. On regular paths the sectors agree up to the number of slips

On Γ let n = Σ_{j<N/2} n_j. Then, with η := 5.5 L N e^{−L/10} + 2e^{−4N} -> 0,
A_+ ≥ 0, A_− = (−1)^n |A_−|, |ln(A_+/|A_−|)| ≤ η.

Proof. A_+ ≥ 0 for every path because K_+ does not contain π/2 and t_{π−k} = conj t_k (PA 3(d)). The rest is PA 7.1 with the cuts above; we check its hypotheses. Block j = [s_j, s_{j+1}] has length in [2 − τ0, 2 + τ0] and lies in J_{2j} ∪ J_{2j+1} ∪ J_{2j+2}. Relative to θ(s_j), θ is within 6ρ of (π/2)Z on the block except on a set of measure ≤ 3τ0, and |δ_j| ≤ 6ρ. Since ρ ≤ 1.5·10⁻⁵ and τ0 ≤ 2·10⁻⁴, the estimate of PA 7.1 applies: W_block = (−1)^{n_j} W~_j with ||W~_j − P_z|| < 0.060 for |Im z| ≤ 0.1, and PA 3(b),(c) and the sign argument apply to the product of the N/2 matrices W~_j. (PA 3(c) with Θ replaced by Σδ_j.) QED

## I.3. A slip costs S0

Let m = 2j and J = [m−b−2, m+6], of length b+8 < N. Let Y_m be the event: all windows J_{m'}, m−b−2 ≤ m' ≤ m+4, are regular, and n_j ≠ 0. It depends only on increments in J, and Γ ∩ {n_j ≠ 0} ⊂ Y_m.

**Proposition I.3.** E[||W_J|| 1_{Y_m}] ≤ 4e⁴ exp(−sqrt(c_*) cos(4ζ) S0 + C sqrt(κ)/ζ), with C an absolute constant, for L large. Hence it is ≤ e^{−(1−ε/4) S0} for L large.

**I.3.1 Geometry.** Work on Y_m, let θ* = θ*_m and Λ = θ* + (π/2)Z. The windows m' listed cover J and drift from θ*_m by at most 2ρ(b+2), so on J, dist(θ_s, Λ) ≤ ρ(2b+5) ≤ ρ1 except on a set of measure ≤ (b+7)τ0 ≤ τ1. Also θ(s_j), θ(s_{j+1}) are within 5ρ ≤ ρ1 of points p, p' of Λ, and since |δ_j| ≤ 6ρ and n_j ≠ 0, p ≠ p'. Say p' > p (upward; downward is the reflection θ -> −θ, applied only to the geometry of the path on J from here on, not to the choice of ψ_m). Put s = s_j, t = s_{j+1}, both in [m, m+4]. Let w be the first time after s with θ − p = π/2 − α0 and u the last time in [s,w] with θ − p = α0 (they exist by continuity since ρ1 < α0). On [u,w], θ − p is in [α0, π/2 − α0], at distance > ρ1 from Λ, so l := w − u ≤ τ1. There is a in [u−b−1, u−b] ⊂ J with dist(θ_a, Λ) ≤ ρ1; write θ_a = (point of Λ) + e_a, |e_a| ≤ ρ1. Since the other factors of W_J are contractions, ||W_J^(k)|| ≤ ||v_w||, where v_s solves v' = −A_k(θ_s − θ_a)v, v_a = 1.

**I.3.2 Buffer.** ||A_k(θ) − A_k(0)|| = 4 sin k |sin 2θ| ≤ min(4, 8 dist(θ,(π/2)Z)). On [a,u], dist(θ_s − θ_a, (π/2)Z) ≤ 2ρ1 except on measure ≤ τ1 (this set contains the rise to α0). All propagators are contractions and ||e^{−tA_k(0)} − P|| ≤ e^{−4t}, P = (1 + n_k·τ)/2, n_k = n_k(0). By Duhamel,
||v_u − P|| ≤ 16ρ1(b+1) + 4τ1 + e^{−4b} ≤ e1/4 + e1/8 + e1/2 ≤ e1.

**I.3.3 Crossing, one mode.** Δ_s = θ_s − θ_a, D² = ∫_u^w sin² 2Δ, I* = (2 sin k·D − e0 sqrt(l))_+² / (1+4l)². Claim: ||v_w ξ|| ≤ e^{−I*} for every unit vector ξ. Note I* ≤ 4D² ≤ 4l ≤ ln 2. If ||v_u ξ|| ≤ 1/2 there is nothing to prove. Otherwise ψ = v_u ξ satisfies ||(1−P)ψ||/||ψ|| ≤ e1/(1/2), so its Bloch vector r_u satisfies |r_u − n_k| ≤ 4e1 = e0. For s in [u,w] let g = |n_k(Δ_s) − r_s|. The norm decreases by the factor e^{−I}, I = ∫_u^w g², and |r'| ≤ 4g. Hence g_s ≥ 2 sin k|sin 2Δ_s| − e0 − 4∫_u^s g. In L²[u,w], using ||∫_u^· g||_2 ≤ l sqrt(I/2): 2 sin k·D ≤ (1 + 4l) sqrt(I) + e0 sqrt(l). So I ≥ I*. QED

**I.3.4 All modes.** Modulo π/2, Δ_s = x_s + α0 − e_a with x_s = θ_s − θ_u. So on [u,w], dist(Δ_s,(π/2)Z) ≥ α0 − ρ1, |sin 2Δ_s| ≥ α0, D² ≥ α0² l, e0² l ≤ ζ² D². Use (x−y)_+² ≥ (1−ζ)x² − y²/ζ for x,y ≥ 0, Σ_{K_±} sin² k = L/4 and |K_±| ≤ L/2:
Σ_k I*_k ≥ (1+4l)^{−2} [(1−ζ) L D² − (L/2) ζ D²], so
||W_J|| ≤ exp(−c1 L ∫_u^w sin² 2Δ_s ds), c1 = (1 − 1.5ζ)(1+4τ1)^{−2}.

**I.3.5 Stopping times.** T_0 = m, T_{i+1} = first time after T_i at which |θ − θ(T_i)| = α0. Let T = T_i be the first with T_i ≥ u. Then |d| ≤ 2α0 for d := θ_T − θ_u, and T < w, because θ_w − θ_u = π/2 − 2α0 > 2α0. Let y = θ − θ_T and σ the first time after T with y = π/2 − ζ. Since y_w = π/2 − 2α0 − d ≥ π/2 − 4α0 ≥ π/2 − ζ, σ ≤ w. On [T,σ], Δ = y + c mod π/2 with c = d + α0 − e_a, |c| ≤ 4α0. For y in [ζ, π/2−ζ]: sin 2y ≥ ζ and |sin 2(y+c) − sin 2y| ≤ 8α0 = 8ζ² ≤ 8ζ sin 2y. Take χ smooth, 0 ≤ χ ≤ 1, supported in [ζ, π/2−ζ], equal to 1 on [2ζ, π/2−2ζ], |χ'| ≤ C'/ζ; let c2 = c1(1−8ζ)² ≥ c_*. Then
||W_J|| ≤ exp(−c2 L ∫_T^σ χ(y) sin² 2y ds), with σ − T ≤ w − u ≤ 4, T ≤ m+4.
The index i is random; bound by the sum over all i with T_i ≤ m+4 and apply the strong Markov property at the stopping time T_i (y is then a fresh Brownian motion with Var y_s = 2κs/L). With the two directions of the slip:
E[||W_J|| 1_{Y_m}] ≤ 2 Σ_i P(T_i ≤ m+4) · E_0[ exp(−c2 L ∫_0^σ χ sin² 2y) 1_{σ ≤ 4} ].
Here Σ_i P(T_i − m ≤ 4) ≤ e⁴ Σ_i (E e^{−T_1'})^i, T_1' = T_1 − m, and E e^{−T_1'} = 1/cosh(α0 sqrt(L/κ)) -> 0, so the sum is ≤ 2e⁴ for L large.

**I.3.6 Exponential supermartingale.** F(y) = sqrt(c2) (L/sqrt(κ)) ∫_0^y χ(z) sin 2z dz, V = c2 L χ sin² 2y + C'' sqrt(κ)/ζ. The generator of y is (κ/L) d²/dy². We have (κ/L)F'² = c2 L χ² sin² 2y and (κ/L)|F''| ≤ C'' sqrt(κ)/ζ. So M_s = exp(F(y_s) − ∫_0^s V) is a nonnegative supermartingale with M_0 = 1, and E[M_{σ∧4}] ≤ 1. On {σ ≤ 4}, M_{σ∧4} = M_σ and F(π/2−ζ) ≥ sqrt(c2) S0 ∫_{2ζ}^{π/2−2ζ} sin 2z dz = sqrt(c2) cos(4ζ) S0. Hence
E_0[exp(−c2 L∫_0^σ χ sin² 2y) 1_{σ≤4}] ≤ exp(−sqrt(c2) cos(4ζ) S0 + 4C'' sqrt(κ)/ζ).
Together with I.3.5 and (0.3) this is Proposition I.3. QED

## I.4. Conclusion

A_+ ≥ 0 for every path, so E[A_+ 1_Γ 1_{n_j≠0}] ≤ E[A_+ 1_{Y_m}]. By cyclicity and independence, E[A_+ 1_{Y_m}] = tr(E[W_J 1_{Y_m}] e^{−(N−|J|)h_+}) ≤ E[||W_J|| 1_{Y_m}] · Z_+(N−|J|), and as in I.1, Z_+(N−|J|) ≤ Z_+(N) exp(|J|(E_+ + ln D_+/N)). With Proposition I.3, (0.1) and |J| = b+8,
Σ_{j<N/2} E[A_+ 1_Γ 1_{n_j≠0}] ≤ N exp(−(1−ε/4)S0 + (b+8)(E_+ + o(1))) Z_+(N) = o(1) Z_+(N).

By I.2, A_− = (1 + O(η)) A_+ on Γ ∩ {all n_j = 0}, and |A_−| ≤ (1 + O(η)) A_+ on all of Γ. Splitting Γ accordingly,
|E[A_− 1_Γ] − E[A_+ 1_Γ]| ≤ O(η) E[A_+ 1_Γ] + (2 + O(η)) Σ_j E[A_+ 1_Γ 1_{n_j≠0}] = o(1) Z_+(N).
Proposition I.1 in both sectors gives Z_−(N)(1+o(1)) = Z_+(N)(1+o(1)), i.e. Z_−(N)/Z_+(N) -> 1. By (0.2), N(E_+ − E_−) ≤ ln D_+ + o(1) and N(E_− − E_+) ≤ ln D_− + o(1). Therefore
|δ| ≤ ((L/2) ln 2 + o(1))/N ≤ L e^{−(1−ε/2)S0} ≤ e^{−(1−ε)S0}
for L large. QED

## Remarks on Part I
- α < 1 is essential: Proposition I.1 needs N q -> 0, i.e. S0 = o(L). At α = 1 and small κ the bound e^{−S0} appears to be false (not proved; exact diagonalization, κ = 0.04, L = 8,10,12: −ln|δ| = 15.63, 20.03, 24.45 against S0 = 40, 50, 60).
- I.3 alone does not use α < 1. It needs only κ/L -> 0.

---

# Part II. Lower bound
**Theorem S′.** For every λ > 0, 0 < α < 1, ε > 0 there is L_0 such that for all even L ≥ L_0:  (−1)^{L/2} δ ≥ exp(−(1+ε) S0), S0 = L/√κ, κ = λL^{1−α}/4.

Part II uses the windows and cuts of I.0, Proposition I.1 and the argument of I.2, but not Theorem S. Its constants are chosen anew: ζ, b, ρ, τ0, ι, η, N have the values given here, not those of Part I. The subscripts e and o denote sectors.

## II.0. Notation and constants

h_± = Σ_{K_±} 2(1 − n_k·τ_k) + (4κ/L)(Σ_k τ_k^z)², θ = √(2κ/L)·Brownian, W = ⊗_k W^(k), E_± = min h_±, Z_±(t) = tr e^{−t h_±} = E[tr W_t], t_k = tr W_N^(k).
e is the sector whose K does not contain π/2 (e = + iff L/2 is even), o the other. K_e has even size, |K_±| ≤ L/2, Σ_{K_±} sin²k = L/4. A_e = Π_{K_e} t_k, A_o = Π_{K_o} t_k. Since (−1)^{L/2}δ = E_o − E_e, we bound E_o − E_e from below.

WLOG ε ≤ 1. Constants, in this order:
- absolute: ρ = 10⁻⁵, τ0 = 10⁻⁴, ι = ρ²τ0/20;
- ζ ∈ (0, 1/10) with 4ζ² ≤ ε/8; t_ζ := (1 + ln cot ζ)/2 (≥ 1.6);
- β ∈ (0, ρ], b := ⌈ln(1/β)/4⌉ + 2, η1 := 8β(b+2) + 3β, with η1 ≤ 1/8 and 3β + 230 t_ζ(η1+β) ≤ ε/8 (possible since η1 → 0 as β → 0);
- β1 := β/(2b+2), γ := 0.9·0.875^b;
- L large (depending on all the above, λ, α).

N := 2⌈e^{(1+ε)S0}/2⌉. Facts: S0 = 2L^{(1+α)/2}/√λ = o(L) (α < 1); √κ (ln L)² = o(S0) (α > 0); E_e, E_o ≤ 28√κ ln L = o(S0) (PA Prop. 3). Put T := t_ζ/√κ; T → 0.

## II.1. Few low levels

h_e ≥ Σ_{K_e} 4ν_k, ν_k = (1 − n_k·τ_k)/2 commuting projectors. By min-max, #{eigenvalues of h_e ≤ E_e+1} ≤ #{P ⊂ K_e : 4|P| ≤ E_e+1} ≤ (|K_e|+1)^{(E_e+1)/4}. The other eigenvalues contribute to Z_e(N) at most 2^{|K_e|} e^{−N(E_e+1)} ≤ e^{−N E_e}. Hence Z_e(N) ≤ M_low e^{−N E_e} with M_low = 1 + (|K_e|+1)^{(E_e+1)/4}, ln M_low = O(√κ (ln L)²) = o(S0).

## II.2. Irregular windows

Extend the increments of θ N-periodically. Windows J_m = [m, m+2], m ∈ Z/N. J_m is *regular* if for some θ*, dist(θ_s − θ*, (π/2)Z) ≤ ρ on J_m outside a set of measure ≤ τ0. This depends only on the increments in J_m. Γ := all windows regular.

(a) If J is irregular then ||W_J|| ≤ e^{−ιL/4}. Measure θ from its value at the start of J. Let e^{−I} = ||W_J^(k)||, attained on a unit state with Bloch vector r_s, g = |n_k(θ_s) − r_s|; then I = ∫_J g² and |r'| ≤ 4g. If sin k ≥ 1/2 and I ≤ ι, then g ≤ ρ/π outside a set of measure ≤ ιπ²/ρ² < τ0. For s, s' outside it, |sin 2(θ_s−θ_{s'})| ≤ |n_k(θ_s) − n_k(θ_{s'})| ≤ 2ρ/π + 4√(2ι) ≤ 0.66ρ, so dist(θ_s − θ_{s'}, (π/2)Z) ≤ ρ and J is regular. For L ≥ 36 there are at least L/4 modes in K_± with sin k ≥ 1/2.

(b) For both sectors, |E[tr W_N 1_Γ] − Z(N)| ≤ ((1+q)^N − 1) Z(N) ≤ 2Nq Z(N), with q := exp(−ιL/8 + 2E + L ln2/N) and Nq → 0. This is Proposition I.1. Its proof uses only (a), ||W|| ≤ 1, dim ≤ 2^{L/2}, independence, cyclicity and Hölder, so it holds with the present constants and with N = e^{(1+ε)S0}: Nq → 0 because S0 and E are o(L). The expansion is signed, so A_o may be negative.

## II.3. Regular paths

**Cuts** (I.0; the choice must be relative to the window). For regular J_{2j} let ψ_{2j} be the least ψ ∈ [0, π/2) with dist(θ_s − θ_{2j} − ψ, (π/2)Z) ≤ ρ off a set of measure ≤ τ0, θ* := θ_{2j} + ψ_{2j}, and s_j the first s ≥ 2j+1/2 with dist(θ_s − θ*, (π/2)Z) ≤ ρ. Then s_j ∈ [2j+1/2, 2j+1/2+τ0] and s_j depends only on the increments in J_{2j}. s_{j+N/2} = s_j + N.

The choice is made relative to θ_{2j}, so that s_j does not depend on increments before the window; II.4 needs this.

On Γ, θ(s_{j+1}) − θ(s_j) = n_jπ/2 + δ_j with n_j ∈ Z, |δ_j| ≤ 8ρ, and block j has propagator (−1)^{n_j} W~_j with ||W~_j − P_z|| < 0.060 for |Im z| ≤ 0.1 (PA 7.1, whose estimate needs only ρ ≤ 1.5·10⁻⁵ and τ0 ≤ 2·10⁻⁴). PA 3(b)-(d) give, with n = Σ n_j:

A_e ≥ 0 (every path), A_o = (−1)^n |A_o|, |ln(A_e/|A_o|)| ≤ η := 5.5·L·N·e^{−L/10} + 2e^{−4N} → 0.

## II.4. Sites and factorization

d := 2⌈S0⌉ + 2b + 20, 𝒥 := ⌊N/d⌋. For r < 𝒥, c := rd (even):
- Reg_r := [c+4, c+6+2b], I_r := [c+6, c+4+2b] ⊂ Reg_r;
- σ_r^- := s_{(c+4)/2}, σ_r^+ := s_{(c+4+2b)/2}. Their windows lie in Reg_r and do not meet the interior of I_r.

x_r := increments on I_r; θ_out := all other increments. They are independent. S_r := propagator over [σ_r^-, σ_r^+] (b cut blocks). O_r := propagator over [σ_r^+, σ_{r+1}^-] (cyclically), a function of θ_out; its length l satisfies l ≥ d − 2b − τ0 ≥ 2S0 and it consists of m ≤ l blocks. A window meeting the interior of I_r lies in Reg_r and meets no other I; hence 1_Γ = 1_{Γ_out}(θ_out) Π_r 1_{Γ_r}(x_r, θ_out), Γ_r := windows meeting int I_r are regular.

Fix k ∈ K_e, omit the index. On Γ, in the orthonormal eigenbasis (g, g⊥) of P_k, every block is ±(diag(1,0)+F) with |F_ij| < 1/12. So the cone |y| ≤ |x|/2 is mapped by a block, and by its adjoint, into |y| ≤ |x|/7, with |x'| ≥ 0.875|x|. Let Q := O_r up to sign. Then |Q_11| ≥ 0.875^m, |Q_21|, |Q_12| ≤ |Q_11|/7, det Q = e^{−4l}, Q_22 = (det Q + Q_12 Q_21)/Q_11, |Q_22| ≤ 0.38|Q_11|. Hence σ1(Q) ≤ 1.29|Q_11|, and σ2/σ1 ≤ e^{−4l}/Q_11² ≤ e^{−3.7 l} ≤ e^{−7S0} =: w.
SVD: O_r = σ1(u_r v_r* + w_r u'_r v'_r*), 0 ≤ w_r ≤ w. Set χ := |Q_11|/σ1 ∈ [0.775, 1]. Applying Q/σ1 to g gives |u_{r,1} v_{r,1}| ≥ χ − w and |u_{r,2} v_{r,1}| ≤ χ/7 + w, so |u_{r,2}/u_{r,1}| ≤ 1/6. Using Q*, |v_{r,2}/v_{r,1}| ≤ 1/6.

Let c_r := v_r* S_r u_{r−1}. On Γ, S_r u_{r−1} lies in the cone with ratio ≤ 1/7 and first component ≥ 0.875^b |u_{r−1,1}|. Since 1/√(1+1/36) ≥ 0.986, **γ ≤ |c_r| ≤ 1**.

t_k = (Π σ1) tr[Π_r (u_r v_r* + w_r R_r) S_r], R_r = u'_r v'_r*. The term with no R is Π_r c_r. A term with R at a nonempty set P of sites keeps all factors c_r except at most 2|P| adjacent ones, and all other factors have norm ≤ 1; so its modulus is ≤ 2 (w/γ²)^{|P|} Π|c_r|. Summing, t_k = (Πσ1)(Π c_r)(1 + h_k), |h_k| ≤ 2((1+w/γ²)^𝒥 − 1) ≤ e^{−4.5 S0}. Since A_e = Π_{K_e}|t_k| on Γ (pairs k, π−k) and L = o(e^{S0/4}):

**A_e = (1+h) F(θ_out) Π_r G_r(x_r, θ_out), |h| ≤ ω := e^{−4S0},** F := Π_{k,r} σ1(O_r^(k)), G_r := Π_{k∈K_e} |c_r^(k)|.

## II.5. Quiet sites

𝒬_r := every unit block [i, i+1] ⊂ Reg_r has osc θ ≤ β1 (2b+2 blocks). On 𝒬_r, osc θ over Reg_r is ≤ β.
τ* := c+5+b, φ a nondecreasing function, 0 before τ*, π/2 after τ*+T ⊂ I_r (II.6). x+φ means θ_out unchanged and x_r shifted. m_r := Σ n_j over the blocks in [σ_r^-, σ_r^+]; then n = n_out(θ_out) + Σ m_r.

Let (x_r, θ_out) ∈ 𝒬_r, θ' = θ or θ+φ. Every window meeting int I_r lies in Reg_r, where θ' is within β ≤ ρ of θ(τ*) mod π/2 except on the ramp (length T ≤ τ0): so both paths are in Γ_r. For every cut s_j in [σ^-, σ^+], θ'(s_j) = θ(τ*) + l_jπ/2 + e_j with |e_j| ≤ 3ρ (its window, of length 2 > 2τ0, has a time which is good for θ* and lies off the ramp). So n_j = l_{j+1} − l_j and m_r = l(σ^+) − l(σ^-). Hence **m_r(x) = 0, m_r(x+φ) = 1.**

## II.6. Cost of one slip

φ: linear from 0 to ζ in time 1/(4√κ); φ' = 2√κ sin 2φ from ζ to π/2−ζ (time ln cot ζ/(2√κ)); linear to π/2 in time 1/(4√κ). Total T. Φ := ∫ sin²2φ over [τ*, τ*+T] ≤ T. Each linear piece has ∫[(L/4κ)φ'² + L sin²2φ] ≤ 2ζ² S0; the middle piece has (L/√κ)∫ sin 2φ dφ ≤ S0. So (L/4κ)∫φ'² + LΦ ≤ (1+4ζ²) S0.

**Density.** For functionals H of x_r at fixed θ_out, E_r[H(x)] = E_r[H(x+φ) 𝔇(x)], 𝔇 = exp(−(L/2κ)∫φ' dθ − (L/4κ)∫φ'²) (Cameron-Martin, variance 2κ/L per unit time). On 𝒬_r, |θ − θ(τ*)| ≤ β, φ' ≤ 2√κ and the total variation of φ' (end jumps included) is ≤ 6√κ, so by parts |∫φ' dθ| ≤ 6β√κ. Hence 𝔇 ≥ exp(−3βS0 − (L/4κ)∫φ'²).

**One mode, x ∈ 𝒬_r.** Let C, M, B be the propagators over [σ^-, τ*], [τ*, τ*+T], [τ*+T, σ^+] for x. Then S_r(x) = B M C and S_r(x+φ) = −B M'' C: C and B use only increments, and e^{2i(π/2)τ^z} = −1. Put y_s = θ_s − θ_{τ*} (|y| ≤ β), D := y(τ*+T). M = e^{2iDτ^z} v_T, M'' = e^{2iDτ^z} v''_T, v' = −A(y)v, v'' ' = −A(y+φ)v'', both starting at 1.
- C has length in [b−2, b+1] and ||C − P_k|| ≤ 2β + 8β(b+1) + e^{−4(b−2)} ≤ η1. Same for B. With |u_1|,|v_1| ≥ 0.98: C u_{r−1} = a_1(g + e1 g⊥), B* v_r = a_2(g + e2 g⊥), a_i ≠ 0, |e_i| ≤ 2η1. Write h1 = g + e1 g⊥, h2 = g + e2 g⊥. Then c_r(x+φ)/c_r(x) = −(h2* M'' h1)/(h2* M h1).
- ||A|| ≤ 4, so ||v_s − 1|| ≤ 4s. With Δ := ∫(A(y+φ) − A(y)), Hermitian, ||Δ|| ≤ 4T: M'' = M − Δ + R, ||R|| ≤ 16T² + 16βT.
- g*A(θ)g = 2(1 − n_k·n_k(θ)) = 4 sin²k sin²2θ. Hence z := g*Δg is real, |z| ≤ 4T, and z ≤ 4 sin²k (Φ + 2βT).
- m := h2* M h1 obeys |m − 1| ≤ θ1 := 16η1² + 8T + 4β, and X := h2*(Δ−R)h1 − z obeys |X| ≤ 40η1T + 32T² + 32βT.

So |c_r(x+φ)/c_r(x)| = |1 − (z+X)/m| ≥ 1 − z − (|z|θ1 + |X|)/(1−θ1) ≥ 1 − 4 sin²k Φ − 160(η1+β+T)T =: 1 − a. By the choice of constants η1+β+T ≤ 1/160, so a ≤ 5T, and ln(1−a) ≥ −a − a² ≥ −4 sin²k Φ − 230(η1+β+T)T for large L.

**All modes.** Σ sin²k = L/4, |K_e| ≤ L/2, LT = t_ζ S0:  G_r(x+φ) ≥ G_r(x) exp(−LΦ − 115 t_ζ(η1+β+T) S0). With 𝔇:

**G_r(x+φ) 𝔇(x) ≥ e^{−(1+ε/2)S0} G_r(x) on 𝒬_r**, since 4ζ² + 3β + 115 t_ζ(η1+β+T) ≤ ε/2 for large L.

## II.7. Conclusion

ν := A_e 1_Γ dP, |ν| = E[A_e 1_Γ] ∈ [1−2Nq, 1+2Nq]·Z_e(N) (II.2). μ := ν/|ν|; μ^ := the probability proportional to F Π G_r 1_Γ dP. By II.4, dμ/dμ^ ∈ [(1−ω)/(1+ω), (1+ω)/(1−ω)]. Under μ^, conditionally on θ_out, the x_r are independent, with laws ∝ G_r 1_{Γ_r} dP.

Call r *active* if μ^(𝒬_r | θ_out) ≥ 1/2. For active r, by II.5 (m_r = 0 on 𝒬_r), μ^(m_r even | θ_out) ≥ 1/2; and by the density identity and II.6,
μ^(m_r odd | θ_out) ≥ E_r[G_r(x+φ) 𝔇 1_{𝒬_r}(x)] / E_r[G_r 1_{Γ_r}] ≥ e^{−(1+ε/2)S0} μ^(𝒬_r|θ_out) ≥ p := e^{−(1+ε/2)S0}/2.
So |E_{μ^}[(−1)^{m_r} | θ_out]| ≤ 1 − 2p, and |E_{μ^}(−1)^n| ≤ (1−2p)^{𝒥/2} + μ^(#active < 𝒥/2).

**Inactive sites.** Two Markov inequalities give μ^(#active < 𝒥/2) ≤ 4 max_r μ^(𝒬_r^c).

*PA Prop. 2 with threshold β1 ≤ 10⁻³.* ||E[W 1_{osc>β1}]|| ≤ b0 := 5√κ e^{−β1² S0/1024} for a unit block. Split into ⌈√κ⌉ intervals. If one has osc ≥ β1/8, the reflection principle gives probability ≤ 4√κ e^{−β1²L/(1024√κ)}. Otherwise two times in different intervals differ by exactly β1, and PA §4 Case 2 (with β1 for ε; 2 sin k |sin 2Δ| ≥ 2.9β1 sin k for Δ ∈ [3β1/4, 5β1/4]) gives ||W|| ≤ e^{−0.057 β1² S0}.

By independence, E[A_e 1_{osc_i>β1}] = tr(E[W_i 1] e^{−(N−1)h_e}) ≤ b0 Z_e(N−1) ≤ b0 e^{E_e + L ln2/(2N)} Z_e(N). Since A_e ≥ 0 and there are 2b+2 blocks, μ(𝒬_r^c) ≤ e^{−β1² S0/2048}.

𝒥 ≥ N/(2d), so p𝒥 ≥ e^{εS0/2}/(4d) → ∞. Therefore

|E_μ(−1)^n| ≤ Υ := e^{−p𝒥} + 5e^{−β1²S0/2048} + 3ω ≤ e^{−β1² S0/4096}.

**End.** By II.3, |E[A_o 1_Γ]| ≤ |E[A_e(−1)^n 1_Γ]| + 2η|ν| ≤ (Υ+2η)|ν|. By II.2 in both sectors, Z_o(N) ≤ 2(Υ+2η) Z_e(N). With II.1: e^{−N E_o} ≤ Z_o(N) ≤ 2(Υ+2η) M_low e^{−N E_e}. Here ln M_low = o(S0), Υ ≤ e^{−cS0} with c = β1²/4096 > 0, and η ≤ e^{−L/20}. So 2(Υ+2η)M_low < 1/e, and E_o − E_e ≥ 1/N ≥ e^{−(1+2ε)S0}. Apply with ε/2 in place of ε. ∎
