# Chiral two-front interface charge and exact endpoint laws

2026-12-31 Pacific. **PAPER PROOF / COMPUTED regression, NOT LEAN-VERIFIED. No decimal Lychrel witness.** Uses the original decimal operation in [LychrelDigitSums](../../../lean/P196/Foundations/LychrelDigitSums.lean). The new scope is a pair of traveling interfaces enclosing a distinct scalar plateau; it is not an exclusion of general finite chiral pulses. The supplied native issue 965 and pulse commit e8a4ccba6abbfbbaff4ec1bc12273ceaf6760034 did not resolve through the current GitHub connection. No existing checked endpoint is replaced.

## 1. Exact complement-normalized local dynamics

Index folded columns outward-to-inward, i.e. by the low digit's index. A coefficient s_i is the sum of the two reflected raw digits. The two carry bits are l_i (incoming low) and r_{i+1} (incoming high), with
l_{i+1}=floor((s_i+l_i)/10), r_i=floor((s_i+r_{i+1})/10).
The emitted digits are U_i=s_i+l_i-10l_{i+1}, V_i=s_i+r_{i+1}-10r_i.
An actual flat clock F (g=0) produces U_i+V_i; an actual growth clock G (g=1) produces U_i+V_{i-1} away from the leading and true central boundaries. This follows by adding the extra leading digit and changing the reflection index by one. The actual exterior, not the bulk, must choose g.

Complementing s to 18-s, every carry c to 1-c and every emitted digit z to 9-z commutes with the interior relation: 19-(s+c) has complementary quotient and remainder under division by 10. Alternately complement the physical profiles so the scalar 6/12 background is always 6 in the normalized coordinates. Then the local normalized update is s'_i=18-U_i-V_{i-g}. A constant scalar a!=9 resets both carry directions to c(a)=1_{a>=10}; its normalized successor is f(a)=18-2a+18c(a). The relevant cycles are 6; (2,14,8); (4,10,16); (0,18).

## 2. Exact finite Laurent identity with boundary correction

Take a bi-infinite interface with constant tails ell and r, neither 9, and a finite nonconstant collar. Fix the reference step S_i=ell for i<0 and r for i>=0, with c_i=c(S_i). Define finite Laurent polynomials (integer coefficients)
D(x)=sum_i(s_i-S_i)x^i,
L(x)=sum_i(l_{i+1}-c_i)x^i,
R(x)=sum_i(r_i-c_i)x^i.
They are finite because both scalar tails reset carries. Set Delta=r-ell and C=c(r)-c(ell). Use the same cut 0 for the new reference step with tails f(ell),f(r). Direct substitution gives
```
D'(x)=-(1+x^g)D(x)-(x-10)L(x)-x^g(x^(-1)-10)R(x)
      +g(Delta-9C)+C(1-x^(g-1)).
```
Indeed the omitted reference terms coefficientwise are
S_i-S_{i-g}+(c_i-c_{i-1})+(c_{i-g}-c_{i-g+1})+9(c_{i-g}-c_i).
Their Laurent sum is exactly the displayed boundary polynomial. Thus for Q=D(1), K=L(1)+R(1),
Q'=-2Q+9K+g(Delta-9C), Delta'=-2Delta+18C.
If the reference cut is moved e columns right after the clock, the recentered charge is Q'_new=Q'+e Delta'. These are exact integer identities, not just residue relations. Carry polynomials still have to be derived from the deterministic digit carries, not chosen to fit the equation.

## 3. Velocity congruence and calendar selection

Let a T-clock collar repeat translated by d in the low-digit coordinate; both scalar tails return. Write G=sum g_t. With a=-2, Delta_t congruent to a^t Delta_0 mod 9. Iteration at the fixed cut gives Q_T congruent to a^T Q_0+a^(T-1)G Delta_0. Translation instead gives Q_T=Q_0-d Delta_0. Since the tails return, a^T Delta_0=Delta_0 mod 9. Hence the exact necessary congruence
```
2d Delta_0 = G Delta_0 - 2(a^T-1)Q_0 (mod 9).
```
In particular if 3 divides T, (2d-G)Delta_0=0 mod 9. For a 6-background interface into either of the normalized three-cycles, Delta_0 is a unit mod 9: **2d=G mod 9**, independent of collar width. For the (0,18) normalized two-cycle, when 3 divides T only 2d=G mod 3 is necessary. When 3 does not divide T retain the charge term instead of imposing this simplification.

For a fixed or expanding scalar plateau in the actual folded halfword, let its left and right front drifts be d_L,d_R. A fixed recurrent finite exterior at the same period can glue without a collision if 0<=d_L<=d_R<=G/2 (with transient gap padding). The two interfaces separately obey the same velocity congruence, since reversing the tail difference changes its sign but not the condition. Thus the physical plateau growth charge Delta(d_R-d_L) vanishes mod 9 whenever 3 divides T. In the physical (unnormalized) profile, a period with the scalar background and head returning, even G, adds G/2 scalar pairs plus the plateau width change. The integer's digit sum is the sum of folded coefficients plus the true odd center digit if present. If T is a multiple of 6, reverse-and-add multiplies the number mod 9 by 2^T=1; hence the physical base scalar 6 or 12 imposes **3 divides G/2**. This uses the actual head return; it does not assume the truncated two-column graph is an actual head.

For A=FFFGFFG, B=FFFGG, a calendar of k macros with a_A occurrences of A has T=5k+2a_A, G=2k. Returning the physical scalar6/12 background and a distinct physical six-cycle plateau requires even k, 6|T, and (for a recurrent head) 3|k. Therefore k is a multiple of 6 and a_A a multiple of 3. At k=6 the only velocity in [0,6] satisfying d=k mod 9 is d=6, so there is no slower-than-center front for this entire scalar-plateau family. At k=12 the allowed velocities are 3 and 12. The first unexcluded genuinely chiral schedules with the supplied no-AA head2 rule have (a_A,a_B)=(3,9) or (6,6), T=66 or72, G=24, d=3. The latter is cyclic AB repeated six times. A plateau could have d_L=d_R=3 or could widen via (3,12). These are necessary arithmetic filters only: no local return or true finite head is asserted. General finite pulses, not containing a separate scalar plateau, are not constrained by this interface velocity theorem.

A second filter is the alternating charge J=2D(-1)+Delta. From the Laurent formula and Delta'=-2Delta+18C, J'=-2J mod 11 on F, J'=0 mod 11 on G. Translation by d multiplies J by (-1)^d. Any returning interface through at least one G therefore has J=0 mod 11 in every phase. This is distinct from requiring Q mod 9.

## 4. Exact support endpoint law on the normalized uniform 6 background

Let [a,b] be the nonempty support of s_i-6. On F the new left endpoint is a-r_a; the new right endpoint is b+l_{b+1}. In fact the outer outgoing carry 1 creates a new deviation -1 at the adjacent scalar site. If r_a=0, then l_a=l_{a+1}=0 and the coefficient at a is 18-2s_a-r_{a+1}. It cannot equal 6: equality would force s_a=6, r_{a+1}=0. The right-side argument follows by reflection. Thus F never contracts either endpoint.

On G define I={i:s_i not in {6,15}}. If I is empty the entire profile is erased. Otherwise the exact new support endpoints are min(I) and max(I)+1. To prove the left statement, a prefix of ghost coefficients 6+9q_i (q_i in {0,1}) resets both carry bits to q_i, and contributes U_i-6=q_{i-1}-q_i, V_i-6=q_{i+1}-q_i, except at the first nonghost. Consequently U_i+V_{i-1}=12 on every ghost prefix site. At the first nonghost index j, using the preceding ghost column,
s'_j=12-s_j-r_j+10l_{j+1}.
If s_j!=9 both outward bits reset to floor(s_j/10); s'_j=6 would force s_j in {6,15}, contradiction. If s_j=9 the possible values are 2,3,12,13, none 6. In all cases the new boundary is in [2,13] minus {6}. Reflection gives the right statement, with the +1 growth shift. A second consecutive G therefore cannot trim either front; it keeps the left endpoint and advances the right by one.

Count E_L,E_R as the numbers of outward F extensions; let R_L,R_R be the total numbers of sites removed from the left/right ghost prefixes/suffixes at G, including scalar holes before the next nonghost. For a nonvanishing profile,
```
a_T-a_0 = R_L-E_L
b_T-b_0 = G+E_R-R_R.
```
A returning fixed-width packet of speed d must satisfy d=R_L-E_L=G+E_R-R_R. In particular both fronts have to supply exact erosion; a high-count body alone does not suffice.

For a left boundary to be ghost 15 immediately after three consecutive F, its front values before and after those three clocks must be 5,8,1,15, with the respective incoming high bits 0,1,1. None of the three may expand that endpoint: an expansion always creates value 5, and the nonexpanding formula above forces the three predecessors backwards. The reflected rule is identical. For two F the required chain is 8,1,15 with bits 1,1. Thus the FFFG part of A/B and the FFG suffix of A have exact local front gates; the second G of B has no erosion. These gates can be imposed before any interior SAT/transfer search. They are necessary and do not imply the prescribed carries actually match.

## 5. Physical gluing and all-time safety criterion

A sufficient (conditional) certificate consists of a single cyclic real exterior with boundary l_0=0, r_0=g_t, actual overflow/leading digit, positive outer coefficient, and a long homogeneous scalar6/12 tail; two exact periodic local interfaces with compatible scalar tails and nondecreasing gaps as above; and a homogeneous scalar gap through the real center. Each phase must provide the literal digit inequality U_i != V_{i-g} at at least one represented pair (or a corresponding actual head inequality). These conditions can be checked on finitely many phase-specific finite collars: the scalar padding resets both carry directions, and all wraparound translations are exact. Choose initial finite gaps exceeding every within-period transient loss plus two guard columns. The gaps are then nondecreasing at full-period boundaries, so all physical transitions repeat inductively for every future period.

At the center, the width is N_t=N_0+sum_{j<t}g_j and the paired halfwidth is floor(N_t/2). The scalar gap extends through its actual mirror: the odd center coefficient is 2 times the center digit, and is 6 or12, hence realizable; the uniform carry emits 6 or3 respectively. On either F or G the center is the corresponding next scalar and the parity is exactly N_t mod 2. This supplies the actual central boundary, not an independently postulated infinite ray. At period return the center travels G/2 pairs. The folded profile at time zero can be realized by digits: each q in [0,18] is split into two digits, the outer q>0 with nonzero leading digit, and odd center q/2. Choose an unequal pair in a long scalar gap to make the initial seed nonpalindromic. Ordinary carry addition then gives exactly the stated next paired sums; the phase-specific digit mismatch proves every later raw number nonpalindromic.

There is an automatic safety test on growth clocks for the particular scalar-plateau interfaces above. Sum the finite mismatches over a normalized interface:
sum_i(U_i-V_{i-1})=Delta-11C-9(L(1)-R(1)).
This follows by telescoping U_i-V_i and V_i-V_{i-1} separately. For ell=6 and r in {0,2,4,8,10,14,16,18}, Delta-2C is nonzero mod 9. Thus on every G such an interface itself supplies a digit mismatch. On F, equality U_i=V_i everywhere forces l_i=r_{i+1} and l_{i+1}=r_i (bits cannot cancel a factor 10); hence l_{i+2}=l_i and the constant tails force uniform carry. In particular any interface into a scalar with differing carry polarity supplies a mismatch on F. Other F phases require explicit witnesses. All mismatches survive the alternating complement normalization. This does not justify accepting an exterior clock sequence without the genuine leading carry.

## 6. Verification and remaining construction

PAPER PROOF: Laurent identity, velocity and alternating-charge filters, endpoint law, conditional gluing and safety. COMPUTED regression: the companion checker uses exact integer arithmetic, 6,859 exhaustive width-three endpoint profiles, 12,000 deterministic finite Laurent/charge/flux comparisons on scalar-tail interfaces, and 3,900 original integer reverse-and-add checks with additional true-center checks. These checks are regression evidence, not the proof of the unbounded statements. A preliminary overly narrow post-G endpoint range [2,12] was falsified and corrected to [2,13]; value 13 occurs when a 9 follows a ghost with differing ports. No Lean executable/official kernel replay was available in this session; none of these endpoints is marked LEAN-VERIFIED.

UNDECIDED: no exact mixed A/B scalar-plateau front pair, recurrent physical exterior, or actual finite seed is supplied. Distinct from the native finite-pulse species search, the next target is the long-period scalar-interface graph filtered by the exact front gates, velocity d=3 under T=66/72 and G=24, matching all carry ports and the actual exterior; a widening pair (3,12) is also admissible geometrically. A zero/18 plateau can use the weaker modulo-three filter, but still needs exact fronts. The original existence proposition remains unresolved.

## 7. Simplified one-interface physical center variant and scoped exact search

The inner scalar plateau need not return to scalar6 before the true center. Every physical scalar in the six-cycle is even and not 9, so a sufficiently long plateau can extend through the real center at either parity, with the appropriate ordinary scalar successor. This needs only **one** local traveling interface in the folded halfword (its reflected counterpart is automatic in the full raw word), a genuine outer head, and safety witnesses. If its period displacement is d and G=2k, the inner scalar region grows by k-d. Its physical digit-mass increase is ell*d+r*(k-d) = ell*k+Delta*(k-d), with the initial physical tails ell,r. The interface velocity congruence implies Delta*(k-d)=0 mod 9 for a returning six-cycle, so the same head condition 3|k applies. The d=3, k=12 variant grows the true inner scalar region by nine folded pairs per period. This removes the separate right-front return requirement, not the genuine exterior or flat-clock safety requirements.

The companion [search.py](search.py) encodes the deterministic two-direction carry equations and phase wraparound in exact 5-bit QF_BV. Bounds ensure modular arithmetic cannot alias an invalid carry/digit equation. Every collar row has W represented columns with fixed scalar tails outside; its reference moves by a unit at the growth events where floor(j*d/G) increases. This is a fixed reference trajectory, not an all-width or arbitrary-trajectory decision. The solver used the locally installed libz3. No satisfiable profile was obtained. Results:
- T66, (ABBB)^3, d=3, 6->2, W=4: UNSAT (3500 ms limit).
- T72, (AB)^6, d=3, 6->2, W=4: UNKNOWN (3500 ms).
- Both T66 and T72, d=3, 6->4, W=5: UNKNOWN (3500 ms).
- T12, AB, d=2, 6->2 or 6->4, W=4: UNSAT; W=6 and W=8: UNKNOWN (2500 ms).
- T12, AB, d=2, 6->0 or 6->18, W=6: UNSAT (2500 ms).
The T12 tests concern local interfaces only; a returning actual head would need a compatible longer period as above. A separate run with redundant per-phase mod-9 and mod-11 charge constraints reached UNKNOWN for T72 W4 6->2, T66 W4 6->2 and T72 W5 6->4 at 4500 ms; this does not weaken the earlier scoped result. The retained base solver has the literal local predicate. Solver UNSAT results are not Lean kernel proofs. All UNKNOWN results remain undecided. No actual head, local return, or finite decimal seed is claimed.
