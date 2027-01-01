# Variable external cap residual quotient (Serotine #1048, 2027-01-01)

Status: exact paper derivation and independent executable cross-checks; NOT a decimal Lychrel existence proof, NOT Lean-verified. Based on main ed9c1ebfed122390fe7ee18bea3185520e697edf. Distinct from #962 fixed cap GF cycle: the cap width changes, both endpoints are tied to one actual integer, and the clock is determined by the true leading carry at every single step. No arbitrary prescribed clocks.

## 1. Exact one-step moving-cap map

Let a>=1, D=10^a, n>=3, X=10^n, 0<=u<=9, R_n=(X-1)/9. Let rev_j be j-digit padded reversal. A true integer is

N=A D X + u R_n D+B,  D/10<=A<D, 0<=B<D.

Set e=floor(2u/10), v=2u-9e, L=B+rev_a(A)=cD+C0, H=A+rev_a(B)+e, g=[H>=D], w=v-e+c. Then 0<=c,e,g<=1 and 0<=w<=9. Direct geometric-sum expansion gives

2u R_n+c=eX+v(10^n-10)/9+w.

This includes u=0,9. All carries are true: H is between D/10 and 2D-1. If g=0 put P=H,k=v; if g=1 put P=floor(H/10), k=H mod 10. Actual N+rev(N) has width 2a+n+g, cap P,C0 of width a, and inner digit word

g=0: v^(n-1) w;
g=1: k v^(n-1) w.

Derivation: reversal is rev_a(B) D X + u R_n D + rev_a(A). Add, divide L by D, then use the displayed core identity, placing its carry e into H. If g=1, dividing H by 10 places its units k at the high end of the inner word. Thus both endpoints and the center come from the same actual integer, not independently specified ports.

If k != v or w != v, the longest centered v run is obtained by moving one digit into EACH cap: (a',A',B',u')=(a+1,10P+k,wD+C0,v), n'=n+g-2. Otherwise the entire inner word is v^(n+g); release as many cap digit pairs as possible while P mod10=v and floor(C0/(D/10))=v. One release changes (a,P,C0,D) to (a-1,floor(P/10),C0 mod(D/10),D/10). If r releases occur, n'=n+g+2r. Width zero is an entire repdigit and hence a palindrome; it is excluded from safe trajectories.

For a nonpal state this is the exact maximal centered repdigit transition, not a lower bound. The cap state transition is independent of n while n>=3 (to continue this model require n'>=3). At g=1, for 1<=u<=8, the no-trim condition is equivalent to (A mod10)+floor(B/(D/10))=2u: the sum x+y controls k modulo 10, and the true c=e excludes x+y=2u +/-10. Conversely x+y=2u gives c=e because the two raw leading digits are even-summed, hence strictly on one side of the carry threshold.

## 2. Exact signed quotient independent of padding / resegmentation

Define signed integers J=9B-uD, K=9 rev_a(A)-uD. The physical palindrome test in this scalar-core class is exactly J=K. Adding one identical core digit to each cap sends a to a+1, A to 10A+u, B to uD+B; J,K remain unchanged since 9(uD+B)-10uD=9B-uD (and padded reversal of 10A+u is uD+rev_a A).

For the true single-step clock above the next signed residual pair is

J' = J+K,
K' = 9 rev_(a+g)(H) - v 10^(a+g),
u' = v.

Proof of J': before moving cuts, 9C0-vD=J+K+9(e-c)D. If w differs from v, the trim inserts wD into B and multiplies D by 10, adding 9(w-v)D=9(c-e)D. If no trim c=e. Any release of a v digit preserves the residual. Hence J'=J+K exactly. For K': when g=0 a possible trimmed high digit is v, which preserves the residual. When g=1 the high cap H is split into floor(H/10),k; if k=v the split preserves the residual; otherwise trim puts k back, leaving H in width a+1. Subsequent releases preserve it.

The formula for K' and g is independent of the chosen legal padding width: adding one u digit to each cap changes H to 10H+v and D to 10D. Therefore g stays the same. Also rev_(a+g+1)(10H+v)=v10^(a+g)+rev_(a+g)(H), giving exactly the same K'. This is an algebraic quotient by cap resegmentation, not a fixed width approximation.

For 1<=u<=8, reconstruction at any sufficiently large padding width a is unique:
B=(J+uD)/9, rev_a(A)=(K+uD)/9,
provided J,K == -u (mod9), K != 0 (mod10), and both reconstructed quantities are in [0,D). The K mod10 condition guarantees a genuine leading digit. The minimal positive cap width is the smallest a>=1 with
-uD <= J,K < (9-u)D.
For a safe state, this agrees with the maximal centered repdigit representation; any larger a is padding. At the next step use that new minimum width. For u=0 or9 additional sign restrictions are necessary; the one-step formulas themselves remain valid.

## 3. Exact finite-seed resource criterion

Let (u_t,J_t,K_t) follow the above signed quotient, with minimal valid cap widths a_t, true g_t, and G_t=sum_{i<t} g_i. If J_t != K_t for every t (or eventually), and the integer deficit 2a_t-G_t is bounded above, choose a finite initial width L_0 >= 3+sup_t(2a_t-G_t), adjusted so its initial core length is L_0-2a_0. Reconstruct the finite integer at t=0. Induction using section 1 gives true width L_t=L_0+G_t and centered repdigit core length n_t=L_t-2a_t>=3 at every t. The exact palindrome test yields a positive decimal Lychrel seed (or its finite safe suffix). No unbounded independent initial width and no hypothetical clocks. Conversely, any actual orbit whose maximal centered repdigit remains length >=3 and whose u belongs to these phases satisfies that resource bound automatically.

This isolates the remaining constructive problem: find ONE concrete initial signed pair with permanently unequal residuals and uniformly bounded 2a_t-G_t. Neither assertion follows from the quotient itself. A bounded-cap cycle would suffice if safe; a genuinely growing cap can also work if it grows no faster than half the accumulated true width growth, up to an additive constant.

## 4. Actual contact / switching scalar classes

At n=1 or2 do not trim away the whole inner word. Retain its exact mixed digits in the center. For n=1 the inner word is w (F) or k,w (G), so the next scalar may switch class at contact, or an even mixed pair occurs. For a two-digit mixed center U=10x+y, the raw inner sum is exactly 11(x+y)+c. Divide this by 100 to obtain e,V, use H=A+rev_a(B)+e, and split H exactly as in section 1. This handles true contact without selecting an imaginary center. Example: 29180 + 8192 = 37372; a=2, initial u=1, n=1, c=1, e=0, F, new center u=3. This really switches the two doubling classes. It is not an all-time recharge invariant.

## 5. Computational checks (not Lean certificates)

- 20,000 deterministic randomized one-step tests (seed 1048, a=1..30, n=5..30, all ten scalar digits) agreed exactly with direct integer reversal and maximal-centered-run extraction.
- Complete finite directed-graph scan of nonpal, maximal cap states at variable widths 1<=a<=3, all ten scalar digits: 8,991,000 states, 8,991,000 visited, zero safe directed cycles. The graph includes all width changes/release moves within the bound; transitions to palindrome or a>3 are exits. This excludes only permanently bounded cap width <=3 in this model, not wider/unbounded caps or actual contact. Reproducible source in this checkpoint. No cycle existence or proof is claimed from finite scouting.

Verification blocker: local environment has no Lean/elan/lake executable. No official kernel replay or endpoint axiom audit was performed. Do not mark this checkpoint as Lean-accepted or integrate it as a verified theorem. No custom axioms or unverified computational proof claims.

Next exact target: prove the resource bound in section 3 for a nonempty invariant class in (u,J,K), allowing K to change sign and a to grow; alternatively prove a contact-driven recharge between scalar phases using section 4 and an actual finite starting seed. P196 existence remains unresolved.
