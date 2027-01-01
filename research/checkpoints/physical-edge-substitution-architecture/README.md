# Physical-edge substitution architecture: linear-growth rigidity

Status: analytical proof of a restricted architecture theorem and exact conditional carry interface. **No decimal Lychrel witness, no closed physical grammar, and no Lean verification claimed.** This is independent of any finite Horn closure run. The original definitions are in `lean/P196/Foundations/LychrelDigitSums.lean` (`reverse10`, `step`, `orbit`, `IsLychrel`).

## 1. Rigidity theorem (including erasing substitutions)

Let A be a finite alphabet, s:A* -> A* a single deterministic morphism (empty images allowed), and w a finite word. Suppose |s^n(w)| = O(n+1). Then for some q>=1, on every residue class of n modulo q, the words are eventually of the form

    U0 V1^t U1 V2^t U2 ... Vr^t Ur

with fixed finite words U_i,V_i for that residue class, where t is the number of further q-step iterations. Empty words are allowed. Thus fixed-clock deterministic substitutions, even with erasure, do not produce a genuinely non-affine block template under a linear length bound.

Proof. Call a letter mortal if some iterate is empty. There is a common K killing all mortal letters. Let pi delete mortal letters, and let tau on immortal letters be pi composed with s. Mortals cannot produce immortals. Each immortal has at least one immortal child (otherwise its finitely many children die after a common finite time). Thus tau is nonerasing and pi s = tau pi. For all n,

    s^(n+K)(w) = s^K(tau^n(pi(w))).

Also |tau^n(pi(w))| <= |s^n(w)| = O(n+1). It suffices to prove the claimed form for tau, since the fixed morphism s^K preserves concatenation and powers. If pi(w) is empty, the claim is immediate.

Make the finite directed occurrence multigraph of tau on reachable letters: one edge per occurrence in the image of a letter, distinguishing parallel edges. Counts in iterates equal counts of walks of the corresponding length from seed occurrences. Any cyclic strongly connected component must be a simple directed cycle with edge multiplicities one. Otherwise a vertex has two different internal outgoing edges; by strong connectivity, each can be extended to a closed walk at that vertex. Repeating the two walks to equal positive length gives two distinct choices for each successive lap, hence exponentially many walks on a subsequence, contradicting the linear bound.

No directed path can visit three distinct cyclic components. Indeed, choose a vertex and a closed walk in each component, and fix a connecting walk from a seed occurrence through all three chosen vertices. Repeat the three closed walks to common length L. At fixed total extra length mL, the nonnegative distributions of m laps among the three components give (m+1)(m+2)/2 distinct walks: their departure times from the first and second components distinguish them. This contradicts the linear bound.

Take q divisible by all simple cycle lengths and write rho=tau^q. Its cyclic letters have exactly one self-occurrence in their image and no other letter of their own original cyclic component. Transient letters form an acyclic graph. A bottom cyclic letter (no other cyclic component reachable) satisfies rho(b)=b: every descendant of a nonerasing morphism reaches some cycle, so it cannot emit any letter outside its component. An upper cyclic letter a has rho(a)=P a Q; every letter in P,Q is downstream and can reach only bottom cyclic components. Otherwise there would be three distinct cyclic components along a path. Iterates of any word of such downstream letters become a fixed bottom-letter word after at most the number of alphabet letters, because their noncyclic paths are acyclic and bottom letters are fixed.

Choose N larger than the number of letters, in rho-clock time. In rho^N(v), for any finite starting word v, every surviving transient letter lies downstream of a cyclic letter (a path of length N cannot be entirely acyclic). Every such transient can reach only bottom cycles: if it could reach an upper cycle, the earlier cyclic component, that upper component and one of its downstream bottom components would be three distinct cyclic components. Thus it remains only to expand upper letters and fixed/transient-to-bottom words.

For each upper letter a, the identity

    rho^t(a) = rho^(t-1)(P) ... rho(P) P a Q rho(Q) ... rho^(t-1)(Q)

follows by induction. For large t, the outer iterates of P and Q are fixed words P_inf and Q_inf. Hence the expression is exactly P_inf^(t-k) C_a Q_inf^(t-k) for a fixed k and fixed central word C_a. Bottom letters are fixed and other surviving transient words stabilize. Expanding the finitely many letters of rho^N(v) proves the claimed form after shifting the starting time. Apply this argument separately to v=tau^j(pi(w)), 0<=j<q, then apply s^K. This completes the proof.

### Consequences and scope

For a positive decimal integer n, n <= step(n) < 2*10^d where d is its canonical digit length, so a step increases digit length by at most one. The orbit strictly increases and digit length is unbounded. A folded physical edge word has floor(d/2) pair positions plus at most one center symbol and a bounded number of boundary symbols. For a proposed fixed-clock substitution representation of one such edge per pair with bounded overhead (or any encoding with length O(d)), the theorem applies. A fixed periodic clock or periodic global tag cycle can be composed into one morphism. A length-preserving projection from finite edge/phase tags to physical pairs preserves the affine block form.

This is not an obstruction to affine templates, to general regular invariants, or to contextual substitutions. A changing phase selected from the current word is not a priori an externally fixed periodic phase; Section 1a handles finite regular guards as well. Unbounded invisible annotations, unbounded elapsed clocks per substitution, and data-dependent rule selection are outside the stated physical application. A finite set of phase tags alone does not avoid the theorem if the rule on each tagged letter is fixed and independent of context.

For a genuinely non-affine substitution, use at least one mechanism not represented by such a fixed morphism: neighbor-dependent rewriting, nonregular phase selection, or correlated global stock/collar constraints that cannot be reduced to finite regular-guarded letterwise rules. Merely replacing one expanding letter by two recurrent expanding letters would instead violate the linear bound.

## 1a. Strengthening: finite-state guarded letterwise rules also collapse

Let the system have finite global control Q, a finite set of deterministic morphisms s_j:A* -> A*, and a finite collection of regular guard languages over A. At each macro-clock let the selected morphism and new control state be deterministic functions of the current control and the guard truth values. Then the sequence of selected rules is eventually periodic, **even when those guards depend on the current word**.

Proof: take one finite monoid M recognizing all guards, for instance the product of their DFA transition monoids. A word w has the finite universal signature

    S(w) = (h(w))_(h:A->M),

where each assignment h extends to a monoid morphism from A*. Each guard truth value is a function of S(w). For any substitution s_j and assignment h, h(s_j(w)) is exactly h'(w) for the assignment h'(a)=h(s_j(a)). Therefore S(s_j(w)) is a deterministic reindexing of S(w), computable from S(w) alone. The finite state (control,S(w)) evolves deterministically and eventually enters a cycle. Hence the actual sequence of morphisms eventually repeats periodically. Compose one full period into a single morphism and apply Section 1; every intermediate phase is a fixed morphic image and hence also has the affine-block form along a further arithmetic subsequence.

This also applies to finite nondeterministic **global** rule choice if every enabled choice is safe and closed and a choice is always available: select the first enabled rule to get a deterministic guarded system. Regular output tests may be pulled back through each fixed morphism. It does not apply to independently chosen local productions coupled by context/neighbor conditions, nor to global guards not recognizable by finite automata.

Physical implication: the distinction F/G by a recorded head carry, regular tests on exact head and terminal tags, and finite position/length residue guards do not by themselves escape the rigidity theorem when the chosen whole-word rewrite is still one of finitely many letterwise morphisms. Even a deterministic word-dependent clock controlled by these regular tests has an eventually periodic schedule. To obtain truly non-affine physical behavior under bounded width growth, the actual rewriting must not reduce to a finite regular-guarded family of letterwise morphisms (or some other hypothesis must fail). In particular, the shifted high-digit track in G and the contextual redecoration by the next true carry gate are substantive, not cosmetic.

This result is independent of the existence of a physical seed; it only narrows grammar architecture. It does not preclude proving existence through an affine-block template.

## 2. Exact physical two-layer interface

Use canonical input digits from outside inward. At pair i=0,...,m-1 let x_i be the low digit, y_i the high digit, z_i=x_i+y_i. Let a_i denote the low incoming carry at pair i, and b_i the high outgoing carry at pair i (so b_(i+1) is its high incoming carry). All carries are bits. The full physical gate is

    a_0 = 0, y_0 > 0,
    z_i + a_i     = L_i + 10 a_(i+1),
    z_i + b_(i+1) = H_i + 10 b_i,
    0 <= L_i,H_i <= 9.

At an even true center a_m=b_m. At an odd true center with digit c, require 2c+a_m = C+10 b_m, 0<=C<=9. The unique actual solution is obtained by propagating low carries from a_0, passing through the true center, then propagating high carries back outward. These gates include the leading/terminal conditions; they do not permit artificial wrap carries.

If b_0=0 (F), target pairs are (L_i,H_i), with odd center C when applicable. If b_0=1 (G), target pairs begin (L_0,1), then (L_i,H_(i-1)) for 1<=i<m. For even source length the new odd center is H_(m-1). For odd source length append the final pair (C,H_(m-1)), giving an even target. This assumes m>=1; single-digit seeds can be handled separately. The G production is already contextual in the source pair alphabet. Decorating the target with its own physical carries requires the same full gate a second time. A target carry guess is sound only after checking its real center and head.

These identities give the exact local payload for a context-sensitive grammar. They are not a proof of closure of any particular language. The center productions must not be replaced by arbitrary interior edges.

## 3. Protected marker criterion and next-clock exact safety

For F, L_i=H_i holds exactly when a_i=b_(i+1), and then a_(i+1)=b_i. If the F output is a palindrome, a_0=b_0=0 forces all carries zero by these equalities (a_(i+1)=a_(i-1) in the interior). Conversely all-zero carries yield a palindrome. Equivalently an F output is a palindrome iff every z_i<=9 and, for odd source length, c<=4. In particular any z_i>=10 certifies F safety.

For G, palindromicity requires L_0=1, hence z_0=11. If z_(i-1) is 0 or 11, then z_(i-1) mod 10 = a_i regardless of incoming carry, and equality L_i=H_(i-1) forces z_i mod 10=b_i. The equation for b_i rules out z_i=10 when b_i=0 and z_i=1 when b_i=1. Therefore z_i is 0 or 11. Induction forces all source pair sums to lie in {0,11}. For an odd source, the last target pair must also satisfy C=H_(m-1). With the established pair sums this is equivalent to 2c congruent to b_m modulo 10; b_m cannot be 1, and b_m=0 then forces c=0 (c=5 would overflow). Conversely z_0=11, all z_i in {0,11}, and c=0 when odd imply the requisite equality of all target pairs, by the same carry equations. This is an exact full-word criterion, not a ring argument.

Thus a marked pair with z in {10,12,13,14,15,16,17,18} excludes a palindrome at the next step under either actual clock, independently of the rest of the word. If source z in {6,7,8,16,17,18} and the clock is F, the same position becomes a protected high marker: its new sum is respectively 2z+a_i+b_(i+1) or 2z+a_i+b_(i+1)-20. Each lies in the protected set. For G, at any i>=1, the target sum is ((z_i+a_i) mod 10)+((z_(i-1)+b_i) mod 10). If both adjacent source sums are in {6,7,8,16,17,18}, the target sum is between 12 and 18 and therefore protected. These are sufficient local transfer rules with actual carry consistency, not necessary ones.

A genuine constructive grammar must provide these or another proven marker transfer for *every* accepted source, together with exact head and center productions and the newly decorated target gate. Marker presence alone is not inductive: 39 -> 132 -> 363, and 39 initially has pair sum 12. The first step destroys the protected marker and the second reaches a palindrome.

## 4. Remaining constructive obligation

A candidate nonperiodic language can attach a distinguished marker to an admissible source pair, let F retain its location when the transfer rule is satisfied, and let G choose a certified adjacent source pair for its shifted target marker. The rule selecting the next marker and the source guard must be context-sensitive. The exact two-layer gate prevents short-source wrap or false-center acceptance; it does NOT by itself exclude genuine off-orbit short sources. To exclude those, establish a concrete seed-dependent invariant (e.g. correlated stock counts and exact center collar) under every actual F/G transition. Require initial seed and all intermediate states to be nonpalindromes. Then induction in the unchanged orbit definition proves IsLychrel. Neither a concrete seed with such a closed language nor all-clock contextual productions are supplied here.

Verification: the above is a paper argument. No Lean toolchain was available in this session, and no kernel verification is asserted. The requested native commits 4029120e99e275dc9e54b7bac5046a704108edab and c275b1208b470734de273eba6c4bd69e44bde342 returned GitHub 422 at retrieval; their implementation was not rerun or assumed accessible.
