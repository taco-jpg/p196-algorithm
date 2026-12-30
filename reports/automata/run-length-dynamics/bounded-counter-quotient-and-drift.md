# P196 bounded-counter normalization: exact scope (research note, 2026-12-29)

**Status:** mathematical conditional result; not Lean-compiled, not an original Step theorem, not a P196 resolution. Distinct from signed physical compression #610 and DFA retiming #226.

## 1. Lossless normalized lift

Fix integer period P>0 and threshold B. For each physical long slot x_i >= B, uniquely write x_i=B+r_i+P*k_i with 0<=r_i<P and k_i>=0. If the same literal local RLE skeleton and branch support an exact signed physical translation x'_i=x_i+delta_i, let

r'_i = (r_i+delta_i) mod P,
c_i = floor((r_i+delta_i)/P),
k'_i = k_i+c_i.

The equalities are Euclidean integer identities, not merely modular equivalences. A normalized node displays B+r'_i but the actual x'_i is B+r'_i+P*k'_i. Never claim the normalized node is the same original digit word.

If guards require x_i>=B, the exact local obligation is k_i+c_i>=0. If stronger absolute thresholds H_i apply, use B_i>=H_i or check B_i+r'_i+P*k'_i >=H_i explicitly. Short slots remain *literal* exact finite lengths and any original cap/center/FIFO/overflow guard must remain attached to the edge.

## 2. Finite-state caveat

Carry phase, original RLE skeleton, finite short-slot values, residues r_i in [0,P), and finite locally stable guards form a finite *control alphabet*, under a uniform bound on number of slots and short values. But general cross-long comparisons (x_i<x_j) are not functions of residues; they depend on k_i-k_j. For example r_1=r_2=0 permits x_1<x_2 or x_1>x_2. No uniform finite exact guard quotient follows from residue data alone. For the conditional quotient, either (a) prove all branch guards invariant on the intended lifted orthant, (b) supply an exact finite relational partition stable under tested transitions, or (c) retain the guard as an integer stock predicate on each edge. The last is finite control plus counters, not an unconditional finite automaton.

## 3. Cycle lift and cocycle

For a control cycle of m steps with exact fixed signed translations delta^(t) on named immortal slots, assume all finite skeleton/short-slot/head/center/terminal guards are checked and the long slots retain their chronological identities. Its normalization transition is k^(t+1)=k^(t)+c^(t), with c_i^(t)=floor((r_i^(t)+delta_i^(t))/P), and r^(m)=r^(0). The period cocycle is G_i=sum_{t<m} c_i^(t) = (sum_{t<m} delta_i^(t))/P. A loop of quotient states thus lifts after q cycles to stock k^(0)+q*G, provided every prefix stock guard holds.

Under pure translation and fixed phase guards stable for all sufficiently large stock vectors, an indefinitely repeatable physical cycle exists iff G_i>=0 for every slot that must remain >=B. Sufficiency: choose each initial k_i large enough for every finite prefix (and for all stable guard thresholds), then nonnegative G ensures guards across all cycles. Necessity: G_i<0 makes k_i+q G_i negative for large q. More generally if finite cycle returns via a permutation A of slot identities, check the orbit of A; after the finite order h of A the effective accumulated drift is Gamma=sum_{j=0}^{h-1} A^j G. Componentwise Gamma>=0 is the relevant translation condition, with prefix thresholds checked for the h-period physical lift. If copying, merging, splitting, or nontranslation stock maps occur, this criterion is not asserted.

For finite length D, arbitrary large initial k may permit D turns even with a negative G. Cohomological stock shifts or normalization offsets change intermediate c vectors by a coboundary; total physical cycle drift is invariant once the named physical slots and start/end normalization agree.

## 4. Sharp counterexample to quotient-cycle lifting

Let P>0, B>=1, two counters x=B+P*k1, y=B+P*k2 (residues 0), and the exact abstract translation edge (x,y)->(x-P,y+2P), guarded by both source and target >=B. Quotient control is a residue-0 self-loop; total physical width increases by P each iteration. Stock cocycle is G=(-1,+2). For any finite D choose k1=D and k2=0; then D actual counter transitions are permitted. No fixed finite starting stock admits infinitely many repetitions, because k1 decreases by one every iteration. This is a signed-stock counterexample in the abstract exact counter-transition class, NOT a claimed decimal reverse-add realization.

## 5. Required original-P196 instantiation

Import the exact signed physical window result from #610, preserve original literal Step and all caps/center/overflow checks, verify named long-slot ancestry, identify a common P and absolute thresholds, bound all fixed short slots in the control graph, and prove each branch guard invariant over the stated lift domain or keep it as an exact stock guard. Only then identify quotient edges, accumulate the integer cocycle, and test cycle drift. Positive aggregate width drift is insufficient: each immortal slot must satisfy its own drift constraints (up to genuine ancestry permutation). This note supplies neither an actual196 recurrent quotient cycle nor an original arithmetic trajectory.

**Verification:** no Lean4.19.0 execution or strict kernel replay available in this session. No checked endpoints claimed.
