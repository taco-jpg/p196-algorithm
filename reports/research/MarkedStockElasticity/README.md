# Exact marked-stock elasticity and the genuine depletion gate

**Status:** mathematical proof on the original decimal folded update, not a Lean kernel-checked result. No universal no-finite-DFA theorem or eventual-Bad witness is claimed. This note proves an obstruction to length-only pumping, including the earlier physical-divergence and true-center requirements. It makes no bounded-strictLow assumption about edited words.

Original definitions: [folded transducer](../../../lean/P196/FoldedCarryTransducer/Definitions.lean), [unique complete physical paths](../../../lean/P196/FoldedCarryTransducer/Graph.lean), [numeric realization](../../../lean/P196/FoldedCarryTransducer/Numeric.lean), [BadWord](../../../lean/P196/Foundations/LychrelDigitSums.lean), [Closed/Safe and stepWord](../../../lean/P196/FoldedDFAMonitor/FinitePrefixCertificate/Core.lean).

## 1. All-exponent local identity

Use the original outer-to-inner folded pair list, with its separate actual optional center. Mark any finite number r of disjoint nonempty homogeneous stocks, in a template

    U_0 x_1^n_1 U_1 ... x_r^n_r U_r ; c.

The U_i are fixed finite lists, x_i in [0,18], and n_i >= 1. The markers are bookkeeping, not new symbols in a DFA or new numerical states. They need not be maximal runs. Assume one expansion is Ready; then every positive expansion is Ready (same first coefficient, alphabet, symmetric expansion, even center coefficient if present).

Write f_x(v) = floor((x+v)/10), r_x(v) = (x+v) mod 10, for v in {0,1}. The carry map f_x is constant 0 for x <= 8, identity for x=9, and constant 1 for x >= 10. Thus f_x^m=f_x for every m>=1.

The entire symmetric coefficient list has mirrored marked runs and fixed middle. Its final carry g, and the carries at all corresponding fixed/stock boundaries, are independent of every positive exponent: replace the carry transfer of each nonempty run by f_x. In particular this is the actual overflow bit, not a chosen branch. The incoming low a, incoming reflected b (high at the INNER end of the block), and entering delay delta of every marked stock are fixed. Set A=f_x(a), B=f_x(b), and D=r_x(A)+r_x(B). Across the stock, the outgoing low is A, the outgoing high is b, and the entering high is B. In a G row the outgoing delay is r_x(b). Entering delay is also independent of lengths, since the immediately preceding symbol and its outgoing high are fixed; at the exterior the original initial G delay is 1.

The following exact outputs are from the original Transition/emit/nextState, for a stock of length m>=2:

* F (g=0): L D^(m-2) R, where L=r_x(a)+r_x(B) and R=r_x(A)+r_x(b).
* G (g=1): L D^(m-1), where L=r_x(a)+delta.

For F, the first input uses low a and next high B; the last uses low A and next high b; every strictly interior letter uses A and B. For G, after the first input the old delay is r_x(B) and low is A, through the last input inclusive. The final delay is r_x(b). These assertions follow by idempotence and the exact state transition, including its delay; no guessed carries, phase choices or detached projected recurrences are involved. The entering and exiting states of fixed intervening lists therefore agree, including overflow and started. The fixed lists emit the same outputs. The original Terminal, terminalExtra and terminalCenter see the same terminal state and input center, so they emit the same true extra pair (if any) and true output center. Growth and parity are identical.

Define e_L=[L != D] and e_R=[R != D] in F; in G take e_L=[L != D], e_R=0. Put e=e_L+e_R. Assign only nonbulk boundary letters to the fixed collars. Then the marked output is exactly D^(m-e), with those boundary letters on the appropriate sides. In particular, if m>e, the tag survives. This identity also holds for m=1 with m>e: then e=0; in F, L=D implies r_x(a)=r_x(A), R=D implies r_x(b)=r_x(B), so the single emission r_x(a)+r_x(b)=D. In G the single emission is exactly L=D. Thus the survival condition m>e is sufficient with no artificial two-cell guard. When m=1 and e=2, the two F boundary corrections overlap, and the separate-collar formula cannot be used. When m=e, a tag can disappear. Neither event is asserted to force a palindrome.

Specializations: x=9 implies e=0 in F, with D=18,9,0 according to (a,b)=(0,0), opposite, (1,1). For x=9 in G, D is the same and e<=1. For x=18, D=18, and in F e=[a=0]+[b=0]; in G e<=1. These are exact local erosion counts, not merely upper bounds and not an assumption that new high stock cannot be born.

## 2. The unbounded marked-template recursion is exact wherever tags survive

Starting from a fixed template as above, define a sequence of marked templates by the preceding formulas: replace each x_i by D_i, append the nonbulk emissions to the neighboring fixed collars, update all other fixed letters, append the true terminal extra pair to U_r when present, and use the true new center. Retain a symbolic tag even when defining this recursion for a hypothetical large expansion. Define E_i(0)=0 and E_i(t+1)=E_i(t)+e_i(t). The recursion is well-defined without choosing an infinite numeral: at every finite t one may take all initial lengths >2(t+1), which realizes all preceding tagged steps by the local identity. Hence every intermediate template has legal positive expansions. All x_i(t), U_i(t), centers c_t, clocks g_t, and E_i(t) are independent of the original exponent vector.

**Exact survival theorem.** For any finite t and any positive initial exponent vector n satisfying n_i>E_i(t) for every i, the genuine t-th stepWord iterate is

    U_0(t) x_1(t)^(n_1-E_1(t)) U_1(t) ... x_r(t)^(n_r-E_r(t)) U_r(t) ; c_t.

Proof by induction: E_i is nondecreasing, and n_i>E_i(t+1) implies that at time t the marked length is >e_i(t). Apply the exact local identity and actual terminal rule. For t=0 the statement is the given expansion. The original graph/numeric realization identifies this entire step with genuine reverse-and-add, not simply a port-compatible local path.

In fact for any two exponent vectors satisfying the survival condition through t, all corresponding fixed collars, their physical low/high/delay boundary states, and the actual clock and true center agree at every j<=t. Absolute indices may differ; marked alignment is the comparison.

The near-center cap alignment is also exact. If the innermost tag is r, let d_t=|U_r(t)| be its distance in folded pair positions to the terminal. Then

    d_(t+1)=d_t+e_R,r(t)+[g_t=1 and c_t is some].

There is one emission for each fixed input pair, a right erosion letter only in F, and one terminal extra pair precisely for G with an odd input center. This is a statement about the marked tag, not the maximal homogeneous run, which may merge into the fixed suffix. Both d_t and the actual optional center are independent of the lengths while the tags survive.

## 3. Exact safety and the depletion gate for a cofinal actual template

Assume that for every K the literal 196 orbit contains an expansion of the SAME marked template with all n_i>=K simultaneously (not merely separate unboundedness of each length at unrelated times). Assume an original Closed/Safe DFA accepts the seed, so every literal orbit row and every genuine forward iterate of it avoids original BadWord.

Both original BadWord arms depend only on the first coefficient and the set of coefficients present, including the true optional center. For fixed t all expansions of the derived template with positive remaining lengths share these data, and hence have identical BadWord truth values. Choose a cofinal literal expansion with all n_i>E_i(t); by closure and safety its actual t-th iterate is not Bad. Consequently:

    For EVERY positive vector n (whether DFA-accepted or not),
    if n_i > E_i(t) for all i, then not BadWord at time t.

This is conditional on cofinal actual-template occurrence and the assumed safe closed DFA, or equivalently on all those literal source expansions having safe future trajectories. It does not transfer bounded strictLow, bounded switches, or any other actual-orbit restriction to edited inputs.

Let the depletion gate of n be inf {t>=0 : some E_i(t)>=n_i}, with infinity for the empty set. A genuine eventually-Bad edited word cannot be Bad before its depletion gate. If the gate is infinite it cannot ever be Bad, under the stated hypotheses. As e_i<=2 per step, E_i(t)<=2t, giving the explicit bound: if all n_i>=2H+1 then every actual step t=0,...,H is safe and has the same clock, fixed collar, and true center as suitable literal expansions. Sharper bounds use the actual erosion counts, e.g. e<=1 for G and e=0 for an F opposite-nine stock. No arithmetic progression or DFA-state equality is required for this safety obstruction.

A putative length-only accepted unsafe pump therefore MUST force an actual tag-depletion/overlap event (or start outside the common template) before its Bad row. The first physically distinct carry behavior cannot occur at corresponding fixed collars, the true terminal, or the interior of a still-surviving stock on a shared earlier clock. Any proof that instead changes an incoming low on a surviving 9-stock while retaining the fixed template/positive stock lengths is incompatible with the unique genuine path. In particular the matched00-to-opposite-nine switch cannot be produced in this manner; it must be supplied by an actual edit of a collar, extinction/overlap, or another physical history outside these premises. This rules out a bounded recent-birth-clock construction for long edits (e.g. all lengths >=43 for any horizon <=21), not one with an independently shortened stock or a genuinely different earlier template.

## 4. Limits

The result is an obstruction, not an all-N impossibility. A DFA may accept a short representative of a pumped length class, allowing a depletion event. This proof says nothing about its continuation after the first lost tag, nor guarantees that a depleted word ever reaches Bad. It also does not show that every accepted word comes from a fixed literal template, or rule out cross-template splicing with genuinely different earlier physical histories. Establishing a whole admissible accepted word that eventually reaches Bad remains the exact missing implication. No finite-state lower bound, scan, new DFA definition, altered Bad predicate, or Lean certification is claimed.
