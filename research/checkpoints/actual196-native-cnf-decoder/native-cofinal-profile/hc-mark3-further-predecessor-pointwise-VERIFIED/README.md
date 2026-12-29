# Further genuine local predecessor: HC(34,11,11)

Exact full-HC cell packed144576, literal slot0, compact allowed. Two original physically linked families of arbitrary width converge at already excluded alternate HC(73,13,2), packed308852, slot4, group0. With 9^n a literal repeated letter sequence:

* source group0: [10,18,0,9] ++ 9^n ++ [12] -> [1,10,9,10] ++ 9^n ++ [2].
* source group1: [10,18,3,9] ++ 9^n ++ [12] -> [1,10,12,13] ++ 9^n ++ [2].

Both exact original carry traces use the SAME loop 9 -> 9, all 7 named mixed nodes, 8 checked original MixedArc gates, terminal row (none,4). Source widths 5+n and exact target width parity from original Link; both source parity and group bits covered. The short target-directed scalar search was used solely to discover positive candidates; no search completeness, general obstruction, or global rank claimed.

h3fPointwiseReject uses original Closed/Safe/seed plus TailActionRefines of the actual flip-on-3 group and HC+parity at B. Any word of length >=B in this new selected full HC cell is rejected, no physical assumption or extra cutoff. This follows from exact physical cofinal propagation to the alternate excluded cell, and the generic verified action_pointwise_reject. Does not imply actual196 occurrence or unrestricted DFA impossibility.

One original Lean4.19.0 strict source build, unchanged object official replay, fresh import/axiom audits of 25 theorems and 17 definitions all pass. Allowed axioms only.
