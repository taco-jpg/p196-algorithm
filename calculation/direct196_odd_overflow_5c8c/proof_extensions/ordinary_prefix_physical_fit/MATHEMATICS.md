# Physical width budget for an actual predecessor history

Status: SOURCE_ONLY_UNCOMPILED. These are source-level arguments awaiting independent review and Lean execution. P196 remains undecided.

Let the current canonical row have width W, and let r actual predecessors be retained in nearest-to-oldest order. Let the consumed pair-sum prefix have length n.

## Exact physical criterion

If n <= W and n <= K for every source row of width K, every consumed index i<n is a physical column of every source. The existing AZeroFullColumns theorems give each original Transition and emit equality, even beyond a source's folded midpoint. The History maps identify the emitted pair sum with the next row's input. Induction on the list of source rows supplies the exact original ProductColumn; productStep_complete and literal_product_prefix_member give initialized frontier membership with the full actual state vector intact.

The existing public History definition is reused. Four wrappers expose the already written private proofs of the initial state equality, binary-initial membership, canonical-history construction, and rowsFrom length. No existing definition, public type, or proof is modified.

## A sufficient bound using current width alone

For the j-th predecessor, with actual width K_j, the accepted interval theorem applied to the SAME ordinary orbit yields

    2*W <= 2*K_j + j + 3.

This follows by composing orbit times and using uniqueness of canonical decimal length; it is not a newly postulated growth bound. If j<=r and

    2*n + r + 3 <= 2*W,

then 2*n+r+3 <= 2*K_j+j+3 and hence n<=K_j. This proves all exact physical fits simultaneously.

The old conservative budget permits r<=W-n. The interval budget permits r<=2*(W-n)-3. The new sufficient bound is stronger once W-n>3; for small slack the old theorem remains useful and is retained. Exact physical fits can be sharper than either sufficient bound.

## Supplying the clocks in the actual196 orbit

For actual196, the accepted numeric bound gives 2*W<=t+7. When n>=2, the interval budget yields

    r+7 <= 2*n+r+3 <= 2*W <= t+7,

so r<=t. Therefore every hypothesized empty binary-initial depth-r prefix frontier excludes an actual occurrence under the stated width budget. This does not assert that such a frontier is empty: that remains an explicit theorem hypothesis supplied by a separate verified certificate.

## Significance and unresolved obligation

The result increases the depth that a current-width prefix certificate can inspect, without assuming older rows have the current width or restarting their carry states. It can strengthen actual-orbit applications of existing finite obstructions. It neither classifies all possible palindrome predecessors nor proves that every candidate eventually reaches an empty frontier. It is not a proof or disproof of P196.

No existing finite frontier, scalar classification census, or path search was rerun. All five proposed endpoints, the four additive wrappers, and all five preserved provider endpoints have complete explicit-type audit files.
