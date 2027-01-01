# Exact physical obstruction to a left-drifting one-sided front witness

This is an addendum to the carry-information balance note. The P34/p9 rows are copied from the published exterior source 2fc9d0c703f444d666b487bfc129c7d5a1207022. No fixed collar-width scan, no actual orbit claimed, no Lean check.

Let i be the first uncertain column (all prior columns exactly the prescribed periodic reference), x its actual coefficient, and e the incoming high carry from i+1. A single physical step determines the entire output prefix through i exactly. Starting at the first non-nine coefficient to its left, propagate the low carries from the known exterior and the high carries back from e. For F use L_j+R_j; for G use L_j+R_(j-1). A one-sided front abstraction keeps only the earliest mismatching output column j, its value, the phase and its spatial residue. If the output agrees through i, it permits the next unknown at i+1. It does NOT retain all the known outputs between the new front and the old front.

The local abstraction on phase mod 12, cut residue mod 9 and coefficient 0..18 gives 2052 states. A concrete 24-edge cycle of this abstraction has total drift -9. Its complete witness is in replay.py. All its local edge equations hold. However, for any left move j<i, the outputs in (j,i] are known, not independently selectable. At the next clock the first non-nine in those known outputs forces the high carry entering j; if no non-nine exists, only then is that carry unconstrained by the strip. This follows by the exact recurrence B_k=floor((q_k+B_(k+1))/10).

Four steps of the reported abstract cycle fail that necessary physical condition:
- phase 2, residue 8, displacement -2: the retained next strip is [18,4]; required bit 1, requested bit 0.
- phase 5, residue 6, displacement -1: retained strip [17]; required 1, requested 0.
- phase 6, residue 2, displacement -2: retained strip [18,18]; required 1, requested 0.
- phase 9, residue 0, displacement -1: retained strip [14]; required 1, requested 0.

Thus this apparent erosion cycle is not an actual trajectory, and must not be used either to refute a physical shielding invariant or to certify a physical connection. The example also supplies an exact rejection condition for arbitrary-time asynchronous cut moves: maintain the full exposed strip in a retained physical queue (not just a front coefficient or scalar charge), and use its actual first non-nine to determine the next incoming carry. If a proposed renewal cuts through an exposed strip, transport the entire retained strip, including all known but currently inactive columns. This gives a constructive refinement that does not require another larger fixed-width collar scan. No closed nonempty physical queue language, complete-center renewal, or Lychrel seed is yet established.
