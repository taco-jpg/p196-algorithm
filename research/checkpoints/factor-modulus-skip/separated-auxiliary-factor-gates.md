# Separated auxiliary factor gates after the rank contact

This is a restricted **negative** result about the literal orbit of the original rank-contact witness in `auxiliary-skew-rank-contact.js` (not every witness of the contact relation). It is an exact necessary-condition rejection, using original decimal reverse-and-add and arbitrary digit splits with the same genuine folded raw row.

For a target width (L), rank (p), and high cap width (w=L-2p), the separated architecture is (n=A10^{2p}+B), with (A) exactly (w) digits and (0\leq B<10^w<10^{2p}). Thus the middle raw cells and true center must be zero. If (i_*) is the last nonzero ordinary folded raw cell, (w>i_*) and (w<2p), hence
[
\lfloor L/4\rfloor+1\le p\le\lfloor(L-i_*-1)/2\rfloor.
]
The cap sum is (T=A+B=(D+1)(10^p-1)), where (Dge0) is at most (p) digits. With (tin\{0,1\}) the leading carry of this sum, let (j=w+t-p). For (j<p), the decimal expansion of (T) is the (j)-digit (D), then (p-j) nines, then its digitwise complement; this is understood with the possible initial leading 1 removed when (t=1). The corresponding mirrored ordinary column sums must pair to 18 throughout the payload, and the central gap sums are 18 (17 at the top-carry seam), with middle 9 or the boundary middle 8 as specified in the checker. These are necessary conditions only.

At mirrored cap index (i) and (w-1-i), the raw digit sums are (q_i,q_{w-1-i}). For exterior carry pair (a=(l,h)) and interior pair (b=(l',h')), their normalized T-digit pair sum is exactly
[
q_i+q_{w-1-i}+l+h'-10(l'+h).
]
Enumerating the four bits at the two cuts, meeting at the center, first through the fixed central-nine gap then from both ends of the payload gives a complete necessary carry-sum gate. All actual widths, both leading-carry choices, and odd cap middle cases are included. No specific auxiliary skew is required, which strengthens the rejection.

The original contact itself has exactly one surviving admissible gate, rank 118 without leading carry. At every subsequent actual age 1 through 12 **all** admissible gates are empty. This does not rule out a later contact, overlapping cap representations or different initial witnesses; it does not establish a recurrence or any all-time result. The corrected orientation is (T=D\mid\mathrm{comp}_p(D)), so an outer pair sum is (9+\delta\), not (9-\delta\), with \(\delta=D_i-D_{j-1-i}\). Root independently replayed exact checker blob `95696ade2e3c70ef4abd9db45411fa47f5139cea`.
