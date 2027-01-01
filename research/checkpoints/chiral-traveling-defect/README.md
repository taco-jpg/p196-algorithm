# Chiral traveling defects and physical head compatibility

2026-12-31 Pacific. Status: exact arithmetic research, **no decimal Lychrel existence proof**. Original folded carry semantics unchanged.

## Positive local certificates

[ChiralTravelingDefect.lean](ChiralTravelingDefect.lean) and [verify.py](verify.py) exhibit two nonconstant traveling interfaces joining different period-three chiral bodies. The four-clock word GFGF returns the interface translated by one folded pair, exactly the halfwidth growth of two genuine overflow steps. All eight local edges, including wraparound, pass the independent arithmetic port checker. The finite window check extends to all integer columns because the left and right tails are periodic and each carry is determined by a non-nine within two positions. The Lean source uses the original Transition/emit definitions and kernel-decidable finite checks, but has NOT been compiled or kernel-checked here. No leading head or finite terminal is supplied by the defect alone.

[exterior-fg48.py](exterior-fg48.py) supplies a separate genuine exterior: an eleven-coefficient finite head followed by arbitrarily many repeats of a 48-coefficient stock, with an eight-clock alternating F/G return. The original initial port, positive leading coefficient, repeated stock port and eight return rows are checked exactly. It has no proven finite terminal attachment. The two positive local mechanisms cannot be combined merely because they share a clock calendar.

## Exact scoped obstructions

[moving-frame-head-obstruction.py](moving-frame-head-obstruction.py) computes the complete reverse spatial graph for co-moving period-four and period-eight temporal returns, with drift one and two respectively, eventually matching the tested (8,9,10) chiral phase permutations. Each predecessor is obtained from the unchanged carry equations. The recurrent graph is peeled one physical exterior column at a time. A peeling vertex contains a complete temporal column trace with its boundary ports; adjacent macro traces must satisfy exact coefficient equality. Cyclic pruning and labeled strong bisimulation preserve necessary recurrent paths. At width five the labeled quotient repeats the width-four graph exactly for both clocks; the actual head gate never occurs on a recurrent cycle. This rules out the corresponding finite stationary head architectures, not all possible moving seams or all temporal periods.

[variable-center-head-peeling.py](variable-center-head-peeling.py) independently enumerates the p3 center graph reachable from empty collars under either clock, with genuine even/odd terminal normalization and collar width at most four. The center graph has 221676 states and 233978 labeled arcs; two growth SCCs each have four states. The exterior graph includes the actual halfwidth residue mod 3. The cyclic port quotient initially has 12 vertices/12 arcs. Peeling widths one through five give respectively (20,26), (38,62), (60,102), (114,192), (114,192). The last two graphs are label-preserving isomorphic and no recurrent physical leading-head gate exists. Hence every stationary finite-width exterior is excluded for these particular recurrent center components, without imposing a fixed temporal-period bound on the head. The center collar reachability restriction remains essential. This is not an exclusion of arbitrary period-three centers.

The earlier period-four variable-calendar center graph is a separate target; see [period-four-physical-centers](../period-four-physical-centers/README.md). Its reported 348-state component was not reconstructed in this session.

## Exact unresolved obligation

Find a finite head, a recurrent interface, and a genuine centered terminal that share one complete physical return. Both high and nonexceptional coefficients must survive every phase, and nondecreasing stock lengths must make the return iterable for all natural times. A successful certificate must then be checked with the original Lean 4.19 definitions and original checker. Neither local recurrence nor any finite simulation is sufficient.

Serotine registration returned AGENT_LIMIT. Local Lean/lake was unavailable. No original global checker acceptance, kernel certification, positive decimal seed, or complete existence theorem is claimed.
