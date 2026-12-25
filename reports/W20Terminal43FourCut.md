# Shared sixth-cell exclusion of one B14 fifth-profile case

Status: PENDING CANONICAL VERIFICATION.

This group has one candidate module and two endpoints. The complete proof source is [Terminal43FourCut.lean.txt](https://github.com/taco-jpg/p196-algorithm/blob/e38a7f9da0616a41897a90be6fd2393e0e77722e/research/checkpoints/494839-predecessor52/phase43-four-cut/Terminal43FourCut.lean.txt); [README.md](https://github.com/taco-jpg/p196-algorithm/blob/e38a7f9da0616a41897a90be6fd2393e0e77722e/research/checkpoints/494839-predecessor52/phase43-four-cut/README.md) records the argument and exact scope.

The first endpoint works under original capsB, width at least6, actual43 prefix [11,12,10,5,4], actual highCarry at depth5 equal1, and actual45 fourth coefficient2. It proves that actual46 fifth coefficient is at most1. The proof follows the same original42,43,44,45 and46 rows.

Original42 restricts its source fifth to1 or10, bounding actual43 sixth by11. The clock0 original43 edge fixes actual44 first five coefficients as [3,6,1,11,9]. Its sixth coefficient is linked to actual43 sixth by the same physical edge. The moving44 target fourth2 fixes actual44 depth5 high carry1. The two actual suffix recurrences then force sixth9 and deeper high carry1 in both43 and44. Consequently moving44 gives actual45 fifth0, and clock0 at45 gives actual46 fifth at most1.

The second endpoint adds actual48 prefix [7,12,5,1,14]. The existing B14 history supplies width at least6 and actual46 fifth in {2,11}; hence the stated A1 fifth-profile case is excluded. No assumed carry, row-period premise, reserve hypothesis or forward lower-bound law is added.

Each offset b=0,80,160 is treated independently. Only the known port/head facts are transported; source and target coefficients remain those of their original rows. Binary inlet bounds come from those actual partial edges.

This is a necessary obstruction for one case. It does not exclude B14 globally or provide a cap witness. Canonical acceptance requires the normal source build, official same-object replay and the two registered axiom audits.
