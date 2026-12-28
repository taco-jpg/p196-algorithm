# Incoming physical cover for [1,2,9]

Status: SOURCE_ONLY_NOT_RUN. This is an authored necessary incoming cover. Independent source review and Lean/native validation remain pending. No actual196 occurrence or accepted-module promotion is asserted.

## Public caller and complete result

The sole public theorem is Direct196Nongrowth.OneTwoNineIncoming.physical_one_two_nine_incoming. Its seven explicit inputs are p, target, L, N, ha, edge, and prefixData. The premises are exactly Admissible L p, PhysicalStep p target L N, and Prefix target N 1 2 9. No target growth mode, extra width bound, time, or carry bit is supplied by the caller.

The complete caller is returned. The result derives target width N>=6 and source width L>=5, N=L+1, and total source carry1. Put A=carry p(L-1), B=carry p(L-2), and H=carry p(L-3). The source prefix is [10,1+9A,8+9B], its low carries are [1,A,B], and A,B,H are retained as the actual recursively computed reflected carries with their bounds <=1. If B=1, then L>=6.

## Widths before any fitted projection

The accepted physical_step_admissible theorem transports admissibility to the supplied target, using the SAME p,target,L,N,ha,edge. The existing prefix_width_ge_five theorem gives N>=5 because 1 differs from9 and2 differs from9.

If N=5, target index2 is the center. Target admissibility makes target2 even, but the exact prefix fixes target2=9. This contradiction gives N>=6. The complete nextWidth equation then gives L>=5 whether the step were nongrowing or growing. Thus every source index0/1/2 and target map index0/1/2 is fitted before use.

## The step is necessarily growing

If the total carry were zero, the accepted public no_overflow_outer_ge_two theorem would give emitted head>=2. The SAME edge and target prefix give emitted head1. This is a contradiction. The actual total carry is bounded by1, so it is1 and N=L+1.

The original growing_outer helper is copied literally, using its immutable abdf5e donor alias. At emitted head1 its conclusion is source head10 and low carry1. The alias provenance preserves the different current binding at the historical source path; that path is not overwritten, and the donor is not an imported module.

## Second-column scalar

Let X=p1 and K=carry p2. The reflected quotient law on the same source is A=floor((X+B)/10). The accepted growing interior-column law, with the exact sourcehead10, low1=1 and total1 substituted, reduces to:
2+10K=X+1+A.

For A=0, the reflected quotient makes X+B<10, hence X<=9. The equation is X=1+10K, so X=1 and K=0.
For A=1, the reflected quotient and B<=1 give 9<=X<=19. The equation is X=10K, so X=10 and K=1.
Therefore X=1+9A and K=A.

The plain-Nat lemma needs only the two bit bounds, reflected quotient, and linear emitted equation. Its proof does not need an extra caller coefficient bound or a separately supplied low quotient.

## Third-column scalar

Let Y=p2 and K=carry p3. The same source gives B=floor((Y+H)/10). In the growing interior equation at index2, the already proved p1=1+9A and low2=A cancel the identical10A contribution on both sides, leaving:
9+10K=Y+1+B.

For B=0, Y+H<10, so Y<=9; the equation gives Y=8+10K, hence Y=8 and K=0.
For B=1, the reflected quotient and H<=1 give 9<=Y<=19; the equation gives Y=7+10K, hence Y=17 and K=1.
Therefore Y=8+9B and K=B.

The reflected aliases L-1-1=L-2, L-1-2=L-3, L-1+1=L, and L-2+1=L-1 are each proved explicitly under the already derived fit. No syntactically distinct reflected carries are left for omega to guess equivalent.

## Conditional width strengthening and retained H

When B=1, the source third coefficient is17. If L=5, it is the source center and must be even. This contradiction gives L>=6. The proof keeps H as the actual carry p(L-3) with H<=1; it does not force a bit value.

The eight local A/B/H bit substitutions in the packet verify only the written local quotient and emission equalities. They are not a census or an existence claim. The original recursively computed carries and width-dependent aliases remain part of the SAME admissible word. In particular small widths may identify indices and impose further correlations; none are discarded.

## Minimal source and custody closure

Only PrefixObstruction and PhysicalTransport are directly imported. Together with their unchanged Foundation source, the exact project closure has four modules and four project edges, plus the existing Std import. The three complete original source records, source/object bindings, and whole restoration context are copied from the authenticated prior basis without alteration.

The new source contains two data predicates, one literal original helper, two new plain-Nat scalar lemmas, and the sole full7 endpoint. The full audit applies all seven arguments in order and includes qualified type and axiom queries. No native execution or original-object acquisition occurs.

## Conservation and deduplication

The constructor reproduces the source from five complete ordered text parts, with the helper taken from the exact immutable donor body. Every part has explicit code-unit and UTF-8 byte boundaries and a complete inverse. The two new files have complete additive forward/inverse records; no old source or audit is changed.

The bounded current105-source scan and two exact default-branch name searches did not locate this incoming caller. Existing head1 inequalities and other fixed-prefix endpoints have different conclusions or target prefixes. This is not a repository-wide novelty claim. Root retains the [4,14,15] direction and the next[2,4,18] source; verification_route retains the next[2,7,8] source. This module constructs only the one-edge [1,2,9] cover.

All21 construction and25 source/API predicates are AUTHOR checks. The reused root33 receipt authenticates the earlier basis and original source/context identities; it is not a review of this new module. Independent review and native validation remain pending.
