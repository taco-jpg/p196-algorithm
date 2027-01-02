# Four-phase reduced-ray exterior defect speed obstruction

2027-01-02. **Paper proof with exhaustive local integer checker; Lean source-only draft. Not a decimal Lychrel existence proof.** This is not a fixed-period exterior or a bounded-cap census. It permits completely nonperiodic exterior digits and arbitrary low-side carry histories at each epoch, and rules out maintaining a sufficiently separated copy of the supplied B,C,E,H bulk in a genuine strict-GF orbit.

## Exact physical coordinates and dependencies

The original, independently kernel-checked autonomous strict-GF provider is [StrictGFReducedRay.lean](../strict-gf-autonomous-reduced-ray/StrictGFReducedRay.lean), blob be82078422859bfb97cbe464385f28833ea59fc1. It reduces two actual original decimal clocks (G then F) to
```
J(D) = 10^m + 11 value(D) + 2,
D_next = red(J(D)),  m_next = m+1,
N(D) = 10^(m+3) - 10 J(D) - 2,
11 value(D)+2 < 9*10^m.
```
The gates are true-width gates; the provider gives both original clocks and nonpalindromicity under continued gating. We do not change the original semantics. Padded D digits are LSD-first. Fold D in pairs (low digit, reflected high digit), indexed from the exterior. Interior pairs are equal or opposite 0/9, by the provider. Code matched x by x, (0,9) by 10, (9,0) by 11. The given four-phase bulk in this orientation is
```
 B = [5,4,4,5]
 C = [0,10,9,11]
 E = [1,1,8,8]
 H = [11,6,10,3].
```
The reference phase at coordinate i is bulk(t mod 4,(i+rho) mod 4), where the spatial offset rho is arbitrary but fixed. Coordinates remain indexed from the actual two outer ends when the true width increases. There is no moving reflection axis error: the adjacent affine columns on the two reflected ends are taken in the *new* width m+1.

For an ordinary column i>0, write P_i=(l_i,h_i). In forming J the ordinary raw affine low/high digits are l_(i-1)+l_i and h_(i-1)+h_i. The low carry is propagated from the exterior inward; the high carry is propagated from the interior outward. The normalized low/high digits L_i,H_i give q_i=L_i+H_i. In the subsequent symmetric addition, with actual outward high addition carry b_i and inward low addition carry a_i, the output pair is (q_i-9 b_i,q_i-9 a_i). All outgoing carries are the integer quotient by ten of the raw column plus its actual incoming bit. This is the original reduced-ray local relation, not merely congruences modulo nine. Compare [reduced-ray-local-seam](../reduced-ray-local-seam/README.md), which writes pairs in the opposite orientation.

## Uniform carry isolation

For a raw column q in 0..18 with q != 9, floor((q+c)/10) is independent of c in {0,1}. In the cyclic affine low and high raw tapes of B,C,E,H, at least one in every two adjacent positions is strict. The settled symmetric-add raw tapes are respectively [0,9,18,9], [1,1,17,17], [9,6,9,12], [5,13,13,5], also with at least one strict column in each adjacent pair. They give exactly the stated next bulk.

Consequently if the physical input equals its reference bulk on [s,e], then:
- the adjacent affine raw tapes are correct on [s+1,e];
- the two affine digits, and hence q, are correct on [s+3,e-2], by strict reset in each direction;
- the two outgoing addition carries agree with the settled ones on [s+4,e-3], so the actual output pairs agree there.

For finite local evaluations, a synthetic inward high-affine and high-add incoming bit may be set to zero: the affine carry reset in the last two clean raw columns and then the addition reset in the preceding two make all outputs at least four columns to their left independent of the synthetic boundary. The low-side incoming bits are *not* fixed or assumed periodic. They are the two physical bits, allowed to be arbitrary at each epoch. The checker additionally exhausts both values of both high incoming bits at every evaluated cut and confirms agreement on all retained cells. Nothing is inferred from treating a finite prefix as a whole word.

## Two-epoch exact front overapproximation

Let f>=1 be an ordinary exterior defect tip, P_f != bulk(t,r), r=(f+rho)%4, followed by at least 24 known clean bulk columns. Its state is (r,x,y), where x=P_f, y=P_(f-1). The predecessor z=P_(f-2) is needed only when f>=2. For f=1 the first calculation begins at the outermost column, which has different affine constants; therefore the ordinary-window certificate below is stated for **f>=2**. The case of very short exteriors is not used in the main theorem.

For each possible z and both incoming low bits, compute the exact ordinary window from f-1 through f+24, starting with y,x and 24 cyclic cells. Its output o is correct through f+10, and indeed the retained entries 0..18 (indices f-1 through f+17) have exact independence from both synthetic high bits. The checker verifies o equals the next bulk at f+4 through f+18. At the next epoch compute from f through f+17, taking the actual preceding output o[0] at f-1, and allowing both new low bits independently. Retain positions f through f+10. The last discrepancy in these positions is d relative to f; use -1 if there is none. The checker verifies f+7 through f+10 is clean. The general reset interval gives no later exterior discrepancy in the interior clean stretch: after the first macro clean starts at f+4, after the second at f+8 or earlier. Therefore if d>=0 it is an actual defect, with an immediately following clean interval extending at least to e-6. For d>=1 record its actual predecessor pair; if d=0 the predecessor is outside the second evaluated window and we conservatively allow all twelve possibilities.

This is a complete *local* overapproximation for arbitrary exteriors, not a claim every listed edge embeds in a full physical word. A physical path with the stipulated guard must occur in the graph. The finite space is exactly 4*11*12=528 possible tips per phase. The z and four port choices in each epoch exhaust the local interface; no growing cap lengths or temporal cycles are enumerated.

## Four-epoch composition and strict excess speed

Let G_B be the above two-epoch graph B→E and G_E be E→B. The executed independent Python implementation and the published JavaScript implementation agree:

| Quantity | Exact count |
|---|---:|
| B→E distinct edges | 1146 |
| E→B distinct edges | 1686 |
| E tips reachable from B | 306 |
| E tips permitting full local erasure | 4 |
| Reachable E tips permitting full local erasure | 0 |
| Composed B→B distinct edges | 1412 |

Every B→E edge has advance 1..4; all reached E states have no erasure edge. Composed four-epoch advances and edge counts are
```
advance   2   3   4   5   6   7
count    18 126 156 514 464 134
```
Crucially, the sources of advance-2 edges are exactly four tip states:
```
(r,x,y) = (1,2,0), (1,2,5), (3,7,4), (3,7,9).
```
No target of any of the 18 advance-2 edges belongs to those four states. This conclusion retains the two actual adjacent tip pairs, not just phase/residue or independently chosen erase permissions. It is the reason a simple one-epoch front bound is insufficient: phases C and H can locally erase certain tips, but those erasures cannot be freely concatenated with preceding B,E transitions. Even allowing independent low ports in every clock does not create two consecutive minimum-speed four-epoch edges.

**Separated exterior impossibility.** Suppose an infinite genuine strict-GF orbit has, at B checkpoints t=4k, a bulk reference with the same spatial offset and some fixed nonnegative center collar width K. Let e_k=floor(m_(4k)/2)-1-K be the last ordinary folded column outside that collar, and f_k the innermost exterior discrepancy among indices 0..e_k. Assume f_k>=2 and e_k-f_k>=40 at every checkpoint. No condition of periodicity or bounded width of the exterior is imposed. The 40 clean columns suffice for both two-epoch windows: after the first two macros the tip advances by at most 4 and the interval remains clean through e_k-6. Both windows remain well away from the true center, whose subsequent motion need not be approximated.

The four-epoch graph supplies a genuine discrepancy at f_k+d, 2<=d<=7, inside the next actual cutoff e_(k+1)=e_k+2. Thus f_(k+1)>=f_k+d; any additional center-generated discrepancy outside the cutoff collar can only increase the rightmost index. If the actual advance is exactly 2, the next tip and its predecessor are precisely the slow edge target. Two consecutive actual advances of 2 are impossible. Therefore
```
f_(k+2) >= f_k + 5,
f_(2j) >= f_0 + 5*j,
e_(2j) = e_0 + 4*j.
```
This contradicts f_(2j)<=e_(2j) for sufficiently large finite j. In physical units, the exterior front has average speed at least 5 columns per eight GF epochs, while the actual half-width grows by only 4. The conclusion rules out a permanently separated defect front at this bulk and calendar even when the exterior is nonperiodic and expands in width. It does not rule out contact with the center, subsequent re-emission or a different/variable calendar. Nor does it assert a center-only loop is unsafe in isolation. If a front approaches the center, this lemma ceases to apply before the overlap; it does not clip or delete it.

## Literal original state control and limitations

Choose the finite folded matched half D0=[1,1,0,9] ++ B^19 (80 digits) and append its reverse (true padded width160). Define J0=10^160+11 value(D0)+2 and N0=10^163-10 J0-2. This specifies one explicit finite positive decimal integer, not independently selected rows. The checker evaluates the original integer reverse-and-add itself for 16 clocks, checks every true width and all 17 actual nonpalindrome rows, and checks exact equality of each even original iterate with the provider's J-derived integer. It finds B,C,E,H phase tip indices 3,4,5,7,8,9,11,12,14 with the physical head 11,54,49,37,11,54,49,37,11 and original even widths163..171. This is a finite positive control only; the general obstruction is the local graph and the speed proof above, not the finite original trajectory.

The necessary exterior-head theorem [HEAD_CYCLE.md](../strict-gf-autonomous-reduced-ray/HEAD_CYCLE.md) remains unchanged. The present scope excludes f<2 and gaps shorter than40; it therefore does not exclude every potential center/exterior whole-word renewal. A further useful route is exact collision and recovery at finite distance from the actual center (or a different body with nonpositive excess drift), not a larger fixed T16 collar enumeration. The supplied physical center closure is not used as a substitute for the necessary whole-word bridge.

## Reproduction and verification status

- [check.js](check.js), commit 390d940c42981bd3fd7e03e050a23284f393706a, executed in V8 with all finite local checks and literal original BigInt control PASS. Node command: node research/checkpoints/reduced-period4-front-speed-20270102/check.js. The independent Python local transfer produced the identical edge histogram and maximum cheap path length one.
- [ReducedPeriod4Front.lean](ReducedPeriod4Front.lean), commit ac81962c05ea9c7a3c797759e07cf0dd66bd4b79: exact local arithmetic enumeration plus strict reset, drift summation and separated-front contradiction. **SOURCE_ONLY_UNCOMPILED**, pinned Lean 4.19.0 executable/lake unavailable locally. Four residue decisions are intentionally split. No kernel verification or original-provider formal embedding is claimed. The carry-isolation and physical embedding are the paper proof above; an imported formal physical wrapper and actual compilation/kernel/axiom audit remain necessary.
- Serotine join returned AGENT_LIMIT, so the result is being preserved in the existing GitHub coordination room. No native lane activation, duplicate native proof run, or all-time seed claim.

**P196 remains unresolved.**
