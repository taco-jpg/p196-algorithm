# Incoming [4,9,16] and [4,14,16]

Status: source-only. The new Lean text has not been compiled or replayed. The construction checks in this packet are author checks, not independent review or acceptance.

## Exact caller and scope

Each public endpoint has seven explicit inputs: p, target, L, N, source admissibility, the SAME PhysicalStep p target L N, and the fitted target prefix. The first caller is [4,9,16]; the second is [4,14,16]. There is no orbit, clock, fourth-column, target-carry or extra ancestry hypothesis.

Both conclusions retain the complete caller and derive N >= 5, L >= 5, N = L, and carry p L = 0. The source rows and ports are:

| Target prefix | Source prefix | Low carries 1,2,3 | Reflected carries L-1,L-2,L-3 |
|---|---|---|---|
| [4,9,16] | [2,4,18] | [0,0,1] | [0,1,0] |
| [4,14,16] | [2,7,8] | [0,0,0] | [0,0,0] |

These are necessary incoming classifications. No occurrence or realization is asserted. Root separately owns the next edge into [2,4,18].

## Width and fitted map indices

The supplied source is admissible. The accepted physical_step_admissible API makes the exact target admissible. Its first and second prefix coefficients differ from its third16, so prefix_width_ge_five gives N >= 5.

PhysicalStep preserves the exact equation N = nextWidth p L. The nextWidth definition gives either N = L or N = L+1, so L >= 4 before any use of source indices0,1,2. All target map indices are also fitted. After excluding growth, N = L upgrades the source width to at least five.

The reflected-index equations L-1-1 = L-2 and L-1-2 = L-3 are explicitly bound and used in transition and emission laws. Low and reflected carries are values of the SAME function; they are not treated as unrelated variables at small widths.

## Growing head4

For a growing input, the folded outer emission law is
4 + 10*low1 = p0 + 1.
The reflected quotient equals1 and the incoming reflected carry is a bit. The literal private growing_outer helper gives p0=13 and low1=1. The new four_head_growing wrapper obtains precisely those hypotheses from the accepted local and outer-emission APIs.

For target second9, write X=p1, H=carry p(L-1), J=carry p(L-2), and K=carry p2. The exact same-step equations are
K = (X+1)/10,
H = (X+J)/10,
9 + 10*K = X+4+H,
with X<=18 and H,J<=1.

The isolated scalar lemma splits H:
- H=0 gives X<=9. K=1 would force X=9 and contradict the emission equation, so K=0 and X=5.
- H=1 gives X>=9. The quotient and coefficient bound give K=1, then X=14.

Thus the only growing second-column rows are (X,K,H)=(5,0,0) and (14,1,1). J stays free subject to its retained bit bound.

The shifted third emission on the SAME map is
16 = (p2+carry p2)%10 + (X+J)%10.
Its first residue is at most9. The four delayed residues for X=5 or14 and J=0 or1 are5,6,4,5. The resulting upper bounds are14,15,13,14, all below16. The proof splits the reflected bit and simplifies those closed residues before omega; it never drops the second growing alternative.

For target second14, the same growing head gives
14 = (p1+1)%10 + (13+H)%10.
The delayed residue is3+H<=4 and the first is at most9, so the sum is at most13. The exact private growing_four_second_false block is reused literally from the saved donor source.

## Nongrowing [4,9,16]

The accepted full10 even_no_overflow_inverse at index0 applies with both incoming carries zero and output4. It returns p0=2, low1=0 and reflected1=0.

At index1, the reflected quotient is zero and the nongrowing output is9. The literal small_odd_inverse helper gives p1=4 and reflected2=1. The low transition then gives low2=0.

At index2, put X=p2, H=reflected3 and K=low3. The exact equations reduce to
K = X/10,
16 + 10*(K+1) = 2*X+H,
with X<=18 and H<=1.
K is zero or one. K=0 contradicts X<10 and the output equation. K=1 gives 36=2X+H, so X=18 and H=0. This is a separate plain-Nat scalar lemma, keeping the physical index aliases outside omega.

The complete source prefix and all six ports are returned.

## Nongrowing [4,14,16]

After the same first even inversion, low1=reflected1=0. Apply the accepted even inverse at index1 with output14=2*7, then at index2 with output16=2*8. These calls return p1=7, p2=8 and zero low/reflected carries through index3. No duplicate even-inverse proof is introduced.

The two public proofs use the accepted even inverse four times in total: once for the first endpoint and three times for the second.

## Relation to the preceding B-parameter cover

The already reviewed [9,9,12+B] source cover has [4,9,16] with target high3=B, or [4,14,15+B] with target high3=1-B. The new endpoints are prefix-only. They do not erase those existing ports: a later consumer must retain the complete previous record and the SAME target function/width before adding the appropriate incoming classification.

In particular, the [4,14,16] endpoint serves the B=1 sibling. The B=0 prefix [4,14,15] has an existing accepted public supplier in source abdf5e; it is not re-proved here. No implication B=0 or B=1 is inferred from either new prefix-only caller.

## Exact source reuse and original boundary

The module imports only PrefixObstruction and PhysicalTransport, with their common Foundation. The complete source closure has four nodes and four project edges, plus the existing Std import. The exact three original source/object descriptors are reused literally from the earlier authenticated basis; this packet selects no new original row or object.

Five private helper blocks, totalling1,019 UTF-8 bytes, are copied literally from saved ordinary source abdf5e: input_width_four, nonzero_bit, small_odd_inverse, growing_outer and growing_four_second_false. Their code-unit offsets, byte offsets, hashes and full text are recorded. That donor module is not imported; no generated private name or public export is assumed.

The additive source/audit operations have a complete inverse back to an empty new-file set. Existing sources, audits, controllers, manifests, refs, resource caps and original evidence remain unchanged.

## Bounded reuse check and remaining gates

The exact98-source context, its complete public headers, the owned Issue505 coordination comment, and exact-name default-branch searches were checked. No matching public [4,9,16] or [4,14,16] supplier was found within that bounded scope. This is not a repository-wide novelty claim. BP's cached FourNineFifteen and TwoFourSeventeen callers differ in their third coefficient.

The full7+7 audit preserves the exact seven arguments, complete result types, qualified applications and qualified axiom queries. A distinct reviewer and strict native compilation/replay/audit are still required. No native, original-endpoint, opaque-payload, ref, or controller action is part of this construction.
