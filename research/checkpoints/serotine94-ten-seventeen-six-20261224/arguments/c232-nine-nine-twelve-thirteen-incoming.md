# Incoming [9,9,12+B]: complete same-edge cover

Status: source-only Lean theorem and full9 audit. Independent review and native compilation remain pending.

## Exact caller and conclusion

The endpoint physical_nine_nine_twelve_thirteen_incoming takes exactly the same source p, target, widths L and N, bit B, source admissibility, physical map, bit bound B <= 1, and target Prefix [9,9,12+B]. It adds no older edge, clock, fourth coefficient, source choice, or actual-orbit premise.

The result preserves that entire caller and derives N = L, carry p L = 0, 5 <= N, and 5 <= L. It returns precisely these two necessary predecessor alternatives:

| Source prefix | Low carries at 1,2,3 | Reflected carries at L-1,L-2,L-3 |
| --- | --- | --- |
| [4,9,16] | [0,0,1] | [1,1,B] |
| [4,14,15+B] | [0,1,1] | [1,1,1-B] |

B is retained throughout. For B=0 the second row is [4,14,15] with final reflected carry1; for B=1 it is [4,14,16] with final reflected carry0. The first row retains the original B as its final reflected carry. Each branch contains the complete Prefix, not only three unguarded coefficient equalities.

## Width and index guards

The accepted physical_step_admissible transfers admissibility to the SAME supplied target. Its head9 and second9 both differ from third12+B, so accepted prefix_width_ge_five gives target width at least five. The exact nextWidth relation then gives source width at least four before any source index0/1/2 is used. Once nongrowth is proved, equal widths give the stronger source width at least five.

Every target coefficient is read from the original map. The reflected indices L-1-1 and L-1-2 are explicitly identified with L-2 and L-3. No independent map, canonical representation or source function is introduced.

## Why growth is impossible here

The existing private growing_outer scalar, reused literally from the saved [9,9,11] source, forces source head18 and low carry1 from emitted head9.

The existing private growing_second_nine scalar then gives exactly two second-position cases:

1. Source second0 with reflected first carry0. The low second carry is0. The third emitted coefficient is p2 modulo10 plus the reflected second carry modulo10. The latter is a bit, so the sum is at most10.
2. Source second9, reflected first and second carries both1. The low second carry is1. The third emitted coefficient is (p2+1) modulo10, at most9.

Both contradict the supplied third12+B. This argument is confined to the supplied growing map into this target. It does not deny the growing predecessor [9,9,12+B] of the different target [10,9,2+B] established by the separately reviewed root full9 theorem.

## Nongrowing head and second

With total carry0, the first odd coefficient9 gives source head4, low carry1=0 and reflected carry L-1=1. The second coefficient9 then has the two familiar necessary inverse possibilities:

- Source second9, low carry2=0, reflected carry L-2=1.
- Source second14, low carry2=1, reflected carry L-2=1.

These first-two-column helpers are exact private source copies with complete immutable provenance. No private generated name is imported, and the old public classifier with fixed third11 is not called on a different target.

## New third-column arithmetic

The third calculation is isolated in two plain-Nat lemmas. Write X for the source third coefficient, H for its reflected incoming bit, K for its low outgoing carry, and B for the target bit. The common bounds are X <= 18, H <= 1, B <= 1, with high quotient 1 = (X+H)/10.

For low incoming carry0:

K = X/10,
12+B+10*(K+1) = 2*X+H.

K=0 is incompatible with the high quotient and this output. K=1 then yields X=16 and H=B.

For low incoming carry1:

K = (X+1)/10,
12+B+10*(K+1) = 2*X+1+H.

K=0 contradicts the high quotient. With K=1, the explicit B=0/B=1 split yields X=15+B and H=1-B.

The physical proof supplies these scalar lemmas with the exact quotient laws and normalized nongrowing emission equation from the same p. The final constructors retain all original premises, both widths, total carry and every correlated low/reflected port.

The four displayed bit-instantiated rows are checked against all three quotient and emission equations. This checks the stated necessary rows only. It is not a search for canonical words, an occurrence census, or a sufficiency proof. Small-width alias and central-parity restrictions remain present in the whole admissibility/map caller.

## Reuse and bounded ownership check

The complete authenticated 92-source context in contract7c3d23e9 contains no matching incoming public endpoint for [9,9,12] or [9,9,13]. Bounded default-branch searches for nine_nine_twelve and nine_nine_thirteen returned no results. The owned Issue505 coordination comment and the latest 32-comment page were read; root explicitly assigns this complementary generic direction to proof_inventory, while root owns the immediate [10,9,2+B] map and verification_route owns the actual85 attachment. This is a bounded checked-context statement, not a repository-wide novelty claim.

The saved 17,501-byte source abdf5e376ea1de9ce94dafbf3573530f0543bde2 contains the fixed-third11 public endpoint and six reusable private helpers. The new module copies those six helper bodies literally, retains their exact byte offsets and hashes, and introduces only the new third-column scalar pair and this same-edge full9 cover. The old module is not a new import or an object-restoration requirement.

The minimal import closure contains the existing Foundation, PrefixObstruction, and PhysicalTransport sources plus this new module: four nodes, four project edges, and the inherited external Std edge. The three original descriptors match the complete historical selected229 basis literally. No original object or archive is acquired or revalidated.

For a later, separately supplied older edge, the already saved old source also exports physical_incoming_four_fourteen_fifteen for the B=0 second row [4,14,15]. That exact fixed caller is not silently applied to either [4,9,16] or [4,14,16], and it is not a dependency of this packet.

## Verification boundary

The source and audit use only autoImplicit false and Elab.async false. No limit, linter, verifier or runtime policy is changed. The constructor reproduces both complete output files, verifies all six literal helper spans, and inverts the two additive-file operations and four source parts exactly.

Author checks are construction evidence only. Independent source review, strict Lean elaboration, replay, imported audit execution and native acceptance remain separate pending obligations. No actual occurrence or whole B1 exclusion follows from this source-only cover.
