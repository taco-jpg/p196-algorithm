# Eight exact head8 prefixes: complete nongrowing head4 incoming cover

## Scope and status

This packet is new source-only work, outside fixed49. It has two modules: a Foundation-only generic incoming classifier with six explicit inputs, and a separate zero-input theorem recording exactly eight positive lookups in the existing FwdW3 table. No Lean compiler, original proof replay, orbit computation, global closure computation, native workflow, ref update, or archive/object payload acquisition was performed.

The mathematical author is R94/proof_inventory. Root authorized the exact eight emitted triples and then recorded the eight candidate source triples before the fixed queries. The generic proof analyzes both possible total carries. It does not assume nongrowth as an input. The conclusion preserves the complete Admissible premise, the supplied width bound, the emitted head and complete target disjunction on the same function p and width L.

## Exact public interface

Module P196.Direct196Nongrowth.EightSixFourEightIncoming exports:

    eight_six_four_eight_incoming_cover
      (p : Nat -> Nat) (L : Nat)
      (ha : Admissible L p) (hL : 3 <= L)
      (hhead : nextColumns p L 0 = 8)
      (htarget : EightSixFourEightTarget p L) :
      EightSixFourEightIncomingCover p L

The target is exactly the following eight alternatives. In every conclusion row, carry p L = 0, nextWidth p L = L, p 0 = 4, low carries at 0,1,2,3 are zero, and reflected carries at L-1 and L-2 are zero.

| Emitted prefix | Same input prefix | Reflected third carry, carry p (L-3) |
|---|---|---|
| [8,6,11] | [4,3,5] | 1 |
| [8,6,16] | [4,3,8] | 0 |
| [8,4,2] | [4,2,1] | 0 |
| [8,4,6] | [4,2,3] | 0 |
| [8,4,4] | [4,2,2] | 0 |
| [8,4,9] | [4,2,4] | 1 |
| [8,8,12] | [4,4,6] | 0 |
| [8,8,16] | [4,4,8] | 0 |

The whole output also retains the reflected-third bit bound, both exact third carry quotient equations, the correlated source/emission rows, and the derived input fit 4 <= L. These are necessary conditions. A row in this list is not a claim of a full-width realization or an original196 occurrence.

## Both growth modes

Write c_i = carry p i and H_i = carry p (L-i). Put N = p 0, M = p 1, K = p 2. The original Foundation supplies the carry recurrences, bit bounds, symmetry and both emission laws. Indices1 and2 are fitted before the interior laws are called.

If total carry is one, the outer law is

    8 + 10*c1 = N + 1,
    c1 = N/10,
    1 = (N+H1)/10.

Together with H1 <= 1, this forces N=17 and c1=1. The second overflow law then becomes

    s + 10*c2 = M + 8 + H1,
    c2 = (M+1)/10,
    H1 = (M+H2)/10.

The source proof splits only the actual bit c2. For the allowed second values6,4,8, these equations force s=8 and precisely one of:

* M=0, c2=0, H1=0, with the still-bounded H2 retained;
* M=9, c2=1, H1=1, H2=1.

Thus the second4 and second6 targets cannot occur in the growing mode. In the remaining second8 targets, the specified third value is12 or16. The first temporary branch satisfies

    third + 10*c3 = K + H2,  c3 = K/10,

so third <= 10. The second branch satisfies

    third + 10*c3 = K + 1,  c3 = (K+1)/10,

so third <= 9; the Lean proof uses the sufficient common bound10. Both contradict the target's third >= 12. No growing source row is silently discarded.

Since the total carry is a bit, the remaining mode is nongrowing. Its outer equation and reflected quotient are

    8 + 10*c1 = 2*N + H1,
    c1 = N/10,
    0 = (N+H1)/10.

They force N=4, c1=0, H1=0.

## Nongrowing correlated ports

H1=0 gives M+H2<10, hence c2=0. The second equation reduces to

    s = 2*M + H2.

Every allowed second is even, while H2 is a bit. Therefore H2=0, with M=3,2,4 according to s=6,4,8.

The next reflected quotient now gives K+H3<10, hence c3=0. The third equation is simply

    third = 2*K + H3.

The eight explicitly supplied third values determine exactly the eight input values and reflected-third bits displayed in the table. The proof constructs each nested Or branch explicitly, so it does not ask omega to synthesize the complete eight-way conclusion at once. All carries are the carries of the same p and L; no independent symbolic port is substituted for an actual carry.

## Width3 overlap

The caller supplies only 3 <= L. The theorem derives 4 <= L.

If L=3, admissible symmetry identifies p 0 with p 2. Since p 0=4, seven of the eight rows contradict that equality directly. The one numerical overlap is [4,2,4], but that row requires carry p (L-3)=1. At L=3 this is carry p 0=0, a contradiction. This handles the alias using the actual carry index. No unsupported ordinary fourth-column emission is used before the fit is established.

No stronger width claim or full-row realization follows from the source.

## Existing-table queries

The eight reserved source codes, in the same order, are 8365,8368,8342,8344,8343,8345,8385,8387. The original source definition is base19 foldl with leading marker1. The one completed bounded query run returned some0 for every word, with path lengths3,11,12,12,11,10,12,12: 83 comparisons total. These positives exclude no row.

The generic classifier imports only the Foundation and does not depend on this query theorem. The separate EightSourcePrefixQueries theorem states the eight positive equalities and uses eight individual decide +kernel goals under unchanged default limits. It has not been compiled.

A runtime replacement occurred after the bounded query result summary had been returned but before its volatile full path arrays were frozen. The summary, exact codes, answers and lengths were preserved in the conversation. The packet explicitly records that the individual node traces were lost. It binds all complete original tree sources, the complete encoding/lookup source and the exact bounded reproducer; the queries were not repeated after the reset. No retained-node-trace claim is made. Independent reproduction can use those immutable inputs.

## Nonduplication and applicability

The current D64B phase37 Prefix8,6 and Prefix8,8 sources are numerically close but have different hypotheses. Their public APIs require five particular Accept closing32Earlier668 through closing36Earlier668 edges on six seam lists, or N228Construction.First228 Q and a phase37 Fin3 slot. Our supplied premises are an ordinary admissible folded row, ordinary reverse-addition maps in the later consumer, and a literal outer prefix. No theorem equating those objects or supplying those closing-frame edges has been provided.

Consequently the phase37 third<=9 or third<=12 results cannot be applied here. The comparison artifact preserves their full public headers and complete source identities. This is a precise applicability gap, not a repository-wide absence claim. Their reported native status is not promoted or independently reacquired.

Root95's reserved actual [8,13,5] direction is also distinct: its second column13 is not one of4,6,8. BP's head16 classifier and actual wrapper remain separately owned. They retain a SAME head8 row with clock101, but this packet does not silently add a predecessor existential to them. A later actual-history consumer must select the one actual predecessor, retain its canonicality, clock, width and full map, and then apply this generic theorem.

## Construction and verification boundaries

The ordinary Foundation carry setup is copied from the authenticated BP head16 template with four declared edits. The rest of the generic module is new mathematics. The three whole-source construction spans reconstruct the new module and invert to the exact template; this is not a claim of proof-preserving repair. The query module has ten exact forward/inverse construction operations, retaining the original proof idiom while changing only the reserved queries and module prose/names.

Both explicit imported-type audits reproduce the complete public types, ordered applications and qualified axiom queries. Source inspection checks the actual Foundation signatures, correct symmetry projection, fitted indices, all eight correlated branches, the width3 argument, default resource options, and the absence of unsafe proof placeholders. These are author source checks. Genuine independent review and native verification remain pending. The accepted original supplier proofs were reused without execution.
