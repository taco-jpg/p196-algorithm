# Original source centre: SAME-history profile and source coefficient

Claim: p196-r90-state21-original-source-centre-exit, fence 1; Serotine announcement 5880.
Module: P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21OriginalCentre.
Complete source: ce7d8e9248ab1687bb4605c4b87f0c832d41c344, 15680 UTF-8 bytes, 333 split lines.
Sole import: P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceExitLift.
Dependency source: 131e77b6c9413127d2de7a864901ee244f9cbb46.
Native/compiler/replay/audit execution by author: 0. Ref mutations: 0.

Status: complete Lean proof source, not yet compiled. SourceExitLift itself remains native-pending at this checkpoint. The entire new source received independent source/API PASS from zero_gap_review with no corrections. The generic endpoint was first reviewed at partial bc21ec77ceff7bfca6638e6ac374d7e1a6234020; its portion remains unchanged. The coupling, parity reduction 和 conditional adapter were reviewed separately against full ce7d8e92. This is not a kernel acceptance receipt.

## Exact endpoint scope

Ordered public audits:

1. physical_state21_original_centre_profile
2. physical_four_marker_original_source_centre_exit

The public definition OriginalCentreProfile e N v names these four exact triples at the SAME indices v,v+1,v+2:

| Row | Left | Middle | Right |
| --- | --- | --- | --- |
| e | 17 | 14 | 17 |
| h = nextColumns e N | 15 | 10 | 15 |
| k = nextColumns h N | 11 | 2 | 11 |
| m = nextColumns k N | 2 | 6 | 2 |

The first theorem assumes Admissible N e, the three actual zero terminal carries for e,h,k, globally low m, State21Ports e N v, N=2*v+3, 和 the literal coupling e(v+1)+20=2*e(v). It concludes OriginalCentreProfile e N v.

The second theorem preserves every premise, every previous conclusion 和 the SAME first-exit witness v of physical_four_marker_source_exit_lift. It appends exactly:

L = 2*v+1 →
  OriginalCentreProfile e N v ∧
  q v = (if (v-1-j)%2 = 0 then 12 else 2).

The original source bound remains 2*v≤L because the sole predecessor theorem is SourceExitLift. No stronger bound or extra EvenCentre import is silently substituted. The source-centre equality is a condition on the retained witness, not an assertion that every witness lies at the original source centre.

## Actual centre equations

For any admissible row Q of width N=2*v+3 with carry Q v=0, put A=Q(v), C=Q(v+1). The actual carries are:

carry Q(v+1) = A/10,
carry Q(v+2) = (C+A/10)/10.

The reflected inlet at v is exactly carry Q(v+2). Therefore the actual outer high carry 和 next-row columns are:

high = (A+(C+A/10)/10)/10,
A' = A%10+(A+(C+A/10)/10)%10,
C' = 2*((C+A/10)%10).

The proof uses folded_carry_transition 和 folded_emission_no_overflow for the outer column. The centre formula directly reuses Foundation.odd_center_no_overflow at v+1. No carry is existentially chosen or detached from the common row.

The coupling excludes A=9. The accepted physical_state21_first_non_nine theorem, applied to the empty strip [v,v), gives A in {14,17,18}. This reuses the established label restriction.

- A=14 forces C=8. The next row has outer/middle 8/18. Its actual outer high carry is (8+(18+8/10)/10)/10=0, contradicting the required state-21 high carry 1.
- A=18 forces C=16. The successive outer/middle pairs are 17/14,15/10,11/2. The last outer coefficient 11 contradicts globally low m.
- A=17 forces C=14. The next three pairs are 15/10,11/2,2/6. Admissibility/symmetry of each SAME row supplies the right-hand coefficients, including m. Admissibility of m follows from the third zero terminal carry; no fourth nongrowth assumption is used.

## Pullback to the original source centre

Retain the literal q,g,e,h,k,m 和 the exact witness v from SourceExitLift. When L=2*v+1, the already established growth widths give W=2*v+2 和 N=2*v+3.

The retained g boundary has carry g(W-v)=0, hence carry g(v+2)=0. SourceExitLift also supplies carry g(v+1)=0 和 e(v)=g(v)+10. Symmetry at the actual even g middle pair gives g(v+1)=g(v).

The original column_equation at v+1, with these two literal zero carries, gives output g(v+1)=g(v). Reusing Foundation.even_center_overflow at v+1 then gives e(v+1)=2*g(v). This proves the required coupling e(v+1)+20=2*e(v) without adding a new numerical premise.

The generic profile gives e(v)=17, so the retained e(v)=g(v)+10 forces g(v)=7. The existing six-row SourceExitSupport reduces to:

- previous source phase 4: q(v)=3 or12;
- previous source phase 5: q(v)=2 or11.

Because v is the genuine original odd source middle, Admissible L q supplies q(v)%2=0. This removes 3 和11. The remaining literal source coefficient is12 for phase4 和2 for phase5, expressed by (v-1-j)%2 in the public conclusion.

## Novelty and limits

Bounded prior-work review by zero_gap_review found no duplicate profile theorem. The accepted EvenCentre endpoint concerns N=2*v+2; the earlier CentreExit odd-centre endpoint concerns N=2*v+1. This source concerns N=2*v+3 with an actual two-growth centre coupling. It reuses their imported physical label API 和 original Foundation centre APIs rather than adding a transition census.

No new graph/carry table, predecessor enumeration, seed search, concrete numeric control, converse or sharpness assertion is included. No actual196 membership or all-time conclusion follows from this conditional local result.

Proof-performance discipline: arithmetic omega appears only in small private Nat lemmas. The physical proofs use explicit actual row aliases, named carry facts, existing equations 和 closed numeral reductions. The generic partial checkpoint is bc21ec77; the complete source contains both endpoints with exactly two #print axioms commands, no sorry/admit/custom axiom/native_decide.

The physical theorem's old statement prefix was mechanically compared to 131e: only the theorem name changes before the final appended conjunction. The existing source conclusions are retained verbatim.
