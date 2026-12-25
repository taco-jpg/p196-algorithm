# Finite physical state-21 centre exit

Complete Lean source: 01ce71e70cd09dab227668c3253b01eb58025773 (7,896 bytes; 186 lines).
Module: P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21CentreExit.
Sole import: ZeroGapMarkerState21NineStrip, source0cc7a036dda6ec49aaf2334f5046138446a44c71.
Status: source-only; root independent review PASS; canonical compilation/replay/audit pending. Native/ref executions:0.

Ordered public audits:
1. physical_state21_first_non_nine_before_centre
2. physical_state21_centre_exit
3. physical_state21_odd_centre_exit_is_eighteen

Every theorem retains one admissible e, literal h=nextColumns e N, k=nextColumns h N, m=nextColumns k N, 和 three zero terminal carries. The starting-left bound2*u<=N is explicit. Six ports are not asserted to imply that bound.

The first theorem constructively selects v withu<=v,2*v<N,e v!=9, 和 all[u,v)9. It does not require low m. A private interval induction returns either all nines or the first non-nine. Setc=(N+1)/2. For evenN, transported state21 ports atc force the SAME carry atc=N-c to equal0 和1. For oddN, an all-nine interval includes centreN/2, contradicting Admissible middle-even. Quotient/subtraction/index Omega is isolated in small Nat helpers.

The second theorem adds globally low m, invokes the existing NineStrip exit endpoint, 和 retains all six ports throughout[u,v], all three successor-nine rows on[u,v), 和 e v in14/17/18.

The third specializes N=2*v+1. Admissibility excludes9 和17. If e v=14, equal reflected inlets0 give h v=8; the required high h carry1 then equals(8+0)/10=0. Hence e v=18. No census or finite table is added.

Prior-work check: accepted ZeroGapMarkerCentre source098c0489bfa9c7c5b1a9d36127313806b0f762fb exports first_low_marker_before_centre for original9,9,10,9 source with explicit11|value q L, concluding2*j+2<=L. The new theorem uses no divisibility premise, imports no oldCentre module, 和 repeats no modular argument.

No actual196 membership, all-time invariant, original-q starting-left bound, or P196 verdict is asserted. No proof placeholders remain. Official Lean acceptance is still required.

Separate authorized preventive variants for the earlier frozen State21 gate:
- NextColumn461de314dce4a4146e6821100432f2be61725c3f,7567bytes.
- SourceNeighbours5808d6c9e8c64bf4f4c779aa2fe6633d45d5de96,12082bytes.
Only theorem-local synthInstance.maxSize4096 lines were added before1/2 private finite theorem doc comments. Removing those lines recovers0f725049762ef8fdd8163906d9f15464d504d1b4/905e94aacbb5d93695dfc827d9ea48d8ac9517ca byte-for-byte. Public types/bodies/tables/imports/audits/global limits are unchanged. These are source-only elaboration safeguards, no new mathematical credit.
