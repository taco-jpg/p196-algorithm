# Original W23 assignment to Boolean prefix tables

Status: SOURCE-COMPLETE DRAFT; module 和 physical-profile dependency compiler-pending. Parent owns the hosted gate 和 remote publication. No local compiler, graph computation, table census, producer edit, or solver was invoked.

## Mathematical contract

Namespace: W20ScalarT240.PrefixWindowTable.

coefficientId t j = 23*t+j is the original semantic coefficient coordinate. coefficientId_injective proves that equality of IDs, with both columns<23, forces the same row 和 column. coefficientId_lt5520 proves the expected bound for t<240,j<23. Both use ordinary omega, with no finite enumeration.

AssignmentAgrees rows assignment requires assignment(23*t+j)=rows[t][j] for every actual t<240 和 j<23. This is an explicit semantic-value contract, not a theorem about a binary decoder.

tupleMatchesB checks exact tuple length 和 every observed coefficient equality. tableSupportB is a Boolean disjunction over the supplied tuple table. tableSupportB_of_mem proves support from one actual member of matching length 和 matching coordinate values.

caps_profile_tableB consumes original capsB23 rows=true, AssignmentAgrees, actual t<240, 和45<=t%80<=53. The pending physical profile provides the actual prefix membership. Existing caps_head_data gives row length23; standard take lemmas preserve each observed coefficient.

caps_all_profile_tablesB combines the necessary relations over all240 original row indices. Its guard selects rows45..53,125..133,205..213. Only table/arity selection uses t%80. coefficientId retains full t.

## Source binding 和 limits

Frozen owner4363 csp.js allocates ALL X rows before U,V,C,H or constants. Its allocator visits coefficients in increasing order, giving X[t][j]=23*t+j at width23. export-cdcl.js copies P.X directly into model.X.

Pinned producer commit: 06d4cba1bd13d032cd013ca16c4a0a163698397e.
Paths under research/checkpoints/4363-w20-t240:
- csp.js Git blob ec1811adda888d0f2542803305cd5d14826c1fdc.
- export-cdcl.js Git blob db237701916f51458a6fc89ee739286da84d77bc.
- cdcl_encoding.py Git blob efe019c9f71392362bc21d1d38b16eda6998eea8.

No theorem here proves Python/JavaScript serialization, SAT-bit allocation, constant/alias handling, blockers, emitted CNF correctness, or satisfaction by an arbitrary SAT model. Binary/CNF correctness remains a separate obligation.

## Pending dependency

Profile checkpoint:c6e4d493b49dbc8f02ab025ea6f0cbed79ab8b69.
Application blob:bf20f7d760f20c5418aa5a15b9a352151640413a.
No-width wrapper blob:92766038559d27947c55085b046735dd7fbc7548.
Remote directory:research/checkpoints/494839-w20-prefix-profile/profile/P196/W20ScalarT240/.
These sources remain .lean.txt in that checkpoint; no pending result is described as verified.

The three table-support theorem bodies received independent source-only semantic review at initial SHA b89a9edec1e5404d4865c5cb9c016c3aa150ce277a41a4f4e3ca4c86b8071bb6. The final source adds only the two requested coordinate arithmetic lemmas 和 their axiom-print commands.

Coordination:https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8026782517.
Owner4363 retains optional-cut emission 和 constructor continuation. Runtime owns the separate paired-end tuple-conditioned row-support binder.

