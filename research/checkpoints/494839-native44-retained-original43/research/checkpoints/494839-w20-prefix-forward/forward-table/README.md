# Boolean support for the saved forward prefix tables

Status: SOURCE-COMPLETE DRAFT; module 和 forward-profile dependency compiler-pending. Parent owns the hosted gate 和 publication. No compiler, finite source/carry check, domain census, encoder, producer modification, or solver was run.

Module:P196.W20ScalarT240.PrefixWindowForwardTable.
Namespace:W20ScalarT240.PrefixWindowTable.

## Reused contract

The source imports the unchanged AssignmentAgrees, coefficientId, tableSupportB, 和 tableSupportB_of_mem interface from PrefixWindowTable. The exact local input includes the parent's Bool.and_eq_true rewrite repair.

No coordinate definition or generic Boolean proof is copied. coefficientId remains23*t+j. The imported injectivity 和 upper-bound lemmas apply unchanged.

The old profileWidth supplies retained lengths4/3/2. New forwardTableB changes only the selected tuple relation to the existing forwardDomain. Neither the old profileDomain nor any forward literal list is changed or redefined.

## Endpoints

caps_forward_tableB states that original capsB23 rows=true 和 AssignmentAgrees imply forwardTableB assignment t=true for every actual t<240 satisfying45<=t%80<=53. It directly consumes caps_phase_forward_window at width23.

The actual row length23 和 standard take lemmas supply the matching tuple to tableSupportB_of_mem. The local length bound unfolds only the existing piecewise profileWidth 和 uses omega; no finite table is examined.

caps_all_forward_tablesB combines this over the240 actual row indices, with the original guard selecting all27 positions45..53,125..133,205..213. Full actual t remains in every semantic coefficient ID. Only the table/arity lookup uses t%80.

## Verification scope

This is necessary Boolean table satisfaction under an explicit actual-row assignment contract. It does not prove binary allocation, CNF emission, decoder correctness, propagation completeness, cap existence, or P196.

Input SHA256:
- PrefixWindowTable.lean:4ed10ce12c8d1c333be69f1c3ced18c692a52438f94e5a7ff9630de41f9a5935.
- PrefixWindowForward.lean:7cc1176d0fabc81bfc671b90a2ac09800d837ae1b5faa8c94f809a397417a777.
- PrefixWindowCaps.lean:e62378862d01e2cebc26ce0e2755ceb46a14cd5fe92c9046d5432ea64c72ed7f.

Coordination:https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8027126917.
The existing original-table Boolean binder remains separate 和 unchanged.

