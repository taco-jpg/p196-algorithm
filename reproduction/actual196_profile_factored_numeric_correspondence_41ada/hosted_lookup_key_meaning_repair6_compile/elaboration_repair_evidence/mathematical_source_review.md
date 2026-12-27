# Repair3 route matcher normalization

The genuine repair2 compiler log reports one type mismatch at line 126. Its helper conclusion exposes a match on the symbolic target-applications list (the diagnostic also displays the helper's proof-dependent matcher parameter). The endpoint goal presents that selection through `lookupKey` applied to the route constructor.

The one proof-body edit is `simpa only [lookupKey] using (...)`. It explicitly normalizes the route-constructor equation before comparing the helper conclusion with the goal. The abstract singleton helper, its callback and the accepted `route_singleton_eq` argument remain unchanged. No concrete table definition is added to the simp set; all five local irreducibility attributes are byte-identical. The table remains a symbolic scrutinee.

The edit is a minimal elaboration repair proposal, not an observed successful compilation. The next separately authorized compile must establish whether Lean accepts the resulting matcher normalization. The original failed receipt, complete compiler diagnostic and error-derived axiom reports remain preserved and unaccepted.

All four public statements, 87 accepted imported pairs / 88-module target closure, two direct imports, 24 progress markers and strict 60-second / 8-GiB / one-thread / 262144-stack / fatal-warning limits remain unchanged. No compiler, decoder, old validator, runtime, original acquisition or proof operation occurred during preparation. P196 remains unresolved.
