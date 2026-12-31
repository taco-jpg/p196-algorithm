# Eliminate the selected9913 first return arm

Status: SOURCE_ONLY_UNCOMPILED.

Both original first-arm patterns v18/u8 and v9/u9 are now covered. The608 new bounded forward assignments have80 matching traces, all with terminal [5,12,11,4,X] fifth X>=11. The existing ReturnHistory carries X<=10 from the accepted ZeroQ obstruction. The actual proof uses each SAME full pointwise map with its actual reflected fifth carry. It removes the entire first return arm, preserving the full supplied FifthCorrelatedReturnHistory and its selected51215 predecessor records. No new caller premise is introduced.

M193's1824 assignments for the51215 patterns are referenced directly at blob310f86415c7a82488371436b6137f6b0e4f4c350; they were not reenumerated. Private image/extension helpers are reused. A separate76-row1093 forward computation and its Lean equalities are saved as supplemental work; they are not needed by this proof.

No inverse, host or native invocation. The other two return arms remain M193's scope. Compilation, kernel checking and independent peer remain pending; P196 is unresolved.
