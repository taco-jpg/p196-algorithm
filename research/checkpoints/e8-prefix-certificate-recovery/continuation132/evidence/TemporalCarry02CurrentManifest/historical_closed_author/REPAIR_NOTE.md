# TemporalCarry repair02

The four public statements are unchanged. The current source is uncompiled.

## Original failure

The saved original native attempt failed at strict-build-2 in EightBulkNineIntervalTemporalCarry. The complete diagnostic has two margin-proof failures at lines 166 and 171 and a missing Decidable instance at line 289. The original log is already consumed; this unit reads only its separately saved complete diagnostic. No original artifact, compiler, proof checker, native runner, or accepted proof was invoked.

## Actual row and terminal scan

Both accepted private recurrence suppliers require j < Q.length. They do not require j+1 < Q.length. The public premises give i ≤ n and r+n < width. Therefore r+i ≤ r+n < width, so j=8+r+i is strictly inside the SAME phase-five full row. At i=n, if r+n=width-1, the scan at j+1 is the row's terminal scan. This is within the existing definitions of lowAt and highAt and the already proved private recurrence.

The repair names Q as fullRow k R 5 at both applications. The shared source_index proof uses only the existing width identity, hi and hmargin, with direct Nat order lemmas. There is no stronger width premise, removed endpoint, projected carry, or new occurrence assumption.

## Finite witness

The literal Q0, Q1, Z and T and their complete Accept assertions remain exact. The proof first reduces the local lets and unfolds Accept and bounded. Ordinary decide then receives explicit finite-list membership predicates, Boolean guards, list equalities, and natural equalities. The saved independent three-edge substitution is reused and checked against the same complete words and frames. No positive-return witness is asserted.

## Preserved interfaces

All 12 declaration headers, the four public types, all four print directives, all imports, and all options are exact. Ten complete declarations are unchanged. The three private scalar theorems used by AllParameters remain exact. All 103 required accepted records are copied field for field from the admitted Native9-derived625 context: 100 original records and three accepted Native9 records. ExactProfile remains the same source provider; its possible successful native-prefix admission is reserved to root.

The AllParameters source contains the same unbound-row call pattern but was unreached. It is preserved as history in this unit and is not labeled failed or repaired here.

## Exact derivation

Two disjoint source regions are changed. EXACT_SOURCE_INVERSE.json contains both old and new complete texts and sequential UTF-16 offsets; forward and reverse application restore the full sources exactly. Source performance and Lean acceptance are not claimed.
