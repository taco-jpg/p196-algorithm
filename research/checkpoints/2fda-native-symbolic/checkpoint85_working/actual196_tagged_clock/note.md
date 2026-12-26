# Actual196AZeroTaggedClock

## Result and status

The authored Lean source gives a necessary condition for the actual decimal196 orbit. For a canonical row at time t >= 113 with the existing A0 target prefix, m >= 1 and width L >= 2m+9, it retains the same four preceding canonical rows, full addition links, the fourth row's initial16, its m+2 nines, all prior low and reflected carry ports, and its return16.

The source selects the six earlier rows from EarlierClock and applies EarlierInverse to that exact chosen oldest row. The resulting nine-row history has one common tag. Tag1 is incompatible with every positive A0 gap; tag2 requires m <= 4; tag0 remains. The existing m <= 6 theorem is reused unchanged.

This is source-only. Independent review, strict compilation, original-object replay and axiom auditing remain pending. No accepted proof was rebuilt and no gate was changed or invoked.

## Correlated inverse alternatives

| Tag | Seventh prefix | Eighth prefix | Ninth prefix | Eighth/ninth growth | New restriction |
|---|---|---|---|---|---|
| 0 | [4,9,15] | [2,4,17] | [1,2,8] | 0,0 | Retained |
| 1 | [4,9,15] | [13,5,9] | [6,12,14] | 1,0 | Excluded |
| 2 | [4,14,15] | [2,7,7] | [11,5,2] or [11,5,11] | 0,1 | m <= 4 |

EarlierInverse already established these exact alternatives. The new work tests their compatibility with the complete actual nine-run/return prefix. It does not claim that a surviving local alternative is globally realizable.

## Finite certificates and physical connection

The source contains135 closed kernel-decide certificates. Tag1 frontier sizes are1,1,2,4,0; tag2 sizes are1,1,4,6,6,26,35,22,0. Both have no terminal16 transition at their stopping column. Supplementary data compare a direct quotient/remainder transition with a separately written linear-balance transition for every certificate. Their logical input domains total1,313,280 assignments; impossible branches are pruned, so this is not an unpruned execution count.

The physical lift is essential. Every frame contains actual low and reflected carries of the same named rows. Growth retains the previous coefficient; nongrowth retains the current reflected coefficient. The overflow reverse-carry guard and ordinary nextColumns identity are imposed on those same rows.

Public physical_step_eq uses the literal oldest input x(i), followed by nine actual reverse-carry arguments, and returns exactly physicalFrame(i+1). It supports all three tags. Public joined_rows derives that interface from the same canonical witnesses in JoinedNine. A subsequent earlier row can therefore attach to the existing input without replacing it by an unrelated existential choice.

For tag1, positive m gives three initial nines followed by9 or16 at column4; neither transition exists. For tag2, m >= 5 gives seven initial nines followed by9 or16 at column8; neither exists.

## Reuse and remaining scope

Five private physical helpers and the lower six-row step proof body are explicitly attributed copies from SixClockGapBound. The local physical row record only relaxes its minimum width from13 to8. The old source and its m <= 6 theorem remain unchanged.

The closure contains141 modules:137 historical accepted inputs and4 pending sources, including this module, with233 project edges and5 Std edges. This is a source closure, not the global cap registry.

No individual m among1 through6 is excluded solely here: tag0 survives throughout, and tag2 survives through4. Root's separate tenth-row extension is outside this source. Neither eventual A0 avoidance nor the decimal196 palindrome conjecture is established.
