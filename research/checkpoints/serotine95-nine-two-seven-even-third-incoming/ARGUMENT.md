# Generic even-third nine-two-seven incoming profile

Status: complete Lean source and literal imported audit; genuine review and native verification pending.

## Exact target

For a supplied canonical actual row of orbit196 at positive time k, width W>=4 and bits b,c, assume its first three column sums are

[9, 2+5b, 2+10(1-b)+4c].

The source concludes W>=5 and gives the SAME canonical actual predecessor at k-1, of unchanged width W, with prefix

[4, 11+2b, 5+5b+2c].

The predecessor is admissible and nongrowing. The complete all-column nextColumns equality is retained, not just the three displayed columns. Its low carries at0,1,2,3 are[0,0,1,b]; its reflected carries at W,W-1,W-2,W-3 are[0,1,b,1]. Width5 and width6 each force b=1.

## Derivation

If W=4, current reflection equates columns1 and2. No binary b,c satisfy 2+5b=2+10(1-b)+4c. Thus W>=5 before invoking the accepted canonical predecessor supplier.

The accepted growing-head9 helper forces predecessor head18. Its growing second output is at least8, whereas the current second column is2 or7. Hence the SAME predecessor is nongrowing. This argument uses the actual carry equations; it does not choose independent artificial ports.

The accepted first-cell and second-cell helpers force predecessor first4 and second11+2b. They leave low carries0,1 and reflected carries1,b at the next two boundaries. Only the third scalar differs from the older accepted +5c family:

| b | c | Current third y | Predecessor third x | Next low carry | Next reflected carry |
|---|---|---|---|---|---|
|0|0|12|5|0|1|
|0|1|16|7|0|1|
|1|0|2|10|1|1|
|1|1|6|12|1|1|

The new Lean scalar proves the complete bounded implication NgCell x 1 b (2+10*(1-b)+4*c) a z -> x=5+5*b+2*c and a=b and z=1. The four bit cases are discharged by omega. The separate once-only diagnostic checks304 bounded assignments,4 antecedents and0 failures; it is evidence for this new scalar only and is not Lean acceptance.

Nongrowth identifies the predecessor width with W. At W=5 the third predecessor column is central and equals twice its middle digit. Therefore5+5b+2c is even, forcing b=1. At W=6 both third carry boundaries are index3, so the already derived low carry b equals reflected carry1. These are constraints on the same canonical predecessor.

## Reuse and relation to P196

All eleven reusable declarations are byte-for-byte copies from the accepted NineTwoSeven source9dde8a3f. The saved partial original result450f accepts that module through compile/replay/audit; a later module's failure does not negate its accepted prefix. The original terminal and accepted proof were not reexecuted.

The existing public NineTwoSeven theorem has +5c and a particular fourth column. This theorem removes that fourth-column premise for the different +4c family; its generic interface cannot be obtained by applying the older public theorem.

The new family is exactly the nongrowing predecessor prefix supplied by the now-accepted EighteenFiveFourAffine theorem. The endpoint itself assumes a supplied actual row; it neither establishes occurrence nor closes all predecessor alternatives. Original196 Entry, First228 realization and P196 remain unresolved.
