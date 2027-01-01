# Period-seven true-centered body families under a 34-clock calendar

The exact original arithmetic permits four nonuniform period-seven folded body/center cycles under the clock word `1010100101010010100010101010010010` (14 growths; the half-width gains one seven-cell tile per macro). Their phase-zero bodies are:

- `[12,12,8,8,8,12,12]`
- `[13,0,15,4,15,0,13]`
- `[5,18,3,14,3,18,5]`
- `[6,6,10,10,10,6,6]`

`T34CenteredSeven.lean` proves all original phase-local Walk/Terminal checks, body/center/tail links, and a physical transition for every repetition count conditional on an exact matching exterior Walk. Some phases have a low-only body: actual safety requires a high exterior there. **A compatible full exterior has not been found. This is not a decimal Lychrel seed or an existence proof.**

Verification: exact source blob `8201d3cf48150d7b68ac4d0d6e9a20b099067a6a`, independently compiled with Lean 4.19.0 and warnings as errors, and official kernel replay passed all five named endpoints. Axioms only `propext` and `Quot.sound`.

Dependency: [TernaryLowCenter](../robust-chiral-body-and-center/TernaryLowCenter.lean), exact blob `30e754cd5402e5f867de751d469811d7b6ac134a`. It imports the original physical FoldedTransducer Walk checker and existing center framework. For replay, stage those original dependencies and this module unchanged in the Lean import root, then run `LEAN_PATH=. lean T34CenteredSeven.lean`, with Lean 4.19.0; use the existing original-kernel checker workflow.
