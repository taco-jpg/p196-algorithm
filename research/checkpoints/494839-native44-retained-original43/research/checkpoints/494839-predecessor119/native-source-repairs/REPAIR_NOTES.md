# Native6 source-only repair

Status: SOURCE_ONLY_REPAIR_NOT_INVOKED. Independent source review and the coordinated remaining-target native run are pending.

## WidthTwelve

The original native diagnostic rejects an explicit argument to the implicit theorem `List.take_length`. The correction first rewrites the concrete length goal with `hlen`, then applies `List.take_length` to that goal. The other two complete public proofs are unchanged.

## TwelveFourteenCut

The original final contradiction left a nested `List.take` unreduced and did not rewrite the known three-cell prefix into its membership hypothesis. The correction explicitly simplifies with `List.take_take`, then rewrites `hthree` into `hp` before reducing the two impossible literal list equalities. All ten private declarations and the actual phase45-to49 adapter are unchanged.

## Preservation

All 15 complete declaration types remain exact; 13 complete proof/definition bodies remain exact. The three exact text replacements have verified whole-source forward and inverse reconstructions. Imports, namespaces, proof limits and axiom-print commands are exact. Both original source texts, complete stdout/stderr and original execution records are retained together under `history/native-51898050315/`.

The original costs are 1.307777408999982 seconds and 0.7558903530000407 seconds, each with return code 1. Neither corrected source has been compiled. The two successful sibling objects remain owned by runtime custody and are outside this repair packet.
