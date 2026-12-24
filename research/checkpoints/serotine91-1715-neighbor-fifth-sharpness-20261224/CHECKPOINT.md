# Three ordinary sharpness controls

Status: complete excluded Lean source; not compiled or accepted.

The three authored symmetric source words are
`[10,6,9,k-9,9,18,9,k-9,9,6,10]`, with k restricted to the three literals 10, 11, and 14. The source digits are `[9,6,9,k-9,9,9,0,0,0,0,1]` in little-endian order. A single recorded computation evaluated exactly these three pairs:

| k | positive source | actual successor | fifth coefficient |
| --- | --- | --- | --- |
| 10 | 10000991969 | 106920891970 | 11 |
| 11 | 10000992969 | 106930892970 | 12 |
| 14 | 10000995969 | 106960895970 | 15 |

Each source has width 11 and each successor width 12. The complete successor paired word is `[1,7,15,k,k+1,8,8,k+1,k,15,7,1]`. Thus these literal certificates, once compiled and audited, demonstrate equality in the incoming upper bound `C4 <= k+1`.

The three theorem statements retain the exact positive source, the equation between its reverse-and-add step and the literal successor, canonical digit functions for both, the full source and successor paired words, the actual terminal carry, and the fifth coefficient. The imported audit expands every digit function to its literal decimal-extraction lambda. The private canonical helper is copied from the already accepted Foundation-only literal certificate. Every closed arithmetic obligation uses ordinary `decide`.

The numbers are ordinary controls. No theorem claims that any of them occurs in the orbit starting at 196, that they are first-hit examples, or that P196 is resolved.

The actual source, complete audit, one-run computation, producer, and machine-readable full intended types are preserved here. All sources remain outside the verified Lean tree. No workflow, ref, or native action was performed.

The independent review of the incoming four-endpoint bound is also retained. Its only identified issue was 35 unused proof binder names in the imported audit; parent c3da6913 corrected those names without changing the proof source or claim types.
