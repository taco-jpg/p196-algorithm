# Delayed duplicate-block pump (seven genuine clocks)

**Scope:** A verified all-parameter finite transition, not a decimal Lychrel number or an infinite-time recurrence. The original folded reverse-and-add definitions are unchanged.

Let `W_k=P·L^k·S`, with
```
P = [10,0,7,9,14,6,7,5,5,2]
L = [1,2,0,3,0,7,3,9,4,6,7,5,5,2]
S = [1,1,9,8,5,1,4,9,3,2,0]
```
The original folded row has ordinary pairs `W_k ++ reverse W_k`, even center, and width `84+56k`. Its seven exact clocks are `G F F F F G F`; the final ordinary pairs are `[17,1] ++ replicate (39+28k) 0 ++ [1,17]`, even center, and width `86+56k`. The pump uses two 14-pair loops at base cuts 10 and 33, with literal complete carry/delay ports. Each of the eight rows has an ordinary pair sum >9 and !=11, providing the usual safety guard.

The source palindrome of pair sums can be realized by an actual duplicate block: split each mirrored pair using `min(q,9)` and `max(q-9,0)`, then repeat that decimal block twice. For k=0, the block is
```
907996755211985149320000000000000000050001
```
Literal independent decimal replay for k=0..8 checked all 72 nonpalindromic integer rows, the exact clock, and the duplicated final block `91·0^(40+28k)·8`. The all-parameter Lean endpoints certify the original folded transition, exact raw target shape, and the exact numerical duplicate identity: for any canonical realization of the penultimate row, the original `Lychrel196.step` is `(91*10^(41+28*k)+8)*(10^(43+28*k)+1)`.

## Verification

- Source `DelayedDuplicatePump.lean`: exact blob `61764c7543248965f98bbd720641fcb17881435b`.
- Native strict Lean 4.19.0 with warningsAsError and independent root strict replay plus official lean4checker v4.19.0: PASS17, exit0. Step0..6 use only propext; safe0..7 use propext/Quot.sound; sourceShape uses propext; targetShape uses propext/Quot.sound. No sorry/admit/native_decide or custom axioms.
- Numeric addendum [DelayedDuplicatePumpNumeric.lean](DelayedDuplicatePumpNumeric.lean), exact blob `846612479207f43e81e1b8d2c9d94cfadce9d1d4`: independent strict Lean 4.19.0 + official kernel replay PASS3 (`penultimate`, `fullRawValue`, `final_numeric`), only propext/Quot.sound. Uses the original `FoldedDecimal.step_eq_word_value`, no additional axioms.
- Imports unchanged [SingletonRelay](../centered-stock-relay/SingletonRelay.lean), with its [exact provider manifest](../multiwall-variable-recharge/manifest.json). Use the existing verified provider directory on LEAN_PATH.
- [Ancestry receipt](ancestry.json): exact two-sided delayed-duplication transducer, accepted witnesses, and a pump extracted from the already explored product. The cap on that discovery search does not imply global completeness; the explicit physical Lean proofs are independent of it.

The immediate-two-growth numeric duplicate reset obstruction does not cover this example because of the final F. The sparse output family has not been shown to return to the dense source family or any other growing safe recurrence. Long finite symbolic survival is not a Lychrel proof.
