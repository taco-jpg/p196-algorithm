# Same-witness integration of the accepted middle consumers

The three modules provide two related interfaces on the actual orbit of196: a necessary clock restriction for the one-cell case 和 a fixed-width middle contract retaining the actual predecessor. Their original hypotheses 和 quantifier order are preserved in `declarations.json`; the complete proof sources are unchanged.

## Clock restriction at width2m+9

`P196Research70.BDeltaOneClockResidue.actual196_delta_one_clock_mod_six` takes the original positive time `t`, a canonical digit row `d` for `orbit 196 t` at width `2*m+9`, the B prefix `ZeroGapB.target m 11`, full terminal carry1 from that current row, 和 `Palindrome (orbit 196 (t+1))`. Its conclusion is exactly `t % 6 = 5`.

The proof consumes researcher13's already accepted `actual196_delta_one_values` for the same `t`, `m` 和 `d`. The resulting exact value gives current-orbit residue8 modulo9. Existing all-time orbit residues 和 power periodicity reduce the conclusion to the original six-residue table. The theorem supplies a necessary phase condition under every displayed hypothesis. It excludes no surviving B family by itself. See the [exact clock source](sources/P196Research70/BDeltaOneClockResidue.lean.txt) 和 [original clock receipt](evidence/clock/receipt.json).

The clock theorem's carry1 concerns the transition from time`t` to time`t+1`. The middle-history carry0 below concerns the preceding transition from time`t-1` to time`t`. These are different transitions in the same orbit; integration must preserve their original time indices.

## MiddleHistory is the shared witness

`P196Research13.BMiddleActual.MiddleHistory t m c d` stores one digit function `source`. Its fields include canonicality of that same source at time`t-1`, full width `2*(m+4)+c`, zero terminal carry, the original source prefix, every full successor coefficient, both zero middle-boundary carries, the preserved middle width, 和 identification of the actual full-word coefficient interval with the column sums of the same source interval.

`padded_digit_join` takes an already supplied `h : MiddleHistory t m c d`. For every `i<c`, it identifies current digit `d(m+4+i)` with the zero-inlet carry-normalized output of the actual coefficient interval belonging to `h.source`. The proof reuses the accepted generic interval-digit theorem. It does not select another predecessor.

`padded_value_join` uses the same `h`. It proves that the current middle's width-c value equals the width-c source-middle value plus the width-c reflected value of that source middle. The zero right boundary removes the outgoing carry term; `h.same_middle_input` supplies the exact reflected-column correspondence. Leading zeroes remain part of the width-c reversal. No canonicality of the isolated middle is asserted. Both standalone joins permit arbitrary natural`c`, including0 when a corresponding history is supplied; positivity is an additional premise of the existential wrapper. See the [exact padded source](sources/P196Research70/BMiddlePaddedValue.lean.txt) 和 [original history structure](sources/dependencies/P196Research13/BMiddleActual.lean.txt).

`actual_B_padded_middle_contract` calls the existing researcher13 contract once, obtains one `h`, 和 proves both joins for that same witness. Its premises are positive time, `1≤c`, canonical current row at width `2*(m+4)+c`, 和 the original B prefix. The existential witness is shared by the digit 和 value conclusions.

## Arbitrary-width caller binding

`P196Research70.BFrontierMiddleAdapter.actual_B_frontier_middle_contract` accepts the caller's original parameters `t,L,m,d,e`, time bound `110≤t`, width bound `2*m+9≤L`, canonical current row, original B prefix, 和 canonical predecessor `e` at time`t-1` with full width`L`.

The conclusion retains `c := L-2*(m+4)`. Its arithmetic premises give `1≤c` 和 `L=2*(m+4)+c`. The proof invokes the accepted padded contract once. Canonical uniqueness then proves `h.source i=e i` for every `i<L`. Both middle joins continue to refer to that same `h.source`. Agreement is bounded by the full width; the conclusion does not assert equality of the two digit functions outside the represented integer.

The adapter imports only `BMiddlePaddedValue`. It is an interface for a caller that already has its displayed frontier data. It adds no EntryFrontier hypothesis, new first-hit classification, earlier-time exclusion, or global nonfull-B contradiction. Future caller composition must supply the original theorem premises without substituting a separately chosen inverse history. See the [exact frontier source](sources/P196Research70/BFrontierMiddleAdapter.lean.txt), [original complete-type harness](audits/original/P196Research70_BFrontierMiddleAdapter.lean.txt) 和 [original frontier receipt](evidence/frontier/receipt.json).

## Original dependency structure

The clock branch is `BDeltaOneFullWord` → `BDeltaOneExactValue` → `BDeltaOneClockResidue`, with the existing arithmetic/temporal residue branch also imported by clock. The middle branch combines `BMiddleProjection` 和 `BDeltaOneFullWord` in `BMiddleActual`; then `BMiddlePaddedValue` combines that witness with generic2 interval transport, 和 frontier binds the result to the caller's predecessor. ExactValue is a clock dependency; the padded proof does not import it.

The four researcher13 records retain their original module identities, source/object pairs 和 per-component acceptance. The separate generic2 subject candidate remains an existing preparation, with no new acceptance claimed here. `mapping-obligations.json` records the complete project import inventory so the owners can map these branches together without changing theorem namespaces or silently replacing accepted definitions.

## Verified scope 和 integration status

The packet preserves original compile/replay/imported-audit evidence. Earlier clock, padded 和 researcher13 harnesses queried axioms only; frontier also checked its complete expected type. All original recorded target axioms lie within `propext`, `Classical.choice` 和 `Quot.sound`. The current preparation verifies byte identities, exact declaration statements 和 dependency correspondence only. No old proof is recompiled or replayed, no canonical placement is invented, 和 P196 remains unresolved.
