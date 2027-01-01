# Palindromic-multiplier coalescent quotient obstruction

This is a scoped computational obstruction, **not** an existence theorem, a Lean/kernel proof, or an obstruction for arbitrary decimal reverse-and-add.

Let (P\in\{3,9,99\}) and let (W>0) be a palindrome in base ten. A folded row is eligible if its complete ordinary mirrored digit sums and true center agree with those of (PW) for at least one such pair. The representative integer and multiplier may change at every clock. Equal folded rows have equal reverse-and-add integers at the next clock; thus this is a broader condition than a literal palindromic quotient at each clock.

The exact local reader in `check.js` generates eligible folded words from the symmetric raw multiplication columns. For (P=b) the column is (bw_i); for (P=11b) it is (b(w_i+w_{i-1})). Multiplication carry bounds, possible one-digit overflow, the pending high digit, the actual ordinary pair count, and both true center parities are retained. The physical successor reader then uses both actual carry directions, actual F/G, the true terminal extra, and the actual one-step nonpalindrome test. No unconstrained truncation or finite input-width limit is used.

Starting from the exact union reader, take its safe preimage within the union four times:

| Horizon | reachable product subsets | minimized output-mask DFA |
|---|---:|---:|
| 0 | 51,359 | 30,999 |
| 1 | 20,352 | 14,688 |
| 2 | 69,403 | 59,665 |
| 3 | 163 | 86 |
| 4 | 134 | 1 (empty) |

Thus no all-time physical path can retain this particular representative property and avoid a palindrome. The multipliers 11 and 33 are **not** excluded by this result. The local representation classifier was separately compared with the direct literal palindrome-multiplier enumeration at 99,900 integers for each of the tested multiplier choices, with no discrepancy. The exact saved checker was independently fetched by the coordinator, SHA checked and replayed successfully under Node without a width cap. Any future extension must still retain the full physical terminal and original safety.

Run `node check.js`. Exact source blob: `33acb2cc5df47e0dcbfafa5241f0da1784d9d062`. The final witness is null.
