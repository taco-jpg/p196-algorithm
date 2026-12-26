# Same-word phase46 neutral-nine obstruction

Status: fixed complete Lean source, independent review pending, native verification pending. Accepted count remains 607. The full parent f93f producer has a completed independent source/API review; it is not natively accepted.

## Exact source and retained maps

The parent describes the same words
`Q43=6::2::0::H`, `Q44=12::4::1::A`, `Q45=8::7::5::P`,
`Q46=(14::10::O)++[14]`, and `Q47=12::6::T`.
It retains `A=aligned H 0 0`, the entire phase44 residual `P++[16]`,
`O=aligned P 0 1`, and `T=phase46TenResidual O`.
The new generic endpoint returns that entire trace unchanged.

The removed arm is the actual correlated row
`P.head4, P.tail.reverse1=1, O.head9, O.tail.reverse1=0, T.head0`.
The phase48 same-word supplier also gives the actual `T.tail.reverse1=0`.
Write the literal words `O=9::D` and `T=0::R`; no independent suffix is selected.

## Reused complete bridge

The full phase46 equation gives
`R=zipWith (+) (digits D 1++[4+exitCarry D 1]) (9::reverse(digits D.reverse 1))`.
The existing reviewed private theorem `shifted_nine_fourteen_bridge` in source86d has precisely this complete residual:
`ShiftedNinePrefix.word (14::D.reverse) 6=10::R.reverse`.

The actual `D.reverse1=0` is the source-zero premise of the accepted shifted-nine theorem after the literal leading14. Boundedness of the same R supplies boundedness of the complete output. The accepted theorem therefore gives the same `R.reverse1=1`, contrary to its actual outlet0. The 14/6 bridge remains a native-pending supplier, while ShiftedNinePrefix is an accepted607 dependency. Neither proof is reproduced.

The raw endpoint permits empty D or R and retains the whole map. It adds no nonempty premise. The generic physical argument obtains D and R only by decomposing the already nonempty actual O and T. Terminal16 and the full physical Q46 terminal14 remain in the returned producer.

## Remaining necessary rows

| H.head | H.tail reverse0 | A.head | A.reverse0 | P.head | P.tail reverse1 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 10 | 0 | 0 | 0 | 1 | 1 |
| 12 | 1 | 5 | 0 | 6 | 0 |
| 17 | 0 | 14 | 1 | 6 | 0 |

All carries are outlets of these literal suffixes. Both P4 rows are removed, and no other row is discarded. Actual T.head is4 and its following reverse-one outlet is1.

The original physical premises remain unchanged. The two wrappers preserve exactly the ten- and eleven-predicate parent results, respectively, before appending the surviving-port predicate. The result is necessary, not a realization statement or a whole-K2 exclusion.
