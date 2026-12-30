# Exact incoming obstruction for the eight-ancestor U18 family

## Lean-verified result

The new module `U18FamilyPreimage`, namespace `P196.Direct196Nongrowth.U18Preimage599`, proves three public theorems using the original folded transducer and original physical Step relation.

1. `no_next_six_prefix`: an admissible source of width at least12 cannot emit the first six paired coefficients `[1,4,12,14,15,15]` in its next physical row.
2. `no_physical_predecessor`: for EVERY natural n and EVERY folded word w, `not (Step w (family n))`, where the accepted family is `([1,4,12,14] ++ replicate (n+7) 15,none)`.
3. `actual196_ne_family`: for EVERY actual196 age t and EVERY n, `Fusion196.OrbitCuts.row t != family n`.

All three first native gates passed: strict compile5.277179340s, original official unchanged-object replay13.106592524s, full imported type/proof/axiom audit1.555900230s. The complete literal command receipts and logs are preserved. No admitted proof, custom axiom or native-decide dependency occurs. Only the usual propext, Classical.choice and Quot.sound axioms occur.

## Mechanism and significance

Six small finite rules are checked by Lean's kernel through ordinary decide. Both original starting overflow flags are included. After emitting1,4,12,14,15, the only remaining original state is (overflow1,low0,high1,delay0,startedtrue). That state cannot emit another15. The accepted actual_emit and actual_accepts theorems connect these rules to the original arithmetic; the new proof does not replace the transition relation or assume a selected carry history.

For the family application, its exact canonical folded width22+2*n forces its putative source to be wide enough for all six values to be genuine emissions. The proof therefore does not mistake an odd-overflow terminal extra coefficient for an ordinary transition output.

The established outgoing family has eight genuine ancestors before its U18 row and a first palindrome at15. This theorem identifies the exact limit of extending THAT specified chain backward: its initial row has no parent. It also proves that its all-future modulo99 alignment with suitable196 ages cannot establish actual196 membership.

This does NOT rule out the later word U_n=[11,7,18,12,4]++6^(n+7), nor assert that all its possible incoming histories are the accepted chain. Alternate ancestors must be considered. It is not a proof/disproof of P196, or a general finite-state impossibility.

## Additional computation — not established Lean results

The attached scripts and exact compressed JSON bodies preserve one bounded inverse-carry investigation for n=0,1,2 through ten incoming levels. The saved predecessor graph is reused for a non-BadWord filter; it is not recomputed for the filter. These enumerations suggest alternate deeper histories of U_n, so the no-parent result must not be promoted to a U_n exclusion. Exhaustiveness of these Python enumerations is NOT claimed as a Lean theorem.

The first filter encoded the exceptional BadWord head as10 instead of the original11. Its script and explanatory record are retained under attempts. The corrected filter reads the original FoldedDecimal.BadWord pattern with head11. No mathematical claim was accepted from the wrong filter. Exact raw hashes and lossless transport identities appear in COMPUTATIONAL_TRANSPORT.json; the original full outputs remain available after decompression.

The actual original Lean definition has two patterns: all full coefficients at most9, or head11 with every full coefficient0 or11. Further positive witnesses require their own Lean acceptance. This checkpoint does not upgrade any finite search count to an all-width theorem.

## Dependency and interruption recovery

All39 accepted imported objects (the original37 closure and two accepted family modules) were reused without compilation or replay. INVERSE_PROVIDER_BINDINGS.json records the identities and original acceptance. The exact original39 sources/objects remain recoverable from the original family packet83253aed and the current37-provider intersection4789a798; no second accepted-provider build is requested.

RESULT.json binds the final source, audit, exact decoded object and its gzip carrier, successful stage receipts and allowed-axiom inventory. The new code is kept in this research checkpoint outside the main verified source tree. P196 remains unresolved.
