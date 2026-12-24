# Independent bounded-control review

Status: STATIC_SOURCE_AND_MANUAL_ARITHMETIC_REVIEW_ONLY. Search execution 和 Lean execution were not repeated. The supplied control remains computational evidence.

The six search contracts pass static inspection: complete symmetric words with even odd centers; canonical seed construction with leading digit3; full carry recursion 和 growth reflection at the new width; one ordinary trajectory; correct clock indices; actual digit/integer palindrome tests.

All eight exact additions 和 all nine digit/pair/carry tables agree. The accompanying JSON preserves every addition 和 an unequal reflected-digit witness for each time0..7. The final digits [7,9,9,7,9,3,3,9,7,9,9,7] are symmetric, giving the reported first palindrome at time8. The source clock00101000 is measured at times0..7; time8's outgoing carry1 is excluded correctly.

The initial fourth coefficient is16 和 its actual inward carry at index6 is1. The candidate concerns seed3999947710; it does not resolve the orbit of196.

The reported25 candidates equal1 at width8,10 at width9, 和14 at width10. Width10's free entry13 is fourteenth in the stated order. Widths11..15 were not visited. Rejection counts were not independently replayed.

The additional Lean scan applies ONLY to the pre-consolidation nine-endpoint draft identified by exact hashes in the JSON. All45 numeric table entries matched the saved search rows. All9 public endpoints had matching expected-type applications 和 axiom requests; all5 finite-row binders were named-applied. The Fin8 earlier-nonpalindrome table is lifted to every Nat t<8, including0. No obvious defect was found. This scan makes no claim about the later two-endpoint source or its added predecessor variant.
