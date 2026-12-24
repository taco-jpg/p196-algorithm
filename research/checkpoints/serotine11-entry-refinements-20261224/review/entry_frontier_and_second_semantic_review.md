# Initial EntryFrontier and FourEntrySecond static review

Status: PASS for the exact sources recorded in the companion JSON. No compiler, official replay, or imported axiom audit was rerun.

The EntryFrontier review is bound to frozen source `verification/entryfrontier-attempt-001-source.lean.txt`, SHA256 `495944d719ff180ea5fd39f852198c858025803f05f42355b6cfb030c7a9a891`. Its subsequent NonfullB revision has a separate owner review; this record does not claim independent review of that delta.

EntryFrontier binds the actual incoming overflow to the same canonical start already retained in the full profiled run. Canonical uniqueness establishes both output width and every output column. In the two-addition branch, the incoming source is at `t-2`, later zero-carry sources are at `t-1` and `t`, and the R33 three-addition endpoint is exactly `t+1`. The exact SourceGuard retains calculated successor inlets; the AllowedPair projection remains necessary only. The four-addition branch preserves the checked outer and conditional prefix restrictions.

FourEntrySecond retains both incoming carries on one symmetric finite source. The second output reduces to `(q1+1)%10 + (q1+carry(L-2))/10`; the declared bounds imply the necessary six-value set. Width two is valid. The actual consumer obtains the comparison through the same predecessor/start binding and keeps the second-output bound explicit. No converse or occurrence claim is made.

Execution evidence remains with the module owners. This review makes no new compilation or kernel acceptance claim.
