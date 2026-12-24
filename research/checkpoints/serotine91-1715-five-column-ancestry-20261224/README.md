# Five-column neighboring ancestry continuation

Status: computational closure plus complete excluded rank-certificate Lean source; native acceptance and actual-orbit transport are pending.

Only the17 roots171510e(e=1..9) and171511e(e=4..11) were explored. The570 prior incoming fifth rows supplied every first query. All884 new five-column queries reused existing4-column rows; zero new4-column queries and zero orbit steps occurred. The bounded depth10 graph has901 expanded nodes,1007 seen,106 depth boundaries, no processed short-width boundary. It is incomplete for9 roots.

Eight roots have CLOSED ACYCLIC computed graphs:171510e for e1..5 and171511e for e9..11. Their union has194 nodes, every minimum admissible target width at least7. The first root has computed rank4; the other7 have rank5. These are NOT yet physical orbit exclusions. The remaining9 roots must not be discarded.

The Lean source reuses EXISTING SevenColumn.prefixPredecessors and SevenColumn.Certificate rank machinery from P196.Agent104P620Witness.PrefixInverse/PrefixCertificate. Every certificate row is checked against the ENTIRE existing executable predecessor relation, not merely the saved edges. Four pending endpoints check all rows, the8 initial roots, the sharper first-root bound, and all stored short-width conflicts. Existing ActualPrefix.actual_longCompatible supplies a promising physical bridge; no generic inverse proof will be duplicated. Original accepted source/object/replay receipts for these older APIs must be located before native consumption.

Graph format is lossless: fixed5 base19 code, each node[id,depth,minimumWidth,rows], each row[sourceId,growth,low6bits,back6bits]. Digits decode most-significant base19 position first; bit i is the ith carry. Queue entries[id,depth]. Root reports and all boundaries are retained. Graph encode/decode equality passed once. Reuse b3a359f5 four-prefix data and decee8245 fifth inputs; continue the saved queue instead of reconstructing or rerunning it.

Next proof obligation: bind actual canonical predecessors to existing ActualPrefix and the checked rank table, including width reflection at every row; then derive the finite ancestry bounds and exact actual196 consumer. No all-time conclusion is claimed here. No main, workflow, branch ref, or native process was changed.
