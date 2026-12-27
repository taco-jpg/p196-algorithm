# Older histories of the two displayed odd-gap11 pump words

All six whole-word inverse computations are complete. The largest intermediate frontier has four paths; no cap was reached.

|Complete word|Width|Neutral predecessors|Growing predecessors|
|---|---:|---:|---:|
|oldest17|42|0|0|
|oldest27|62|1|0|
|prior27, the sole neutral predecessor|62|0|0|

The m17 growing branch dies at column3 and its neutral branch fails at its actual centre. The sole m27 predecessor has no predecessor: its neutral branch dies at column10 and its growing branch at column1. Column indices are zero-based.

BOddGapElevenOlderPump/full3 contains all six exact finite computations and two semantic exclusions using the source-reviewed whole-history completeness bridge. The semantic statements preserve the supplied complete physical words, widths and row order. They cover every admissible representative with these columns, not just the initially displayed numerical seeds. They do not assert the sole m27 predecessor maps to the particular chosen numeric seed.

Status: computations complete; Lean source and full3 audit UNCOMPILED. Their new completeness dependency also awaits native verification. No sorry, admit, custom axiom or native_decide is used.

Both words share prefix[10,3,9,2,8,7,3,8,4,0,1]. A separately assigned uniform two-older-row product test found this prefix impossible for all four growth pairs. Issue_frontier is formalizing that result and its attachment to the displayed pump. That separate argument is not assumed here. Other nine-row survivors remain; neither result settles P196.

This checkpoint contains actual source, all input words, complete inverse output lists, every layer count, exact provenance and the reproducible JavaScript checker. No graph-wide search or accepted forward proof was repeated. The checker also preserves partial states if a future run reaches its cap; this run did not. Continue with the uniform prefix obstruction and its independent peer/native gates.
