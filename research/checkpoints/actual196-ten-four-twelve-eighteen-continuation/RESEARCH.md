# Residual SAME-q [10,4,12,18]

Root95 owns this continuation, separate from R134[10,13,3,9]. Exact code and issue searches were empty before claim in Issue505 comment8112003308.

Preliminary derivation: growing incoming fourth is at most17, so [10,4,12,18] has only local nongrowing prefix[5,2,6,9]. That row has local nongrowing inputs[2,11,2,9+5e], e<=1. Their next predecessors are[1,5,11,4] or[1,5,11,9] when e=0, and[1,5,11,6] when e=1. The [1,5,11,4] branch has only a leading-zero nongrowing input and no growing input; it should be excluded by actual admissibility. The other two branches remain and must not be deleted. Their entire computed local carry rows are preserved in LOCAL_DIAGNOSTIC.json.

No obstruction or actual-orbit theorem is claimed. A useful Lean continuation must retain all canonical clocks, widths, same-witness joins and remaining branches; the fifth-column approach used for the complementary R134 case does not immediately close these residuals. Actual Lean source is still being constructed. No accepted source or original was rerun.
