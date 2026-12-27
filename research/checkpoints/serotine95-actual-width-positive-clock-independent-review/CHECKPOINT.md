# Actual width positive-clock bridge: independent source/API review

The exact paired source f3dfb39c5c8cc47b50a8d720da08278e9ef5b978 has one public theorem and five explicit callers. Existing Foundation numeric196_width_bounds and decimalLength_of_canonical are applied directly to the same orbit value. Equality of the two canonical widths turns the established upper inequality into 2*W <= k+7; W >= 4 therefore implies a positive clock.

The current review records 76 source/API checks, 30 report-contract checks and ten separate mathematical findings. Complete literal raw/trimmed types, source/audit pins and all actual input records are retained. Root's preliminary observation and R134's implementation are disclosed. The author package's 95 checks are attributed, not rerun or accumulated.

This report covers only the standalone bridge. The separate selected-growth consumer is outside its approval. The source is native pending; no Lean parser, compiler, accepted proof, scalar enumeration, original endpoint, binary read, intake or ref action was invoked. Current native selection is unchanged and P196 remains UNDECIDED.

Run `node reproduce_review.mjs` to reproduce only the saved independent static text/hash/API checks and complete report bytes.
