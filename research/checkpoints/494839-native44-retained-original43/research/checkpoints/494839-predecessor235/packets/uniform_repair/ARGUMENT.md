# Uniform late-return arithmetic repair

Current source: 3dec6032a752c0a9f4f225a5ae0d5ceb0496afe5.

The official Lean4.19 executable compiled this source once, with exit0 and all six expected standard-axiom reports. The exact original result is 55cb9ded38f4bba2598a9ef5f134e212eecd3861. Its object is retained locally and losslessly as four immutable base64-gzip parts.

The two failed statements were phase78_second_cover and phase76_third_cover. The initial repair explicitly derived that each input quotient and input-plus-binary-carry quotient is at most1. That version still failed in the final omega calls; its complete original diagnostics are preserved. The current proof additionally splits each quotient into0 or1. This is a proof-local arithmetic refinement, with no additional assumptions.

All six public theorem types remain exact. The other four complete declarations, import Std, options and six print selectors are unchanged. The conclusions continue to express the same phase79 second cover, phase78 second cover, phase77 second cover, phase76 third cover, combined late-return cover and midrange chain.

The first local failed attempt and the successful changed-source attempt are distinct, consumed originals. Neither source was invoked twice. No accepted project import was recompiled, and no physical graph, mathematical query or original endpoint was replayed. Root owns the separate ThirdReturnAlgebra repair; its result is not part of this source's compilation.
