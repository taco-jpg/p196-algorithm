# Exact [11,14,1] source checkpoint

Source/audit pair: abc384d5dc7a2051b1069f44ef29a090791cc343. Full1, nine explicit callers. Author static review:43 checks passed, zero failed. The source imports only Foundation and accepted Actual196OuterOneGlobal. Native compilation, replay and full-statement audit have not run. No accepted theorem is reexecuted by this checkpoint.

The actual source and expanded imported audit are under sources/. FULL_API.json preserves the exact statement and application. ARGUMENT.md records every predecessor, clock and carry correlation. REUSE.json credits the existing utilities; AUTHOR_INPUTS.json and check_source.js preserve the executed static review. Run node reproduce.cjs to reproduce the static checks. The original scalar code, exact eight-cell inputs and saved result are preserved separately; the default reproduction does not rerun that diagnostic.

Independent source/API review is assigned to /root/earlier_witness_source. Current frozen native4 scope is unchanged. P196 remains UNDECIDED. The failed host executor was not probed; eventual native verification uses the reviewed pinned Lean4.19/noMathlib route with no sorry, admit, custom axioms or native_decide.
