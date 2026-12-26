# Reproduce the saved static review

Run `node reproduce.cjs` from this directory. The script reads only the complete saved UTF-8 text inputs, checks their hashes, reproduces the independent static result 和 native-format report contract, 和 compares the exact saved report. It performs no network request, Lean/native execution, scalar diagnostic, binary read, original endpoint request, production intake or ref action.

`FIRST_CHECK_RESULTS.json` 和 `check_source.initial.js` preserve the initial 254 PASS / 2 FAIL reviewer result. `CHECKER_CORRECTIONS.json` contains the two exact metadata-interpretation amendments. The candidate source 和 audit are unchanged.
