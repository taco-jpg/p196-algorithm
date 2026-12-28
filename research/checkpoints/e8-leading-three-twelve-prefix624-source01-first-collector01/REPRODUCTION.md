# Leading3/12 FIRST source collector reproduction

Read the complete ordinary UTF-8 files listed in the author manifest. No original archive, producer job log, opaque binary, LOCAL commit, compiler or native runtime is needed.

The pure function in `evidence/STATIC_VERIFIER.js` accepts the parsed `evidence/STATIC_INPUTS.json`, a dictionary from each listed Git blob ID to its complete text, and the supplied SHA/Git-tree utility object. Evaluate the pinned hash utilities with `RootRecoveryUtilitiesSource` set to the complete SHA256 helper source; then call the verifier. It reconstructs both complete executables forward and backward, checks complete declaration/header spans, the unchanged archive body, producer terminal and workflow, canonical execution bindings, exact artifact order and complete expected source/type/dependency scope.

Whole candidate verification is separate: recompute every node in `CANDIDATE_TREE_INTENT.json`, compare each complete new node with a fresh ordinary Git tree response, require the sole fixed parent, and resolve the one runtime checkout leaf plus workflow. All changes must be listed additions. No source output or theorem acceptance follows from these checks.
