# Reproduce the source/metadata checks

Read the complete UTF-8 input JSON from Git blob 20705f76c172e535f3bf28c208e3328c7c2d5fae.
Read the complete JavaScript checker from Git blob 964d99835895d549362cf7eda4b377b2fe43abfe.
Evaluate the checker as a function with its sole argument I equal to the parsed input object.
The result is compared as complete JSON with Git blob 6f2d00b9c3f41ddec8693f5736217e2fc5c604d0.

The executed result has191 comparisons,191 passed,0 failed.
This script checks exact source/audit/contract/provider/graph identities and joins.
It does not invoke Lean, evaluate the new kernel lookup, regenerate the original
forward set, calculate an orbit, fetch an object, or modify any repository ref.
The12 source assessments are separate recorded human-readable proof checks,
not compiler output or an independent source peer.
