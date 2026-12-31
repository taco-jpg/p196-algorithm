# Isolated preservation suffix boundary tests

This control branch selects exactly the 32 new `SuffixTests` in `isolated/suffix32/test_fixed_suffix.py`. The fixture runner authenticates all 11 selected source files before and after execution, derives the exact test-method domain from the selected source, and preserves complete actual outcomes and logs.

The selected helper extends the existing preservation batch with the accepted 840-file addition and the separate 240-to-248 documentation metadata transition. The tests use synthetic records only. Production input, production DATA, current ownership and execution grants remain unbound; a synthetic pass cannot satisfy a production same-job gate.

All historical 94-case and 43-case sources and original-artifact recovery readers remain preserved at their existing paths. They are not invoked by this selection. The original 43-case archive and its recovery have already been acquired; this workflow makes no original artifact or job-log request.

The workflow has read-only repository permissions, checks out its exact immutable commit, authenticates the runner and fixture manifest before executing Python, retains the existing 900-second child bound and 4 GiB address-space bound, and uploads complete success or failure evidence. It performs no Lean invocation, mathematical research, repository publication, or main update.

The original P196 conjecture remains unresolved. No production or native acceptance follows from this diagnostic.
