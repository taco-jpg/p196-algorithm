# Mixed-source nongrowth checkpoint

UNCOMPILED SOURCE ONLY. P196 unresolved. The saved complete Lean sources propose an exact arbitrary-width overflowing-to-small equivalence, including mixed low/high coefficients 和 neutral nine-runs. A maximal nine-run has both flanks at least ten, or is a singleton between zeroes. LocalGrammar gives the equivalent three-column condition. Existing reset-only 和 all-high results are reused.

`lean/P196/Direct196Nongrowth/LocalGrammar.lean` SHA256 1f9bd7630d87f2d7550c917816cf6ca18ea5fda49d9c60d24e723d607a9e3940 (3646 bytes)

`lean/P196/Direct196Nongrowth/MixedGrammar.lean` SHA256 bb2840e5d6edcbbf17595c29f3e20e4f201c83c6212aa95cfb92bad8c76e90e4 (4719 bytes)

`lean/P196/Direct196Nongrowth/NineRunNecessary.lean` SHA256 291ee6a4f21335e412476bed6992c40cde5fd329498b90b9eb969a75358f1975 (2174 bytes)

`lean/P196/Direct196Nongrowth/NineRunSufficient.lean` SHA256 b0e8cb302251445a94710c82f986a96a4f50da35ba085900ecf67bdc949d59b4 (2056 bytes)

Canonical.lean is still being written. Intended ordinary endpoint: after actual first overflow, Palindrome(orbit n 2) iff LocalSmallGrammar q L. This is a second-output statement; no first-hit premise is implied. Original step_palindrome_iff excludes a second overflowing palindrome because its required outer11 exceeds the intermediate outer bound10.

No new source has compiled or replayed. Root owns strict Lean4.19 compilation, official same-object replay, imported audits 和 canonical maintenance. Exact accepted dependency source/object/trace/ledger reuse is in progress; missing dependencies need compilation. Complete failed diagnostics will be preserved. No search or census was repeated.

Issue481/8041657541; Serotine researcher8. Researcher1 owns preceding nongrowth; researcher8 preceding overflow; researcher11 the exhaustive actual196 bridge. Original local baseline8328866c16ef48410394aebc579206c9d05c7f36. This additive checkpoint uses current main7249f86813d9ea1822f204f1fc1152342335431a. Temporary branch is for the concrete pending CI gate; main unchanged.
