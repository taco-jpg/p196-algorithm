# Recovering an original source or packet

This is a preservation resolver, not a runtime admission or a replacement proof environment. The fixed original interval is `946293d13b206b68d0f9e3d6433261df5ef61d57` to `ce08eb9466dc1d27410cab103b4538002ee421b9`.

## Choose exact bytes

Locate the original path and version in [ORIGINAL_VERSIONS.json](ORIGINAL_VERSIONS.json). Its tuple is ordered `[mode, type, Git blob, byte count]`; its occurrence records identify the original stage, commit, side and change kind. [SUBJECT_ROUTES.json](SUBJECT_ROUTES.json) gives the selected current path for the same tuple. Different before/after versions remain separate even when they used the same original filename.

A Git blob can be inspected with `git cat-file blob <recorded-blob>`. Check the complete byte count and Git blob identity. Retain the mode, including executable or symlink semantics where present. A current-path alias is an exact content identity, not a claim that the surrounding original package has already been restored.

## Restore a coherent original layout

Use a clean separate destination and the recorded original commit. For an after occurrence, inspect the path at that commit. For a before occurrence, inspect its sole chronological predecessor identified by the sealed stage ledger. The original endpoint is retained as a commit parent of the proposed physical intake, so original history remains reachable.

An original packet may be extracted from the chosen original commit with Git's ordinary archive facilities. Restore every required source, imported module, audit driver, configuration and relative-path dependency under its original name. The archived subject filenames deliberately improve navigation; they do not rewrite imports or pretend to be an executable replacement package.

The exact 176-stage ledger, 177 ordered commit providers, whole version proof and source/status review are pinned by the complete SOURCE packet. Reconstructing a chosen original hierarchy must agree with its recorded identities before any execution. No omitted supplier may be invented from a module name or a later status summary.

## Preserve status and verification distinctions

A historical successful source compilation does not automatically certify a renamed current module. A copied object, cache manifest, prepared selection, source-only peer review or incomplete original batch does not create a fresh proof invocation or official checker result. Failed, blocked, uninvoked and source-only versions remain distinct.

[HISTORICAL_STATUS.json](HISTORICAL_STATUS.json) retains source-specific qualifications and the original-record joins. [SOURCE_REVIEW.json](SOURCE_REVIEW.json) retains complete textual imports, declaration headers and audit commands. Those textual observations are not an independent parser or kernel verdict.

Any authorized future verification must use the maintained current public controls, exact source/runtime identities, complete supplier closure, full public types, ordered axiom reports and required official same-object replay. This preservation packet grants no private session, cache restoration authority, original-source retry, Actions artifact request or ref publication permission.

## Inverse and earlier cuts

Every original path/version is recoverable from the complete resolver, including all seventeen before-images. Earlier failed/source-only records remain immutable when a later distinct source is accepted. The English copies have complete literal source inverses; they are reading aids and never replace their originals.

The physical proposal is additive. Its actual native-tree checker separately verifies every added typed leaf, all selected current aliases, every changed directory's complete inverse, and all untouched root/subtree boundaries. The original history and this source resolver do not by themselves claim that the final public manifest fits its byte/path limits or that current native verification has passed.
