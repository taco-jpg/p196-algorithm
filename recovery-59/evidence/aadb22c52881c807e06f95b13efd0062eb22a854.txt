# Recovering an exact original source or packet

The fixed interval is `ce08eb9466dc1d27410cab103b4538002ee421b9` to `ffc5798da67bd2817754cb6ee337d1e626c861bc`. Its complete ledger contains 210 stages, 211 ordered commits, 6,341 original path/version records and 40 before-version obligations.

## Select an exact original version

Find the original path in [ORIGINAL_VERSIONS.json](ORIGINAL_VERSIONS.json). Each version has the ordered tuple `[mode, type, Git blob, byte count]` and complete occurrences identifying stage, commit, side and change kind. Different before and after versions remain separate even when they used the same filename.

Find the matching version index in `route_metadata.routes[*].original_version_indexes` inside [SUBJECT_ROUTES.json](SUBJECT_ROUTES.json). Its typed tuple must agree with the ledger. The selected current path contains that exact body or names an existing exact current alias.

Inspect an immutable body with `git cat-file blob <recorded-blob>`. Verify the complete Git blob identity and byte count, and retain the recorded mode. A matching current alias establishes content identity; coherent original package restoration remains a separate obligation.

## Restore the original layout

Use a clean separate destination and the chosen original commit. An after occurrence uses that commit's original path. A before occurrence uses the exact predecessor recorded in the corresponding chronological stage summary. The physical integration must preserve the original endpoint ancestry alongside the current subject tree; the source resolver itself makes no claim that a proposed commit has already been adopted.

Git's ordinary archive facilities can extract a chosen original commit. Restore all required source modules, imported suppliers, audit drivers, configuration and relative-path dependencies under their original names. The descriptive subject filenames do not rewrite imports and do not by themselves form an executable replacement package.

Every required supplier must be bound to exact original bytes before any authorized reproduction. Do not reconstruct a missing supplier from a module name, a written theorem header or a later admission. Sources referenced by the status projection but outside this changed interval retain explicit original-supplier and current-path obligations.

## Reconstruct the expanded routing evidence

The complete expanded routing evidence has Git blob `bc1252cf924758bf57fabd5c3f68f0f661308c14`, 8,171,039 bytes and SHA256 `60ed0e8d85847bdd295f6740438608ff0f5d867384bb42a1ea9775e5d3f491d5`.

Its lossless physical representation uses two files. `SUBJECT_ROUTES.json` retains every expanded top-level field except the version rows inside `route_metadata`. `ORIGINAL_VERSIONS.json` retains the exact ordered source versions and occurrences. For each ledger version, select its unique route by `original_version_indexes`, then form the ordered fields `original_version_index`, `original_path`, `tuple`, `occurrences`, `query_index`, `current_path`, and `disposition`. Insert that ordered array under the `versions` key immediately before `qualification` in the route metadata. Serialize using two-space JSON indentation and a final newline.

The sealed pure expander `5380a5f330053cf855a44e25eaa6f8adba950a82` and result `cb4fb0ae38ced5b0ae1062620a7602b731122fa6` prove this complete byte inverse in 19,028 conditions. The representation removes duplicated occurrence text from the physical support pair without discarding any version, path, tuple, status or qualification.

## Keep original verification scope

[HISTORICAL_STATUS.json](HISTORICAL_STATUS.json) retains the complete source-specific original projections. The source, object, type and audit identities remain tied to the original recorded execution. Failed, blocked, uninvoked, unentered and source-only versions remain present when a distinct later source is accepted.

[SOURCE_REVIEW.json](SOURCE_REVIEW.json) retains the textual imports, namespace and declaration headers, audit commands, source status statements and relative links. These observations are not a compiler, parser or kernel verdict. A current canonical rename or import change requires separate complete supplier closure and the maintained current public verification.

The 19 English copies are reading aids. Their full originals, exact spans and whole inverses remain in [ENGLISH_PAIRS.json](ENGLISH_PAIRS.json); they never replace the original bodies.

## Public preservation and admission gates

The additive operation set and complete original history remain separate from actual native-tree verification, current manifest/schema/owner admission, generated inventory, final map/file limits and native acceptance. Historical workflows are preserved as evidence and are not selected as active controls.

Any future authorized verification must use the maintained current source/runtime controls, exact supplier and object identities, complete public types, ordered axiom reports and required official same-object replay. This packet provides no private session, cache restoration authority, new original endpoint request or ref publication authority.
