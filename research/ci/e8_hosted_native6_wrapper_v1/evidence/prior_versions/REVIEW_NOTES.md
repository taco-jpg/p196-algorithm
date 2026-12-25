# Hosted native6 preparation

Status: source-only preparation. No workflow/ref mutation, archive pack, intake restoration, compiler, checker, graph, or data query has run through these controls.

## Immutable controls

The wrapper calls the unchanged native gate `b9fc2db1...`, native intake `b00ded0...`, strict utility `3207a138...`, and native packer `44636170...`. It restores the previously built official compiler and checker from artifact17787232837; it does not build a runtime. The original installer and artifact-download helpers are copied byte for byte. The installer is imported and receives only its new owned deployment root.

The original 243 accepted modules remain inputs. The seven new targets and thirteen endpoints are exactly those in source plan `68ba3848...`. The original per-stage one-CPU, one-thread,8GiB address-space,1200CPU-second and1210-wall-second limits remain in b9fc/3207. The hosted batch additionally has a300-minute wall budget so a360-minute job retains time for transport and failure preservation. This does not promise that seven worst-case three-stage targets can all finish in that overall budget.

## Exact intake transport

The source inventory contains6227 regular files,902 directories and896024567 file bytes. There are1491 unique contents totaling150088023 bytes. The transport stores each unique content once, plus every original relative path, byte count, SHA256 and mode. Fresh restoration writes independent regular files; it does not share mutable hardlinks, rewrite receipts, or reinterpret source/object identities. Symlinks, path escapes and `.git` members are rejected. Timestamps, extended attributes and inode identity are not part of the intake's byte identity and are not claimed to be reproduced.

Packing streams and hashes all original inputs, all stored ZIP objects and the original inputs again. Fresh hosted restoration verifies the whole ZIP and manifest, all reconstructed bytes and exact original source-plan/map/receipt hashes. The wrapper then invokes the unchanged `b00.recovered` against the restored public-source checkout. Real Git metadata checks occur; no old proof compile or replay occurs. Fresh restoration and `b00.recovered` have not yet been exercised through this transport.

## Source and execution identity

The runtime artifact supplies the exact public source prerequisite `d788998ed6ac44d7ec5c3549ab48990e47ec417d`. Root will bind a new source commit/tree and a Gitv2 bundle with that sole prerequisite. The restored checkout must have the exact source-plan bytes and be clean.

At execution time, the wrapper derives a fresh native run ID from the real GitHub run ID, records actual runner paths, and writes the original native context schema. The separate job-provenance record retains GitHub identity. It never substitutes a GitHub publication commit for the frozen native proof-source identity.

The workflow is restricted to its isolated branch, uses a fixed concurrency group, checks the actual first run/attempt through GitHub, and refuses prior branch attempts. A future continuation must be separately frozen and reviewed. Tokens are supplied only to first-attempt metadata checks and original artifact metadata/locator access and are removed before any proof child. Redirected object storage receives no GitHub authorization. Transport exception text is sanitized to avoid exposing temporary download URLs.

## Preservation and pending bindings

Every new native gate stage and failure remains in its original history. The unchanged packer runs after a complete gate manifest exists, even when the gate failed. The workflow always attempts to upload raw gate/evidence files and separately records the actual returned artifact ID and digest. An incomplete upload or abrupt termination never counts as accepted preservation.

`wrapper_plan.draft.json` fails closed. Activation requires the reviewed content ZIP/manifest pins, root's exact source commit/tree/bundle, `binding_status=FROZEN_READY`, and the resulting plan hash in the workflow. The preview is not installed under `.github` and has not been activated. Root owns the final binding and activation.
