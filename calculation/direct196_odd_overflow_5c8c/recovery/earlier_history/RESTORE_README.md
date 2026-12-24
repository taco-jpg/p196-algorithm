# Exact earlier-history import recovery

Status: source complete; the10 new Python integrity fixtures are not yet executed.
The local process probe was rejected before process creation. No Lean, Lake,
official checker, full verifier, archive intake, CI or ref operation ran here.

The fixed plan is `X07_reuse_plan.json` SHA256
`dcf356cd949628907085119795bf68a69d9f714f405dd7b441a6003913ac6623`.
It binds125 modules and375 source/object/trace files to one exact original
accepted-base archive. The plan's original184 report/manifest/native-key
provenance remains distinct from the older archive's storage identity.

## Preconditions and entry point

All125 current source files must already be present at their pinned bytes.
Root separately owns activation of the24 previously absent source blobs.
The current original native ledger must already contain all125 exact keys.
Supply its exact SHA256 from existing accepted provenance; the restorer never
imports, constructs, replaces or repairs a ledger entry.

Run the small fixture suite from the candidate checkout with:

```sh
python3 calculation/direct196_odd_overflow_5c8c/recovery/earlier_history/test_restore_x07_dependencies.py
```

The execution job can use an already authenticated local archive:

```sh
python3 calculation/direct196_odd_overflow_5c8c/recovery/earlier_history/restore_x07_dependencies.py \
  --root . \
  --archive /path/to/original-accepted-base.zip \
  --current-ledger-sha256 "$P196_CURRENT_ORIGINAL_LEDGER_SHA256" \
  --receipt /path/to/new-original125-restore-receipt.json
```

Or replace `--archive` with `--download-cache /path/to/private-cache`.
This performs one bounded HTTPS GET of exact Git blob
`6e2742d6c19d72773e4ecda4159e8d53a9b77c3d`; ordinary TLS verification remains on.
The exact55,507,283-byte archive is streamed and authenticated by both its
original SHA256 and Git blob identity. No workflow is included or activated.

## Preserved trust boundary

The unchanged protected verifier is parsed as data. Only its original
`replay_key` function AST is loaded, following the already reviewed scoped
key-reader pattern. Its top-level gate is never imported or executed.
The current pinned toolchain, parser, Lake configuration and manifest are
checked; an alternate Lake configuration is rejected.

Every archived selected member is streamed, size/hash checked, and staged.
Source members are authenticated but never installed. All125 staged native
keys must match the pinned original keys and current original ledger.
Conflicting existing object/trace files fail before installation. Missing
files alone are published atomically without replacing a racing destination.
All250 final payloads and keys are rechecked, as are exact before/after
source/protected/ledger snapshots. The original ledger is never written.

A failed or interrupted attempt may retain only already authenticated
original object/trace bytes. Such a partial receipt is not success or new
proof acceptance. A repeated completed restoration skips identical files.

The10 synthetic fixtures cover source presence, immutable inputs, missing/
conflicting ledger keys, archive/member integrity, changed native keys,
destination conflicts/symlinks, a source-change race and bounded download.
They invoke no Lean and create no production acceptance. See
`restore_source_packet.json` for exact source pins and observed test status.
