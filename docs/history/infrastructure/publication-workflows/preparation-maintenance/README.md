# Frozen preparation maintenance

This directory preserves the original preparation-maintenance worker and its
review records as historical infrastructure. The retained workflow targets the
old candidate `db9b1cee88d24250c6ebe69032b199fc2f9cd119`; it is not an active
workflow for the current repository layout.

The [literal workflow](frozen-original/WORKFLOW.yml.txt) is stored outside
`.github/workflows`. Its original path was
`.github/workflows/p196-root797-preparation-maintenance.yml`. The matching
[worker](frozen-original/MAIN_PREPARATION_MAINTENANCE.py) and
[publication plan](frozen-original/PUBLICATION_PLAN.json) remain byte-for-byte
historical records. The [origin record](ORIGIN.json) binds both original path
contexts to the same retained workflow identity.

The original workflow selected a fixed candidate and performed its own
changed-only maintenance sequence. Its old candidate, owner context, worker
location and reported outcomes do not authorize a current invocation or establish
a full current build. Preserve any historical failure, interruption or limited
scope in the original records.

No manual successor is supplied here. A later current maintenance invocation
requires a separately reviewed current worker path, candidate, purpose, owner
binding and execution scope. Copying this workflow back into the active workflow
directory would not satisfy those requirements.

For current maintenance entry points, use the
[repository tools guide](../../../../../tools/README.md).
