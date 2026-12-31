# Exact historical 494839 control-schema repair

This packet handles only the 63 original unsupported manifest paths observed at
commit `65521c1032c7b0bd1d9aafb038c76923264d5cab` in run `52826040458`.
It does not change original manifests, source files, historical statuses,
provider objects, the catalog partition, or any mandatory native gate.

## Install these three exact files

- `tools/audit_native494839_control_manifests.py`
- `tools/native494839_control_bindings.json`
- `tools/test_audit_native494839_control_manifests.py`

The map and report bind their exact source identities. The helper pins the
binding table internally. The table recognizes 63 paths and 25 distinct bodies;
it is not a directory or schema wildcard exemption.

## Dispatcher integration

Root owns the dispatcher edit. Add the new inspector alongside the existing
strict schema handlers and before generic fallback:

```python
from audit_native494839_control_manifests import inspect as inspect_native494839_controls
```

The call uses the existing callback contract:

```python
inspect_native494839_controls(name, value, rows, check=check, root=ROOT)
```

Keep the original handlers, generic checks and failure counter unchanged.
The inspector returns `None` only for unlisted paths. A recognized mismatch
returns `needs-schema-review`, so it remains blocking in the existing chain.

## What is actually checked

The native-control validator preserves every original status and validates
declared source/provider identities, transport metadata, counts and import
closure. It reuses the existing Native43 metadata validator for the three
identical old bodies. Sixty-nine actual source bodies were retrieved and
hashed during author work; their 222 declared import occurrences all match.
Other source/provider/runtime fingerprints remain explicit historical metadata.

The source-only packet requires both retained sources and its 13 endpoint
metadata correspondences. Preparation records preserve canonical empty-file
references; the initial positive-length-only defect and its actual 794/2
author result are retained.

The publication validator requires all 239 original stored files plus the
1112 exact original ZIP members, including 882 archive-only members. Its
repository-path/index correspondence was checked from actual immutable trees.
The ZIP and provider objects were not acquired or executed during author work.

## Actual execution still required

The V8 author checker passed all 800 checks. This is not Python execution or
a whole maintenance PASS. The fourteen Python regression methods must run
against the retained complete checkout before native entry:

```sh
python3 tools/test_audit_native494839_control_manifests.py
```

The mandatory tooling and complete checkpoint-audit gates must also run
normally. Missing original custody or any failing fixture remains blocking.
No accepted-provider rebuild, replay, download, activation or ref change is
part of this packet.

## Reproduce the V8 author result

The complete input descriptor embeds the selected source, tests, binding table,
original Native43/lexer code, original publication index, actual original tree
responses and all exact source/control locators. Materialize only its
`original_manifest_bodies` and `retained_source_bodies` as UTF-8 strings keyed by
Git blob. These are 94 already published text objects, not provider binaries.
Evaluate `author_check.js` as a function body and call the returned async
function with `(inputs, bodies)`. The hash-library source and lexical counterpart
are embedded in the input. No graph or Lean proof is executed by this checker.

The original defective helper/test/checker/input/result and the exact inverse
repair are retained separately. The selected source remains unexecuted Python
until the required CI checks actually pass.
