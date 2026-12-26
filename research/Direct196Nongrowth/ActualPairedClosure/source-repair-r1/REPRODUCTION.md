# Actual20 source repair reproduction

Evaluate `verify_source_repair.js` as an expression and invoke its returned function with `(files, referenceFiles, H)`. `files` maps every relative filename in this packet to its complete UTF-8 body. `referenceFiles` maps each `audit.path` and `endpoints_file.path` in `REPAIR.json` to its complete body at immutable commit `18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e`. Evaluate `hash_utilities.js` and expose `{utf8, sha256, gitBlob}` as `H`.

Serialize the returned object using `JSON.stringify(result, null, 2) + "\n"`. The actual cloud-JavaScript replay reproduced `AUTHOR_SOURCE_CHECKS.json` byte for byte: 144 checks. This is source/data verification, not Lean verification. The twenty complete public theorem statements and full audits must still pass the native compile/replay/type-and-axiom gate.

The only edited source spans are the sixteen literal replacements recorded in `REPAIR.json`. The first two address actual diagnostics from run51985020796; the fourteen other outer-let fixes address the same unattempted source pattern. All original sources and the complete inverse are preserved. Existing accepted imports must be copied, not recompiled.
