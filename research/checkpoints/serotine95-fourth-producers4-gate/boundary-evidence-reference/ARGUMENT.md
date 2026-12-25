# Fixed Boundary evidence reference

The chunk-only Boundary reader already reconstructs the exact original ZIP and authenticates its full identity, all original members, receipts and selected object before restoration. The additional restorer then copied that same 54,681,896-byte original ZIP into the next native evidence. The five existing distinct raw ZIP inputs total 47,211,890 bytes, so that redundant new copy alone brings known raw nested ZIP inputs to 101,893,786 bytes before newly produced objects.

This patch changes exactly that one evidence-output site. For the fixed Boundary module and its fixed chunk-only storage schema, it writes a complete archive/provenance JSON containing the authentic archive and original-module intake descriptors, original run/artifact identity, exact acquisition provenance, reconstructed length/SHA and computed-only whole-ZIP identity. All immutable chunk and metadata locators remain available. The whole-ZIP Git blob is still explicitly absent.

All earlier reconstruction, hash, ZIP/member, source/object, original receipt and dependency checks are exact. All later selected original member writes and NativeGate operations are exact. The legacy else branch is the original raw-ZIP write. No source, audit, workflow, input, scope, limits or source-snapshot constant changed. The existing source snapshot remains c196d5490dce687e6aec215b09433d13973da474; no unnecessary snapshot-literal update is introduced.

This is an inactive preparation. Actual intake, root/peer controls and activation remain pending. Static source checks and remote readbacks are reported; Python execution, original byte intake and native proof execution were not performed. The final evidence archive size remains an observation for the future original run.
