# Separate future-copy logging proposal

This is an observability proposal, not a repair of the original copy failure. The frozen controller `9edbaf5fe82bc67edf26b6324fb9e1f82bb1794a` and spec `eb2e8831a9ed8cdb8f0c3f05f1f6c59bbaf5c501` remain unchanged.

## Minimal control-flow change

The current `finish(error)` already writes the complete `artifact-bindings.json` on the failure path. It does not return or print those bytes. Preserve that exact file and return its serialized bytes after the successful write:

```python
raw = json_bytes(value)
new_file(self.out / self.spec["paths"]["final_binding"], raw)
return raw
```

In the existing unconditional finalization block, retain the returned bytes and invoke one bounded final-binding exporter:

```python
binding_raw = session.finish(error)
try:
    session.export_final_binding(binding_raw)
except BaseException:
    sys.stderr.write("Final custody retained; bounded console export incomplete.\n")
```

The exporter should use BEGIN/CHUNK/COMPLETE frames with the exact bytes, SHA256, Git blob identity, raw offsets and base64 chunks of at most16KiB. It must run on both success and failure. Reserve a fixed part of the existing console budget for this final record; do not enlarge the job or native limits. Enforce a small explicit final-binding size bound and the existing OS finalization deadline. If the bound or deadline is exceeded, preserve the complete file and report that the console copy is incomplete rather than claiming full recovery.

The existing `console_file` cannot simply be called unchanged after every failure: it invokes the ordinary work deadline through `tick()`, which may already have expired. Use an explicit finalization deadline for this one final record, with no network, retry, proof execution or new historical intake.

This proposal does not change `primary()`, its clearance guard, the original request counters, the copy scope, or the actual failure classification. The static task-name mismatch is preserved separately in `StaticBindingDiagnosis.json`; its future correction belongs in the activation binding, with the full real Serotine claim retained separately. The genuine original error and counters remain unobserved until the diagnostic ZIP is read.
