# Minimal runtime-transfer timeout repair

The original job51678492092 at source625daa is still running its configured transport retry. The rendered original GitHub job log reports:
```
curl: (28) Operation timed out after 900019 milliseconds with 548585472 out of 563141676 bytes received
Warning: Problem : timeout. Will retry in 1 second. 3 retries left.
```

The original log API has not yet returned the incomplete job archive. This live observation is identified separately; it is not a fabricated complete job transcript or a native proof result.

The proposed workflow delta changes only the original runtime download's per-attempt maximum from900 to1200 seconds. The pinned artifact ID, archive SHA256, full manifest validation, hydration helper, original six import objects, new Lean source/audit, exact controller03eaa, all strict proof flags, the three proof stages, their shared1200-second native limit, and the existing60-minute job cap remain unchanged.

This proposal has not been activated. The existing job has not been cancelled, restarted, or widened. Before any replacement, its actual status and available original evidence must be retained; an already-started or successful proof stage must not be duplicated. The mathematical source remains7f11, with four unchanged endpoints and unchanged full audit494c.
