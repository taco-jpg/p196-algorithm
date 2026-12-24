# RunCompletion: isolated direct gate for 21 endpoints

Status: pending. This packet contains no new accepted proof. Its only native target is the unchanged RunCompletion source `407780cd`, followed by official same-object replay and the exact imported 21-endpoint type/axiom audit.

The 14 dependency source/object pairs retain their previous proof credit. Their exact original sources, objects, acceptance receipts and raw verification logs are in `sealed-inputs.zip`; the input manifest gives every byte binding. The native overlay imports only these accepted pairs and the pinned official Lean 4.19.0 runtime. There is no Lake build, dependency recompilation, dependency replay, or canonical registry activation.

One sequential controller gives compile, replay and imported audit one shared 1200-second wall deadline. Each native process inherits a 3 GiB virtual-address-space ceiling; this is a per-process limit, not a cgroup-wide memory cap. Runtime download/restoration and read-only input validation occur before that native deadline. The workflow allows only its first push attempt and never retries a failed proof stage.

Acceptance requires three successful stage receipts, exactly 21 permitted axiom rows in both compile and imported-audit logs, unchanged source/dependency bytes, and the identical new object through official replay and audit. Every failure or timeout stops the sequence. Always-uploaded evidence includes exact inputs, command records, original and new receipts, raw logs, and any produced object. No missing receipt or green workflow alone establishes acceptance.

The carrier's first parent is the observed main commit `7abbbb61`; its second parent `fb1ed3b0` preserves the previous original100 research history (including `10cd375e`) without copying its stale tree. Only this packet and its dedicated workflow differ from the first-parent tree. Publishing this carrier does not update main.
