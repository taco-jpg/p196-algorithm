# Exact reconstruction

Start from immutable parent cd46a6991e92e43b3f8e270ee899a8a203cecb9c, which retains original failure b49af343 and the genuine finite-simp source review. The unchanged native packet baseline is bd076107adf3bf1399902d615b1da59811262648.

CONTROLLER_DELTA.json and WORKFLOW_DELTA.json contain ordered literal replacements with exact inverses. CONFIG_DELTA.json records all non-file pin mutations. METADATA_DELTA.json records the changed descriptive JSON fields. Every overwritten original body is retained at prior/full_gate_before_retry4/<same relative path> using its original Git blob and SHA256. Original failure files are inherited without decoding or rebuilding binary logs.

SOURCE_MANIFEST.json excludes itself, BODY_BINDINGS.json, gate_pins.json and the mutable control-review placeholder. BODY_BINDINGS covers the manifest and all remaining immutable bodies. gate_pins covers all payload bodies except itself. Root may replace only the genuine control-review body and its two pin bindings, enable the gate, clear blockers, and add the exact proposed workflow after fresh preflight.
