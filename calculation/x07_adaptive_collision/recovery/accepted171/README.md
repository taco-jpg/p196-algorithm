# Exact accepted171 recovery export

This helper performs byte-integrity work only. It launches no Lean process, no shell command, no Git operation, and creates no replay-ledger entry.

The original accepted171 source is 329bc3dad369b68ef73aba1094002ded779fbacd, gate51607116676. Its307-module closure has921 source/object/trace files. The authenticated accepted169 recovery map already locates915 of them. The two added modules are BeforePalindromeInitial and BeforePalindrome.

## Inputs and scope

The unchanged calculation/x07_finite_aggregate/intake_accepted.py reader first authenticates the original dependency and verification ZIPs using intake_pins.json. Its SHA256 is f2131d8b494acd77f0212c571d0a7811c377de9fb6012624ee2f42fecaa62c1b. Its original output metadata and receipts are consumed unchanged.

export_accepted171.py independently streams both original ZIPs, checks the original manifest/report/binding/registry/toolchain, compares every inherited file against the exact accepted169 map, and compares the two new objects with the already durable exact_compiled_objects.zip. A mismatch blocks export. It does not redownload or reverify the older durable archives; their previously authenticated locators are retained verbatim.

The expected old map is at0969bd0f9f0cea7a537761927321548be63947b5, with SHA2562cd0fc49fbb8e912bb4e71a6b425deb2aa2a292b6c572ded9ffc91f197c41f37. The guarded two-object ZIP is at329bc3dad369b68ef73aba1094002ded779fbacd, Git blob769299cd095338c589793c855ea8e67edfd2eb55, SHA25699f9fd2042189a2f9efc92846b8f5532f4ca09a1f8cf52e3b38cb2f3d51df886.

## Outputs

- accepted171_delta.zip contains only the two original hosted Lean sources and their two Lake trace files. It contains no object files.
- accepted171_evidence.zip contains exact original manifest, report, native ledger, binding, registry, toolchain and original verification log, plus the unchanged read-only intake provenance. The report is stored once.
- recovery_map.json gives921 unambiguous archive/member locators. Old archive locations remain pinned; guarded objects are reused from their existing durable archive.
- verified_recovery_receipt.json records original pins, unchanged915-file comparison, two exact object matches, four delta entries, and zero proof executions or ledger changes.
- export_inventory.json binds the four deliverable files by SHA256 and size.

No future accepted state is inferred from the old native ledger. That ledger is copied as opaque original bytes and bound to its original report/source/run.

The optional --emit-base64 flag emits numbered JSON transport records for those four deliverables. Each file has a header and ending SHA256/size/chunk count. This allows recovery through authenticated hosted job logs when the executor is offline. It does not publish or alter a ref.

## Hosted operation

The separate workflow research-x07-accepted171-recovery.yml is manual-dispatch only, with contents:read and actions:read. It runs the18 new synthetic integrity tests, the unchanged original-artifact intake, and this byte-export helper. It does not invoke any Lean or replay command. The root coordinator must activate or dispatch it; this checkpoint changes no ref.

The synthetic tests use explicitly nonproof fixture bytes and exercise missing/changed inherited entries, mismatched guarded objects, failed intake, changed reader, changed native binding, failed original phases, extra modules, missing traces, duplicate/traversal/symlink ZIP entries, mutation during packaging, and repeated export. Passing them does not establish any mathematical theorem.

At this source checkpoint the execution host is offline. The18 new Python tests and real accepted171 export have not yet been run. No original171 recovery success is claimed until the hosted export receipt is actually observed.

The checkpoint includes byte-identical copies of the reader and its three Python imports from e2c3884423521eec793361af8dcf2c53334d6edf. The workflow pins every copied source. These files were absent from the earlier proof-history tree; they are added solely for this read-only intake.
