# Exact A10 restoration with two alias rebuilds

Separate derivative of original restorer b273c59a; the original is unchanged. This prepares cache bytes and cannot accept proofs.

Add exactly the supplied rebuild policy fragment to the original A10 pins. Both module names and all four old/new hashes are independently fixed in the script. Any third changed original source, missing/extra module, or wrong old/new hash fails before restoration.

Every original manifest file is still read and authenticated, including both skipped modules. Only after validation succeeds, their cached .olean/.trace files are removed. Every other original object/trace is restored unchanged. The original native ledger is copied byte-for-byte, with no inferred, edited, or filtered keys. The unchanged verifier must rebuild and verify both changed modules.

Usage: `python3 restore_a10_alias_rebuilds.py --pins ORIGINAL_A10_PINS_WITH_FRAGMENT.json --output RESTORE_RECEIPT.json`.

Observed: Python syntax PASS; four focused delta tests PASS, including eight invalid-policy cases and exact cache-deletion scope. Tests create only temporary sentinel cache bytes, with no network, proof receipt, native ledger, or Lean. Full original-artifact restoration remains pending. Root owns complete A10 metadata/protected pins and CI integration. No workflow/ref is changed here.
