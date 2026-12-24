# Uniform context with one Carry alias rebuild

Source-only successor of the reviewed A10 alias restorer b2bdd98f. The prior script remains unchanged. The validation, streaming restoration, original report/native-ledger binding, protected-input checks, and exact ledger-byte copy are unchanged.

The sole exception is P196.Direct196Overflow.AZeroRunCarry:
- old source033326531ca8a0db7a05e73b6c38967ae06aeb835bddc87c7c5db94b8d06c504
- new source42d54dc0ba2c5f781ab16412c05d34c00755ef5ba30f4a0253ead34d1478862a

Only its .olean and .trace cache paths are skipped/deleted. Every original archive file, including this old module triple, is still authenticated. Residue and Mod11 are ordinary exact dependencies again; their previous exception policy is rejected. No key is constructed, inferred, changed, or filtered. The unchanged official verifier must rebuild and verify Carry.

Root must supply real accepted Uniform archive/report/native pins after actual acceptance. This checkpoint contains only the exact rebuild policy fragment; it does not invent an accepted Uniform report or artifact. The candidate run51655072609 is still pending at preparation time.

Future commands, not executed here:

```sh
python3 calculation/direct196_odd_overflow_5c8c/recovery/uniform_carry_alias/test_uniform_carry_alias.py
python3 calculation/direct196_odd_overflow_5c8c/recovery/uniform_carry_alias/restore_uniform_carry_alias.py --pins COMPLETE_ORIGINAL_UNIFORM_PINS_WITH_FRAGMENT.json --output RESTORE_RECEIPT.json
```

Four prepared delta fixtures cover the exact one-module policy, ten rejected policies, deletion of only the two Carry paths, preservation of both former alias modules, and rejection before any unapproved deletion. They create temporary sentinel cache bytes only, not proof receipts or native ledgers. This exact successor and its tests have NOT been executed. No workflow, ref, verifier, parser, toolchain, or resource cap changes occur here.
