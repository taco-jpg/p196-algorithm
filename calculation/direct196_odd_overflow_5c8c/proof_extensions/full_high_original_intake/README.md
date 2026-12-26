# FullHighTrap original TARGET_ONLY intake

This detached source packet stages the one original FullHighTrap contract from run 51844260985, job 160281919605. Its source, object, imported full1 audit, three action receipts, logs, runtime identities, seven-dependency intake and postcheck remain bound to the original provider. The original scope remains TARGET_ONLY; canonical key, lake trace, replay key and report ID remain null.

## Interface

`prepare(root, out, cfg, runtime, current_inputs, reader, utility)` authenticates the original run/job/artifact metadata, then obtains the single published Git blob through the unchanged reader. It verifies all 120 original files plus SHA256SUMS.json, stages only 15 selected evidence members plus that inventory under `out/full_high_original`, writes a restoration receipt and performs offline validation.

`validate(root, out, cfg, runtime, current_inputs, utility)` authenticates the existing stage without network or writes. Both functions return `{binding, source, object, receipt}`; source/object are staged Path objects, and receipt is a dictionary. The caller owns exclusive payload copies.

The returned binding uses `acceptance_source = "original_FullHighTrap_TARGET_ONLY_contract"`, the complete original provider row, three original actions, one full-type assertion and false new-compilation/replay flags. Pass the original 314-input binding map, not the expanded first38 inventory. All seven original source/object pairs must match that map.

## Exact transport boundary

The original Actions ZIP is authenticated as provenance metadata only. The acquired container is Git blob `2e17074f5a3be3b105ff1e9e64355ca011006249`, 7,315,902 bytes, SHA256 `7f029d4827f741db2948bd56fde3c30154ba7a24e974f2fb4e1c70c55d926f36`. These are distinct containers. There is one normal Git-blob JSON acquisition and no fallback request. The fixed JSON/base64 limits derive only from this exact blob; protected reader b273 and utility 3207 remain unchanged.

All regular members are hashed, including unselected files. Only the FullHighTrap source/object/audit/audit object, original three-action evidence, runtime identities, dependency intake and postcheck are staged. A failed preparation leaves its fresh stage for diagnosis and never silently retries or overwrites it.

## Review status

68 source-level checks passed. Eighteen unittest methods are authored with exact original text records and small synthetic parser fixtures; none has been executed. No original tar/object was acquired while authoring this packet. No Lean, checker, compiler, CI, ref or ledger action occurred. The source packet awaits independent review and the native owner's controller integration.
