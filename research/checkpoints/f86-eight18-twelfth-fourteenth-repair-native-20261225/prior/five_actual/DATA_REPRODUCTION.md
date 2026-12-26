# Repaired five-target inactive gate: DATA reproduction

Read AUTHOR_DATA_INPUT_RECIPE.json and fetch exactly its ordered current_files from this immutable packet. Preserve UTF-8 bodies without normalization. gate_pins.json is first; remaining names use explicit lexical order. The recipe is not a controller invocation.

Load AUTHOR_HASH_HELPERS.js and AUTHOR_DATA_CHECKER.js as ordinary JavaScript DATA functions. Call verifyRepairedFiveGate(files, H), with H = {pins, canon, treeFromFiles}. No Python/project helper/controller/Lean/model is invoked. Compare the complete returned object to AUTHOR_DATA_CHECKS.json.

AUTHOR_BASELINE_BINDINGS.json carries authenticated original2288, reviewed repair135 and failed-original25 complete identities. SOURCE_MANIFEST.json and BODY_BINDINGS.json list every current body except their two self-bodies and gate_pins.json; the checker derives those three identities from the actual supplied bytes. Other current bytes must either be supplied in full or exactly reuse one of those authenticated origins.

AUTHOR_PACKET_BUILDER.js exports buildRepairedFiveCore(I,H). Its inputs are described by BUILD_INPUT_LOCATORS in the early preparation checkpoint. AUTHOR_FINALIZER.js exports finalizeRepairedFiveGate(core,meta,basefiles,artifacts,H,verify). artifacts contains these exact author scripts, hash helper, early locator, and preserved observations. Finalization runs only this DATA checker twice and demands a stable exact report after report/map/pin regeneration.

The actual inactive packet has not run controller preflight, --check, native proof stages, or original providers. Root alone binds genuine current control approval, checks live task/fence and unused route, and performs the separately reviewed activation.
