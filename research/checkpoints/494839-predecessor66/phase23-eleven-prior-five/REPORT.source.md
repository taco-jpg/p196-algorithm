# W20Terminal23EightTenElevenPriorFive

Status: independently source-reviewed; compilation, endpoint axiom audit 和 canonical replay remain pending.

The generic original-caps endpoint `W20ScalarT240.Terminal23EightTenElevenPriorFive.caps_phase23_eight_ten_eleven_prior_five` takes only actual23 prefix[16,11,8,10,11]. It returns the paired actual22/actual21 histories [18,11,6,13,7]/[9,5,13,6,3]/H21(5)=1, [18,11,6,13,16]/[9,5,13,6,8]/H21(5)=0, or [18,11,15,4,7]/[9,5,17,11,13]/H21(5)=0.

The proof uses original20 moving bounds 和 original21/22 stationary equations. Distinct actual carry depths remain separate. The valid fifth20=9/H20(5)=0 crossing is retained. No extra width/carry premise or whole-A3 conclusion is added.

Five accepted public modules are imported. Sixteen complete private helpers carry exact provenance: fifteen from reviewed ec07 和 one from reviewed f267. Two scalar lemmas 和 the target-specific actual-row adapter are new.

## Immutable source

- Git blob: `34bfbed656bd4ea4c9663014fd024aba3a397304`
- Bytes: 21566
- SHA256: `1b159fdda97a23f7d660597e83b54eeb6633ff93e6e8ebee658e19f8ff259d64`

The manifest binds the source, `registry-preview.json`, `HELPER_IDENTITY.json`, `ARGUMENT.md`, 和 this report. No relative sibling links are required.

Canonical source: `lean/P196/W20ScalarT240/Terminal23EightTenElevenPriorFive.lean`.

Canonical registry: `lean/registry.d/W20Terminal23EightTenElevenPriorFive.json`.

Canonical report: `reports/W20Terminal23EightTenElevenPriorFive.md`.

Frozen cohorts 和 active gate configuration remain unchanged.

## Independent source review

Review `ffab7a1ae7a0dfad7dd35aba095b370c807bc0ec` is PASS_SOURCE_ONLY_UNCOMPILED_UNREPLAYED. It covers the complete source, all sixteen copied declarations, both new scalar lemmas, the original20–23 adapter, the five accepted public APIs 和 the original five-file packet. No concrete blocker was found. This review does not establish native acceptance.

Original report `b7bd1a8880aca9ba96338592cd043065b31b0213` 和 pending descriptor `99294484e929892bd9359ea883e20f187c783d14` remain preserved in this packet.
