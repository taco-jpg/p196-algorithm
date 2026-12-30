# Native37 offline Git transport proposal

Status: exact source fragments 和 inventory; final Root controller, observation, staging commit, 和 activation remain separate. No compiler, provider rebuild, archive decompression, branch change, or activation occurred in this review.

## Minimal transport change

Retain all 755 accepted provider records, their original source/object identities, receipt exceptions, 和 acceptance authority. Replace only the API fallback in get_blob, the legacy archive acquisition in legacy_objects, 和 the live-history span in guard. Root's successor selection is 100 sources / 459 planned audits; its first 87 subject records must equal frozen Native36 exactly.

The exact fragments are:

- get_blob.py: c55f93f45059bfc4978483775a3921d25320bee9.
- legacy_objects.py: 1ad082d19b689dea5ca6fb16aecbf98f0494fb26.
- offline_history_observation.py: 21e6974889d84146e72c46a60a4b714d5159f26e.
- guard_replacement_span.py: 38a5e290e46549bdde87f9f16ae76dd09e6d2cdc.

The accompanying packet index supplies exact bytes 和 SHA256 for every file.

The guard span replaces the original runs=api(...) through previous-head check only:

```python
    previous=offline_history_observation(raw,activation,root)
    previous_id=52565551826
    # previous is a pinned Root-observed native35 record, not a live API response.
```

The existing native35_index_raw block 和 every earlier immutable consumption check remain literal. The old current-activation status string must receive Root's explicit Native37 successor status, alongside the exact new target list 和 manifest hash. These selection/activation changes are separate from provider acceptance.

## Complete frozen dependency inventory

REQUIRED_GIT_BLOBS.json b9b8408cd4123979cb923b2f03c4a7074f92128e contains 3,021 unique blobs / 341,302,339 raw bytes for the complete frozen dab77 controller get_blob closure. This includes literal guard pins, dynamic consumed-source/receipt/PASS-stdout pins, all provider sources/object carriers/receipts, 和 all 87 selected sources. It does not require fetching all 925 Native34 original records.

The legacy replacement adds 26 raw ZIP-part blobs, the old cache manifest, 和 the 62-way equality map. The resulting baseline-plus-legacy closure is 3,049 blobs / 355,246,424 bytes.

The new guard reads five additional exact blobs: Native36 index, original failure, original transport event, original controller, 和 original manifest. REQUIRED_GIT_ADDITIONS.json e5ce932abc9a5bcca3b5160b10674673a6ed6b95 gives the known closure as 3,054 unique blobs / 357,181,985 bytes.

Root must append the exact 13 additional source pins, any new successor metadata, 和 the final offline observation pin. Thus 3,054 is the known input closure, not a final Native37 count.

Stage each blob by its existing Git object ID at cas/<first-two-hex>/<full-Git-ID>, mode 100644. Resolve every required object locally before runtime installation or source entry, with lazy fetch disabled. Existing check() continues verifying exact byte length, SHA256, 和 Git blob ID on actual reads. Missing local data fails before compilation; no API fallback is retained.

## Exact legacy62 archive transport

All 62 current legacy object identities have a complete existing Git transport in the Accepted50 closure. The authority remains the current original143 acceptance metadata; the archive supplies bytes only.

LEGACY_CHECKOUT_ARCHIVE.json e6793aa2e00f1c2c2c7ee14b1be636b2fc987bd4 supplies 26 ordered raw binary Git blobs. Concatenate their bytes directly. No base64 decoding applies to the Git contents.

| Layer | Bytes | SHA256 |
|---|---:|---|
| Joined closure ZIP | 13,393,898 | 84a96b7ce25394c50e2905c24d8ca64622d0dc37b1c06a81b0dc0d7fa8d0d1c7 |
| Inner lake.tar.zst | 9,811,143 | 95e54ba6f290bc161b896f44b982470df266601d7746ca5861ab660f2a77655c |
| Selected 62 raw objects | 25,589,064 total | Each exact object pin remains in its current provider record |

LEGACY_CHECKOUT_ARCHIVE_MAP.json 31815f631fc94f942f56c2d98e0c36297a74b45e binds every complete current provider/source/object/destination record to the matching regular member in cache manifest 283ec4e309dbcb04a16faef3c579dc22109da6e7. All 62 byte counts 和 SHA256 hashes agree.

The replacement checks all 26 part pins, archive hashes, unique inner member, complete equality map, 和 exactly the current 62 selected tar members. Its final 757-byte tar-selection block is literal original code. The original_partial_archive_member kind 和 original143 receipt checks remain unchanged. Archive payloads were not downloaded or decoded during this static review; the runtime checks remain required.

The independent fragment peer reports 615 exact checks 和 12 bounded topics, zero findings: REVIEW 8ccf9a6ac085bdb02f9343ff862116ec7ccd9183 / INDEX 8db7bad0e7a0cd49ecd38672f29ce51ced850532. That peer covers the legacy/get_blob fragments 和 equality map, not a future assembled Native37 controller.

## Offline control observation

Root's authorized connector observed workflow 472486473, Native35 run_number 35, 和 Native36 run_number 36, both original terminal failures. Expected current GITHUB_RUN_NUMBER is therefore 37.

The helper requires an explicitly labeled ROOT_AUTHENTICATED_IMMUTABLE_SNAPSHOT_NOT_LIVE observation, with connector provenance retained. It binds the exact successor controller, manifest hash, target order, repository, branch, 和 unchanged workflow source 43e4ca494fd5633f25ac987198f709c9295eaa31. It checks actual current run_number=37, a fresh run ID, 和 the observed original statuses/heads. No API response is fabricated.

Native36 evidence is exact INDEX 88ec9b78077e8e7fdaef892246d471fbb360e286. Its original failure contains consumed_sources=[] 和 guard line247, with no runtime/restore/invoke frame. The helper checks that exact original controller line, HTTP403/core0 event, original reset1798568195, zero provider/source/audit counts, 和 the unchanged 87-subject manifest prefix.

Prior Native34 successful AUTHORIZATION 6fbbaaaf15fea32952e6aa015c5409151abc7442 provides the archived full-history context; old Native34-and-earlier immutable source-consumption guards remain unchanged.

Freshness qualification: run-number continuity detects a workflow run created between the observation 和 this run. The pinned concurrency group p196-494839-native311-originals with cancel-in-progress:false serializes executions. An offline observation cannot detect a later queued activation. The claim is snapshot + exact next run number + serialization, not live history set equality.

The observation uses activation.offline_history_pin. Seal controller 和 manifest first, obtain the Root observation binding them, stage its full pin, then create the activation-only child. This avoids a manifest/observation self-hash cycle. Existing exact HEAD, single expected parent, repository/ref/event/attempt1, 和 ACTIVATE-only diff checks remain.

No new Native36 quota wait is needed because the successor performs no GitHub API call. The recorded failure/reset remains immutable history; no automatic retry or credential substitution is introduced.

## Runtime boundary

The minimal proposal retains the single fixed anonymous official Lean4.19 archive download: 343,842,845 bytes, SHA256 6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe. This supplies the SDK/runtime tree; the pinned lean executable alone is insufficient.

That public release download is separate from GitHub core API history/artifact calls. Fully network-free runtime installation would require a separately pinned complete official archive transport; this packet does not claim one.

## Assembly boundary

OFFLINE_STAGING_PLAN.json 4083f4ad23ae6147c1a0ed3516f15a838696cf0e contains all exact control/archive/evidence references. OFFLINE_GUARD_DELTA.json c73a8f309e263340c5f3ade1e2cb16e7822e1050 contains the exact replaced guard span 和 unchanged suffix hash. REPLACEMENT_INVERSE.json 9d9f7f80ae57d255f4f771a20a8785dae0fd2136 contains exact before/after transport functions.

Root must bind the final assembled controller, final 100-source manifest, complete final CAS inventory, 和 actual connector observation before activation. No final controller acceptance or source outcome is inferred by these fragments.
