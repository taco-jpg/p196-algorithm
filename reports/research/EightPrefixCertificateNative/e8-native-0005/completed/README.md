# Native5 terminal checkpoint

All **74 new target modules / 74 audited endpoints** completed strict compilation, unchanged-object official kernel replay 和 imported endpoint audit. The original terminal master reports `passed`. The subsequent exact b00 intake also passed, producing **243 accepted source/object pairs**: 169 prior pairs plus these 74 targets.

This report preserves the original terminal packet 和 intake bytes. Earlier running snapshots remain unchanged in their historical directories.

## Mathematical scope

- **Retained inverse leaves:** native5 adds 64 leaves covering `[64,4156)`. With native4's existing `[0,64)` leaf, all **4156 retained indices** are covered by 65 accepted leaves. The typed complete-range assembly remains **UNCOMPILED / pending its separate gate** in this checkpoint.
- **Source successor checks:** native5 adds ten disjoint 64-index calibration leaves. Together with native4's `[0,64)` source leaf, this gives **704 checked source indices** across eleven intervals. The complete source domain contains **219488 indices**.
- The full source-domain certificate 和 concrete `HeadRigid 7` remain pending. No conclusion about the original P196 conjecture follows from this checkpoint alone.

The ten new source intervals are:

`[1088,1152)`, `[5440,5504)`, `[16064,16128)`, `[54400,54464)`, `[109504,109568)`, `[109824,109888)`, `[164096,164160)`, `[165120,165184)`, `[175360,175424)`, `[218880,218944)`.

Every new endpoint is the corresponding interval module's `valid` theorem. All 222 original stages passed; the recorded endpoint axioms are `propext` 和 `Quot.sound`. `SUMMARY.json` lists all 74 module names, endpoints, intervals, source/object hashes 和 original receipt hashes.

## Exact original packet

The original ZIP is preserved as two opaque byte parts:

| File | Offset | Bytes |
|---|---:|---:|
| `native_result.zip.part001` | 0 | 4194304 |
| `native_result.zip.part002` | 4194304 | 1522402 |

Concatenate the parts in that order:

```sh
cat native_result.zip.part001 native_result.zip.part002 > native_result.zip
sha256sum native_result.zip
```

The reconstructed ZIP must contain **5716706 bytes** with SHA256:

`fa15daeece3911a72721b43486b83b3505587b45177aad6524d6f9e967cd36e2`

`ARCHIVE_PARTS.json` records each part's offset, size, SHA256 和 Git blob identity. An independent byte rejoin matched the original ZIP exactly. No archive recompression occurred.

All 74 current targets' original sources, objects, receipts 和 logs are already inside that ZIP. Its 915 members include the unchanged original gate manifest 和 the native source packet. `PACKET_FILES.json` records 914 payload hashes plus the 338 inherited payload omissions. Those omissions are tied to the exact prior169 intake; all current-target evidence remains present.

## Native source 和 actual intake identity

| Record | Exact identity |
|---|---|
| Native source commit | `c153291826596a789e898857bd65e7c9c6b800a0` |
| Native source tree | `fa21c836f72378cec6f75f2b865c5fce25fd74be` |
| Terminal master SHA256 | `4a5925c7ba368168f2aeace4020900699c1a0fe903f0c40f6247034d42889b4e` |
| Original gate manifest SHA256 | `320a832558e0f5e123e85604a282516c514ec1f4279cefa4bd54415505ed3642` |
| Native243 source-plan SHA256 | `a25008faf4be43eb26bd1d13e3804b074ef9526615da242659e3c9be6fb843ff` |
| Native243 intake-receipt SHA256 | `156e16e5f07ecc7bdcb4867813776c48778da9029be667ed14a598bb0df63cc3` |
| Native243 module-map SHA256 | `3016668e46179909af633c590f18e2c5bfb83f4b1fe580ce221693d13c74e657` |

The native proof source identity remains distinct from the publication commit. `receipts/` preserves the original terminal master, gate manifest, source plan 和 context. `intake243/` preserves the actual accepted intake metadata. The unchanged packer receipt retains its earlier preparation status; the separate actual intake receipt records the subsequent completed acceptance.

## Independent timing review 和 history

`reviews/native5_terminal_timing_review_v1.json` preserves the independent review of all 74 targets / 222 stages, SHA256 `3652bb9c83dea356cb90f35b2ff9b5c596899a042ffa596a9af25029d9539899`. It treats the recorded RSS field as a cumulative batch statistic 和 keeps observed timings separate from full-domain performance guarantees.

Historical accepted-prefix snapshots remain at commits `89a6956fc4b844ce67b638e48712ed6e62073747` (targets0–58) 和 `5d9c0cae87575e414edeb9208ff771d93e10cd61` (targets59–64). Their captured running-master statuses are unchanged.

This publication uses byte copying, hash checks, archive-member comparisons 和 catalog maintenance only. It invokes no proof, predicate, graph query or intake rerun.
