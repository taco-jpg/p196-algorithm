# Five accepted pairs: immutable remote providers

Status: source/provider mapping only. No Lean/checker process, runtime download/extraction, or plan002 modification occurred.

The trimmed R1 archive contains the three Product module sets. It does not contain Adjacency.Basic or Adjacency.Profiles; the original full-artifact bindings list those files, but their appearance in the bindings does not place them in the trimmed ZIP. The mapping therefore uses two existing public archives, with no new transport archive.

| Archive | Bytes | SHA256 |
|---|---:|---|
| `r17_adjacency` | 2,211,202 | `248b2f90567e20e95d9ffc96dca6172502cafe558ede252391a2b5d9d96ffd36` |
| `r1_product` | 1,391,037 | `e0e2cd1a12577d6c0d93bba77662774b93d2b29b732cc99d03bfba61363be0e7` |

Combined archive size: 3,602,239 bytes. Every archive provider names a full immutable commit 和 exact repository path. The JSON maps all 15 selected source/object/trace members, their sizes 和 hashes, plus 19 original receipt/log providers.

| Module | Byte provider | Original acceptance credit |
|---|---|---|
| `P196.Actual196NongrowthAdjacency.Basic` | `r17_adjacency` | accepted unchanged in R17; original fresh R10 compile/replay/audit preserved |
| `P196.Actual196NongrowthAdjacency.Profiles` | `r17_adjacency` | accepted unchanged in R17; original fresh R10 compile/replay/audit preserved |
| `P196.Direct196Nongrowth.TripleProduct` | `r1_product` | fresh replay in R1 source gate |
| `P196.Direct196Nongrowth.TripleProductConstraints` | `r1_product` | fresh replay in R1 source gate |
| `P196.Direct196Nongrowth.TripleProductProfiles` | `r1_product` | fresh replay in R1 source gate |

R1 acceptance comes from original source commit `43a57dce326e4b088564bf00740f4cee1aa8398e`, run `51652366751`, report SHA256 `6aef9c3df24ed3708c7a58911bf7e7b6f3ba855f5eb5cd972699f0397e87adc5`. Its permanent evidence commit is `a5d9996532b645cfd5ae7a79e19d193debbc3677`.

The adjacency pairs match source/object/trace keys accepted unchanged by the original R17 report at source commit `c8cf42b01cf6f21ff19028106d30c2d104460b4f`, run `51647708768`, report SHA256 `999fb869cc9fa59d194266bee32dc16a6e092a620cee60e9a2c39f84333937c4`. Permanent evidence commit: `b445b4f50287d838ff335a0e44589d6465ab1481`. Original R10 fresh compile/replay/imported-audit records 和 raw logs are mapped at `1e5e7663ac86cfbeeb5f54b962b9451c624652ac`. No fresh replay credit is attributed to the unchanged R17 reuse.

The six shared direct dependencies remain the already accepted source/object identities listed in the resolved intake. This mapping supplies only the five additional pairs; it is not a new native runner or a replacement for the complete follow-on gate manifest.

Historical intake, resolved intake, hosted002 controls, 和 frozen future source inventories remain unchanged.
