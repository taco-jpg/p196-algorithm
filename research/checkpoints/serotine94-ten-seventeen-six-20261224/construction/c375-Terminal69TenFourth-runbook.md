# Terminal69 exact two-source handoff

Status: SOURCE_ONLY; both targets are wholly UNENTERED. This package launches nothing.

## Scope

| Order | New module | Imported full audits | Explicit inputs |
|---|---|---|---|
| 1 | P196.W20ScalarT240.Terminal69TenFourthAlgebra | certificate; source_values | 12 + 4 |
| 2 | P196.W20ScalarT240.Terminal69TenFourthActual | profile; values; destination | 8 + 8 + 8 |

Exactly57 accepted imports supply25,776,232 original object bytes. Their57 source files total368,785 bytes. All57 complete rows remain literal in API e17d3b2222804ffe72c8579a29b5018dc586c10c, accepted915 registry e2e36a7dda05f1f11069c6d332f15c8c74053038 和 the retained Native44 manifest ec6a508f866695c40e5b7ecfbe2f0530e8a29b60.

The unchanged two Lean sources have closed source peer247+15, review e126ee791f1212e4e507c78ba897155bb1557545. The newly authored imported audits have separate bounded interface support VR44, packet6303c3430b988b5df3dd7f5f556283b1ef395517. Neither review is native acceptance.

## Exact preparation inputs

- Input plan: 31f18128972cf7b9bbda16887f4edf121b6306c0, 253026 bytes, SHA256 845a6d8549c3865139bcdd3afbfcc4a4199ca81880b5d23308c5b379d94b5592.
- Offline materializer: 2287cbb11aaf408b4ad71717efbff54d34a1e9e2, 18443 bytes, SHA256 0b9c9c65c7e2f7fafecb6bebb09626eb740ff9741d67679493eddf11d640b0ab.
- Algebra audit:66969bfc0d31189cc17f68f5488b3976229f9f2a.
- Actual audit:277ea4a8e982abf39ba3c4a64753d0c2c7f03ee6.

Mount each required existing blob as `CAS/GIT_BLOB_ID`, preserving raw bytes. The plan lists exact size/SHA256/Git identities and roles. It provides88 required CAS keys for existing-raw mode,155 for carrier mode, plus2 supplementary peer documents. No network request is performed by the materializer.

The existing-raw mode uses an already retained original import directory. Its57 selected files are authenticated individually; only those57 are copied into the fresh output. Other files in that supplied directory never enter the new import view.

```sh
python3 c375-Terminal69TenFourth-materialize-only.py.txt \
  --plan c375-Terminal69TenFourth-exact57-inputs.json \
  --plan-sha256 845a6d8549c3865139bcdd3afbfcc4a4199ca81880b5d23308c5b379d94b5592 \
  --cas /absolute/retained/cas \
  --out /absolute/fresh/terminal69 \
  --accepted-lib /absolute/existing/original/lib
```

Carrier mode omits `--accepted-lib`. It consumes only the pinned local carriers:
34 selected legacy members from the existing26-part ZIP;9 gzip routes;8 zlib/base64 routes;6 direct raw Git objects. The legacy ZIP is13,393,898 bytes, its inner archive9,811,143 bytes. The unchanged62-row equality map31815f631fc94f942f56c2d98e0c36297a74b45e supplies the exact34-member subset /15,086,472 bytes. No archive endpoint, accepted compiler invocation, accepted replay or current915 rebuild is needed.

The historical whole-archive status remains `UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS`. This transport label does not supply new acceptance. The current accepted915 rows and original143 identities are reused literally; the requested separate positive143 ledger locator may be attached externally if the runner needs it.

## External native entry

Root owns fresh admission to a compatible existing original runner. The handover is issue505#8207922991. Phase73 remains reserved Native45 and is outside this package. Unknown G1/M237 executions are outside scope.

Use the verified Lean4.19.0 executable SHA25692c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023 and checker SHA2564265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9. Verify the full compatible runtime before entry. The prior exact runtime-manifest digest is5e815ff6e9cc0103b0e54cd251810aadae9780b7f70d43b2b2f9b0bbe40c96b0. This package has not rechecked or reconstructed an offline runtime.

The command specification below is for the existing capped runner. Never launch these stages uncapped. Each stage retains1200s wall/CPU,8GiB address space,64MiB stack,one CPU,process-group kill and LEAN_NUM_THREADS=1. Source heartbeat/options remain unchanged. The existing frozen capped runner/audit parser are preserved in helper56632090671db0f9a7d724f9b383ff655f2c44fe. That whole helper has width12-specific admission fields and is not a plug-in controller for this pair; only its established stage semantics are referenced.

Use one combined project import root. Before target1 it contains exactly57 original objects. Target2 becomes eligible only after target1's complete three-stage receipt is authenticated against the same source,audit,runtime,object and logs. Do not rerun a completed accepted target. A failed/partial current object must be quarantined and must never become a dependency.

For every target preserve actual argv,cwd,environment,caps,return status,wall elapsed,full logs,exact object hashes and each of the three stage receipts. Require every expected qualified axiom report exactly once in order, with no extra reports; allowed axioms are propext,Classical.choice,Quot.sound. Preserve any literal pinned type-display output. Authenticate every original object before and after the batch. A timeout is a timeout; missing terminal evidence remains UNKNOWN. Final native admission is separate from this preparation.

## Planned stage commands

```json
[
  {
    "module": "P196.W20ScalarT240.Terminal69TenFourthAlgebra",
    "requires_pending": [],
    "source": {
      "git_blob": "cf3235eb7dd1398c0152af4d90dce04c1b8fbdcd",
      "bytes": 3745,
      "sha256": "8ed091763ee3cb44f64f502caa011fe0637294416a4353ad6e1173b07b99aed6"
    },
    "audit": {
      "git_blob": "66969bfc0d31189cc17f68f5488b3976229f9f2a",
      "bytes": 974,
      "sha256": "0d0dc9f92307884a5f6e78c7b5450228059bbfab9cec4234b480db5a870e6d0c"
    },
    "cwd": "{WORK}/pending/sources",
    "environment": {
      "LEAN_PATH": "{WORK}/lib:{CHECKER_BUILD}/lib/lean",
      "LEAN_NUM_THREADS": "1"
    },
    "stages": [
      {
        "stage": "compile",
        "argv": [
          "{LEAN}",
          "-j1",
          "-s65536",
          "-DwarningAsError=true",
          "-DautoImplicit=false",
          "-DElab.async=false",
          "--root={WORK}/pending/sources",
          "-o",
          "{WORK}/lib/P196/W20ScalarT240/Terminal69TenFourthAlgebra.olean",
          "{WORK}/pending/sources/P196/W20ScalarT240/Terminal69TenFourthAlgebra.lean"
        ],
        "expected_axiom_queries": [
          "W20ScalarT240.Terminal69TenFourth.certificate",
          "W20ScalarT240.Terminal69TenFourth.source_values"
        ]
      },
      {
        "stage": "official-replay",
        "argv": [
          "{CHECKER}",
          "P196.W20ScalarT240.Terminal69TenFourthAlgebra"
        ]
      },
      {
        "stage": "imported-full-audit",
        "argv": [
          "{LEAN}",
          "-j1",
          "-s65536",
          "-DwarningAsError=true",
          "-DautoImplicit=false",
          "-DElab.async=false",
          "--root={WORK}/pending/audits",
          "-o",
          "{WORK}/audit-objects/Terminal69TenFourthAlgebraAudit.olean",
          "{WORK}/pending/audits/Terminal69TenFourthAlgebraAudit.lean"
        ],
        "expected_axiom_queries": [
          "W20ScalarT240.Terminal69TenFourth.certificate",
          "W20ScalarT240.Terminal69TenFourth.source_values"
        ]
      }
    ]
  },
  {
    "module": "P196.W20ScalarT240.Terminal69TenFourthActual",
    "requires_pending": [
      "P196.W20ScalarT240.Terminal69TenFourthAlgebra"
    ],
    "source": {
      "git_blob": "ffbb4e904c90cbe89a4e05fcf101a3daa66b6321",
      "bytes": 9982,
      "sha256": "74d839439a0fc559bc2361b89671bb1411e149b50d599b5d4c4be5a6a471a823"
    },
    "audit": {
      "git_blob": "277ea4a8e982abf39ba3c4a64753d0c2c7f03ee6",
      "bytes": 1707,
      "sha256": "a271ab7b62953eb6f6a15bda7c0d7039a5ea56fd44cf65adb700483e1e0bc4b1"
    },
    "cwd": "{WORK}/pending/sources",
    "environment": {
      "LEAN_PATH": "{WORK}/lib:{CHECKER_BUILD}/lib/lean",
      "LEAN_NUM_THREADS": "1"
    },
    "stages": [
      {
        "stage": "compile",
        "argv": [
          "{LEAN}",
          "-j1",
          "-s65536",
          "-DwarningAsError=true",
          "-DautoImplicit=false",
          "-DElab.async=false",
          "--root={WORK}/pending/sources",
          "-o",
          "{WORK}/lib/P196/W20ScalarT240/Terminal69TenFourthActual.olean",
          "{WORK}/pending/sources/P196/W20ScalarT240/Terminal69TenFourthActual.lean"
        ],
        "expected_axiom_queries": [
          "W20ScalarT240.Terminal69TenFourth.caps_phase69_ten_fourth_profile",
          "W20ScalarT240.Terminal69TenFourth.caps_phase69_ten_fourth_values",
          "W20ScalarT240.Terminal69TenFourth.caps_phase69_ten_fourth_destination"
        ]
      },
      {
        "stage": "official-replay",
        "argv": [
          "{CHECKER}",
          "P196.W20ScalarT240.Terminal69TenFourthActual"
        ]
      },
      {
        "stage": "imported-full-audit",
        "argv": [
          "{LEAN}",
          "-j1",
          "-s65536",
          "-DwarningAsError=true",
          "-DautoImplicit=false",
          "-DElab.async=false",
          "--root={WORK}/pending/audits",
          "-o",
          "{WORK}/audit-objects/Terminal69TenFourthActualAudit.olean",
          "{WORK}/pending/audits/Terminal69TenFourthActualAudit.lean"
        ],
        "expected_axiom_queries": [
          "W20ScalarT240.Terminal69TenFourth.caps_phase69_ten_fourth_profile",
          "W20ScalarT240.Terminal69TenFourth.caps_phase69_ten_fourth_values",
          "W20ScalarT240.Terminal69TenFourth.caps_phase69_ten_fourth_destination"
        ]
      }
    ]
  }
]
```

## Preparation limits

Only ordinary metadata/source blobs were read. No opaque carrier was acquired, no codec was invoked, no Lean/checker was invoked, no branch/ref was written, and no source proof or accepted provider program was rerun. The materializer is new source-only preparation; its execution receipt does not exist yet. The complete input plan retains both full source contracts and all original provider rows.
