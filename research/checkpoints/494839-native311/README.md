# Two isolated P196 originals: 634c / 764d

Status: source-only draft, Root review 和 activation pending. No workflow or branch was changed during preparation.

## Exact selection

1. `P196.W20ScalarT240.Terminal55SevenNinePhysicalAlgebra`, source `634c5c9e5b30ac0863d6af9372a0c4ec5da92fe5`, two audits.
2. `P196.W20ScalarT240.Terminal65SeventeenFourthAlgebra`, source `764db3529a6b1a400e04d1976fa44234df9b57b7`, four audits.

The second original starts after a clean first PASS. Each source retains 1200 seconds, 6 GiB address space 和 explicit `-j 1`. The unchanged Actual `b5b89bbc2aac8fb3e63c6f4ae686b7a2ef7b7903` remains uninvoked outside this bounded selection. Root94104 mode0 和 later unknown queue outcomes are excluded.

The existing f86 recovery workflow recreates a historical merge 和 can publish main. The existing verifier runs repository verification. Neither is changed or invoked. The 23 inspected existing workflow push filters target other branches. This draft adds one dedicated workflow on the current owned branch `research/494839-cp126-source-progress`.

## Root publication 和 activation

Publish these three draft files on the existing branch:

- `research-494839-native311-once.yml` → `.github/workflows/research-494839-native311-once.yml`
- `controller.py` → `research/checkpoints/494839-native311/controller.py`
- `RESTORE_MANIFEST.json` → `research/checkpoints/494839-native311/RESTORE_MANIFEST.json`

Keep `ACTIVATE.json` absent in that staging commit. The workflow has a path filter for that file only. Preserve the resulting reviewed plan commit SHA.

Root then confirms both targets remain uninvoked, records original ownership, 和 makes one child commit changing only `research/checkpoints/494839-native311/ACTIVATE.json`. Use the example fields, set `expected_plan_parent` to the staging commit, `status` to `ROOT_ACTIVATE_TWO_NEW_SOURCES`, 和 `root_authorized_original` to `true`. The exact manifest SHA256 is `7367098824820a59c599aeb98218d2349adf538e1ab5efa3bdff95fa7193b5bd`.

The controller requires the correct branch, parent, activation-only diff, first workflow attempt 和 exactly one run of this newly named workflow. Prior/concurrent runs block compiler entry. Root must preserve an unavailable outcome rather than rerunning it.

Permissions are `contents: read` 和 `actions: read`; checkout does not retain credentials. The automatic repository token is used only for authenticated GitHub reads 和 is stripped on redirects. No main-write permission, merge, push, new branch, custom secret, Lake build, accepted proof replay, or historical controller appears in the draft.

## Exact restoration

The official Lean4.19 archive is pinned to 343842845 bytes, SHA256 `6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe`. Its executable is 8880 bytes, SHA256 `92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023`. The existing hydration receipt is `d1e8b150e4cf3bdb5ca39f7c4f0e07c1025d2aba`. No version probe is needed.

Five original foundation objects come from artifact17853656480/run51798074596; current metadata reports `expired:false`, expiry `2027-01-24T14:21:19Z`. The outer ZIP 和 inner `lake.tar.zst` are independently pinned. Boundary uses its two exact gzip carriers. Six later PURE objects use eighteen exact zlib/base64 carriers from CP304/305/306/307/310. Selected raw objects total7035416 bytes.

| Module suffix | Raw bytes | Raw SHA256 | Existing transport |
|---|---:|---|---|
| Spec | 380504 | `74b2f9b0775d53f177dafd6095c3208eed34c1511a343cd55853c08ea8024744` | original_partial_archive_member |
| ExceptionalPrefix | 289240 | `d61eec783750a1890c113344775687e1bff1bbe29f44f9d578627fcda5d3ad62` | original_partial_archive_member |
| Tail | 1213112 | `ab2b531a3d0c03eb910e216196b7f151633cc3637a8e1189f0d6aef19d153b6b` | original_partial_archive_member |
| OuterHead | 268072 | `3a5ed9aa6feb11d933f28e9e94da531b26c94fde100e0dfe8e8469c808251f03` | original_partial_archive_member |
| HeadDomains | 313768 | `adb8354dcc1960e601c7f5eb452dfbdbdadd79091bb1da95ee784e989915e73b` | original_partial_archive_member |
| Terminal76BoundaryAlgebra | 415840 | `b5b923e86585571e664dce74542d3064f25a306ef53b17c2ce49ed122dd93a20` | retained_gzip_carriers |
| Terminal55SevenFifthAlgebra | 136144 | `2c3b880518dab4659daa8f0a92b6ad1d6980facc3ea1ebaf37c1452ce885057a` | retained_zlib_base64_chunks |
| Terminal55SevenSixthAlgebra | 146840 | `f6399715a781f627171053e08157a48f5178135acc8fe9fb7e24a84ebbf4d4f7` | retained_zlib_base64_chunks |
| Terminal55SevenSeventhAlgebra | 116112 | `224127e816251579f663d8e65342e95eb94499d659b2d5ec28fea69d1c722122` | retained_zlib_base64_chunks |
| Terminal55SevenNineAlgebra | 3156624 | `0679e2450746fb148cf5ed9db5ea507b494266ad9c72da39e989b47fcad23658` | retained_zlib_base64_chunks |
| Terminal55SevenEighthAlgebra | 327472 | `1ee4f80087126bc59156378b349db584c58f7b5cd121a5ce3be00398903d026c` | retained_zlib_base64_chunks |
| Terminal55SevenNinthAlgebra | 271688 | `71fb60ff9a88ab067dbca1e678f747653152b430ade219f264c6189845f84218` | retained_zlib_base64_chunks |

Every provider source/import list, carrier, compressed object 和 raw object is authenticated before installation. Accepted copies receive mode0444 in an isolated import directory. The official archive supplies Std. Complete old resource histories remain in the restore manifest through the prior accepted provider plan.

## Evidence 和 limits

The Actions artifact `p196-494839-native311-${run_id}-${run_attempt}` retains the exact manifest, authorization, runtime/restore receipts, selected sources, full stdout/stderr, consumption records, original outcomes 和 candidate output objects. A raw object is marked adoptable only after exit0 plus the exact ordered audit names 和 permitted axioms. Rejected/partial outputs remain evidence.

This preparation performed14 static source/metadata checks. It did not download archives/carriers, execute the Python controller, invoke Lean, mutate a workflow, or activate Actions. Python syntax/runtime availability 和 payload decoding remain execution-time checks. A missing or mismatching provider stops before native entry; recompilation is not a fallback.

The job's65-minute envelope includes download/restoration 和 two sequential20-minute originals. Per-source resource limits remain unchanged. The scope is two new originals; repository-wide verification 和 the overall P196 question remain open.
