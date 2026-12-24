# Direct196Nongrowth integration intake

Inspected main `0793ee3ce6dc3610867af3b64b3c0c21d8f6ed11`. Its entire Lean subtree `f2c30b9a9ccd3409569e097c4e00dfb1f8d40811` matches the earlier direct-read snapshot `d584906a6eb1684b6d278cdc801ae4117bf7ce6f`.

## Accepted scope

The successful canonical changed gate at `43a57dce326e4b088564bf00740f4cee1aa8398e` (run 51652366751) builds 和 replays the 11 selected Direct196Nongrowth modules 和 audits 46 endpoint entries. Every retained source hash matches that report. All 11 active source paths are absent from inspected main. The two new spacer modules add eight endpoints 和 remain outside that accepted report.

## Exact external dependencies

| Module | Main status | Accepted source SHA256 |
| --- | --- | --- |
| `P196.Actual196NongrowthAdjacency.Basic` | Absent | `8bfd3e28e997b176a6c9a9d0a07db6591beab28f74b6d304f1f1781c94182e2f` |
| `P196.Actual196NongrowthAdjacency.Profiles` | Absent | `b9ccb20304a10c8b054e7af72767994026e6ee9e232afc645b790864d16cbb52` |
| `P196.Drafts.Agent3TwoHistory.InverseFibers` | Present; byte-identical | `64f4fa5df54d9365b1b3706eceeab3d3f358eb1040a95e3057ac4d9f82806b70` |
| `P196.Drafts.Agent3PrefixContraction.PathCounts` | Present; byte-identical | `097bca055334f0e4e9f787dd6d4830347a5c53250e06a1ed06a2d1ebaa981919` |
| `P196.Drafts.Agent3TwoHistory.WordBridge` | Present; byte-identical | `1401131cf20bc9edf05af6f28f32fa3dcc83e17bf7660b3a403a8be184ac8659` |
| `P196.Foundations.LychrelDigitSums` | Present; byte-identical | `ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57` |

The four original modules already have registry membership: InverseFibers 和 WordBridge under Drafts.Agent3TwoHistory, PathCounts under Drafts.Agent3PrefixContraction, 和 LychrelDigitSums under Orbit196Basics. Their existing sources remain reusable.

## Registry compatibility 和 remaining activation dependency

Inspected all 571 project entries 和 12306 endpoint entries. The root registry 和 all 269 fragments are blob-identical to the available immutable baseline. Project-ID collisions: 0. Overlaps with the 46 accepted or eight pending endpoints: 0.

The missing external source pair is Basic plus Profiles. Together with the accepted own modules this is 13 source files; including the pending spacers gives 15. Basic supplies the existing two-state product encoding 和 output; Profiles supplies carryState 和 actual_column_local. The exact API names 和 import graph are in the JSON intake.

There is a concrete metadata dependency: verify.py rejects unregistered Lean files. The current Direct196Nongrowth fragment covers only its 11 own modules, so the two external modules still need project membership coordinated with owner17. The retained owner fragment has 13 modules 和 74 endpoints; copying it with only Basic 和 Profiles would leave 11 missing owner modules. This intake leaves owner source 和 registry unchanged.

## Evidence 和 execution scope

`main_activation_intake.json` contains complete hashes, import edges, endpoint checks 和 evidence bindings. `main_activation_remote_evidence.json` retains pinned source/directory observations 和 all registry blob identities. `main_activation_owner_registry_evidence.json` retains the exact existing owner fragment from the accepted commit.

Native compiles: 0. Kernel replays: 0. Source edits: 0. Registry edits: 0. Branch mutations: 0. Remote writes: 0. The pending spacer acceptance is outside the earlier gate.
