# Original P196 later 18 endpoint gate

Scope: StationaryFourthTerminalBridge (10 endpoints), StationaryFourthTerminalCore (4), StationaryFourthSavedCore (4), in that order. All names use P196.UniformSixRelaxationProbe. Sources remain unchanged from 1686a9cf7f29227a7ea63de4c67ffe75b16d0768; explicit-type audits remain unchanged from 8e8457be6ef4df1bc68726b1a1fb4fa942c51dd0.

The exact 391 accepted imports are copied from existing transports. No accepted import is compiled, replayed, or re-encoded. All 782 input bindings remain pinned, including six target source/audit files.

Each target runs strict compilation, official replay of the same object, then imported complete-type/axiom checks. Expected endpoint counts are 10/4/4. Allowed axioms: propext, Classical.choice, Quot.sound. All source/object bytes are rehashed between stages. A failed stage stops execution; earlier successes and every actual log/receipt remain available.

Per native stage: 4 GiB address space, one CPU/thread, 64 MiB stack, 1200 seconds CPU/wall. The official runtime archive, compiler, checker source/binary, and bounded helper are pinned. The root-owned workflow has a 240-minute outer timeout and always retains evidence.

Invocation: controller.py prepare --out OUT --manifest-sha HASH; controller.py runtime --out OUT --manifest-sha HASH --toolchain TOOLCHAIN --checker-root CHECKER --archive ARCHIVE; controller.py verify --out OUT --manifest-sha HASH. The workflow supplies the exact push context and paths. No local Lean/checker execution occurred during packet preparation.

Root receipts are under OUT; per-target receipts are under targets/000_StationaryFourthTerminalBridge, targets/001_StationaryFourthTerminalCore, targets/002_StationaryFourthSavedCore. Each has strict-object-verification.json and three stage log/receipt pairs. Global acceptance requires all 18 endpoints. This packet does not claim P196 is resolved.

The original input checkpoint is f0e4acce44c25a3a88a7e123014c0087630b0fe2. Branchless recovery checkpoint ace801118182657729ff34e9086d45c7cddf3190 preserves the exact repaired controller and manifest. Reversing only the six-path allowlist correction reproduces baseline bb4de2bc exactly. Recovery did not update a ref or launch a workflow. Root owns final publication and activation of research/serotine77-tailbridge-verify-20261224.
