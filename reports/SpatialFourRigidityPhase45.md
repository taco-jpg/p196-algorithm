# Existing spatial-four phase4 and phase5 rank obligations

Status: LEAN-VERIFIED by exact canonical and strict-object receipts. P196 remains unresolved.

This isolated package retains the original finite RankEdge propositions and their full state, carry, and digit domains. It does not establish Local, Physical, Cone, Main, any cap nonexistence statement, or P196.

The local strict/replay verification of Defs, ArithmeticProbe, and the fixed x8 branch is existing work, credited at issue481 comment8026287240. The x17 object compiled locally but its replay exited signal9; Certificate5's strict build exited signal9 without an object. Those failed attempts remain preserved. This hosted gate reconstructs the unavailable local dependencies on an isolated runner and checks the pending consumers; no previous receipt is rebound to a new object.

The only canonical-path repair moves the unchanged ArithmeticProbe source bytes under P196.SpatialFourRigidity and updates that one import in the phase4 wrapper. Original and new SHA256 pins are separate in research/ci/d13_spatial4_phase45/source_pins.json.

The unchanged tools/verify.py performs repository source rules, Lake compilation, official lean4checker replay, and registered endpoint audits. A separate strict pass compiles each selected source with warningAsError into an isolated overlay, replays that exact object before continuing, and audits the six endpoints against only propext, Classical.choice, and Quot.sound. The workflow preserves canonical and strict receipts independently.

## Exact endpoints

- SpatialFourRigidityProbe.valid_phase4_x_arithmetic
- SpatialFourRigidityProbe.phase4_classification
- SpatialFourRigidity.checked_edges_4_x8
- SpatialFourRigidity.checked_edges_4_x17
- SpatialFourRigidity.checked_edges_4
- SpatialFourRigidity.checked_edges_5

## Provenance

- Source-era baseline: f0226331937874c910faa84d6bf48c4f426e94a3.
- Hosted branch base: 7ecde82274b2655effdda373f6751d84b83120c6.
- Hosted-gate coordination: https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8026626580.
- Dependency and x8 sources: https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8026287240.
- Complete unchanged phase5 source: https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8026118970.
- Exact phase5 failed attempt: https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8026501121.

## Actual first hosted failure and narrow proof repair

Run51547816682 passed repository source rules and compiled Defs, ArithmeticProbe, both fixed phase4 branches, and Certificate5. The full gate stopped at the phase4 wrapper: its two simp-only calls did not rewrite a structure-projection equality into the scalar x.val equality. No official replay or strict-overlay gate ran, and no complete gate PASS is credited.

The repaired wrapper adds only `change x.val = 8 at hx` and `change x.val = 17 at hx` before the respective existing simp calls. Its full public proposition, classification lemma, and both finite certificates are unchanged. Original source7f4b918292dedb853a0ee9ef550a64754b12c61e9618220975e34ba35ac7f40a and failed evidence ZIP9ff5f4573a422c3850ecf6047d1d9f90e808512faca83f640de9ce7b3485e915 remain preserved. The next hosted source has its own exact pin and must pass the same full gate.
