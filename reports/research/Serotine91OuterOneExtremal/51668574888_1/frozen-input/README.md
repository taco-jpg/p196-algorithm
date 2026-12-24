# Outer-one Extremal: isolated six-endpoint verification

Status: READY_FOR_ISOLATED_GATE, inactive. No native Lean execution or branch-ref mutation occurred during preparation.

Target: P196.Direct196Nongrowth.OuterOneExtremal.
Original source commit: 9212ec917bb33a51554be0dc2d69a502077bf27c.
Original source: 8823 bytes; SHA256 acf8e56761a236e570711aaa07dd203c2f8174eaa9c35929e972e6d86267bcb2.
Intermediate repair1 source: 8842 bytes; SHA256 d63178c3300364aac990c45d5e029d9f507f3afdf43e63082cab895f0097e527.
Current repair2 source: 8849 bytes; SHA256 ef84a610cc70a67a4f0748c0adea57b5aa84e3c6ed91091180a835c56f982ccc.

Actual run51665987168 failed at one unfold command; its evidence remains at2776bc8fdc6a1fec49c28e7203d44d60697cdec8. The first repair split that command between hypothesis he 和 the goal. Actual retry51667604638 then failed because a refinement supplied rfl where simplification had produced True; its evidence remains at62a774a3905c5ae7b39f836103f8116bf4cfd443. The second repair replaces that unique rfl with True.intro. All six statements/imports/audits remain unchanged. Both raw diagnostics, repair1 metadata, the original source 和 the intermediate source are retained. Preparation enforces exactly the original-to-R1-to-R2 chain. The repaired target remains uncompiled.

All six intended endpoint types appear as imported examples with underscore-prefixed proof binders, plus exact axiom checks. The scalar equality intentionally requires no upper bound on u. The strongest endpoint retains the same actual predecessor coefficients 和 carries. There is no first-hit, occurrence, or P196 verdict.

## Accepted imports

Direct imports are Scalar 和 Prefix. The complete project closure consists of the target, Scalar, Prefix 和 Foundation.

Original Prefix/Foundation source/object/trace carriers, accepted keys 和 four copy-only transport functions remain unchanged from9c06d36dab983fbbb469cd945f9d92fded4de187.

The pending Scalar audit slot remained unresolved until actual acceptance at47bc2bc62a8b2c6f32100ca3d1e1abbd7cb38cf5, run51664926479. Its corrected imported audit passed against the same objectd9296675753264a0611131356af9ecfe186be6b5a3c5203d09ad44d19575e29b already compiled/replayed in run51663098360. Twelve immutable acceptance files bind that proof chain. The later Witness failure does not revoke separately retained Scalar acceptance.

No dependency compilation or replay occurs. No Scalar trace or ledger is reconstructed.

## Target stages 和 retention

The controller follows the published Mixed6 strict pattern atfdd725fb0323bf88b5d22afd4c48b1ec3a912dfa: strict compile, official same-object replay, imported six full-type examples 和 axiom audit. Exactly three new native stages are allowed. The existing stage helper keeps its8GiB/1200-second limits 和 original Lean4.19/runtime pins.

The target object must be absent initially 和 stays frozen after compilation. Publication independently validates exact commands, exits, source/object/audit/log bindings 和 parsed axioms. Actual sources, objects, receipts 和 errors are retained remotely. Publication-validation failures are themselves preserved before the job fails; workflow artifacts provide an additional copy.

## Isolation

Branch: research/serotine91-outer-one-extremal-verify-20261224.
Workflow: .github/workflows/serotine91-outer-one-extremal.yml.
Evidence: reports/research/Serotine91OuterOneExtremal/<run>_<attempt>/.

Root owns independent review 和 activation. Support15 scope is untouched. Local execution is unavailable; static review is not compilation.
