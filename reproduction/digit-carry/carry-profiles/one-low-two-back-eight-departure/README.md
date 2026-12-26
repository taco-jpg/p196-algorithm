# Reproducing One-low two-back eight departure

## Bound source scope

Use the exact [canonical source](../../../../lean/P196/DigitCarry/CarryProfiles/OneLowTwoBackEightDeparture.lean), [registry](../../../../lean/registry.d/digit-carry/carry-profiles/OneLowTwoBackEightDeparture.json) and [literal imported audit](ImportedAudit.lean) described by [verification_contract.json](verification_contract.json). The contract retains all three complete source types and expanded public types. The original namespace is `P196.Direct196Nongrowth.OneLowTwoBackEightDeparture`; changing the module path does not rename these declarations.

The current full baseline is `b1e3256cd05f573762fefa5334cecea0c20a0251`. The actual integrated target, observed interpreter, official runtime/checker identities, finite authority and evidence paths must be bound by the reviewed producer. This document supplies no runtime or successful result.

## Canonical changed verification

From the actual isolated repository root, the reviewed producer runs:

```sh
"$PYTHON" -B tools/verify.py --changed b1e3256cd05f573762fefa5334cecea0c20a0251 --report-json "$EXTERNAL/incoming-three-verification.json"
```

Here `PYTHON` is the producer's observed interpreter and `EXTERNAL` is its separate evidence directory. The canonical verifier must freshly compile the changed modules, replay their objects with the official checker, and audit every imported endpoint against the original axiom policy. A source review or a historical acceptance receipt cannot substitute for those results.

## Complete literal type audit

From the same checkout's `lean/` directory, using its authenticated explicit fixed-j1 compiler wrapper:

```sh
lake env lean "$ROOT/reproduction/digit-carry/carry-profiles/one-low-two-back-eight-departure/ImportedAudit.lean"
```

`ROOT` denotes the exact isolated repository root. Preserve the complete command, exit status, source-before/source-after identities and original stdout/stderr. Require every literal example to elaborate and every endpoint axiom query to match the unchanged policy. A partial stream, successful earlier source identity or skipped audit is not acceptance. The actual audit timeout and producer identities remain separately bound inputs.

## Historical custody

The [original acceptance receipt](../../../../research/digit-carry/carry-profiles/one-low-two-back-eight-departure/historical-originals/ROOT_ADMISSION_EIGHT_ODD.json) and [original source package](../../../../research/digit-carry/carry-profiles/one-low-two-back-eight-departure/historical-originals/source/SOURCE_PACKET.json) remain exact. They retain their original namespace, paths, runtime and failure history. The canonical source and audit each have one reversible import-only change; all other bytes are preserved. See the [mathematical report](../../../../reports/digit-carry/carry-profiles/one-low-two-back-eight-departure/README.md) for the conditional claims and explicit limits.

No FirstDeparture result or unconditional conclusion about the 196 conjecture is introduced.
