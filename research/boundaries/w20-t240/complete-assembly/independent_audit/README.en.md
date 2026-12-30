> **Maintained English reading copy.** The [preserved original](README.md) remains unchanged. Links and runnable locations below use the canonical subject layout. Verification and source-byte claims belong only to their recorded historical source/module identities; verification of the renamed modules remains pending.

# Independent audit of the W20 assembly control

## Current source correspondence

The canonical [Assembly report](../../../../../reports/boundaries/scalar-240/complete-raw-return-assembly.md), [AssemblyData](../../../../../lean/P196/Boundaries/Scalar240/Assembly/AssemblyData.lean), [AssemblyStep](../../../../../lean/P196/Boundaries/Scalar240/Assembly/AssemblyStep.lean), and [ScalarPairing](../../../../../lean/P196/Boundaries/Scalar240/Core/ScalarPairing.lean) have a separate [successful historical Lean receipt](../../../../../reports/boundaries/scalar-240/complete-raw-return-assembly/evidence/verification.json). The draft/pending wording below records this computational audit's earlier context. Its 1,920 saved single-edge checks and 240 exterior checks remain computational evidence and are not a complete cap or a compiler receipt.

## Preserved computational audit

Computational/source audit: PASS. This is not a Lean verification claim.

The original control script and its fixture/sample files were left unchanged.
The audit parsed the exact head and tile tables from pinned repository source
at `becb5246df580cdf1a108cacb4d5fcd212b1276e`, compared them to the fixture,
and replayed precisely the 1920 already saved accepted local edges. No new
samples, cap-cycle search, SAT query, or search-frontier change was made.

The independent Python replay uses integer polynomial evaluation and repeated
`divmod` for canonical decimal digits. This differs from the original JS
Horner evaluator and decimal-string conversion. It also recomputes both
original physical exits and the actual `P8UniversalPump.nextCore` marker.
Every sample agrees with both complete core and complete word targets.

For all 240 phases, a second finite audit checks actual exterior inlet,
overflow, preceding high digit, aligned exterior pairing, scalar-stock
normalization, stock-length update, and consumed next exterior cell.
Tile winding occurs at source phases 76, 156, and 236. At source phase239,
`cut % 20 = 0`, the preceding high digit is6, overflow is0, and winding is0;
the target is the true phase0 row.

At a zero cut index, `ports(t).p` correctly uses the normalization of the
entire reversed tile at its steady high carry. Replacing that carry lookup
by an unconditionally empty suffix would not implement the original index
formula. The control retains the correct modulo20 lookup.

The marker is the first digit of the normalized high cap when overflow is1;
it is not the outer final overflow digit1. `coreNext` follows the published
marker definition. The separate full-word check includes the actual final
overflow through canonical decimal conversion. The JS zero-value convention
is immaterial here: every complete template has positive integer value,
which the independent audit asserts for every sample.

Historical pre-gate correspondence (retained): Lean counterparts are the current separately owned AssemblyData/AssemblyStep
drafts: `exterior_facts_checked`, `stock_facts_checked`, and
`edge_normalized_pairing`. ScalarPairing provides the exact imported list
identities. Those sources require the parent-owned compilation/replay gate;
this audit does not replace it.

Current locations of the historical counterparts: [AssemblyData.lean](../../../../../lean/P196/Boundaries/Scalar240/Assembly/AssemblyData.lean), [AssemblyStep.lean](../../../../../lean/P196/Boundaries/Scalar240/Assembly/AssemblyStep.lean) and [ScalarPairing.lean](../../../../../lean/P196/Boundaries/Scalar240/Core/ScalarPairing.lean) are the current registered locations of the historical verified sources. The [fresh historical gate](../../../../../reports/boundaries/scalar-240/complete-raw-return-assembly/evidence/verification-fresh-e5c5b8d.json) covers five modules/43 endpoints; [AssemblySafety.lean](../../../../../lean/P196/Boundaries/Scalar240/Assembly/AssemblySafety.lean) additionally proves conditional ordinary safety at reserve1. This computational audit remains separate from those proofs. Use the [saved-data replay instructions](../README.en.md#reproduce-only-the-saved-audit) and [wrapper](../replay_saved.py); the original script retains its historical absolute root while the wrapper retargets only an isolated copy.

`audit-receipt.json` records exact source Git blobs, input/output file digests,
coverage, and boundary rows. `frozen-source-values.json` preserves the values
extracted from the pinned source so the comparison can be repeated without
trusting the original fixture alone.

## Replay the retained control

Run this from the repository root. The original auditor retains its historical absolute input path and original receipt hash. This recipe checks the retained input/script hashes, decodes the saved payloads, and adapts only that one path in a temporary copy. It leaves every repository input, source, and receipt unchanged.

```bash
python3 - <<'PY'
from pathlib import Path
import base64, gzip, hashlib, json, shutil, subprocess, sys, tempfile

saved = Path("research/boundaries/w20-t240/complete-assembly").resolve()
scratch = Path(tempfile.mkdtemp(prefix="p196-assembly-replay-"))
control, audit = scratch / "control", scratch / "audit"
control.mkdir()
audit.mkdir()
for name in ("assembly-control.cjs", "fixture.json"):
    shutil.copy2(saved / "control" / name, control / name)
for name in ("samples", "receipt"):
    encoded = (saved / "control" / (name + ".json.gz.b64")).read_bytes()
    (control / (name + ".json")).write_bytes(gzip.decompress(base64.b64decode(encoded)))
shutil.copy2(saved / "independent_audit/frozen-source-values.json", audit)
original = json.loads((saved / "independent_audit/audit-receipt.json").read_text())
for old_path, expected in original["files"].items():
    name = Path(old_path).name
    retained = (saved / "independent_audit" / name
                if name in ("audit.py", "frozen-source-values.json") else control / name)
    assert hashlib.sha256(retained.read_bytes()).hexdigest() == expected, name
text = (saved / "independent_audit/audit.py").read_text()
old = "ROOT = Path('/dev/shm/p196_494839_assembly_control')"
assert text.count(old) == 1
(audit / "audit.py").write_text(text.replace(old, f"ROOT = Path({str(control)!r})"))
subprocess.run([sys.executable, str(audit / "audit.py")], check=True)
replayed = json.loads((audit / "audit-receipt.json").read_text())
assert {k: v for k, v in replayed.items() if k != "files"} == {
    k: v for k, v in original.items() if k != "files"}
print("Replayed the retained 1920 edges and 240 exterior cases:", scratch)
PY
```

The predecessor recipe was executed successfully during the earlier organization pass. This repair changes only its checkpoint location; the repaired command has not been executed here. Every non-file field in its output matched the historical audit receipt, including all 1,920 samples, 240 exterior configurations, and boundary cases. Only scratch paths and the temporary auditor's path-adaptation hash differ. The four pinned source Git blobs recorded by the original audit were also checked against their exact `becb5246` snapshot. The replay uses the retained extracted source values; it does not introduce new samples, rerun the original sample generator, or replace Lean verification.
