# Preserved dependency cache

`DecimalSafeRuns-restored-source-object.tar.gz` preserves the unchanged established source and its already compiled object. Original restoration provenance: `dependency-restore.json`. This additive preservation executed no Lean compiler or kernel checker.

## Exact identities

| Artifact | Bytes | SHA256 |
| --- | ---: | --- |
| `DecimalSafeRuns-restored-source-object.tar.gz` | 178195 | `6a6e3439fd828523b50c179d0e165af3d20dad0fbd5f07c0d9c3536637a74551` |
| `P196/Agent1Pr104Repair/DecimalSafeRuns.lean` | 6783 | `0224db0f66a10461a5333b2fdddcd810fb4351331b51254123a01fd1213465a6` |
| `P196/Agent1Pr104Repair/DecimalSafeRuns.olean` | 527528 | `882d23177fc01c608f07ec8fec37641c3dfe8ca849d2ef3f6b4c337df980e2fd` |

Original source: `/workspace/scratch/b18db2e8ff6b/repo/lean/P196/Agent1Pr104Repair/DecimalSafeRuns.lean`.

Restored source and object: `/tmp/p196-r530-semantic-cache/P196/Agent1Pr104Repair/DecimalSafeRuns.lean` and `/tmp/p196-r530-semantic-cache/P196/Agent1Pr104Repair/DecimalSafeRuns.olean`.

The restored module imports `P196.Foundations.LychrelDigitSums`. Its reused object remains at `/workspace/scratch/b18db2e8ff6b/repo/lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.olean`, 13922984 bytes, SHA256 `a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4`. Other established imports remain in that original cache. The archive contains exactly the two `DecimalSafeRuns` files; it is not a standalone Lean dependency distribution.

## Restore without compilation

The commands below restore the archive into a separate directory, retaining existing established dependencies through directory symlinks. Paths assume this session's source checkout and Lean4.19.0 toolchain remain available. For another checkout, change the three `P196_*` paths while retaining matching dependency objects. A source-only checkout requires its established dependency cache first.

```bash
export P196_SEMANTIC_DIR=/workspace/scratch/2636d75f0462/letter18_semantic
export P196_RESTORE_CACHE=/tmp/p196-r530-semantic-restored
export P196_ORIGINAL_CACHE=/workspace/scratch/b18db2e8ff6b/repo/lean/.lake/build/lib/lean
python - <<'PY'
import hashlib
import os
from pathlib import Path
import tarfile

semantic = Path(os.environ['P196_SEMANTIC_DIR'])
target = Path(os.environ['P196_RESTORE_CACHE'])
base = Path(os.environ['P196_ORIGINAL_CACHE'])
archive = semantic / 'DecimalSafeRuns-restored-source-object.tar.gz'
expected = {
    'P196/Agent1Pr104Repair/DecimalSafeRuns.lean':
        '0224db0f66a10461a5333b2fdddcd810fb4351331b51254123a01fd1213465a6',
    'P196/Agent1Pr104Repair/DecimalSafeRuns.olean':
        '882d23177fc01c608f07ec8fec37641c3dfe8ca849d2ef3f6b4c337df980e2fd',
}
assert hashlib.sha256(archive.read_bytes()).hexdigest() == \
    '6a6e3439fd828523b50c179d0e165af3d20dad0fbd5f07c0d9c3536637a74551'
foundation = base / 'P196/Foundations/LychrelDigitSums.olean'
assert hashlib.sha256(foundation.read_bytes()).hexdigest() == \
    'a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4'

with tarfile.open(archive, 'r:gz') as bundle:
    assert {member.name for member in bundle.getmembers()} == set(expected)
    for name, digest in expected.items():
        member = bundle.getmember(name)
        assert member.isfile()
        content = bundle.extractfile(member).read()
        assert hashlib.sha256(content).hexdigest() == digest
        destination = target / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        if destination.exists() or destination.is_symlink():
            assert destination.read_bytes() == content
        else:
            destination.write_bytes(content)

for established in (base / 'P196').iterdir():
    destination = target / 'P196' / established.name
    if not destination.exists() and not destination.is_symlink():
        destination.symlink_to(established.resolve(), target_is_directory=established.is_dir())
PY
export PATH=/tmp/lean-4.19.0-linux/bin:$PATH
export LEAN_PATH="$P196_SEMANTIC_DIR:$P196_RESTORE_CACHE"
```

The symlinks are necessary because the isolated `P196` root must also expose its established imported modules. The original successful restoration compiled only the unchanged `DecimalSafeRuns` source; `Foundation` and other existing dependencies were reused. Original successful module compilation and checker commands remain in `README.md`, `compile.json`, `verification.json`, and `Inserted18Columns-original-compilation.json`.

## Object identity timing

`Inserted18Columns-original-compilation.json` preserves the original successful compilation command, working directory, exit0, tool wall time0.462815384 seconds, and empty tool output. Its exact later object identity is `94a82033a77a38db0b1a00afbb8546c224eb5810118c9b9199564fc07cbec104`. A distinct pre-checker hash for this object was not separately recorded.

For `Inserted18FiniteHorizon.olean`, `compile.json` recorded SHA256 `a40f349486e998cb29d813058266d66530fcf338513a484a61cfb09464873a43` before the checker. The later post-checker `manifest.json` recorded the same hash. No additional immediate paired pre/post-checker hash collection was performed. Both modules are explicitly named in the original successful kernel replay output.
