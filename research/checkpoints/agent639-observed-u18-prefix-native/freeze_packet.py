"""Freeze the actual new proof and its existing verification records."""
from datetime import datetime, timezone
import gzip
import hashlib
import json
from pathlib import Path
import shutil

ROOT = Path(__file__).resolve().parent
OUT = ROOT.parent / "observed_u18_publication639" / "files"
MODULE = "P196.Direct196Nongrowth.ObservedU18Prefix"
SOURCE = ROOT / "P196/Direct196Nongrowth/ObservedU18Prefix.lean"
AUDIT = ROOT / "ImportedAudit.lean"
OBJECT = SOURCE.with_suffix(".olean")
EXPECTED_SOURCE = "3cbfcf26d9d894d80a520456d00b97c36d1ae1e941fa6e16869ccfe7cfc94f46"
EXPECTED_AUDIT = "0631df2f0eb53c13c58665b6fdab9ceb4f17a6127fd60c9decef76fc2e6306bf"


def pin(path):
    data = path.read_bytes()
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def save(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")


assert pin(SOURCE)["sha256"] == EXPECTED_SOURCE
assert pin(AUDIT)["sha256"] == EXPECTED_AUDIT
object_pin = pin(OBJECT)
stages = [json.loads((ROOT / "logs" / (name + ".json")).read_text())
          for name in ("01_compile", "02_replay", "03_audit")]
for stage in stages:
    assert stage["returncode"] == 0 and stage["provider_objects_unchanged"]
    assert stage["proof_source_sha256"] == EXPECTED_SOURCE
    assert stage["audit_source_sha256"] == EXPECTED_AUDIT
    assert stage["source_sha256_after"] == stage["source_sha256"]
    assert stage["object_sha256_after"] == object_pin["sha256"]
assert stages[1]["same_object_preserved"]
compile_log = (ROOT / "logs/01_compile.log").read_text()
audit_log = (ROOT / "logs/03_audit.log").read_text()
assert compile_log == audit_log
endpoints = ("prefix27306", "prefix28306", "prefix74286")
for endpoint in endpoints:
    expected = "'" + MODULE + "." + endpoint + "' depends on axioms: [propext, Quot.sound]"
    assert expected in audit_log
assert len(audit_log.splitlines()) == 3
preparation = json.loads((ROOT / "PREPARATION.json").read_text())
review = ROOT / "INDEPENDENT_SPECIFICATION_REVIEW607.json"
assert pin(review)["sha256"] == "066e5196ff89591f2d4bf7c2d9026dd65e31bf1bf3a563e4958716db23c536f8"

result = {
    "status": "COMPILE_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT_PASS",
    "recorded_utc": datetime.now(timezone.utc).isoformat(),
    "owner": "Serotine639 / actual196_frontier under manager599",
    "module": MODULE,
    "claim": {"task": "p196-observed-u18-prefix-dd8919-first-native", "fence": 1,
              "announcement_event": 16809},
    "original_source_commit": "dd8919dffa3899454662f5236922288e4ed3e952",
    "source": pin(SOURCE), "audit": pin(AUDIT), "object": object_pin,
    "original_source_unchanged": True, "original_full_audit_unchanged": True,
    "public_contracts": [
        {"theorem": MODULE + ".prefix27306", "literal_arguments": 5,
         "minimum_width": 9, "prefix": [11, 7, 18, 10, 8, 9, 6, 16, 10],
         "forced_high_index": 7},
        {"theorem": MODULE + ".prefix28306", "literal_arguments": 5,
         "minimum_width": 10, "prefix": [11, 7, 18, 12, 11, 9, 2, 1, 13, 12],
         "forced_high_index": 8},
        {"theorem": MODULE + ".prefix74286", "literal_arguments": 5,
         "minimum_width": 8, "prefix": [11, 7, 18, 1, 14, 9, 9, 8],
         "forced_high_index": 5},
    ],
    "common_hypotheses": "An arbitrary supplied coefficient function q, width L, Admissible L q, the stated width lower bound, and exact equality of the supplied finite prefix.",
    "common_conclusion": "For the SAME actual iterPairs q L 6 row: head = 8, coefficient at the stated index > 9, and not BadWord at its actual resulting width.",
    "branch_coverage": "All 64 six-step choices of high inner carry; actual_forward_admitted supplies every actual transition. No supplied clock or selected-branch premise is required.",
    "observations_scope": "The associations with literal196 ages27306/28306/74286 remain computational. The proved statements are conditional on the supplied prefixes and do not assert those orbit occurrences.",
    "global_P196_resolved": False,
    "axioms": {MODULE + "." + endpoint: ["propext", "Quot.sound"] for endpoint in endpoints},
    "stages": stages,
    "native_calls": 3, "failed_native_calls": 0,
    "provider_compile_calls": 0, "provider_replay_calls": 0, "census_executions": 0,
    "total_wall_seconds": sum(stage["wall_seconds"] for stage in stages),
    "total_child_cpu_seconds": sum(stage["child_user_seconds"] + stage["child_system_seconds"] for stage in stages),
    "provider_reuse": preparation["providers"],
    "independent_source_review": pin(review),
    "review_history_note": "The unchanged independent review recorded native pending when authored. The separate three completed native receipts now establish verification; its historical wording has not been rewritten.",
    "publication_parent_coordination": "Sole publisher630 serializes this packet after current PR520 head83253aed8121428330e64f6994061059e5a0f2fe. This script creates no Git commit or ref.",
}
save(ROOT / "RESULT.json", result)

readme = """# Verified exclusions for the three observed U18 prefixes

The original `ObservedU18Prefix` source from commit
`dd8919dffa3899454662f5236922288e4ed3e952` passed its first strict Lean 4.19
compilation, default official same-object replay, and unchanged complete
imported audit. Each theorem has five literal inputs: `q`, `L`, admissibility,
the width lower bound, and the exact supplied prefix. The only reported axioms
are `propext` and `Quot.sound`.

| Theorem | Required prefix | Minimum L | Forced high index after six steps |
| --- | --- | ---: | ---: |
| `prefix27306` | `[11,7,18,10,8,9,6,16,10]` | 9 | 7 |
| `prefix28306` | `[11,7,18,12,11,9,2,1,13,12]` | 10 | 8 |
| `prefix74286` | `[11,7,18,1,14,9,9,8]` | 8 | 5 |

All three conclusions concern the SAME `iterPairs q L 6` row at its actual
resulting width. Its head is8, its specified coefficient exceeds9, and it is
not `BadWord`. The finite-prefix abstraction covers all64 inner-carry paths;
the accepted `actual_forward_admitted` theorem places every actual whole-row
transition in that abstraction. No phase or selected-path assumption is
added. These results eliminate these prefix extensions from a six-step
terminal bad-row obligation.

The ages in the theorem names come from the separately archived decimal196
census. Their actual occurrence is computational evidence, not a proposition
proved by this module. P196 remains unresolved. The original source header
that said verification was pending is retained byte-for-byte; `RESULT.json`
and the actual stage records give its new verification status.

## Native evidence

The runner used one worker,180 CPU seconds/210 wall seconds per stage,8GiB
address space, and a64MiB stack. All three first attempts succeeded:

| Stage | Wall seconds | Scope |
| --- | ---: | --- |
| `01_compile` | 87.170599 | New source only, warnings treated as errors |
| `02_replay` | 13.316481 | Default official checker, exact emitted object |
| `03_audit` | 3.067695 | Three unchanged complete five-input contracts and axiom queries |

Every actual command, source hash, object hash, timing, and log hash is saved.
The replay's pre/post object hashes agree. All accepted provider objects are
unchanged, with zero provider compile/replay calls. No census was rerun.
The three project dependencies are exactly Foundation, PrefixInverse, and
ActualPrefix; their original source/object pins and custody metadata are in
`PREPARATION.json`. They were symlinked from the existing authenticated
exact38 cache. Standard-library files and the official runtime were reused.

The independent source review by607 is included unchanged. It predates the
native run and deliberately retains that historical verification status.
There were no source repairs or failed native attempts in this packet.

The `.olean.gz` file is a deterministic, lossless carrier of the actual new
object. Its decompressed SHA256 is recorded in `RESULT.json`. The archived
runner documents the original639 claim and must not be presented as another
agent's authorization or identity. Any later verification must preserve its
own actual command and identity; the exact three commands are already in the
stage records. No canonical source-tree or main-ref mutation occurred here.
"""
(ROOT / "README.md").write_text(readme)
OUT.mkdir(parents=True, exist_ok=True)
assert not any(OUT.iterdir())
copy_plan = {
    "P196/Direct196Nongrowth/ObservedU18Prefix.lean.in": SOURCE,
    "ImportedAudit.lean.in": AUDIT,
    "RESULT.json": ROOT / "RESULT.json",
    "PREPARATION.json": ROOT / "PREPARATION.json",
    "CLAIM.json": ROOT / "CLAIM.json",
    "INDEPENDENT_SPECIFICATION_REVIEW607.json": review,
    "README.md": ROOT / "README.md",
    "run_stage.py": ROOT / "run_stage.py",
    "freeze_packet.py": Path(__file__),
}
for directory in ("logs", "attempts"):
    for source_path in (ROOT / directory).rglob("*"):
        if source_path.is_file():
            copy_plan[str(source_path.relative_to(ROOT))] = source_path
for relative, source_path in copy_plan.items():
    target = OUT / relative
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source_path, target)
compressed = OUT / "P196/Direct196Nongrowth/ObservedU18Prefix.olean.gz"
compressed.write_bytes(gzip.compress(OBJECT.read_bytes(), compresslevel=9, mtime=0))
assert hashlib.sha256(gzip.decompress(compressed.read_bytes())).hexdigest() == object_pin["sha256"]
entries = [{"path": str(path.relative_to(OUT)), **pin(path)}
           for path in sorted(OUT.rglob("*")) if path.is_file()]
manifest = {
    "status": "FROZEN_NEW_MODULE_PACKET_ALL_THREE_GATES_PASS",
    "suggested_checkpoint_prefix": "research/checkpoints/agent639-observed-u18-prefix-native",
    "files": entries, "file_count_excluding_manifest": len(entries),
    "bytes_excluding_manifest": sum(entry["bytes"] for entry in entries),
    "new_object": {"compressed_path": str(compressed.relative_to(OUT)),
                   "compressed": pin(compressed), "decompressed": object_pin},
    "provider_binaries_included": False,
    "no_git_ref_or_commit_created": True,
}
save(OUT / "MANIFEST.json", manifest)
print(json.dumps({"status": manifest["status"], "directory": str(OUT),
                  "files_including_manifest": len(entries) + 1,
                  "bytes_including_manifest": manifest["bytes_excluding_manifest"] + (OUT / "MANIFEST.json").stat().st_size,
                  "result": pin(ROOT / "RESULT.json"), "manifest": pin(OUT / "MANIFEST.json"),
                  "object": object_pin, "compressed": pin(compressed)}, indent=2))
