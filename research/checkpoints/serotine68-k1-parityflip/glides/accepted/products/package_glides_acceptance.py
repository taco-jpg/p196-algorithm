#!/usr/bin/env python3
"""Read-only intake of the actual successful glides artifact; no native execution."""
from pathlib import Path
import hashlib
import json
import re
import zipfile

ROOT = Path(__file__).resolve().parents[1]
ART = ROOT / "evidence/ci51671308734/original"
OUT = ROOT / "evidence/ci51671308734/accepted8"
SOURCE = "952375de0b3cda0161d4e798df36956a0e921729"
BASE = "6726e5fec0fde2f5969bfe60a69610db94a66e37"
CP = "research/checkpoints/serotine68-k1-parityflip"
NEW = ["P196.K1Finite.StoredComplementCarries", "P196.K1Finite.IndependentComplementGlides"]
PERIODIC = "P196.K1Finite.PeriodicComplementCarries"
FACETS = (".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace", ".c", ".c.hash")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def info(raw):
    return {"bytes": len(raw), "sha256": sha(raw)}


def read(path):
    assert path.is_file() and not path.is_symlink(), path
    return path.read_bytes()


def actual(relative):
    return read(ART / relative)


def pinned_json(relative, pin):
    raw = actual(relative)
    assert sha(raw) == pin, relative
    return json.loads(raw)


def source_path(module):
    return "lean/" + module.replace(".", "/") + ".lean"


def facet_path(module, suffix):
    folder = "lean/.lake/build/ir/" if suffix in (".c", ".c.hash") else "lean/.lake/build/lib/lean/"
    return folder + module.replace(".", "/") + suffix


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    run = pinned_json("run.json", "c0501637ce2f7cce4fdba5b4736813d6ad659e0237e2a6e234c876f2406dca43")
    canonical = pinned_json("canonical.json", "219688d53df2b17eb4988b3486c5f1825a03f82ccd654b1a794e61352e209e5d")
    old = pinned_json("baseline-acceptance/run.json", "2ae0a0ddaab68d3313b4bb2bfd5660763548658a704e7ce1aca5ed7600d08437")
    old_canonical = pinned_json("baseline-acceptance/canonical.json", "bb2e589386c0ff7ee66b39f8cb4dc1c79fe968163f0400afb55d9cf500a73794")
    assert run["status"] == canonical["status"] == old["status"] == old_canonical["status"] == "passed"
    assert not run["errors"] and not canonical["errors"] and not old["errors"] and not old_canonical["errors"]
    assert run["source_commit"] == canonical["source_commit"] == SOURCE
    assert run["base"] == canonical["base"] == old["source_commit"] == old_canonical["source_commit"] == BASE
    assert canonical["compiler_version"] == "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)"
    assert canonical["verification_script_sha256"] == "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
    assert canonical["verification_support_sha256"] == {"lean_source.py": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"}
    assert set(canonical["allowed_axioms"]) == ALLOWED
    assert run["checker_source_commit"] == "e11f65c651edd58d68ba260015d2bfde5102cd7f"
    assert run["checker_binary_sha256"] == "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
    assert run["new_cache_intake"]["accepted_module_keys"] == {}
    assert len(run["new_mathematical_endpoints"]) == 8 and run["imported_type_contract_count"] == 19
    retained = run["retained_files"]

    def original(path):
        row = retained[path]
        raw = actual(row["artifact_path"])
        assert info(raw) == {k: row[k] for k in ("bytes", "sha256")}, path
        return raw

    # Check every original retained file, including actual products and audits.
    for path in retained:
        original(path)
    assert len(run["source_sha256"]) == 52
    assert set(run["facets_after_build"]) == set(run["facets_after_canonical"]) == set(run["facets_at_end"]) == set(run["source_sha256"])
    toolchain = original("lean/lean-toolchain").decode().strip()
    assert toolchain == canonical["toolchain"] == "leanprover/lean4:v4.19.0"
    accepted = dict(run["all_dependency_keys"], **run["new_official_acceptances"])
    assert set(accepted) == set(run["source_sha256"])
    ledger = json.loads(original("lean/.lake/kernel-replay-ok.json"))
    for module, source_sha in run["source_sha256"].items():
        assert sha(original(source_path(module))) == source_sha == canonical["source_modules_sha256"][module]
        assert run["facets_after_build"][module] == run["facets_after_canonical"][module] == run["facets_at_end"][module]
        assert set(run["facets_at_end"][module]) == set(FACETS)
        for suffix in FACETS:
            assert info(original(facet_path(module, suffix))) == run["facets_at_end"][module][suffix]
        key = sha(toolchain.encode() + original(facet_path(module, ".olean")) + original(facet_path(module, ".trace")))
        assert key == accepted[module] == ledger[module], module
    expected_protected = dict(old["all_dependency_keys"])
    expected_protected[PERIODIC] = old["new_official_acceptances"][PERIODIC]
    assert len(expected_protected) == 50 and run["all_dependency_keys"] == expected_protected
    for module in expected_protected:
        assert run["source_sha256"][module] == old["source_sha256"][module]
        assert run["all_dependency_facets"][module] == old["facets_at_end"][module] == run["facets_at_end"][module]
    assert run["dependency_intake"]["reconstructed_modules"] == []
    assert run["dependency_intake"]["fresh_replayed_dependencies"] == []
    assert run["dependency_intake"]["restored_ledger_entries_from_pinned_actual_acceptance"] == {}

    executed = {}
    for name, row in run["stages"].items():
        if name == "02a_retained_new_freshness":
            assert row["status"] == "not-needed"
            continue
        assert row["status"] == "passed" and row["returncode"] == 0
        assert not row["wall_timeout"] and not row["interrupted"]
        raw = actual(row["log"])
        assert len(raw) == row["log_bytes"] and sha(raw) == row["log_sha256"]
        executed[name] = {k: row[k] for k in ("command", "log", "log_sha256", "wall_seconds", "returncode")}
    assert len(executed) == 9
    assert run["stages"]["06_canonical"]["command"][1:4] == ["tools/verify.py", "--changed", BASE]
    for stage in ("04_stored_strict", "05_glides_strict"):
        cmd = run["stages"][stage]["command"]
        assert "-DwarningAsError=true" in cmd and "-DautoImplicit=false" in cmd and "-DElab.async=false" in cmd
        assert not set(cmd) & {"-o", "-i", "-c"}
    replay = canonical["phases"]["kernel_replay"]
    assert replay["status"] == "passed" and not replay["errors"] and replay["incomplete_count"] == 0
    assert replay["module_count"] == 3 and replay["accepted_unchanged_count"] == 1 and replay["requested_replay_count"] == 2
    assert set(replay["accepted_module_keys"]) == set(NEW) | {PERIODIC}
    assert run["new_official_acceptances"] == {m: replay["accepted_module_keys"][m] for m in NEW}
    assert canonical["phases"]["axioms"]["endpoint_entries_checked"] == 26
    for phase in ("rules", "build", "axioms"):
        assert canonical["phases"][phase]["status"] == "passed" and not canonical["phases"][phase].get("errors")
    for project in canonical["endpoint_audits"].values():
        assert set(project["requested"]) == set(project["observed_axioms"])
        assert all(set(a) <= ALLOWED for a in project["observed_axioms"].values())
    assert set(run["imported_type_axioms"]) == set(NEW)
    assert run["source_sha256"][NEW[0]] == "a4a4ac3cc37b64a806e334185bea533302af87f201574c96580e6ae75d9a4a71"
    assert run["source_sha256"][NEW[1]] == "4bd75cb90df22283b59cbd4d9474d58c49dfbe8c99f2a7f6b38a34e7e3fd5811"
    assert sha(original(CP + "/glides/run_glides_gate.py")) == "3463487e7932c42d9b39155c6faaf2c558026f941111239d715bc158a6a76472"
    old_stored = read(ROOT / "evidence/ci51668838721/original/selected/files" / source_path(NEW[0]))
    assert sha(old_stored) == "cb9ce728fe55069d9957cccea04198ffd3965a604619e08abcc6558108d13c30"
    assert original(source_path(NEW[0])) == old_stored.replace(b"private theorem steadyComplement_of_coefficients\n", b"theorem steadyComplement_of_coefficients\n", 1)
    for module, stage in zip(NEW, ("07_stored_types", "08_glides_types")):
        text = actual(run["stages"][stage]["log"]).decode()
        pairs = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text)
        observed = {name: [a.strip() for a in axioms.split(",") if a.strip()] for name, axioms in pairs}
        assert len(pairs) == len(observed) == (10 if module == NEW[0] else 9)
        assert observed == run["imported_type_axioms"][module]
        assert all(set(a) <= ALLOWED for a in observed.values())

    members = {}
    for module in NEW:
        members[source_path(module)] = original(source_path(module))
        for suffix in FACETS:
            path = facet_path(module, suffix)
            members[path] = original(path)
    for name in ("run.json", "canonical.json", "rules.json", "ledger_before_canonical.json", "ledger_after_canonical.json"):
        members["reports/" + name] = actual(name)
    for row in run["stages"].values():
        if "log" in row:
            members[row["log"]] = actual(row["log"])
    for path in retained:
        if path.startswith(CP + "/glides/"):
            members[path] = original(path)
    for path in ("lean/lean-toolchain", "lean/lakefile.toml", "lean/registry.d/K1SteadyComplement.json", "lean/registry.d/K1IndependentComplementGlides.json"):
        members[path] = original(path)
    review = {
        "status": "CHECKED_ACTUAL_GLIDES8_AND_EXISTING_HELPER_EXPORT",
        "source_commit": SOURCE, "run_id": 51671308734, "job_id": 159724095242,
        "new_mathematical_endpoint_count": 8, "total_new_endpoint_count_this_work": 62,
        "reverified_existing_endpoint_count": 10, "helper_export_new_mathematical_credit": 0,
        "actual_artifact": {"id": 17801818860, "bytes": 16751040, "sha256": "164fad5e1af60cdb923e6755253ce93b84ae692e646e25daf9b2da9b8a9d15b9"},
        "raw_run": info(actual("run.json")), "raw_canonical": info(actual("canonical.json")),
        "retained_files_independently_checked": len(retained), "source_count": 52,
        "facet_count": 52 * 7, "protected_dependency_count": 50,
        "accepted_module_keys": run["new_official_acceptances"],
        "new_module_facets": {m: run["facets_at_end"][m] for m in NEW},
        "source_sha256": {m: run["source_sha256"][m] for m in NEW},
        "canonical_replay": replay, "explicit_imported_axioms": run["imported_type_axioms"],
        "executed_stages": executed, "native_commands_during_packaging": [],
        "dependency_evidence": {"accepted_parent": "9becd60df979a3f26b9de7aad42f02224b22d2ac", "native_parent": BASE, "accepted_run_id": 51668838721, "protected_keys": run["all_dependency_keys"]},
        "scope": "Exact independent coefficient/carry glides of four original stored lattices, all natural shifts. No physical-centre realization or original196 conclusion.",
    }
    review_raw = (json.dumps(review, indent=2, sort_keys=True) + "\n").encode()
    members["REVIEW.json"] = review_raw
    manifest = {"source_commit": SOURCE, "run_id": 51671308734, "files": {p: info(b) for p, b in sorted(members.items())}}
    manifest_raw = (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode()
    members["MANIFEST.json"] = manifest_raw
    archive = OUT / "accepted8.zip"
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for path, raw in sorted(members.items()):
            item = zipfile.ZipInfo(path, date_time=(2026, 12, 24, 0, 0, 0))
            item.compress_type = zipfile.ZIP_DEFLATED
            item.external_attr = 0o100644 << 16
            z.writestr(item, raw)
    archive_raw = read(archive)
    part_rows = []
    for index, start in enumerate(range(0, len(archive_raw), 300000)):
        raw = archive_raw[start:start + 300000]
        name = f"accepted8.zip.part{index:03d}"
        (OUT / name).write_bytes(raw)
        part_rows.append({"path": name, **info(raw)})
    parts = {"archive": {"path": archive.name, **info(archive_raw)}, "part_bytes": 300000, "parts": part_rows, "member_count": len(members)}
    for name, raw in (("REVIEW.json", review_raw), ("MANIFEST.json", manifest_raw), ("PARTS.json", (json.dumps(parts, indent=2) + "\n").encode())):
        (OUT / name).write_bytes(raw)
    print(json.dumps({"output": str(OUT), "parts": parts, "review": info(review_raw), "manifest": info(manifest_raw), "new_acceptances": run["new_official_acceptances"]}, indent=2))


if __name__ == "__main__":
    main()
