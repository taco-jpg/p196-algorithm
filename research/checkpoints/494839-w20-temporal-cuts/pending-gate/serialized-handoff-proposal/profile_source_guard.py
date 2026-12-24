import hashlib, json, os, shutil, subprocess
from pathlib import Path

BASE = "e3daa7fa3883510d57441a65b93c2f9e4057f73a"
PROFILE_BASE = "df040211b2bfb2d518ac6ef309928368ec0a9bc9"
EXPECTED_VERIFIER = "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
EXPECTED_MODULES = {
    "P196.W20ScalarT240.PrefixWindowEdges",
    "P196.W20ScalarT240.PrefixWindowEdgeTable",
    "P196.W20ScalarT240.SavedFiveCuts",
    "P196.W20ScalarT240.SavedFiveThreeCuts",
    "P196.W20ScalarT240.SavedFiveSpecial52",
    "P196.W20ScalarT240.SavedFivePhase53",
    "P196.W20ScalarT240.SavedFiveValues",
    "P196.W20ScalarT240.SavedFiveCarry",
    "P196.W20ScalarT240.PrefixWindowRefined",
    "P196.W20ScalarT240.PrefixWindowRefinedTable",
}
NEW_PROJECTS = ("W20PrefixWindowEdges", "W20SavedFiveCuts", "W20PrefixWindowRefined")
PROFILE_PROJECTS = ("W20PrefixTransport", "W20PrefixWindow45", "W20PrefixWindowForward")
PROTECTED = (
    "tools/verify.py", "tools/lean_source.py", "lean/lean-toolchain",
    "lean/lakefile.toml", "lean/lakefile.lean", "lean/lake-manifest.json",
)

def git(*args):
    return subprocess.check_output(["git", *args], text=True)

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

git("cat-file", "-e", BASE + "^{commit}")
head = git("rev-parse", "HEAD").strip()
assert head == os.environ["GITHUB_SHA"], "checkout differs from workflow source"
subprocess.run(["git", "diff", "--exit-code", "HEAD", "--", "lean/P196",
                "lean/registry.json", "lean/registry.d", *PROTECTED], check=True)
changed = [line.split("\t") for line in git(
    "diff", "--name-status", "--no-renames", BASE, "HEAD", "--", "lean/P196").splitlines()]
expected = {("A", "lean/" + m.replace(".", "/") + ".lean") for m in EXPECTED_MODULES}
assert {tuple(x) for x in changed} == expected, "expected exactly ten new Lean sources; do not reconcile newer main here"
registry_changes = {tuple(x.split("\t")) for x in git(
    "diff", "--name-status", "--no-renames", BASE, "HEAD", "--",
    "lean/registry.json", "lean/registry.d").splitlines()}
assert registry_changes == {("A", "lean/registry.d/" + p + ".json") for p in NEW_PROJECTS}, "unexpected registry change"
assert not git("diff", "--name-only", BASE, "HEAD", "--", *PROTECTED).strip(), "canonical gate input changed"

projects = {p: json.loads(Path("lean/registry.d/" + p + ".json").read_text())[p]
            for p in NEW_PROJECTS}
assert {m for p in projects.values() for m in p["modules"]} == EXPECTED_MODULES
assert sum(len(p["endpoints"]) for p in projects.values()) == 40

receipt_path = Path("reports/research/W20PrefixWindow45/verification.json")
manifest_path = Path("reports/research/W20PrefixWindow45/source_manifest.json")
receipt = json.loads(receipt_path.read_text())
manifest = json.loads(manifest_path.read_text())
assert receipt["status"] == "passed" and receipt["mode"] == "changed"
assert receipt["source_commit"] == BASE and receipt["base"] == PROFILE_BASE
assert manifest["source_commit"] == BASE and manifest["base_commit"] == PROFILE_BASE
assert receipt["verification_script_sha256"] == EXPECTED_VERIFIER == sha("tools/verify.py")
assert receipt["verification_support_sha256"]["lean_source.py"] == sha("tools/lean_source.py")
toolchain = Path("lean/lean-toolchain").read_text().strip()
assert receipt["toolchain"] == toolchain
assert set(receipt["allowed_axioms"]) == {"Classical.choice", "Quot.sound", "propext"}
for name in ("rules", "build", "kernel_replay", "axioms"):
    assert receipt["phases"][name]["status"] == "passed", "profile phase not accepted: " + name
    assert not receipt["phases"][name].get("errors", []), "profile phase has errors: " + name
assert receipt["phases"]["kernel_replay"]["incomplete_count"] == 0

tree_data = {"modules": receipt["source_modules_sha256"],
             "registry": receipt["registry_sha256"], "toolchain": receipt["toolchain"]}
assert hashlib.sha256(json.dumps(tree_data, sort_keys=True).encode()).hexdigest() == receipt["source_tree_sha256"]
profile_regs = {p: json.loads(git("show", BASE + ":lean/registry.d/" + p + ".json"))[p]
                for p in PROFILE_PROJECTS}
profile_modules = sorted({m for p in profile_regs.values() for m in p["modules"]})
assert len(profile_modules) == 11
assert set(receipt["requested_build_modules"]) == set(profile_modules)
assert set(receipt["requested_audit_projects"]) == set(PROFILE_PROJECTS)
assert receipt["phases"]["axioms"]["endpoint_entries_checked"] == 38
for identifier, project in profile_regs.items():
    audit = receipt["endpoint_audits"][identifier]
    assert set(audit["requested"]) == set(project["endpoints"])
    assert set(audit["observed_axioms"]) == set(project["endpoints"])
    assert all(set(xs) <= {"Classical.choice", "Quot.sound", "propext"}
               for xs in audit["observed_axioms"].values())
for module in profile_modules:
    path = "lean/" + module.replace(".", "/") + ".lean"
    assert sha(path) == receipt["source_modules_sha256"][module] == manifest["source_files"][path]["sha256"]
    assert Path(path).stat().st_size == manifest["source_files"][path]["bytes"]
    assert module in receipt["phases"]["kernel_replay"]["accepted_module_keys"]

for src, name in ((receipt_path, "verification-fresh-e3daa7fa.json"),
                  (manifest_path, "source_manifest-fresh-e3daa7fa.json")):
    dst = src.with_name(name)
    if dst.exists():
        assert dst.read_bytes() == src.read_bytes(), "existing accepted archive differs: " + str(dst)
    else:
        shutil.copyfile(src, dst)
binding = {
    "status": "accepted-profile-source-validated; cache-not-yet-validated",
    "profile_source_commit": BASE,
    "profile_source_tree_sha256": receipt["source_tree_sha256"],
    "profile_receipt_sha256": sha(receipt_path),
    "profile_manifest_sha256": sha(manifest_path),
    "profile_run_id": 51552516458, "profile_run_attempt": 1,
    "profile_modules": profile_modules,
    "followon_source_commit": head,
    "followon_modules": sorted(EXPECTED_MODULES),
    "expected_cache_key": "w20-window-profile-e3daa7fa3883510d57441a65b93c2f9e4057f73a-51552516458-1",
}
Path(os.environ["RUNNER_TEMP"], "w20-temporal-cuts-cache-binding.json").write_text(
    json.dumps(binding, indent=2) + "\n")
print("Accepted profile receipt archived; exactly ten new Lean sources and three new registry entries.")
