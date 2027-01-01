"""Validate the exact current source, external48 fixtures and complete unit results."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess

def need(value, message):
    if not value:
        raise ValueError(message)

def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def plain(path, bound=16777216):
    path = Path(path)
    need(path.is_absolute() and path.resolve(strict=True) == path, "Canonical ordinary path")
    before = path.lstat()
    need(stat.S_ISREG(before.st_mode) and before.st_nlink == 1 and before.st_size <= bound,
         "Bounded ordinary file")
    raw = path.read_bytes()
    after = path.lstat()
    need((before.st_dev, before.st_ino, before.st_mode, before.st_size, before.st_mtime_ns)
         == (after.st_dev, after.st_ino, after.st_mode, after.st_size, after.st_mtime_ns)
         and len(raw) == before.st_size, "Complete unchanged file")
    return raw

def git(repo, *args):
    value = subprocess.run(["git", "-C", str(repo), *args], stdout=subprocess.PIPE,
                           stderr=subprocess.PIPE, timeout=60, check=False)
    need(value.returncode == 0 and not value.stderr and len(value.stdout) <= 67108864,
         "Complete bounded Git observation")
    return value.stdout

def observe(repo, selected):
    need(git(repo, "rev-parse", "HEAD").decode().strip() == selected["commit"], "Exact commit")
    need(git(repo, "rev-parse", "HEAD^{tree}").decode().strip() == selected["tree"], "Exact tree")
    need(not git(repo, "status", "--porcelain=v1", "-z", "--untracked-files=all"), "Clean source")
    names = git(repo, "ls-files", "-z").split(b"\0")
    need(names[-1] == b"" and len(names) - 1 == selected["files"], "Exact tracked file count")

def contract_inputs(root, controls):
    contract_raw = plain(controls / "fixed179-case-contract.json")
    fixture_raw = plain(controls / "fixed179-fixtures.json")
    need(pin(contract_raw) == root["case_contract"] and pin(fixture_raw) == root["fixture_index"],
         "Exact fixed179 contract and fixture index")
    contract, document = json.loads(contract_raw), json.loads(fixture_raw)
    need(contract["schema"] == "p196.fixed179.exact48-case-contract.v1"
         and document["schema"] == "p196.fixed179.exact-fixtures.v1"
         and contract["fixtures"] == root["fixture_index"]
         and contract["fixture_files"] == document["files"]
         and contract["source_files"] == root["source_pins"]
         and contract["expected_methods"] == root["fixed179_methods"]
         and contract["expected_method_count"] == 48
         and contract["source_file_count"] == 30 and contract["source_file_bytes"] == 5068797,
         "Exact existing48-case contract")
    rows = document["files"]
    need(type(rows) is list and len(rows) == 29
         and len({row["file"] for row in rows}) == 29
         and len({row["identity"]["git_blob"] for row in rows}) == 29
         and sum(row["identity"]["bytes"] for row in rows) == 7143719,
         "Complete29 original fixture bodies")
    for row in rows:
        path = row["canonical_path"]
        need(type(path) is str and path.startswith("research/")
             and "\\" not in path and all(x not in ("", ".", "..") for x in path.split("/"))
             and row["file"] == row["identity"]["git_blob"] + ".json"
             and "/" not in row["file"] and "\\" not in row["file"],
             "Exact canonical source and external fixture names")
    return contract, fixture_raw, rows

def create_plain(path, raw):
    need(not path.exists() and not path.is_symlink(), "New owned external file")
    descriptor = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    with os.fdopen(descriptor, "wb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    need(plain(path) == raw, "Complete external file readback")

def fixture_snapshot(root, controls, repo, evidence):
    contract, fixture_raw, rows = contract_inputs(root, controls)
    directory = evidence / "fixed179-fixtures"
    need(directory.resolve(strict=True) == directory and directory.is_dir()
         and not directory.is_symlink(), "Canonical external fixture directory")
    need({p.name for p in directory.iterdir()} == {"index.json", *(row["file"] for row in rows)},
         "Complete external fixture file domain")
    need(plain(directory / "index.json") == fixture_raw, "Literal external fixture index")
    expected = dict(root["source_pins"])
    expected["fixture-index"] = root["fixture_index"]
    for row in rows:
        original = pin(plain(repo / row["canonical_path"]))
        copied = pin(plain(directory / row["file"]))
        need(original == copied == row["identity"], "Whole original and external fixture remain identical")
        expected["fixture/" + row["identity"]["git_blob"]] = copied
    return expected

def prepare_fixtures(root, controls, repo, evidence):
    contract, fixture_raw, rows = contract_inputs(root, controls)
    directory = evidence / "fixed179-fixtures"
    need(not directory.exists() and not directory.is_symlink(), "Fresh external fixture directory")
    directory.mkdir(mode=0o700)
    receipt = {"schema": "p196.current-unit-fixed179-fixture-copy.v1", "status": "FAILED",
               "source": root["source"], "contract": root["case_contract"],
               "fixture_index": root["fixture_index"], "copied": [], "inputs": None,
               "source_execution": False, "external_payload_acquisition": False}
    try:
        create_plain(directory / "index.json", fixture_raw)
        for row in rows:
            raw = plain(repo / row["canonical_path"])
            need(pin(raw) == row["identity"], "Whole selected canonical fixture")
            create_plain(directory / row["file"], raw)
            receipt["copied"].append({"source": row["canonical_path"], "file": row["file"],
                                      "identity": row["identity"]})
        receipt["inputs"] = fixture_snapshot(root, controls, repo, evidence)
        receipt["status"] = "PASS"
    finally:
        encoded = (json.dumps(receipt, indent=2, sort_keys=True, allow_nan=False) + "\n").encode("utf-8")
        create_plain(evidence / "fixture-preparation.json", encoded)


def fixed185_snapshot(root, controls, repo):
    directory = controls / "public-p196-fixed185"
    need(directory.resolve(strict=True) == directory and directory.is_dir()
         and not directory.is_symlink(), "Canonical fixed185 fixture directory")
    fixture_raw = plain(directory / "INDEX.json")
    need(pin(fixture_raw) == root["fixed185_fixture_index"], "Exact fixed185 fixture index")
    document = json.loads(fixture_raw)
    rows = document["files"]
    need(document["schema"] == "p196.fixed185.exact-fixtures.v1"
         and type(rows) is list and len(rows) == 33
         and len({row["file"] for row in rows}) == 33
         and len({row["identity"]["git_blob"] for row in rows}) == 33
         and sum(row["identity"]["bytes"] for row in rows) == 2840759,
         "Complete33 original fixed185 fixture bodies")
    need({p.name for p in directory.iterdir()} == {"INDEX.json", "objects"}
         and (directory / "objects").resolve(strict=True) == directory / "objects"
         and (directory / "objects").is_dir()
         and not (directory / "objects").is_symlink()
         and {p.name for p in (directory / "objects").iterdir()}
             == {row["identity"]["git_blob"] + ".json" for row in rows},
         "Exact fixed185 fixture directory domain")
    expected = {}
    for path, identity in root["fixed185_source_pins"].items():
        need(path.startswith("tools/") and ".." not in path.split("/")
             and root["maintenance_pins"].get(path, root["source_pins"].get(path)) == identity
             and pin(plain(repo / path)) == identity, "Exact fixed185 source body")
        expected[path] = identity
    need(len(expected) == 32, "Exact fixed185 source input domain")
    expected["fixture-index"] = root["fixed185_fixture_index"]
    for row in rows:
        identity = row["identity"]
        selected = root["fixed185_canonical"][identity["git_blob"]]
        path = selected["path"]
        need(row["file"] == "objects/" + identity["git_blob"] + ".json"
             and selected["identity"] == identity
             and path.startswith("research/") and "\\" not in path
             and all(part not in ("", ".", "..") for part in path.split("/")),
             "Exact original fixed185 canonical path")
        need(pin(plain(repo / path)) == pin(plain(directory / row["file"])) == identity,
             "Whole current canonical and external185 fixture bodies")
        expected["fixture/" + identity["git_blob"]] = identity
    need(len(expected) == 66, "Exact complete fixed185 input snapshot")
    return expected

def verify_fixed185(root, controls, repo, evidence, unfiltered):
    raw = plain(evidence / "fixed185-cases.json")
    report = json.loads(raw)
    initial = plain(evidence / "fixed185-inputs.json")
    inputs = fixed185_snapshot(root, controls, repo)
    need(json.loads(initial) == inputs, "Complete fixed185 inputs remain literal")
    ids = ["__main__.Fixed185ManifestTests." + name for name in root["fixed185_methods"]]
    need(report["schema"] == "p196.fixed185-manifest-tests.v1"
         and report["status"] == "PASS"
         and report["methods"] == root["fixed185_methods"]
         and type(report["tests_expected"]) is int and type(report["tests_run"]) is int
         and report["tests_expected"] == report["tests_run"] == 40
         and report["expected_ids"] == report["started_ids"] == report["passed_ids"] == ids
         and len(ids) == len(set(ids)) == 40
         and report["inputs_before"] == report["inputs_after"] == inputs
         and report["post_input_error"] is None
         and report["whole_original_bodies"] == 33 and report["whole_original_bytes"] == 2840759
         and report["automatic_bodies"] == report["new_automatic_bodies"] == 31
         and report["automatic_original_roles"] == 37
         and report["nonautomatic_selection_bodies"] == report["nonautomatic_selection_roles"] == 2
         and report["existing_alias_new_roles"] == report["local_dependencies"] == 0
         and report["literal_prior_methods"] == 442
         and report["native_execution"] is False and report["external_payload_acquisition"] is False
         and report["aggregate_origin_profile_selected"] is False
         and report["current_authority"] is None, "Complete exact fixed185 standalone40 result")
    prefix = "tests.test_audit_fixed185_manifests.Fixed185ManifestTests."
    discovered = [name for name in unfiltered["expected_ids"] if name.startswith(prefix)]
    need(discovered == [prefix + name for name in root["fixed185_methods"]],
         "All40 fixed185 cases included in complete unfiltered discovery")
    return report, raw, initial

def main():
    p = argparse.ArgumentParser()
    p.add_argument("mode", choices=["authenticate", "finalize"])
    p.add_argument("--controls", required=True, type=Path)
    p.add_argument("--repo", required=True, type=Path)
    p.add_argument("--evidence", required=True, type=Path)
    a = p.parse_args()
    controls, repo = a.controls.resolve(strict=True), a.repo.resolve(strict=True)
    rootraw = plain(controls / "Root-binding.json")
    need(hashlib.sha256(rootraw).hexdigest() == os.environ["P196_CURRENT_UNIT_ROOT_SHA256"],
         "Exact external Root binding")
    root = json.loads(rootraw)
    need(root["schema"] == "p196.Root.current-unit-gate.v1" and root["issuer"] == "Root"
         and root["native_acceptance"] is None and root["full39_acceptance"] is None
         and root["original_owner_profile"] is None, "Additive unit scope only")
    for name, identity in root["controls"].items():
        need("/" not in name and pin(plain(controls / name)) == identity, "Exact control source")
    for path, identity in root["source_pins"].items():
        need(path.startswith("tools/") and ".." not in path.split("/")
             and pin(plain(repo / path)) == identity, "Exact selected source body")
    for path, identity in root["maintenance_pins"].items():
        need((path.startswith("tools/") or path == "docs/CURRENT_STATE.md")
             and ".." not in path.split("/")
             and pin(plain(repo / path)) == identity, "Exact complete48 maintenance source selection")
    need(len(root["maintenance_pins"]) == 48, "Complete48 maintenance source count")
    observe(repo, root["source"])
    if a.mode == "authenticate":
        need(not a.evidence.exists() and a.evidence.is_absolute(), "New external evidence directory")
        parent = a.evidence.parent.resolve(strict=True)
        need(repo != parent and repo not in parent.parents, "Evidence outside repository")
        a.evidence.mkdir(mode=0o700)
        prepare_fixtures(root, controls, repo, a.evidence)
        initial185 = fixed185_snapshot(root, controls, repo)
        create_plain(a.evidence / "fixed185-inputs.json",
                     (json.dumps(initial185, indent=2, sort_keys=True) + "\n").encode("utf-8"))
        print("P196_CURRENT_UNIT_AUTHENTICATED " + json.dumps(root["source"], sort_keys=True), flush=True)
        return 0
    evidence = a.evidence.resolve(strict=True)
    fixedraw = plain(evidence / "fixed127.json")
    freshraw = plain(evidence / "fixed179-cases.json")
    prepareraw = plain(evidence / "fixture-preparation.json")
    allraw = plain(evidence / "unfiltered.json")
    fixed, alltests = json.loads(fixedraw), json.loads(allraw)
    fresh, prepared = json.loads(freshraw), json.loads(prepareraw)
    expected_inputs = fixture_snapshot(root, controls, repo, evidence)
    need(prepared["status"] == "PASS" and prepared["source"] == root["source"]
         and prepared["contract"] == root["case_contract"]
         and prepared["fixture_index"] == root["fixture_index"]
         and prepared["inputs"] == expected_inputs
         and len(prepared["copied"]) == 29, "Complete original fixture preparation")
    fresh_ids = ["__main__.Fixed179ManifestTests." + name for name in root["fixed179_methods"]]
    need(fresh["schema"] == "p196.fixed179-manifest-tests.v1" and fresh["status"] == "PASS"
         and fresh["methods"] == root["fixed179_methods"]
         and type(fresh["tests_expected"]) is int and type(fresh["tests_run"]) is int
         and fresh["tests_expected"] == fresh["tests_run"] == 48
         and fresh["expected_ids"] == fresh["started_ids"] == fresh["passed_ids"] == fresh_ids
         and len(fresh_ids) == len(set(fresh_ids)) == 48
         and fresh["inputs_before"] == fresh["inputs_after"] == expected_inputs
         and fresh["post_input_error"] is None
         and fresh["whole_original_bodies"] == 29 and fresh["whole_original_bytes"] == 7143719
         and fresh["native_execution"] is False and fresh["external_payload_acquisition"] is False
         and fresh["current_authority"] is None, "Complete exact external-fixture48 result")
    need(fixed["schema"] == "p196.fixed127-manifest-tests.v1" and fixed["status"] == "PASS"
         and fixed["methods"] == root["fixed127_methods"]
         and fixed["tests_expected"] == fixed["tests_run"] == 40
         and fixed["expected_ids"] == fixed["started_ids"] == fixed["passed_ids"]
         and len(fixed["expected_ids"]) == 40
         and len(set(fixed["expected_ids"])) == 40
         and fixed["inputs_before"] == fixed["inputs_after"]
         and fixed["post_input_error"] is None, "Complete exact standalone40 result")
    need(alltests["schema"] == "p196.repository.unfiltered-unittest.v1"
         and alltests["status"] == "PASS"
         and alltests["discovery"] == {"start": "tools", "pattern": "test*.py",
                                       "top_level": "tools", "filters": []}
         and alltests["target"] == alltests["after_target"]
         == {k: root["source"][k] for k in ("commit", "tree")}
         and alltests["before_sources"] == alltests["after_sources"]
         and alltests["tests_expected"] == alltests["tests_run"] == root["expected_unfiltered_cases"]
         and alltests["expected_ids"] == alltests["started_ids"] == alltests["passed_ids"]
         and len(alltests["expected_ids"]) == root["expected_unfiltered_cases"]
         and len(set(alltests["expected_ids"])) == root["expected_unfiltered_cases"]
         and not alltests["loader_errors"], "Complete unfiltered result")
    suffix = "tests.test_audit_fixed127_manifests.Fixed127ManifestTests."
    fixed_ids = [x for x in alltests["expected_ids"] if x.startswith(suffix)]
    need(fixed_ids == [suffix + name for name in root["fixed127_methods"]],
         "All40 new cases are included in full discovery")
    fresh_suffix = "tests.test_audit_fixed179_manifests.Fixed179ManifestTests."
    discovered_fresh = [x for x in alltests["expected_ids"] if x.startswith(fresh_suffix)]
    need(discovered_fresh == [fresh_suffix + name for name in root["fixed179_methods"]],
         "All48 exact cases are included in full discovery")
    exact185, exact185raw, initial185raw = verify_fixed185(root, controls, repo, evidence, alltests)
    for report in (fixed, fresh, exact185, alltests):
        for name in ("failures", "errors", "skipped", "expected_failures", "unexpected_successes"):
            need(report[name] == [], "No failure, skip, expected failure or unexpected success")
    result = {"schema": "p196.current-unit-gate.result.v1", "status": "PASS",
              "source": root["source"], "standalone_cases": 40, "fixed179_cases": 48,
              "fixed185_cases": 40,
              "unfiltered_cases": root["expected_unfiltered_cases"],
              "reports": {"fixed127.json": pin(fixedraw), "fixed179-cases.json": pin(freshraw),
                          "fixture-preparation.json": pin(prepareraw), "unfiltered.json": pin(allraw),
                          "fixed185-cases.json": pin(exact185raw), "fixed185-inputs.json": pin(initial185raw)},
              "source_unchanged": True, "original_Actions_endpoint_requests": 0,
              "native_acceptance": None, "full39_acceptance": None,
              "original_owner_profile": None, "main_publication": False}
    raw = (json.dumps(result, indent=2, sort_keys=True) + "\n").encode()
    path = evidence / "result.json"
    with path.open("xb") as out:
        out.write(raw)
    need(plain(path) == raw, "Exact result readback")
    print("P196_CURRENT_UNIT_RESULT " + json.dumps(result, sort_keys=True), flush=True)
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
