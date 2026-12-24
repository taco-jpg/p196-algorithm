#!/usr/bin/env python3
"""Restore nine exact accepted imports. No compiler, Lake command, or replay.
Usage from repository root: restore_product_inputs.py PRODUCT_DONOR OWN_DONOR RECEIPT
Reads candidate-inputs.json and original-basic-report.json beside this script.
"""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import sys
sys.dont_write_bytecode = True

INVERSE = "P196.Drafts.Agent3TwoHistory.InverseFibers"
PATHCOUNTS = "P196.Drafts.Agent3PrefixContraction.PathCounts"
WORD = "P196.Drafts.Agent3TwoHistory.WordBridge"
BASIC = "P196.Actual196NongrowthAdjacency.Basic"
SCALAR = "P196.Direct196Nongrowth.Scalar"
TRIPLE = "P196.Direct196Nongrowth.Triple"
PRODUCT = "P196.Direct196Nongrowth.TripleProduct"
FOUNDATION = "P196.Foundations.LychrelDigitSums"
LOWEXIT = "P196.Actual196NongrowthAdjacency.ZeroGapMarkerLowExit"
SECOND = "P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth"
KEYS = {
    "P196.Drafts.Agent3TwoHistory.InverseFibers": "7a2b901dfbd375497e83e874fb6eb1d9513467a71e26d349e04ae8145be34f5d",
    "P196.Drafts.Agent3PrefixContraction.PathCounts": "da45ffe238c1b6e509aa814aa775f9e649f0bd69fa6083b2569a739a4a4a7c76",
    "P196.Drafts.Agent3TwoHistory.WordBridge": "b9069b3148d8709f59bc243dd26152a5a74e1675749398920f5a7a23da803ab4",
    "P196.Actual196NongrowthAdjacency.Basic": "e7fda91681cd3299b70292eb239b41568b2a5f4a2a48e8184a55a45b096830cd",
    "P196.Direct196Nongrowth.Scalar": "3c0dd4c074b9ed1c7987ec06657e66318df2080e03847d6a8f72e20dfe8737d3",
    "P196.Direct196Nongrowth.Triple": "9bcaee77a4c0b62a6c2ce14aea2e711f5c94c25642e30bdd44db4c2f852cb851",
    "P196.Direct196Nongrowth.TripleProduct": "79080a987315728d588f962750f76d0380f1df57e571e6e99c1e35e445db0631",
    "P196.Foundations.LychrelDigitSums": "24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerLowExit": "285ee0eec578893bc4644ed1d279c1f03c75d6d0f527144f8852387111b6e4ef"
}
SOURCE_BLOBS = {
    "P196.Drafts.Agent3TwoHistory.InverseFibers": "cade8ace6359fe8246a29ec781859e3a39b00e11",
    "P196.Drafts.Agent3PrefixContraction.PathCounts": "c78a085954024374a280d0208e5cbdfc90294ff8",
    "P196.Drafts.Agent3TwoHistory.WordBridge": "ffee0ee11a31bd7dd5535b4aa836bf65f2e70e60",
    "P196.Actual196NongrowthAdjacency.Basic": "b790817033e49fc44fb7792bc4dd4ca79a786bcd",
    "P196.Direct196Nongrowth.Scalar": "2856b2d6dc9c821ed726cc68d2a9e5d8eb8bcf1c",
    "P196.Direct196Nongrowth.Triple": "34773f12a6445a6dbca4e32ff34e6289a29ef374",
    "P196.Direct196Nongrowth.TripleProduct": "a076f9af8b30d61367b1bdf8b9204eb32411865a",
    "P196.Foundations.LychrelDigitSums": "8a865176625283648a8a20dd2411ed77670eb0a2",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerLowExit": "15278efdca92d513ac7415bfa05472513f1bdc28"
}

PRODUCT_MODULES = (INVERSE, PATHCOUNTS, WORD, BASIC, SCALAR, TRIPLE, PRODUCT)
OWN_MODULES = (FOUNDATION, LOWEXIT)
MODULES = PRODUCT_MODULES + OWN_MODULES
DEPENDENCY_DONORS = {m: "product" for m in PRODUCT_MODULES}
DEPENDENCY_DONORS.update({m: "own" for m in OWN_MODULES})
TOOLCHAIN = "leanprover/lean4:v4.19.0"
PRODUCT_COMMIT = "7b04f146c9a34d9a8ff13712e7c47e351ca8f54d"
OWN_COMMIT = "931e8cd0ed16957f8d75c3ca447caec9a4abc021"
BASIC_COMMIT = "f5485ebfc6e8ecd7f4b130b59e216d1836fc45f3"
FULL_COMMIT = "92af573a93dc23479019fd189ca711318fb086a1"
CONTROL_PINS = {
    "lean/lean-toolchain": "55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea",
    "tools/verify.py": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
    "tools/lean_source.py": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764",
}
CONTROLS = ["lean/lean-toolchain", "lean/lakefile.toml", "lean/lake-manifest.json",
            "tools/verify.py", "tools/lean_source.py"]
LEDGER = "lean/.lake/kernel-replay-ok.json"
PRODUCT_REPORT = "r1-direct196-verification.json"
OWN_REPORT = "serotine90-second-growth-verification.json"
FULL_REPORT = "original/92af-active-verification.json"
PRODUCT_BINDING_PIN = (40478, "9e7b1a8ce1ceda51e6b867296f0c3c955a4960336f359d3ce5b4a507479cda76")
PRODUCT_REPORT_PIN = (819359, "ed64aeeb51b135a5f9151abb4d4907d450c6378882fca75a8a567a8191178840")
PRODUCT_LEDGER_PIN = (1665, "b336d606befad865250160e2cc2192fba1141ce6bf5be758e5193e1a4c33da2e")
BASIC_REPORT_PIN = (837510, "633b164deef5d5b8b6475832f3f56497da3dd2301dbeba83ae508977ce57aa8d")
FULL_REPORT_PIN = (4009636, "8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d")
OWN_PROJECT = "Actual196ZeroGapMarkerContinuation"
OWN_ENDPOINTS = [SECOND + ".high_marker_output_strip",
                 SECOND + ".first_marker_two_step_output", LOWEXIT + ".low_marker_exit_iff"]
OWN_ACCEPTED = {
    SECOND: "c93b4379ebc40702d43fa9896a380d4fa07d013b37bd2ab778748592f81ef891",
    LOWEXIT: KEYS[LOWEXIT],
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def record(data):
    return {"bytes": len(data), "sha256": sha(data)}


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def source_path(module):
    return "lean/" + module.replace(".", "/") + ".lean"


def object_stem(module):
    return "lean/.lake/build/lib/lean/" + module.replace(".", "/")


def build_paths(module):
    stem = object_stem(module)
    ir = "lean/.lake/build/ir/" + module.replace(".", "/")
    return [stem + suffix for suffix in
            (".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace")] + [
                ir + ".c", ir + ".c.hash"]


def safe_path(base, relative):
    parts = Path(relative).parts
    require(parts and not Path(relative).is_absolute(), "Invalid relative path")
    require(".." not in parts, "Parent traversal rejected")
    current = base
    for part in parts:
        current = current / part
        require(not current.is_symlink(), "Symlink rejected: " + relative)
    return current


def regular_bytes(base, relative):
    path = safe_path(base, relative)
    require(path.is_file(), "Missing regular file: " + relative)
    return path.read_bytes()


def check_pin(data, pin, label):
    size, digest = pin
    require(len(data) == size, "Size mismatch: " + label)
    require(sha(data) == digest, "SHA256 mismatch: " + label)


def check_record(data, row, label):
    require(isinstance(row, dict), "Invalid file binding: " + label)
    check_pin(data, (row["bytes"], row["sha256"]), label)


def parse_json(data, label):
    value = json.loads(data)
    require(isinstance(value, dict), "JSON object required: " + label)
    return value


def replay_key(olean, trace):
    return sha(TOOLCHAIN.encode() + olean + trace)


def validate_report(report, commit):
    require(report["schema"] == 1, "Unexpected canonical report schema")
    require(report["source_commit"] == commit, "Canonical source commit mismatch")
    require(report["toolchain"] == TOOLCHAIN, "Canonical toolchain mismatch")
    require(report["status"] == "passed", "Canonical report did not pass")
    require(report["errors"] == [], "Canonical report contains errors")
    require(set(report["allowed_axioms"]) == AXIOMS, "Canonical axiom policy mismatch")
    require(report["verification_script_sha256"] == CONTROL_PINS["tools/verify.py"],
            "Canonical verifier hash mismatch")
    require(report["verification_support_sha256"]["lean_source.py"]
            == CONTROL_PINS["tools/lean_source.py"], "Source parser hash mismatch")
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        row = report["phases"][phase]
        require(row["status"] == "passed", "Canonical phase failed: " + phase)
        require(row.get("errors", []) == [], "Canonical phase errors: " + phase)
    require(report["phases"]["build"]["returncode"] == 0, "Canonical build failed")
    require(report["phases"]["kernel_replay"]["incomplete_count"] == 0,
            "Canonical replay incomplete")


def write_receipt(path, state):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".writing")
    require(not temporary.exists() and not temporary.is_symlink(),
            "Receipt temporary path already exists")
    with temporary.open("x", encoding="utf-8") as stream:
        json.dump(state, stream, indent=2, sort_keys=True)
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(temporary, path)


def install_exact(root, relative, data):
    dest = safe_path(root, relative)
    if dest.exists():
        require(dest.is_file() and dest.read_bytes() == data,
                "Different preexisting destination: " + relative)
    else:
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open("xb") as stream:
            stream.write(data)
    require(regular_bytes(root, relative) == data, "Installed readback mismatch: " + relative)



def validate_counts(report, modules, unchanged, fresh, endpoints):
    replay = report["phases"]["kernel_replay"]
    require(report["phases"]["build"]["selected_module_count"] == modules,
            "Original selected-module count mismatch")
    require(replay["module_count"] == modules
            and replay["accepted_unchanged_count"] == unchanged
            and replay["requested_replay_count"] == fresh,
            "Original replay scope mismatch")
    require(report["phases"]["axioms"]["endpoint_entries_checked"] == endpoints,
            "Original endpoint count mismatch")


def read_donor(directory, kind):
    raw = regular_bytes(directory, "artifact-bindings.json")
    if kind == "product":
        check_pin(raw, PRODUCT_BINDING_PIN, "Original product artifact bindings")
        commit, run, count, missing = PRODUCT_COMMIT, "51659863047", 211, ["lean/lakefile.lean"]
        names = CONTROLS + [LEDGER, PRODUCT_REPORT]
        modules = PRODUCT_MODULES
    else:
        commit, run, count, missing = OWN_COMMIT, "51667518395", 88, []
        names = CONTROLS + [LEDGER, OWN_REPORT, FULL_REPORT]
        modules = OWN_MODULES
    binding = parse_json(raw, kind + " bindings")
    require(binding["source_commit"] == commit and str(binding["run_id"]) == run
            and str(binding["run_attempt"]) == "1", "Wrong artifact provenance: " + kind)
    require(binding["missing"] == missing, "Unexpected artifact missing files: " + kind)
    require(isinstance(binding["files"], dict) and len(binding["files"]) == count,
            "Unexpected artifact binding count: " + kind)
    for module in modules:
        names += [source_path(module)] + build_paths(module)
    payload = {}
    for name in names:
        data = regular_bytes(directory, name)
        check_record(data, binding["files"][name], kind + ": " + name)
        payload[name] = data
    return payload, {"bindings": record(raw), "used_files": {
        name: record(data) for name, data in payload.items()}}


def main():
    require(len(sys.argv) == 4,
            "Usage: restore_product_inputs.py PRODUCT_DONOR OWN_DONOR RECEIPT")
    product_arg, own_arg, receipt = map(Path, sys.argv[1:])
    require(not product_arg.is_symlink() and not own_arg.is_symlink(),
            "Donor directory is a symlink")
    product_dir, own_dir = product_arg.resolve(strict=True), own_arg.resolve(strict=True)
    require(product_dir.is_dir() and own_dir.is_dir() and product_dir != own_dir,
            "Distinct extracted artifact directories required")
    root = Path.cwd().resolve(strict=True)
    packet = Path(__file__).resolve(strict=True).parent
    packet_relative = packet.relative_to(root).as_posix()
    require(not packet.is_symlink(), "Script packet is a symlink")
    receipt = receipt.absolute()
    require(not receipt.exists() and not receipt.is_symlink(), "Receipt already exists")
    provenance_relative = receipt.stem + ".provenance/own-kernel-replay-ok.json"
    state = {
        "schema": "serotine90-product-accepted-input-intake-v1",
        "status": "VALIDATING_ORIGINAL_INPUTS",
        "carrier_commit": os.environ.get("GITHUB_SHA"),
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
        "compiler_invocations": 0, "lake_build_invocations": 0,
        "kernel_replay_invocations": 0, "new_mathematical_results": 0,
        "donors": {
            "product": {
                "artifact_id": 17798126696, "run_id": 51659863047,
                "artifact_name": "r1-direct196-source-gate-51659863047-1",
                "source_commit": PRODUCT_COMMIT,
                "expected_zip_sha256":
                    "ed34c85c41f5694bb46381ea09d441a93843432c595b6a030817abdfe826c851",
            },
            "own": {
                "artifact_id": 17801338631, "run_id": 51667518395,
                "artifact_name": "serotine90-second-growth-evidence-51667518395-1",
                "source_commit": OWN_COMMIT,
                "expected_zip_sha256":
                    "9fe23c146e0c799b8ab9fd3ed8f1a72ef87ca8e91bf5f7b2c764114a4cd70c5b",
            },
        },
        "download_integrity_scope":
            "ZIP expectations are provenance; this script validates extracted bytes. "
            "The workflow must download the specified immutable artifacts.",
    }
    write_receipt(receipt, state)
    try:
        manifest_raw = regular_bytes(packet, "candidate-inputs.json")
        manifest = parse_json(manifest_raw, "candidate-inputs.json")
        require(manifest["accepted_dependencies"] == KEYS,
                "Candidate must bind exactly the nine accepted dependency keys")
        require(manifest["dependency_donors"] == DEPENDENCY_DONORS,
                "Candidate dependency donor assignment mismatch")
        require(manifest["registry_key"] == "Actual196ZeroGapMarkerProduct",
                "New candidate registry key mismatch")
        targets = manifest["targets"]
        require(isinstance(targets, list) and len(targets) == 2, "Exactly two new targets required")
        target_modules = [target["module"] for target in targets]
        require(len(set(target_modules)) == 2, "Duplicate new target module")
        for module in target_modules:
            require(re.fullmatch(r"P196(?:\.[A-Za-z_][A-Za-z0-9_]*)+", module) is not None,
                    "Invalid new target module name")
            require(module not in KEYS, "New target overlaps an accepted dependency")
        endpoints = [endpoint for target in targets for endpoint in target["endpoints"]]
        require(len(endpoints) == 6 and len(set(endpoints)) == 6,
                "Exactly six distinct new audit names required")
        if "endpoints" in manifest:
            require(manifest["endpoints"] == endpoints, "New endpoint list mismatch")
        state["target_modules"] = target_modules
        state["requested_new_audits"] = endpoints
        state["candidate_manifest"] = record(manifest_raw)
        product, product_evidence = read_donor(product_dir, "product")
        own, own_evidence = read_donor(own_dir, "own")
        state["donors"]["product"].update(product_evidence)
        state["donors"]["own"].update(own_evidence)
        payloads = {"product": product, "own": own}

        for name in CONTROLS:
            require(product[name] == own[name], "Donors have different protected controls: " + name)
            require(regular_bytes(root, name) == product[name],
                    "Checkout protected control differs from donors: " + name)
        for name, wanted in CONTROL_PINS.items():
            require(sha(product[name]) == wanted, "Protected control pin mismatch: " + name)
        require(product["lean/lean-toolchain"].decode().strip() == TOOLCHAIN,
                "Pinned toolchain mismatch")
        for module in MODULES:
            payload = payloads[DEPENDENCY_DONORS[module]]
            require(git_blob(payload[source_path(module)]) == SOURCE_BLOBS[module],
                    "Accepted source Git blob mismatch: " + module)
            key = replay_key(payload[object_stem(module) + ".olean"],
                             payload[object_stem(module) + ".trace"])
            require(key == KEYS[module], "Actual accepted object/trace pair mismatch: " + module)

        check_pin(product[PRODUCT_REPORT], PRODUCT_REPORT_PIN, "Original product report")
        product_report = parse_json(product[PRODUCT_REPORT], PRODUCT_REPORT)
        validate_report(product_report, PRODUCT_COMMIT)
        validate_counts(product_report, 15, 14, 1, 63)
        require(product_report["mode"] == "changed", "Original product report mode mismatch")
        for module in PRODUCT_MODULES:
            require(product_report["source_modules_sha256"][module]
                    == sha(product[source_path(module)]), "Product report source mismatch: " + module)
        for module in (SCALAR, TRIPLE, PRODUCT):
            require(product_report["phases"]["kernel_replay"]["accepted_module_keys"][module]
                    == KEYS[module], "Product report acceptance mismatch: " + module)

        basic_raw = regular_bytes(packet, "original-basic-report.json")
        check_pin(basic_raw, BASIC_REPORT_PIN, "Original complete adjacency report")
        basic_report = parse_json(basic_raw, "original-basic-report.json")
        validate_report(basic_report, BASIC_COMMIT)
        validate_counts(basic_report, 21, 13, 8, 135)
        require(basic_report["mode"] == "changed"
                and basic_report["base"] == "c8cf42b01cf6f21ff19028106d30c2d104460b4f",
                "Original adjacency report provenance mismatch")
        require(basic_report["source_modules_sha256"][BASIC] == sha(product[source_path(BASIC)]),
                "Original adjacency report binds a different Basic source")
        require(basic_report["phases"]["kernel_replay"]["accepted_module_keys"][BASIC]
                == KEYS[BASIC], "Original adjacency report does not accept the actual Basic pair")
        state["original_basic_acceptance"] = {
            "artifact_id": 17798032810, "run_id": 51658889000,
            "source_commit": BASIC_COMMIT, "report": record(basic_raw),
            "source_git_blob": "d59497655e47dd1ea30d09a06545029440fa830c",
            "accepted_key": KEYS[BASIC],
            "acceptance_kind": "Actual unchanged original canonical report; reused Basic acceptance",
        }

        own_report = parse_json(own[OWN_REPORT], OWN_REPORT)
        validate_report(own_report, OWN_COMMIT)
        validate_counts(own_report, 2, 0, 2, 3)
        require(own_report["mode"] == "changed", "Original own report mode mismatch")
        require(set(own_report["requested_build_modules"]) == {SECOND, LOWEXIT}
                and len(own_report["requested_build_modules"]) == 2,
                "Original own selected roots mismatch")
        require(own_report["requested_audit_projects"] == [OWN_PROJECT],
                "Original own audit project mismatch")
        require(own_report["phases"]["kernel_replay"]["accepted_module_keys"] == OWN_ACCEPTED,
                "Original own accepted keys mismatch")
        audit = own_report["endpoint_audits"][OWN_PROJECT]
        require(len(audit["requested"]) == 3 and set(audit["requested"]) == set(OWN_ENDPOINTS)
                and set(audit["observed_axioms"]) == set(OWN_ENDPOINTS),
                "Original own endpoint coverage mismatch")
        for endpoint in OWN_ENDPOINTS:
            require(set(audit["observed_axioms"][endpoint]) <= AXIOMS,
                    "Original own endpoint has an unapproved axiom")
        for module in OWN_MODULES:
            require(own_report["source_modules_sha256"][module] == sha(own[source_path(module)]),
                    "Original own report source mismatch: " + module)

        check_pin(own[FULL_REPORT], FULL_REPORT_PIN, "Original complete 92af report")
        full = parse_json(own[FULL_REPORT], FULL_REPORT)
        validate_report(full, FULL_COMMIT)
        validate_counts(full, 6784, 6321, 463, 12031)
        require(full["mode"] == "full" and full["base"] is None,
                "Original 92af report scope mismatch")
        for module in (INVERSE, PATHCOUNTS, WORD, FOUNDATION):
            payload = payloads[DEPENDENCY_DONORS[module]]
            require(full["source_modules_sha256"][module] == sha(payload[source_path(module)]),
                    "Original 92af report source mismatch: " + module)
            require(full["phases"]["kernel_replay"]["accepted_module_keys"][module] == KEYS[module],
                    "Original 92af acceptance mismatch: " + module)

        check_pin(product[LEDGER], PRODUCT_LEDGER_PIN, "Original product ledger")
        ledger = parse_json(product[LEDGER], "Original product ledger")
        own_ledger = parse_json(own[LEDGER], "Original own ledger")
        product_keys = product_report["phases"]["kernel_replay"]["accepted_module_keys"]
        require(len(product_keys) == 15
                and all(ledger.get(module) == key for module, key in product_keys.items()),
                "Original product ledger/report mismatch")
        require(all(own_ledger.get(module) == key for module, key in OWN_ACCEPTED.items()),
                "Original own ledger/report mismatch")
        for original_ledger in (ledger, own_ledger):
            for module, key in KEYS.items():
                if module in original_ledger:
                    require(original_ledger[module] == key, "Conflicting original ledger entry: " + module)
            require(all(module not in original_ledger for module in target_modules),
                    "New target already appears in an original donor ledger")

        protected = {name: product[name] for name in CONTROLS}
        protected[packet_relative + "/candidate-inputs.json"] = manifest_raw
        protected[packet_relative + "/original-basic-report.json"] = basic_raw
        for module in MODULES:
            protected[source_path(module)] = payloads[DEPENDENCY_DONORS[module]][source_path(module)]
        for name, data in protected.items():
            require(regular_bytes(root, name) == data, "Checkout differs from accepted input: " + name)
        spec = importlib.util.spec_from_file_location(
            "serotine90_pinned_source_parser", safe_path(root, "tools/lean_source.py"))
        require(spec is not None and spec.loader is not None, "Pinned source parser cannot be loaded")
        parser = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(parser)
        allowed_project_imports = set(MODULES) | set(target_modules)
        for module in MODULES:
            source_data = protected[source_path(module)]
            dependencies = parser.imports(source_data.decode())
            require(all(not dependency.startswith("P196.") or dependency in MODULES
                        for dependency in dependencies),
                    "Accepted source has an unbound project import: " + module)
        for target in targets:
            module = target["module"]
            name = source_path(module)
            require(target["source_path"] == name, "New target source path mismatch")
            data = regular_bytes(root, name)
            require(git_blob(data) == target["source_git_blob"], "New source Git blob mismatch: " + module)
            imports = parser.imports(data.decode())
            require(imports == target["imports"], "New target imports mismatch: " + module)
            require(all(not dependency.startswith("P196.") or dependency in allowed_project_imports
                        for dependency in imports), "New target has an unbound project import")
            protected[name] = data

        target_outputs = [name for module in target_modules for name in build_paths(module)]
        require(len(target_outputs) == 14 and len(set(target_outputs)) == 14,
                "Unexpected new-target product count")
        for name in target_outputs:
            require(not safe_path(root, name).exists(), "New target product already exists: " + name)
        install = {}
        for module in MODULES:
            payload = payloads[DEPENDENCY_DONORS[module]]
            for name in build_paths(module):
                install[name] = payload[name]
        require(len(install) == 63, "Unexpected accepted build-product count")
        install[LEDGER] = product[LEDGER]
        for name, data in install.items():
            dest = safe_path(root, name)
            if dest.exists():
                require(dest.is_file() and dest.read_bytes() == data,
                        "Different preexisting destination: " + name)
        provenance_path = safe_path(receipt.parent, provenance_relative)
        if provenance_path.exists():
            require(provenance_path.is_file() and provenance_path.read_bytes() == own[LEDGER],
                    "Different preexisting provenance ledger")

        state["accepted_module_keys"] = dict(KEYS)
        state["dependency_donors"] = dict(DEPENDENCY_DONORS)
        state["acceptance_authorities"] = {
            INVERSE: FULL_REPORT, PATHCOUNTS: FULL_REPORT, WORD: FULL_REPORT,
            FOUNDATION: FULL_REPORT, BASIC: "original-basic-report.json",
            SCALAR: PRODUCT_REPORT, TRIPLE: PRODUCT_REPORT, PRODUCT: PRODUCT_REPORT,
            LOWEXIT: OWN_REPORT,
        }
        state["protected_checkout_files"] = {name: record(data) for name, data in protected.items()}
        state["installed_original_files"] = {name: record(data) for name, data in install.items()}
        state["preserved_own_ledger"] = {
            "path": str(provenance_path), **record(own[LEDGER]), "installed_as_live_ledger": False}
        state["live_ledger"] = {
            "donor": "product", "path": LEDGER, **record(product[LEDGER]),
            "entries_synthesized": 0}
        state["status"] = "ALL_INPUTS_VALIDATED_BEFORE_INSTALLATION"
        write_receipt(receipt, state)

        # Every destination is an existing accepted product or unchanged ledger.
        # No source, control, hash sidecar, trace, or acceptance entry is invented.
        install_exact(receipt.parent, provenance_relative, own[LEDGER])
        for name, data in install.items():
            install_exact(root, name, data)
        for name, data in install.items():
            require(regular_bytes(root, name) == data, "Restored bytes changed: " + name)
        for name, data in protected.items():
            require(regular_bytes(root, name) == data, "Protected checkout bytes changed: " + name)
        require(regular_bytes(receipt.parent, provenance_relative) == own[LEDGER],
                "Preserved own ledger changed")
        after_ledger = parse_json(regular_bytes(root, LEDGER), "Restored live ledger")
        require(after_ledger == ledger
                and all(module not in after_ledger for module in target_modules),
                "Live ledger changed or contains a new target")
        for name in target_outputs:
            require(not safe_path(root, name).exists(), "Intake created a new target product: " + name)
        state["target_products_absent"] = target_outputs
        state["status"] = "EXACT_ACCEPTED_PRODUCT_IMPORTS_READY"
        write_receipt(receipt, state)
        print(json.dumps({
            "status": state["status"], "receipt": str(receipt),
            "target_modules": target_modules, "accepted_dependency_modules": 9,
            "installed_build_products": 63, "installed_original_files": len(install),
            "live_ledger_donor": "product", "preserved_own_ledger": str(provenance_path),
            "compiler_invocations": 0, "lake_build_invocations": 0,
            "kernel_replay_invocations": 0,
        }, sort_keys=True))
    except BaseException as error:
        state["failed_at"] = state["status"]
        state["status"] = "FAILED_CLOSED"
        state["failure"] = {"type": type(error).__name__, "message": str(error)}
        try:
            write_receipt(receipt, state)
        except BaseException as receipt_error:
            print("Could not update failure receipt: " + str(receipt_error), file=sys.stderr)
        raise


if __name__ == "__main__":
    main()
