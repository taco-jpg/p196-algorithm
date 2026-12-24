"""Packet12 append-only preparation with exact reviewed inputs and Lean PASS.
No solver, residual transport, active-model mutation or new variables.
Paths are explicit and relative to a frozen configuration file.
Importing this module performs no preparation or file I/O.
"""
from pathlib import Path, PurePosixPath
import argparse
import gzip
import hashlib
import importlib.util
import json
import re
import shutil
import sys

PARENT_SHA256 = "55dd0351636c2494b3690cc6190928ceac45e8b19ef5c862b59af4daf06e5360"
PARENT_FREEZE_SHA256 = "cba4809e7f0b8002675a00099e075d74f75a437d3d842023094b40384ff8bb78"
MAP_SHA256 = "7e52bcbfdebdd16becbac05fa1022532efea90b96b882dbd698c5e495ce5f74e"
PROVIDER_SHA256 = "af87bfa92107627ce5a864bd5da0cb73a8b88cdd0b4ff8f6e6972a8bca069470"
PROOF_CHECKER_SHA256 = "c7a671b0fff588bce723b7c241bb5b87296f783377cc9bd01b5957ff4369be69"
CLOCK_BINDING_SHA256 = "117fbbfcf4911d5285c7d3fca1b433d57d0d9af0435ee3d08368259360649091"
PARENT_AUDIT_SHA256 = "88e68d94086e84f582455a4876969e40e0d6e93af1c69b7359c05dad53f26474"
PROVIDER_REVIEW_SHA256 = "a36dff5ea1846f1ef2df1a66ce0d596b1c8c4bad16765dac142867c2bf92c0fc"
NORMALIZER_SHA256 = "40558653d59fdc17bfea69e2259b3eb83b0b09d0634be251d67a6e545423d392"
CIRCUIT_SHA256 = "35281a3c1048e00b08a4b9362423b02dbd6c2d5d9144f450bf92746423f55cd5"
BASELINE_PINS_SHA256 = "288714a1186a11547c02135e69a23735a580321e08f95032a2df9246c85461ec"
COMPILER_SHA256 = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_SHA256 = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
CHECKER_COMMIT = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
RUNNER_SHA256 = "3388edab40c48066a9aaee1d857f3cd9343e664b2896ad8cb2089268a24724f9"
MAX_VARIABLE = 218112
PARENT_CLAUSES = 899105
PARENT_HEADER = b"p cnf 218112 899105\n"
RAW_COUNTS = {"aligned_neighbour_parity": 42750}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
HEX64 = re.compile(r"[0-9a-f]{64}")


def digest(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def read_json(path, maximum=16 * 1024**2):
    if not path.is_file() or path.stat().st_size > maximum:
        raise ValueError(("missing or oversized JSON", str(path)))
    return json.loads(path.read_bytes())


def configured_path(root, value):
    if not isinstance(value, str) or not value:
        raise ValueError("explicit relative input path required")
    rel = PurePosixPath(value)
    if rel.is_absolute() or ".." in rel.parts:
        raise ValueError(("input path escapes configuration root", value))
    path = root.joinpath(*rel.parts).resolve()
    if not path.is_relative_to(root) or not path.is_file():
        raise ValueError(("missing or escaped input", value))
    return path


def check_pin(path, expected, label):
    if not isinstance(expected, str) or not HEX64.fullmatch(expected):
        raise ValueError(("actual SHA256 pin required", label))
    actual = digest(path)
    if actual != expected:
        raise ValueError(("input hash mismatch", label, actual, expected))
    return {"path": str(path), "sha256": actual, "bytes": path.stat().st_size}


def load_inert_provider(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise ValueError(("cannot load pinned provider", str(path)))
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def canonical_baseline_check(manifest):
    names = manifest["protected_baseline_modules"]
    if len(names) != 94 or len(set(names)) != 94:
        raise ValueError("canonical94 baseline list changed")
    selected = {}
    for name in sorted(names):
        row = manifest["modules"][name]
        if row["status"] != "previously_verified" or name in manifest["pending_modules"]:
            raise ValueError(("baseline rebuild or status change", name))
        selected[name] = {"imports": row["imports"], "olean_sha256": row["olean_sha256"],
                          "source_sha256": row["source_sha256"]}
    raw = json.dumps(selected, sort_keys=True, separators=(",", ":")).encode()
    if hashlib.sha256(raw).hexdigest() != BASELINE_PINS_SHA256:
        raise ValueError("canonical94 source/object/import fingerprint changed")


def accepted_proof(root, family, selected, declaration):
    module = declaration["module"]
    if not re.fullmatch(r"[0-9a-f]{40}", str(selected.get("source_commit", ""))) or \
            not str(selected.get("run_id", "")).isdigit():
        raise ValueError("actual hosted run and full commit pins required")
    paths = {key: configured_path(root, selected[key]) for key in
             ("source", "object", "gate_manifest", "gate_report")}
    if selected["source_sha256"] != declaration["source_sha256"]:
        raise ValueError(("provider and proof source differ", family))
    pins = {key: check_pin(paths[key], selected[key + "_sha256"], family + "." + key)
            for key in paths}
    manifest = read_json(paths["gate_manifest"])
    report = read_json(paths["gate_report"])
    canonical_baseline_check(manifest)
    if report["requested_modules"] != manifest["pending_modules"] or \
            report["validated_pending_targets"] != len(manifest["pending_modules"]) or \
            report["validated_previous_dependency_objects"] != len(manifest["modules"]) - len(manifest["pending_modules"]):
        raise ValueError("actual gate module inventory mismatch")
    if manifest["resource_limits"] != {"one_cpu": True, "lean_threads": 1, \
            "address_space_bytes": 8589934592, "cpu_seconds_per_command": 1200, \
            "wall_seconds_per_command": 1200}:
        raise ValueError("mathematical gate resource contract changed")
    if manifest["runner_sha256"] != RUNNER_SHA256 or report["runner_sha256"] != RUNNER_SHA256:
        raise ValueError("unexpected mathematical gate runner")
    if report["input_manifest_sha256"] != selected["gate_manifest_sha256"]:
        raise ValueError("gate manifest/report mismatch")
    if report["source_commit"] != selected["source_commit"] or \
            str(report["run_id"]) != str(selected["run_id"]):
        raise ValueError("actual gate run/commit mismatch")
    if report["compiler_binary_sha256"] != COMPILER_SHA256 or \
            report["official_checker_binary_sha256"] != CHECKER_SHA256 or \
            report["official_checker_commit"] != CHECKER_COMMIT:
        raise ValueError("proof compiler/checker mismatch")
    if report["rules"] != "passed_using_unchanged_canonical_lean_source_functions" or \
            report["protected_baseline_dependency_rebuilds"] != 0 or \
            report["invented_lake_traces"] != 0 or \
            report["canonical_whole_closure_gate"] is not False:
        raise ValueError("canonical gate boundary changed")
    if module not in report["requested_modules"] or module not in manifest["pending_modules"]:
        raise ValueError(("selected proof was not gated", module))
    row = report["targets"][module]
    expected = manifest["modules"][module]
    if row["passed"] is not True or row["source_unchanged"] is not True:
        raise ValueError(("proof target is not accepted", module))
    if row["module"] != module or row["source_commit"] != report["source_commit"] or \
            str(row["run_id"]) != str(report["run_id"]):
        raise ValueError("proof target identity mismatch")
    if row["source_sha256"] != declaration["source_sha256"] or \
            expected["source_sha256"] != declaration["source_sha256"]:
        raise ValueError("formal consumer source mismatch")
    if row["compiled_olean_sha256"] != selected["object_sha256"] or \
            row["post_replay_olean_sha256"] != selected["object_sha256"]:
        raise ValueError("compiled/replayed proof object changed")
    if row["official_checker_commit"] != CHECKER_COMMIT or \
            row["official_checker_binary_sha256"] != CHECKER_SHA256:
        raise ValueError("proof target checker mismatch")
    if [step["step"] for step in row["steps"]] != ["compile", "kernel_replay"] or \
            not all(step["exit"] == step["native_returncode"] == 0 for step in row["steps"]):
        raise ValueError("actual compiler/replay exits0 required")
    if set(row["axioms"]) != set(expected["expected_endpoints"]) or \
            declaration["endpoint"] not in row["axioms"] or \
            not all(set(a) <= ALLOWED_AXIOMS for a in row["axioms"].values()):
        raise ValueError("proof endpoint or axiom inventory mismatch")
    custom = {dep for dep in expected["imports"]
              if dep.startswith("P196.") or dep == "InteriorEncodingReflection"}
    if set(row["dependency_source_object_hashes"]) != custom:
        raise ValueError("proof dependency inventory changed")
    for dep, bound in row["dependency_source_object_hashes"].items():
        dep_spec = manifest["modules"][dep]
        if bound["source_sha256"] != dep_spec["source_sha256"]:
            raise ValueError(("proof dependency source changed", dep))
        if dep in manifest["pending_modules"]:
            parent = report["targets"][dep]
            if parent["passed"] is not True:
                raise ValueError(("proof parent not accepted", dep))
            dep_object = parent["post_replay_olean_sha256"]
        else:
            dep_object = dep_spec["olean_sha256"]
        if bound["olean_sha256"] != dep_object:
            raise ValueError(("proof dependency object changed", dep))
    return {"family": family, "module": module, "endpoint": declaration["endpoint"],
            "source_sha256": declaration["source_sha256"],
            "object_sha256": selected["object_sha256"],
            "gate_report_sha256": selected["gate_report_sha256"],
            "gate_manifest_sha256": selected["gate_manifest_sha256"],
            "source_commit": selected["source_commit"], "run_id": str(selected["run_id"]),
            "native_steps": row["steps"], "axioms": row["axioms"], "target_record": row,
            "pins": pins, "paths": paths}


def clause_bytes(clause):
    return (" ".join(map(str, clause)) + (" " if clause else "") + "0\n").encode()


def prepare(config_path, output, review_path, state):
    config_path = config_path.resolve()
    root = config_path.parent
    config = read_json(config_path)
    if config.get("schema") != "p196.packet12.append.input.v1" or \
            config.get("generation_enabled") is not True:
        raise ValueError("a complete frozen generation configuration is required")
    expected = {
        "parent_model": PARENT_SHA256, "map": MAP_SHA256,
        "parent_freeze": PARENT_FREEZE_SHA256, "provider": PROVIDER_SHA256,
        "normalizer": NORMALIZER_SHA256, "original_circuit_source": CIRCUIT_SHA256,
        "proof_checker": PROOF_CHECKER_SHA256,
        "clock_binding": CLOCK_BINDING_SHA256,
        "parent_actual_audit": PARENT_AUDIT_SHA256,
        "provider_source_review": PROVIDER_REVIEW_SHA256,
    }
    paths = {key: configured_path(root, config["paths"][key]) for key in expected}
    inputs = {key: check_pin(paths[key], pin, key) for key, pin in expected.items()}
    config_hash = digest(config_path)
    producer_hash = digest(Path(__file__))
    normalizer = load_inert_provider(paths["normalizer"], "emit_zero_triple_clauses")
    provider = load_inert_provider(paths["provider"], "p196_packet12_inert_provider")
    proof_checker = load_inert_provider(paths["proof_checker"], "p196_packet12_native_proof_checker")
    if provider.normalize_clause is not normalizer.normalize_clause or \
            provider.validate_rows is not normalizer.validate_rows:
        raise ValueError("provider imported a different original normalizer")
    if provider.PERIOD != 228 or provider.WIDTH != 17 or provider.BIT_WIDTH != 5 or \
            provider.MAX_VARIABLE != MAX_VARIABLE or provider.MAP_SHA256 != MAP_SHA256 or \
            provider.TOTAL_RAW_INSTANCES != RAW_COUNTS["aligned_neighbour_parity"]:
        raise ValueError("exact original width/clock/raw-count contract changed")
    clock = read_json(paths["clock_binding"])
    if clock["eligible_phases"] != list(provider.eligible_low_phases()) or \
            clock["eligible_count"] != 114 or clock["moving_eligible_count"] != 18 or \
            clock["raw_clause_count"] != 42750:
        raise ValueError("accepted original low-phase clock binding changed")
    parent_audit = read_json(paths["parent_actual_audit"])
    if parent_audit.get("status") != "PASS" or \
            parent_audit["observed"]["clauses"] != PARENT_CLAUSES or \
            not {PARENT_SHA256, PARENT_FREEZE_SHA256} <= set(parent_audit["pins"].values()):
        raise ValueError("actual parent11 audit binding changed")
    provider_review = read_json(paths["provider_source_review"])
    if provider_review.get("status") != "PASS" or \
            provider_review["provider_sha256"] != PROVIDER_SHA256 or \
            provider_review["clock_binding_sha256"] != CLOCK_BINDING_SHA256:
        raise ValueError("independent parity provider review changed")
    if set(config["proofs"]) != set(RAW_COUNTS) or \
            set(provider.LEAN_SOURCES) != set(RAW_COUNTS):
        raise ValueError("exactly the aligned-neighbour parity family is required")
    proofs = {
        family: proof_checker.accepted_parity_proof(root, family, config["proofs"][family],
            provider.LEAN_SOURCES[family], {"accepted_proof": accepted_proof,
                "read_json": read_json, "check_pin": check_pin, "configured_path": configured_path})
        for family in RAW_COUNTS
    }
    parent_freeze = read_json(paths["parent_freeze"])
    if parent_freeze.get("status") != "PREPARED_NOT_ACTIVATED" or \
            parent_freeze.get("variables") != MAX_VARIABLE or \
            parent_freeze.get("clauses") != PARENT_CLAUSES:
        raise ValueError("selected packet11 freeze shape changed")
    source_pins = {
        "producer_sha256": producer_hash, "provider_sha256": PROVIDER_SHA256,
        "proof_checker_sha256": PROOF_CHECKER_SHA256,
        "normalizer_sha256": NORMALIZER_SHA256, "config_sha256": config_hash,
        "parent_sha256": PARENT_SHA256, "map_sha256": MAP_SHA256,
        "parent_freeze_sha256": PARENT_FREEZE_SHA256,
        "original_circuit_source_sha256": CIRCUIT_SHA256,
        "clock_binding_sha256": CLOCK_BINDING_SHA256,
        "parent_actual_audit_sha256": PARENT_AUDIT_SHA256,
        "provider_source_review_sha256": PROVIDER_REVIEW_SHA256,
    }
    for family, proof in proofs.items():
        for key in ("source_sha256", "object_sha256",
                    "gate_report_sha256", "gate_manifest_sha256"):
            source_pins[family + "_" + key] = proof[key]
    review_hash = digest(review_path)
    review = read_json(review_path)
    if review.get("status") != "PASS" or \
            review.get("scope") != "packet12_exact_source_input_configuration" or \
            any(review.get(key) != value for key, value in source_pins.items()):
        raise ValueError("exact source/config/proof-bound independent PASS review required")
    output = output.resolve()
    if output.exists():
        raise ValueError("output must be a fresh nonexistent directory")
    selected_paths = list(paths.values()) + [config_path, review_path.resolve(), Path(__file__).resolve()]
    selected_paths += [path for proof in proofs.values() for path in proof["paths"].values()]
    if any(path.is_relative_to(output) for path in selected_paths):
        raise ValueError("output would contain a selected immutable input")
    rows = read_json(paths["map"])["rows"]
    provider.validate_rows(rows)
    output.mkdir(parents=True, exist_ok=False)
    state["created_output"] = str(output)
    write_json(output / "preparation_status.json", {
        "status": "GENERATING_NOT_ACCEPTED", "activated": False,
        "native_solver_queries": 0, "source_pins": source_pins,
    })
    candidates = {}
    order = []
    raw_count = tautologies = duplicates = 0
    family_counts = {family: 0 for family in RAW_COUNTS}
    raw_path = output / "raw_providers.jsonl.gz"
    with raw_path.open("wb") as raw:
        with gzip.GzipFile(filename="", fileobj=raw, mode="wb", compresslevel=6, mtime=0) as gz:
            for index, item in enumerate(provider.instances(rows)):
                family = item["family"]
                if family not in family_counts:
                    raise ValueError("unexpected clause family")
                family_counts[family] += 1
                if item["phase"] not in provider.eligible_low_phases() or \
                        item["target_phase"] != (item["phase"] + 1) % 228 or \
                        item["width_hypothesis"] != item["j"] + 3 or not 0 <= item["j"] < 15 or \
                        item["width_hypothesis"] > 17 or item["required_high"] is not False or \
                        item["moving"] != provider.moving_at(item["phase"]) or \
                        item["target_column"] != (item["j"] if item["moving"] else item["j"] + 1):
                    raise ValueError("original clock, aligned target or width changed")
                for phase, column, bit, sign in item["positions"]:
                    if not (0 <= phase < 228 and 0 <= column < 17 and
                            0 <= bit < 5 and sign in (-1, 1)):
                        raise ValueError("invalid original-map position")
                reconstructed = tuple(sign * rows[phase][column][bit]
                                      for phase, column, bit, sign in item["positions"])
                if tuple(item["raw_literals"]) != reconstructed or \
                        item["normalized_clause"] != normalizer.normalize_clause(reconstructed):
                    raise ValueError("literal/provenance/normalization mismatch")
                item["provider_index"] = index
                gz.write((json.dumps(item, separators=(",", ":")) + "\n").encode())
                raw_count += 1
                clause = item["normalized_clause"]
                if clause is None:
                    tautologies += 1
                elif clause in candidates:
                    candidates[clause]["provider_indices"].append(index)
                    duplicates += 1
                else:
                    candidates[clause] = {"provider_indices": [index], "parent_lines": []}
                    order.append(clause)
    if raw_count != 42750 or family_counts != RAW_COUNTS:
        raise ValueError("missing formal aligned-parity clause instances")
    body_hash = hashlib.sha256()
    body_bytes = parent_count = native_constant_count = 0
    with gzip.open(paths["parent_model"], "rb") as parent:
        if parent.readline() != PARENT_HEADER:
            raise ValueError("exact packet11 parent header changed")
        for line in parent:
            if not line.endswith(b"\n"):
                raise ValueError("unterminated parent clause")
            fields = line.split()
            if not fields or fields[-1] != b"0":
                raise ValueError("unexpected non-clause parent line")
            lits = tuple(int(x) for x in fields[:-1])
            if any(lit == 0 or abs(lit) > MAX_VARIABLE for lit in lits):
                raise ValueError("invalid native parent literal")
            if any(abs(lit) == 1 for lit in lits):
                raise ValueError("symbolic constants leaked into native parent")
            parent_count += 1
            body_bytes += len(line)
            body_hash.update(line)
            clause = normalizer.normalize_clause(lits)
            if clause in candidates:
                candidates[clause]["parent_lines"].append(parent_count)
    if parent_count != PARENT_CLAUSES:
        raise ValueError("packet11 parent clause count changed")
    parent_body_hash = body_hash.hexdigest()
    additions = [clause for clause in order if not candidates[clause]["parent_lines"]]
    fragment = output / "added_clauses.cnf"
    with fragment.open("wb") as stream:
        for clause in additions:
            if any(abs(lit) == 1 for lit in clause):
                raise ValueError("symbolic constants survived normalization")
            stream.write(clause_bytes(clause))
    final = output / "model.cnf.gz"
    copied_hash = hashlib.sha256()
    copied_bytes = copied_lines = 0
    header = f"p cnf {MAX_VARIABLE} {PARENT_CLAUSES + len(additions)}\n".encode()
    with final.open("wb") as raw:
        with gzip.GzipFile(filename="", fileobj=raw, mode="wb", compresslevel=6, mtime=0) as gz:
            gz.write(header)
            with gzip.open(paths["parent_model"], "rb") as parent:
                if parent.readline() != PARENT_HEADER:
                    raise ValueError("parent changed during copy")
                for line in parent:
                    gz.write(line)
                    copied_hash.update(line)
                    copied_bytes += len(line)
                    copied_lines += 1
            with fragment.open("rb") as stream:
                for block in iter(lambda: stream.read(1024 * 1024), b""):
                    gz.write(block)
    if copied_hash.hexdigest() != parent_body_hash or copied_bytes != body_bytes or \
            copied_lines != PARENT_CLAUSES:
        raise ValueError("copied parent body changed")
    verified_parent_lines = verified_added_lines = 0
    with gzip.open(final, "rb") as result, gzip.open(paths["parent_model"], "rb") as parent:
        if result.readline() != header or parent.readline() != PARENT_HEADER:
            raise ValueError("readback header mismatch")
        for line in parent:
            if result.readline() != line:
                raise ValueError("original parent body byte mismatch")
            verified_parent_lines += 1
        with fragment.open("rb") as stream:
            for line in stream:
                if result.readline() != line:
                    raise ValueError("append fragment byte mismatch")
                verified_added_lines += 1
        if result.read() != b"":
            raise ValueError("extra generated model bytes")
    if verified_parent_lines != PARENT_CLAUSES or verified_added_lines != len(additions):
        raise ValueError("full gzip/body/EOF inventory mismatch")
    provenance_counts = {family: 0 for family in RAW_COUNTS}
    with gzip.open(raw_path, "rb") as stream:
        seen = 0
        for line in stream:
            item = json.loads(line)
            if item["provider_index"] != seen:
                raise ValueError("provenance order changed")
            provenance_counts[item["family"]] += 1
            seen += 1
    if seen != raw_count or provenance_counts != RAW_COUNTS:
        raise ValueError("provenance gzip trailer/count mismatch")
    shutil.copyfile(paths["map"], output / "variables.json")
    shutil.copyfile(paths["parent_model"], output / "parent11_model.cnf.gz")
    shutil.copyfile(paths["parent_freeze"], output / "parent11_freeze.json")
    shutil.copyfile(paths["original_circuit_source"], output / "original_circuit_source.py")
    write_json(output / "candidate_provenance.json", [
        {"clause": list(clause), **candidates[clause],
         "appended": not bool(candidates[clause]["parent_lines"])}
        for clause in order
    ])
    shutil.copyfile(config_path, output / "input_configuration.json")
    shutil.copyfile(review_path, output / "source_review.json")
    shutil.copyfile(paths["provider"], output / "provider_snapshot.py")
    shutil.copyfile(paths["normalizer"], output / "normalizer_snapshot.py")
    shutil.copyfile(paths["proof_checker"], output / "proof_checker_snapshot.py")
    shutil.copyfile(paths["clock_binding"], output / "clock_binding.json")
    shutil.copyfile(paths["parent_actual_audit"], output / "parent11_actual_audit.json")
    shutil.copyfile(paths["provider_source_review"], output / "provider_source_review.json")
    shutil.copyfile(Path(__file__), output / "producer_snapshot.py")
    evidence = output / "proof_evidence"
    evidence.mkdir()
    bindings = {}
    for family, proof in proofs.items():
        binding = {key: value for key, value in proof.items() if key not in ("paths", "pins")}
        binding["retained_files"] = {}
        for kind, original in proof["paths"].items():
            suffix = original.suffix
            target = evidence / (proof["pins"][kind]["sha256"] + suffix)
            if target.exists():
                if digest(target) != proof["pins"][kind]["sha256"]:
                    raise ValueError("proof-evidence dedup collision")
            else:
                shutil.copyfile(original, target)
            if digest(target) != proof["pins"][kind]["sha256"]:
                raise ValueError("copied proof evidence hash mismatch")
            binding["retained_files"][kind] = str(target.relative_to(output))
        # This is an explicit extraction from the exact full report, not a
        # claim that its JSON bytes equal the original standalone receipt.
        target_record = evidence / (family + ".accepted_target_record.json")
        write_json(target_record, proof["target_record"])
        binding["target_record_derivation"] = {
            "source_gate_report_sha256": proof["gate_report_sha256"],
            "record_key": proof.get("target_record_key", proof["module"]),
            "extracted_json_sha256": digest(target_record),
            "original_standalone_receipt_byte_identity_claimed": False,
        }
        bindings[family] = binding
    write_json(output / "proof_bindings.json", bindings)
    for key, expected_hash in expected.items():
        if digest(paths[key]) != expected_hash:
            raise ValueError(("selected immutable input changed", key))
    for proof in proofs.values():
        for key, path in proof["paths"].items():
            if digest(path) != proof["pins"][key]["sha256"]:
                raise ValueError(("accepted proof input changed", proof["family"], key))
    copied_pins = {
        "variables.json": MAP_SHA256, "parent11_model.cnf.gz": PARENT_SHA256,
        "parent11_freeze.json": PARENT_FREEZE_SHA256,
        "original_circuit_source.py": CIRCUIT_SHA256,
        "provider_snapshot.py": PROVIDER_SHA256,
        "normalizer_snapshot.py": NORMALIZER_SHA256,
        "proof_checker_snapshot.py": PROOF_CHECKER_SHA256,
        "producer_snapshot.py": producer_hash,
        "input_configuration.json": config_hash, "source_review.json": review_hash,
        "clock_binding.json": CLOCK_BINDING_SHA256,
        "parent11_actual_audit.json": PARENT_AUDIT_SHA256,
        "provider_source_review.json": PROVIDER_REVIEW_SHA256,
    }
    for name, expected_hash in copied_pins.items():
        if digest(output / name) != expected_hash:
            raise ValueError(("copied retained input changed", name))
    if digest(config_path) != config_hash or digest(review_path) != review_hash or \
            digest(Path(__file__)) != producer_hash:
        raise ValueError("configuration/review/producer changed")
    write_json(output / "preparation_status.json", {
        "status": "PREPARED_NOT_ACTIVATED", "activated": False,
        "native_solver_queries": 0, "source_pins": source_pins,
    })
    artifacts = {
        str(path.relative_to(output)): {"sha256": digest(path), "bytes": path.stat().st_size}
        for path in sorted(output.rglob("*")) if path.is_file()
    }
    freeze = {
        "schema": "p196.packet12.model.freeze.v1",
        "status": "PREPARED_NOT_ACTIVATED", "activated": False,
        "native_solver_queries": 0, "fresh_variables": 0,
        "residual_or_journal_transport": False,
        "domain": "same original genuine228 RIGHT17 rotation0 parent11",
        "source_pins": source_pins,
        "independent_source_input_review_sha256": review_hash,
        "inputs": inputs,
        "proof_execution_origin": "Native exact-source verification; immutable Git blobs locate source bytes, source_commit is null, no Actions execution or publication commit is invented",
        "proof_bindings": {
            family: {key: proof[key] for key in
                     ("module", "endpoint", "source_sha256", "object_sha256",
                      "gate_report_sha256", "gate_manifest_sha256", "source_commit", "source_git_blob", "run_id")}
            for family, proof in proofs.items()
        },
        "variables": MAX_VARIABLE, "parent_clauses": PARENT_CLAUSES,
        "parent_body_bytes": body_bytes, "parent_body_sha256": parent_body_hash,
        "all_parent_clause_bytes_preserved": True,
        "original_map_unchanged": True, "closing_auxiliary_row228_used": False,
        "native_parent_constant_literal_count": native_constant_count,
        "map_symbolic_constants": "1=true,-1=false; eliminated before native DIMACS",
        "phases": provider.eligible_low_phases(),
        "families": {
            "aligned_neighbour_parity": {
                "j_range_inclusive": [0, 14], "k_range_inclusive": [0, 4], "l_range_inclusive": [0, 4],
                "required_width": "j+3", "raw_instances": 42750,
                "phases": provider.eligible_low_phases(), "moving_phases": 18, "stationary_phases": 96,
                "source_free_columns": ["j", "j+2"], "target_free_column": "j if moving else j+1",
            },
        },
        "source_width": 17, "maximum_required_width": 17,
        "raw_instances": raw_count, "raw_family_counts": family_counts,
        "tautologies": tautologies, "internal_duplicates": duplicates,
        "unique_candidates": len(order),
        "existing_parent_duplicates": sum(bool(candidates[x]["parent_lines"]) for x in order),
        "added_clauses": len(additions), "added_literals": sum(map(len, additions)),
        "clauses": PARENT_CLAUSES + len(additions),
        "canonical_clause_order": "signed integer ascending; remove false-1 and duplicates; true1 or complementary literals mean tautology",
        "append_order": "first occurrence in frozen phase, j, k, l order; skip tautologies, internal duplicates and exact normalized parent matches",
        "artifacts": artifacts,
        "formal_original_ID_DIMACS_compiler_certificate_claimed": False,
        "independent_actual_model_audit": "pending; source/config review is not this audit",
        "P196_resolved": False,
    }
    write_json(output / "freeze_model.json", freeze)
    print(json.dumps({
        "status": "PREPARED_NOT_ACTIVATED", "output": str(output),
        "model_sha256": digest(final), "freeze_sha256": digest(output / "freeze_model.json"),
        "parent_clauses": PARENT_CLAUSES, "raw_instances": raw_count,
        "clauses": freeze["clauses"], "added_clauses": len(additions),
        "native_solver_queries": 0,
    }, sort_keys=True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--config", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--source-review", type=Path, required=True)
    args = parser.parse_args()
    state = {}
    try:
        prepare(args.config, args.output, args.source_review, state)
    except Exception as error:
        if state.get("created_output"):
            try:
                write_json(Path(state["created_output"]) / "generation_failure.json", {
                    "status": "FAILED_PREPARATION_NOT_ACCEPTED", "activated": False,
                    "native_solver_queries": 0, "error": repr(error),
                })
            except OSError:
                pass
        raise
