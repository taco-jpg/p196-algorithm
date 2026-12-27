"""Restore the exact legacy166 accepted source/object closure for the head5 cohort.

The current R94 runner owns all fresh compilation, official replay, full type/
axiom audits, runtime limits and publication. No action occurs on import.
This adapter only delivers immutable original bytes and validates the existing
acceptance metadata. It never rebuilds or replays an accepted dependency.
Historical trace/key fields remain explicit metadata; no new key is synthesized.
"""
from pathlib import Path, PurePosixPath
import copy
import hashlib
import json
import os
import re
import stat
import tarfile
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPOSITORY = "taco-jpg/p196-algorithm"
KIND = "LEGACY_ORIGINAL_ACCEPTED"
SCHEMA = "p196-r94-legacy166-original-schema-context-v1"
TOOLCHAIN = "leanprover/lean4:v4.19.0"
COMPILER_SHA256 = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_SHA256 = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
CHECKER_COMMIT = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
MAP_SHA256 = "3fa0b3a311c0e4754746914e6cc3834ceefff5d9f3f7d20e6965bcaf4fad1403"
CONFIG_SHA256 = "dde14170c475930fee64436f0f03fc2c3f6f26b578dd7a8788bddc259c4752d0"
STRONG_MODULE = "P196.Direct196Nongrowth.FourEntryStrong"
ROOTS = sorted(["P196.Foundations.LychrelDigitSums",
                "P196.Direct196Overflow.ZeroGapASecondActual", STRONG_MODULE])
RECORDS = {
    "ec4449b761cf8185e8218460f5f99657c95d47f28fab7ebf5fa791b387bd69cd": "coverage",
    "f6eeb9f4b73aa455d4020adb2f353bff362b31d2214e6b95cd68d7bf85ac346c": "records",
    "1f0a52642d9caa02fbcb42f8d12eeeb06c116f82d67fab1ce5d8121617ce4004": "modules",
    "493015b355154f726f24896386b666581a7441400701f6a10cc3db64028a1210": "modules",
    "10b94eaa3aa8ff347bb1b995659ea121182e0c8ea4cb1c09ccf0faf6b2e8700c": None,
    "b2f87e55aa8e0f42c6247a010436251fe6d50dfb33cdf600f1f9dbb265fb695e": "modules",
    "0ac9a040d601216360a240d230f2919fa09a157766e2cb32145793b8f2360dfc": "accepted_pairs",
}


def relative(name):
    assert isinstance(name, str) and name and "\\" not in name
    path = PurePosixPath(name)
    assert not path.is_absolute() and all(p not in ("", ".", "..") for p in name.split("/"))
    return path


def digest(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def check(path, expected):
    if digest(path) != expected:
        raise RuntimeError("Pinned byte mismatch: " + str(path))


def transfer(stream, target, expected, maximum):
    target = Path(target)
    target.parent.mkdir(parents=True, exist_ok=True)
    count = 0
    with stream, target.open("xb") as output:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            count += len(block)
            if count > maximum:
                raise RuntimeError("Input exceeded its declared size cap")
            output.write(block)
    check(target, expected)
    return target


def copy_exact(source, target, expected):
    check(source, expected)
    return transfer(Path(source).open("rb"), target, expected, Path(source).stat().st_size)


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, newurl):
        return None


class Inputs:
    def __init__(self, config, checkout, directory, token):
        self.config, self.checkout, self.directory, self.token = config, checkout, directory, token
        self.cache, self.records = {}, []
        directory.mkdir(exist_ok=False)
        self.opener = urllib.request.build_opener(NoRedirect())

    def api(self, suffix, accept="application/vnd.github+json"):
        request = urllib.request.Request("https://api.github.com/repos/" + REPOSITORY + "/" + suffix,
            headers={"Authorization": "Bearer " + self.token, "Accept": accept,
                     "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "p196-pinned-gate"})
        try:
            return self.opener.open(request, timeout=60)
        except urllib.error.HTTPError as exc:
            if exc.code not in (301, 302, 303, 307, 308):
                raise RuntimeError("GitHub read failed, HTTP " + str(exc.code)) from None
            location = exc.headers.get("Location", "")
            parsed = urllib.parse.urlsplit(location)
            if parsed.scheme != "https" or not parsed.hostname or parsed.username or parsed.password:
                raise RuntimeError("Invalid artifact redirect") from None
            # A new anonymous request avoids forwarding the GitHub token.
            # Never record the signed redirect URL or authentication headers.
            try:
                return urllib.request.urlopen(location, timeout=60)
            except (urllib.error.URLError, TimeoutError):
                raise RuntimeError("Anonymous artifact transfer failed") from None
        except (urllib.error.URLError, TimeoutError):
            raise RuntimeError("GitHub read failed before receiving bytes") from None

    def fetch(self, spec, target, expected, maximum):
        kind = spec["kind"]
        if kind == "carrier_file":
            result = copy_exact(self.checkout / relative(spec["path"]), target, expected)
        elif kind == "repository_file":
            if not re.fullmatch(r"[0-9a-f]{40}", spec["commit"]):
                raise RuntimeError("Repository input is not an immutable commit")
            suffix = "contents/" + urllib.parse.quote(str(relative(spec["path"])), safe="/")
            result = transfer(self.api(suffix + "?ref=" + spec["commit"], "application/vnd.github.raw+json"),
                              target, expected, maximum)
        elif kind == "artifact":
            identifier = spec["artifact_id"]
            if not isinstance(identifier, int):
                raise RuntimeError("Artifact ID must be an integer")
            with self.api("actions/artifacts/" + str(identifier)) as stream:
                meta = json.load(stream)
            run = meta.get("workflow_run", {})
            if meta.get("id") != identifier or meta.get("expired") is not False:
                raise RuntimeError("Pinned artifact is missing or expired")
            if run.get("id") != spec["run_id"] or run.get("head_sha") != spec["source_commit"]:
                raise RuntimeError("Artifact run/source identity changed")
            if meta.get("size_in_bytes") != spec["bytes"]:
                raise RuntimeError("Artifact size metadata changed")
            if meta.get("digest") != "sha256:" + expected:
                raise RuntimeError("Artifact digest metadata changed")
            result = transfer(self.api("actions/artifacts/" + str(identifier) + "/zip"), target, expected, maximum)
        else:
            raise RuntimeError("Unknown download provider")
        if "bytes" in spec and result.stat().st_size != spec["bytes"]:
            raise RuntimeError("Pinned provider size changed")
        self.records.append({"provider": spec, "sha256": expected, "bytes": result.stat().st_size})
        return result

    def archive(self, key):
        if key not in self.cache:
            spec = self.config["archives"][key]
            path = self.directory / (key + (".zip" if spec["format"] == "zip" else ".tar.gz"))
            self.fetch(spec, path, spec["sha256"], spec["download_limit_bytes"])
            self.cache[key] = path
        return self.cache[key]

    def member(self, key, name, target, expected, maximum):
        relative(name)
        path = self.archive(key)
        if self.config["archives"][key]["format"] == "zip":
            with zipfile.ZipFile(path) as archive:
                names = archive.namelist()
                if len(names) >= 10000:
                    raise RuntimeError("Legacy ZIP has too many members")
                for archived_name in names:
                    relative(archived_name[:-1] if archived_name.endswith("/") else archived_name)
                if len(set(names)) != len(names):
                    raise RuntimeError("Duplicate archive member")
                info = archive.getinfo(name)
                if info.is_dir() or info.flag_bits & 1 or stat.S_ISLNK(info.external_attr >> 16) or info.file_size > maximum:
                    raise RuntimeError("Invalid selected ZIP member")
                return transfer(archive.open(info), target, expected, maximum)
        with tarfile.open(path, "r:gz") as archive:
            members = archive.getmembers()
            names = [item.name for item in members]
            if len(set(names)) != len(names):
                raise RuntimeError("Duplicate archive member")
            info = archive.getmember(name)
            if not info.isfile() or info.size > maximum:
                raise RuntimeError("Invalid selected tar member")
            return transfer(archive.extractfile(info), target, expected, maximum)

    def materialize(self, provider, target, expected, maximum):
        if provider["kind"] == "archive_member":
            return self.member(provider["archive"], provider["member"], target, expected, maximum)
        return self.fetch(provider, target, expected, maximum)




class LegacyContext:
    def __init__(self, deps, manifest, root, runner_relative, match, save):
        self.deps, self.manifest = deps, manifest
        self.root, self.runner_relative, self.match, self.save = root, runner_relative, match, save
        self.context = deps["original_schema_adapter"]["context"]
        assert set(deps["original_schema_adapter"]["metadata_files"][i]["role"] for i in range(len(deps["original_schema_adapter"]["metadata_files"]))) == ({"accepted207", "original003_config", "original003_run", "original003_jobs", "original003_artifacts", "original003_public_receipt", "gate5_readonly_availability"} | {"record_" + h for h in RECORDS})
        assert self.context["schema"] == SCHEMA and self.context["repository"] == REPOSITORY
        assert self.context["accepted_provider_count"] == 166
        assert self.context["requested_roots"] == ROOTS == deps["requested_roots"]
        assert deps["reports"] == [] and deps["raw_intakes"] == []
        assert deps["original_cache_provenance"] is None and not deps["required_pending_modules"]
        assert len(manifest["targets"]) == 3
        assert sum(len(t["endpoints"]) for t in manifest["targets"]) == 3
        assert [t["module"] for t in manifest["targets"]] == self.context["target_modules"]
        assert manifest["base_commit"] == deps["comparison_base_commit"] == self.context["base_commit"]
        runtime = self.context["current_runtime"]
        assert runtime["toolchain"] == TOOLCHAIN
        assert runtime["compiler_sha256"] == COMPILER_SHA256
        assert runtime["checker_sha256"] == CHECKER_SHA256
        assert runtime["checker_source_commit"] == CHECKER_COMMIT
        self.metadata = {pin["role"]: pin for pin in deps["original_schema_adapter"]["metadata_files"]}
        assert len(self.metadata) == len(deps["original_schema_adapter"]["metadata_files"])
        self.metadata_raw = {}
        self.original_map = self.read_json("accepted207")
        assert self.metadata["accepted207"]["sha256"] == MAP_SHA256
        assert self.original_map["status"] == "ALL207_ORIGINAL_IMPORTS_ACCEPTED_GLOBAL_GATE_DISABLED"
        assert self.original_map["original_context_compatibility"] == "accepted_same_object_context"
        assert self.original_map["context_conflicts"] == []
        self.original_config = self.read_json("original003_config")
        assert self.metadata["original003_config"]["sha256"] == CONFIG_SHA256
        assert self.original_config["accepted_dependency_count"] == 184
        assert self.original_config["runtime"] == self.original_map["runtime"]
        assert self.original_map["toolchain"]["lean"]["sha256"] == COMPILER_SHA256
        assert self.original_map["toolchain"]["checker"]["sha256"] == CHECKER_SHA256
        self.map_rows = {row["module"]: row for row in self.original_map["imports"]}
        assert len(self.map_rows) == len(self.original_map["imports"]) == 207
        self.rows = {row["module"]: row for row in deps["modules"]}
        assert len(self.rows) == len(deps["modules"]) == deps["selected_module_count"] == 166
        self.carriers = {row["id"]: row for row in deps["archives"]}
        assert len(self.carriers) == len(deps["archives"]) == 10
        self.records = {h: self.read_json("record_" + h) for h in RECORDS}
        for h in RECORDS:
            assert self.metadata["record_" + h]["sha256"] == h
        self.entry_bindings = {}
        for module, row in self.rows.items():
            self.validate_row(module, row)
        self.validate_closure()
        self.validate_original003_publication()
        token = os.environ.get("GH_TOKEN")
        assert token, "The restore step requires its scoped GitHub read token"
        archive_config = {"archives": {}}
        for ident, row in self.carriers.items():
            pin = copy.deepcopy(row["original_provider"])
            pin["bytes"] = row["bytes"]
            archive_config["archives"][ident] = pin
        cache = Path(os.environ["RUNNER_TEMP"]) / "r94-head5-legacy-original-inputs"
        self.inputs = Inputs(archive_config, root, cache, token)
        self.byte_cache, self.strong_stages = {}, None
        self.save("legacy-original-context.json", {
            "status": "EXACT_ORIGINAL_METADATA_CONTEXT_VALIDATED", "schema": SCHEMA,
            "selected_modules": sorted(self.rows), "source_map": self.metadata["accepted207"],
            "original003_config": self.metadata["original003_config"],
            "original_record_pins": [self.metadata["record_" + h] for h in sorted(RECORDS)],
            "historical_runtime_not_downloaded": True, "current_runtime": runtime,
            "historical_trace_key_metadata_preserved": True,
            "accepted_dependency_rebuilds": 0, "accepted_dependency_replays": 0,
            "new_acceptance_claimed": False})

    def read_raw(self, role):
        if role not in self.metadata_raw:
            pin = self.metadata[role]
            path = self.root / self.runner_relative(pin["path"])
            assert path.is_file() and not path.is_symlink()
            raw = path.read_bytes()
            self.match(raw, pin, "legacy original metadata " + role)
            self.metadata_raw[role] = raw
        return self.metadata_raw[role]

    def read_json(self, role):
        return json.loads(self.read_raw(role))

    @staticmethod
    def locator(pin):
        return {key: pin.get(key) for key in ("kind", "archive", "member", "commit", "path")}

    def validate_row(self, module, row):
        assert re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", module)
        assert row["acceptance_kind"] == KIND
        assert row["trace"] is None and row["replay_key"] is None and row["report_id"] is None
        assert row["new_proof_acceptance"] is False
        original = self.map_rows[module]
        assert row["original_provider_row"] == original
        assert row["original_acceptance"] == original["original_acceptance"]
        assert row["source"] == original["source"] and row["object"] == original["object"]
        assert row["direct_imports"] == original["imports"]
        for role in ("source", "object"):
            pin = row[role]
            assert re.fullmatch(r"[0-9a-f]{64}", pin["sha256"])
            assert isinstance(pin["bytes"], int) and 0 < pin["bytes"] < 64 * 1024**2
            assert pin["kind"] in ("archive_member", "repository_file")
            if pin["kind"] == "archive_member":
                assert pin["archive"] in self.carriers
                relative(pin["member"])
            else:
                assert role == "source" and re.fullmatch(r"[0-9a-f]{40}", pin["commit"])
                relative(pin["path"])
        acceptance = original["original_acceptance"]
        record_hash = acceptance.get("record_sha256")
        if module == STRONG_MODULE:
            assert record_hash is None
            assert acceptance["status"] == "ORIGINAL_STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_AXIOM_AUDIT_PASSED"
            assert acceptance["source_commit"] == "dd7e4c724003270a568657e489eaad1923d8496b"
            assert acceptance["run_id"] == 51658663634
            assert set(acceptance["endpoint_axioms"]) == {
                "Direct196Nongrowth.FourEntryStrong.four_run_second_small",
                "Direct196Nongrowth.FourEntryStrong.complete_four_first_hit"}
            for axioms in acceptance["endpoint_axioms"].values():
                assert set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}
            self.entry_bindings[module] = {"kind": "completed_original003",
                                          "original_acceptance": copy.deepcopy(acceptance)}
            return
        assert record_hash in RECORDS
        record, key = self.records[record_hash], RECORDS[record_hash]
        entries = record[key] if key is not None else [record]
        matches = [entry for entry in entries if entry["module"] == module]
        assert len(matches) == 1
        entry = matches[0]
        assert entry == acceptance["record_module_entry"]
        if record_hash == "ec4449b761cf8185e8218460f5f99657c95d47f28fab7ebf5fa791b387bd69cd":
            assert record["new_compilation_performed"] is False and record["new_kernel_replay_performed"] is False
            assert entry["accepted_kernel_key"] == acceptance["replay_key"]
            for role, extension in (("source", ".lean"), ("object", ".olean")):
                found = [f for f in entry["files"] if f["path"].endswith(extension)]
                assert len(found) == 1
                assert found[0]["sha256"] == row[role]["sha256"] and found[0]["bytes"] == row[role]["bytes"]
            traces = [f for f in entry["files"] if f["path"].endswith(".trace")]
            assert len(traces) == 1 and traces[0]["sha256"] == acceptance["trace_sha256"]
        else:
            assert entry["source_sha256"] == row["source"]["sha256"]
            assert entry["object_sha256"] == row["object"]["sha256"]
            for role in ("source", "object"):
                if role + "_bytes" in entry:
                    assert entry[role + "_bytes"] == row[role]["bytes"]
            if "imports" in entry:
                assert entry["imports"] == row["direct_imports"]
            if "original_report_acceptance" in entry:
                assert entry["original_report_acceptance"] is True
                assert entry["original_replay_key"] == acceptance["replay_key"]
                assert entry["trace_sha256"] == acceptance["trace_sha256"]
            if "stages" in entry:
                assert entry["stages"]["compile"]["exit_code"] == entry["stages"]["replay"]["exit_code"] == 0
            if record_hash == "f6eeb9f4b73aa455d4020adb2f353bff362b31d2214e6b95cd68d7bf85ac346c":
                assert entry["compile"]["exit_code"] == entry["replay"]["exit_code"] == 0
                assert entry["replay"]["object_sha256_before"] == entry["replay"]["object_sha256_after"] == row["object"]["sha256"]
            if record_hash == "1f0a52642d9caa02fbcb42f8d12eeeb06c116f82d67fab1ce5d8121617ce4004":
                assert entry["status"] == "COMPILED_OFFICIAL_SAME_OBJECT_KERNEL_REPLAY_AND_IMPORTED_ENDPOINT_AUDIT_PASSED"
                for axioms in entry["endpoint_axioms"].values():
                    assert set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}
        prior = self.original_config["dependencies"][module]
        assert self.locator(prior["source"]) == self.locator(row["source"])
        assert self.locator(prior["object"]) == self.locator(row["object"])
        self.entry_bindings[module] = {
            "kind": "exact_original_record_entry", "record_pin": self.metadata["record_" + record_hash],
            "original_acceptance": copy.deepcopy(acceptance)}

    def validate_closure(self):
        seen, visiting, edges, external = set(), set(), [], set()

        def visit(module):
            assert module in self.rows and module not in visiting
            if module in seen:
                return
            visiting.add(module)
            for dependency in self.rows[module]["direct_imports"]:
                edges.append((module, dependency))
                if dependency.startswith("P196."):
                    visit(dependency)
                else:
                    external.add(dependency)
            visiting.remove(module)
            seen.add(module)

        for module in ROOTS:
            visit(module)
        assert seen == set(self.rows) and external == {"Std"}
        assert sum(dependency.startswith("P196.") for _, dependency in edges) == 275
        assert len(edges) == 281
        order = self.context["provider_topological_order"]
        assert len(order) == len(set(order)) == 166 and set(order) == seen
        position = {module: i for i, module in enumerate(order)}
        for module, dependency in edges:
            if dependency.startswith("P196."):
                assert position[dependency] < position[module]
        used = {row[role]["archive"] for row in self.rows.values()
                for role in ("source", "object") if row[role]["kind"] == "archive_member"}
        assert used == set(self.carriers)
        assert sum(row["source"]["kind"] == "repository_file" for row in self.rows.values()) == 11
        for ident, carrier in self.carriers.items():
            original = self.original_map["providers"][ident]
            assert carrier["original_provider"] == original
            assert carrier["format"] == original["format"] == "zip"
            assert carrier["sha256"] == original["sha256"]
            assert 0 < carrier["bytes"] <= original["download_limit_bytes"]
            if "bytes" in original:
                assert carrier["bytes"] == original["bytes"]
            if ident != "strongentry003":
                assert self.original_config["archives"][ident] == original
        assert set(self.original_config["dependencies"]).issuperset(seen - {STRONG_MODULE})

    def validate_original003_publication(self):
        run = self.read_json("original003_run")
        assert run["id"] == 51658663634 and run["run_attempt"] == 1
        assert run["head_sha"] == "dd7e4c724003270a568657e489eaad1923d8496b"
        assert run["status"] == "completed" and run["conclusion"] == "success"
        jobs = self.read_json("original003_jobs")["jobs"]
        matches = [j for j in jobs if j["id"] == 159682201774]
        assert len(matches) == 1
        job = matches[0]
        assert job["run_id"] == run["id"] and job["status"] == "completed"
        assert job["conclusion"] == "success"
        artifacts = self.read_json("original003_artifacts")["artifacts"]
        matches = [a for a in artifacts if a["id"] == 17797464427]
        assert len(matches) == 1
        artifact = matches[0]
        assert artifact["workflow_run"]["id"] == run["id"]
        assert artifact["workflow_run"]["head_sha"] == run["head_sha"]
        carrier = self.carriers["strongentry003"]
        assert artifact["size_in_bytes"] == carrier["bytes"] == 616911
        assert artifact["digest"] == "sha256:" + carrier["sha256"]
        receipt = self.read_raw("original003_public_receipt").decode("utf-8")
        assert "184 dependency restoration bindings" in receipt
        assert "No historical dependency or runtime rebuild occurred." in receipt
        gate5 = self.read_json("gate5_readonly_availability")["artifact"]
        original = self.carriers["gate5"]["original_provider"]
        assert gate5["id"] == original["artifact_id"] == 17791409213
        assert gate5["workflow_run"]["id"] == original["run_id"]
        assert gate5["workflow_run"]["head_sha"] == original["source_commit"]
        assert gate5["expired"] is False
        assert gate5["size_in_bytes"] == self.carriers["gate5"]["bytes"]
        assert gate5["digest"] == "sha256:" + original["sha256"]

    def read(self, row, role):
        assert role in ("source", "object") and row == self.rows[row["module"]]
        key = (row["module"], role)
        if key not in self.byte_cache:
            pin = row[role]
            suffix = ".lean" if role == "source" else ".olean"
            target = self.inputs.directory / "selected" / role / (row["module"].replace(".", "/") + suffix)
            path = self.inputs.materialize(pin, target, pin["sha256"], pin["bytes"])
            assert path.is_file() and not path.is_symlink()
            raw = path.read_bytes()
            self.match(raw, pin, row["module"] + " original " + role)
            self.byte_cache[key] = (raw, copy.deepcopy(pin))
            self.save("legacy-original-delivery.json", {
                "status": "PINNED_ORIGINAL_BYTES_DELIVERED",
                "providers": copy.deepcopy(self.inputs.records),
                "delivered_members": [{"module": module, "role": kind,
                    "pin": value[1]} for (module, kind), value in sorted(self.byte_cache.items())],
                "historical_runtime_downloaded": False,
                "accepted_dependency_rebuilds": 0, "accepted_dependency_replays": 0})
        return self.byte_cache[key]

    def original003_stages(self):
        if self.strong_stages is not None:
            return self.strong_stages
        row = self.rows[STRONG_MODULE]
        acceptance = row["original_acceptance"]
        receipts = {}
        for label in ("compile", "replay", "audit"):
            pin = (acceptance[label + "_receipt"] if label != "audit"
                   else self.context["original003_endpoint_validation"])
            assert pin["kind"] == "archive_member" and pin["archive"] == "strongentry003"
            if label == "audit":
                assert pin["member"] == "attempt/06-endpoint-inventory-validation.json"
                assert pin["sha256"] == "1f5e232e43acba5924360c11c81272cea7df7eef4f173358e08e654d1d04b5db"
            target = self.inputs.directory / "original003-receipts" / (label + ".json")
            path = self.inputs.member(pin["archive"], pin["member"], target,
                                      pin["sha256"], 2 * 1024**2)
            raw = path.read_bytes()
            document = json.loads(raw)
            assert document["status"] == "PASSED"
            if label != "audit":
                assert document["kind"] == label and document["modules"] == [STRONG_MODULE]
                assert document["process_exit_code"] == 0
                assert document["timed_out"] is False and document["unreaped_process"] is False
                assert document["launch_error"] is None and document["integrity_error"] is None
                assert document["warning_seen"] is False
                assert document["source_hashes_before"][STRONG_MODULE] == row["source"]["sha256"]
                assert document["source_hashes_after"][STRONG_MODULE] == row["source"]["sha256"]
                assert document["object_hashes_after"][STRONG_MODULE] == row["object"]["sha256"]
                expected_before = None if label == "compile" else row["object"]["sha256"]
                assert document["object_hashes_before"][STRONG_MODULE] == expected_before
                before = document["direct_dependency_hashes_before"]
                assert before == document["direct_dependency_hashes_after"]
                assert set(before) == set(row["direct_imports"])
                for module, object_hash in before.items():
                    assert object_hash == self.rows[module]["object"]["sha256"]
            else:
                assert document["errors"] == []
                assert len(document["requested_endpoints"]) == len(document["observed_axioms"]) == 28
                assert set(document["requested_endpoints"]) == set(document["observed_axioms"])
                assert set(document["allowed_axioms"]) == {"propext", "Classical.choice", "Quot.sound"}
                assert all(set(axioms) <= set(document["allowed_axioms"])
                           for axioms in document["observed_axioms"].values())
                assert document["object_hashes"][STRONG_MODULE] == row["object"]["sha256"]
                for name, axioms in acceptance["endpoint_axioms"].items():
                    assert document["observed_axioms"][name] == axioms
            output = Path(os.environ["RUNNER_TEMP"]) / "r94-evidence" / "legacy-original-receipts" / ("strongentry003-" + label + ".json")
            output.parent.mkdir(parents=True, exist_ok=True)
            with output.open("xb") as stream:
                stream.write(raw)
            check(output, pin["sha256"])
            receipts[label] = {"original_member": copy.deepcopy(pin), "bytes": len(raw),
                               "sha256": pin["sha256"], "complete_original_receipt": document,
                               "native_execution_performed": False}
        self.strong_stages = receipts
        return receipts

    def bind(self, row, source_bytes, object_bytes, trace, key):
        assert row == self.rows[row["module"]] and trace is None and key is None
        assert self.read(row, "source")[0] == source_bytes
        assert self.read(row, "object")[0] == object_bytes
        self.match(source_bytes, row["source"], row["module"] + " legacy source binding")
        self.match(object_bytes, row["object"], row["module"] + " legacy object binding")
        original = copy.deepcopy(row["original_acceptance"])
        bound = {
            "status": "passed", "acceptance_kind": KIND, "module": row["module"],
            "original_record_matched": True, "original_trace_key_retained": True,
            "trace_restored": False, "source_recompiled": False, "object_replayed": False,
            "original_provider_row": copy.deepcopy(row["original_provider_row"]),
            "original_acceptance": original,
            "original_record_binding": copy.deepcopy(self.entry_bindings[row["module"]]),
            "original_source_pin": copy.deepcopy(row["source"]),
            "original_object_pin": copy.deepcopy(row["object"]),
            "historical_trace_sha256": original.get("trace_sha256"),
            "historical_replay_key": original.get("replay_key"),
            "active_trace": None, "active_replay_key": None,
            "original_map_pin": self.metadata["accepted207"],
            "original003_prior_restore_config": self.metadata["original003_config"],
            "current_compiler_sha256": COMPILER_SHA256, "current_checker_sha256": CHECKER_SHA256,
            "new_acceptance_claimed": False}
        if row["module"] == STRONG_MODULE:
            bound["completed_original003_stage_receipts"] = self.original003_stages()
            bound["original003_role"] = "ORIGINAL_NEW_TARGET_ACCEPTANCE"
        else:
            bound["original003_role"] = "HISTORICAL_ACCEPTED_IMPORT_RESTORED_WITHOUT_REBUILD"
        return bound


def prepare(deps, manifest, reports, original_bytes, audit_axioms, root, runner_relative, match, save):
    assert reports == {}
    return LegacyContext(deps, manifest, root, runner_relative, match, save)
