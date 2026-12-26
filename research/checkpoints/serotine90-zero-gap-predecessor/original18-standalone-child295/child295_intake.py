#!/usr/bin/env python3
"""Inactive original295-only transport and exact accepted-input authority.
No work occurs at import. The caller authenticates the Root-bound execution,
compatible local runtime, static inputs and strict compiler before acquire().
Historical receipts remain original bytes; old semantic controllers never run.
"""
from pathlib import Path
import hashlib
import json
import math
import os
import re
import signal
import stat
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile

_LIVE_AUTHORITY = object()

class _NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, new_url):
        return None

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def plain_record(record):
    return {"bytes": record["bytes"], "sha256": record["sha256"],
            "computed_git_blob": record.get("computed_git_blob", record.get("git_blob"))}

def same_bytes(left, right):
    return plain_record(left) == plain_record(right)

def same_byte_sha(left, right):
    return left["bytes"] == right["bytes"] and left["sha256"] == right["sha256"]

def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode("utf-8")

def build_paths(module):
    relative = module.replace(".", "/")
    lib = "lean/.lake/build/lib/lean/" + relative
    ir = "lean/.lake/build/ir/" + relative
    return [lib + ".olean", lib + ".olean.hash", lib + ".ilean",
            lib + ".ilean.hash", lib + ".trace", ir + ".c", ir + ".c.hash"]

class Carrier295:
    def __init__(self, standalone, gate, spec):
        self.g = standalone
        self.gate = gate
        self.spec = spec
        self.parent = spec["parent"]
        self.started = None
        self.completed = False
        self.event_number = 0
        self.raw = {}
        self.records = {}
        self.selected = {}
        self.binding = None
        self.archive_record = None
        self.authenticated = None
        self.original_dir = gate.evidence / "original"
        require(not self.original_dir.exists() and not self.original_dir.is_symlink(),
                "Child original evidence directory already exists")
        self.original_dir.mkdir()
        self.archive = gate.evidence / standalone.safe_relative(
            spec["paths"]["archive_relative_to_evidence"])
        self.partial = gate.evidence / standalone.safe_relative(
            spec["paths"]["partial_relative_to_evidence"])
        self.inner_dir = gate.tmp / spec["paths"]["temporary_inner_directory"]
        require(not self.inner_dir.exists() and not self.inner_dir.is_symlink(),
                "Child temporary inner view already exists")
        self.inner_dir.mkdir(mode=0o700)
        self.inner = self.inner_dir / spec["paths"]["temporary_inner_name"]
        self.receipt = {
            "schema": "p196-original18-original295-single-intake-v1",
            "status": "PRECONDITIONS_REQUIRED",
            "source_commit": gate.binding["source_commit"],
            "run_id": gate.binding["run_id"], "job_id": gate.binding["job_id"], "attempt": 1,
            "parent_source_commit": self.parent["source_commit"],
            "parent_run_id": self.parent["run_id"], "artifact_id": self.parent["artifact"]["id"],
            "archive_endpoint_request_attempts": 0, "archive_transfer_count": 0,
            "original295_acquisitions": 0, "original291_acquisitions": 0,
            "old_original_provider_acquisitions": 0, "fresh_metadata_requests": 0,
            "separate_capsule_acquisitions": 0, "request_count_known": True,
            "historical_semantic_controller_calls": 0, "ledger_entries_synthesized": 0,
            "accepted_input_compilations": 0, "accepted_input_replays": 0,
            "partial_is_diagnostic_only": True, "acceptance_claimed": False,
        }
        self.event("PRECONDITIONS_REQUIRED")

    def remaining(self):
        wall, _ = self.gate.remaining()
        if self.started is not None and not self.completed:
            left = self.spec["limits"]["intake_wall_seconds"] - (time.monotonic() - self.started)
            require(left > 0, "The single child295 intake budget expired")
            wall = min(wall, left)
        return wall

    def event(self, status, **extra):
        self.receipt.update(extra)
        self.receipt["status"] = status
        self.receipt["elapsed_intake_seconds"] = (
            None if self.started is None else time.monotonic() - self.started)
        self.event_number += 1
        path = self.gate.evidence / "intake-events" / (
            str(self.event_number).zfill(3) + "-" + status.lower() + ".json")
        self.g.write_new(path, json_bytes(self.receipt))

    def path_stat(self, path):
        st = path.lstat()
        require(stat.S_ISREG(st.st_mode) and not path.is_symlink(), "Nonregular original archive")
        return self.g.stat_tuple(st)

    def archive_unchanged(self):
        old = self.archive_record
        require(old is not None, "No authenticated original archive")
        require(self.path_stat(self.archive) ==
                (old["device"], old["inode"], old["mode"], old["size"],
                 old["mtime_ns"], old["ctime_ns"], old["links"]),
                "Whole original295 archive changed")

    def _response(self, token):
        url = self.parent["artifact"]["archive_download_url"]
        require(url == "https://api.github.com/repos/" + self.spec["repository"] +
                "/actions/artifacts/" + str(self.parent["artifact"]["id"]) + "/zip",
                "The only authorized original endpoint changed")
        request = urllib.request.Request(
            url, headers={"Authorization": "Bearer " + token,
                          "Accept": "application/vnd.github+json",
                          "X-GitHub-Api-Version": "2022-11-28",
                          "User-Agent": "p196-original18-single-original295-intake"})
        try:
            response = urllib.request.build_opener(_NoRedirect()).open(
                request, timeout=min(60, self.remaining()))
        except urllib.error.HTTPError as error:
            if error.code != 302:
                error.close()
                raise RuntimeError("The single original295 request failed") from None
            location = error.headers.get("Location")
            error.close()
        except BaseException as error:
            raise RuntimeError("The single original295 endpoint failed: " +
                               type(error).__name__) from None
        else:
            response.close()
            raise RuntimeError("Expected the original archive endpoint's single HTTPS redirect")
        require(isinstance(location, str), "Original endpoint omitted its download location")
        parsed = urllib.parse.urlsplit(location)
        require(parsed.scheme == "https" and parsed.hostname is not None
                and parsed.username is None and parsed.password is None
                and parsed.fragment == "" and parsed.port in (None, 443)
                and (parsed.hostname.endswith(".blob.core.windows.net")
                     or parsed.hostname.endswith(".githubusercontent.com")
                     or parsed.hostname.endswith(".amazonaws.com")),
                "Original redirect is not an allowed HTTPS object-storage host")
        self.remaining()
        try:
            response = urllib.request.build_opener(_NoRedirect()).open(
                urllib.request.Request(location, headers={"User-Agent": "p196-original18-data-intake"}),
                timeout=min(60, self.remaining()))
        except BaseException as error:
            raise RuntimeError("The single original295 transfer failed: " +
                               type(error).__name__) from None
        if response.status != 200:
            response.close()
            raise RuntimeError("Unexpected original295 object-store status")
        return response

    def acquire(self):
        require(self.spec["source_activation_blockers"] == [],
                "A known source failure blocks both intake and native execution")
        require(self.gate.compiler_records.get("before-acquisition", {}).get("status") ==
                "EXACT_VERSION_PASSED", "No strict compiler observation precedes intake")
        require(self.gate.binding["child295_intake"]["enabled"] is True,
                "Root has not enabled the sole child295 intake")
        token = os.environ.get("GH_TOKEN", "")
        require(token != "", "The one authorized original295 request requires a token")
        require(not self.archive.exists() and not self.archive.is_symlink()
                and not self.partial.exists() and not self.partial.is_symlink(),
                "Original output path already exists")
        self.started = time.monotonic()
        self.event("READY_FOR_ONE_REQUEST")
        # This durable event precedes the sole request, even if transfer or hashing fails.
        self.event("ONE_REQUEST_STARTED", archive_endpoint_request_attempts=1,
                   original295_acquisitions=1)
        response = self._response(token)
        self.event("ONE_TRANSFER_STARTED", archive_transfer_count=1)
        expected = self.parent["artifact"]
        total = 0
        sha = hashlib.sha256()
        git = hashlib.sha1(("blob " + str(expected["bytes"]) + "\0").encode("ascii"))
        # The unverified partial is created INSIDE the retained artifact directory.
        # No later fallback copy or deadline-dependent custody action is needed.
        fd = None
        try:
            fd = os.open(self.partial, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
            with response, os.fdopen(fd, "wb", closefd=False) as target:
                while True:
                    self.remaining()
                    chunk = response.read(self.spec["limits"]["chunk_bytes"])
                    if not chunk:
                        break
                    total += len(chunk)
                    require(total <= expected["bytes"], "Original295 exceeds its exact byte length")
                    target.write(chunk)
                    sha.update(chunk)
                    git.update(chunk)
                target.flush()
                os.fsync(target.fileno())
        finally:
            response.close()
            if fd is not None:
                os.close(fd)
        self.remaining()
        require(total == expected["bytes"] and sha.hexdigest() == expected["sha256"],
                "Complete original295 byte length or SHA256 differs")
        self.partial.chmod(0o444)
        self.partial.rename(self.archive)
        st = self.archive.lstat()
        self.archive_record = {
            "bytes": total, "sha256": sha.hexdigest(), "git_blob": git.hexdigest(),
            "device": st.st_dev, "inode": st.st_ino, "mode": st.st_mode,
            "size": st.st_size, "mtime_ns": st.st_mtime_ns,
            "ctime_ns": st.st_ctime_ns, "links": st.st_nlink,
        }
        self.event("WHOLE_ORIGINAL295_AUTHENTICATED",
                   archive=plain_record(self.archive_record),
                   retained_member="evidence/" + self.spec["paths"]["archive_relative_to_evidence"])
        return self.archive

    def zip_index(self, archive, expected_count):
        infos = archive.infolist()
        require(len(infos) == expected_count, "Wrong complete ZIP member count")
        result = {}
        for info in infos:
            self.g.safe_relative(info.filename)
            require(info.filename not in result and not info.is_dir()
                    and not info.flag_bits & 1
                    and stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG),
                    "Duplicate, encrypted or nonregular ZIP member")
            require(info.orig_filename == info.filename and info.file_size >= 0,
                    "ZIP path or byte length changed")
            result[info.filename] = info
        return result

    def stream_member(self, archive, info, expected, sink=None, keep=False, key_hash=None):
        self.remaining()
        require(info.file_size == expected["bytes"], "ZIP member length differs: " + info.filename)
        total = 0
        sha = hashlib.sha256()
        git = hashlib.sha1(("blob " + str(expected["bytes"]) + "\0").encode("ascii"))
        chunks = [] if keep else None
        with archive.open(info, "r") as source:
            while True:
                self.remaining()
                chunk = source.read(self.spec["limits"]["chunk_bytes"])
                if not chunk:
                    break
                total += len(chunk)
                require(total <= expected["bytes"], "ZIP member grew beyond its exact bound")
                sha.update(chunk)
                git.update(chunk)
                if sink is not None:
                    sink.write(chunk)
                if key_hash is not None:
                    key_hash.update(chunk)
                if keep:
                    chunks.append(chunk)
        actual = {"bytes": total, "sha256": sha.hexdigest(), "computed_git_blob": git.hexdigest()}
        require(same_bytes(actual, expected), "ZIP member byte identity differs: " + info.filename)
        return actual, b"".join(chunks) if keep else None

    def write_selected(self, relative, raw, expected):
        path = self.gate.inputs / self.g.safe_relative(relative)
        require(same_bytes(self.g.byte_identity(raw), expected), "Selected raw member identity differs")
        self.g.write_new(path, raw, readonly=True)
        rec = self.g.file_record(path, expected["bytes"])
        self.gate.protected_inputs[str(path)] = rec
        self.selected[relative] = plain_record(rec)
        return rec

    def authenticate_all_members(self):
        self.archive_unchanged()
        spec = self.spec
        raw_by_member = {row["member"]: role for role, row in spec["raw_members"].items()}
        require(len(raw_by_member) == len(spec["raw_members"]), "Current raw routes collide")
        projection = {row["member"]: row for row in spec["standalone_projection"]}
        sources = {row["source_member"]: row for row in spec["standalone_projection"]}
        key_routes, key_hashes, key_order = {}, {}, {}
        for row in spec["module_product_joins"]:
            require([x["path"] for x in row["products"]] == build_paths(row["module"]),
                    "A retained module lacks its exact seven product routes")
            key_hashes[row["module"]] = hashlib.sha256(b"leanprover/lean4:v4.19.0")
            key_order[row["module"]] = []
            for suffix in (".olean", ".trace"):
                member = next(x["path"] for x in row["products"] if x["path"].endswith(suffix))
                require(member not in key_routes, "Retained object/key routes overlap")
                key_routes[member] = (row["module"], suffix)
        non_inner_bytes = 0
        with zipfile.ZipFile(self.archive, "r") as archive:
            infos = self.zip_index(archive, spec["parent"]["zip_files"])
            name = spec["parent"]["binding"]["member"]
            require(name in infos, "The whole carrier binding is missing")
            _, raw = self.stream_member(archive, infos[name], spec["parent"]["binding"]["record"], keep=True)
            binding = self.g.load_json(raw, "whole original295 binding")
            files = binding.pop("files")
            require(binding == spec["expected_binding_without_files"],
                    "Original295 collection provenance or accounting differs")
            binding["files"] = files
            require(type(files) is dict and len(files) == 484
                    and set(infos) == set(files) | {name}, "Incomplete or unbound carrier payload")
            self.g.write_new(self.gate.evidence / "original295-binding.original.json", raw, readonly=True)
            self.binding = binding
            expected_fixed = {}
            expected_fixed.update(spec["complete_current_protected_file_records"])
            expected_fixed.update(spec["all322_product_records"])
            for row in spec["raw_members"].values():
                expected_fixed[row["member"]] = row["record"]
            expected_fixed[spec["retained_original291"]["member"]] = spec["retained_original291"]["record"]
            for member, expected in expected_fixed.items():
                require(member in files and same_bytes(files[member], expected),
                        "Required exact current carrier member differs: " + member)
            require(set(spec["all46_source_records"]) <= set(files), "Accepted source tree is incomplete")
            for name in sorted(files):
                expected = files[name]
                require(set(expected) == {"bytes", "sha256", "computed_git_blob"}
                        and type(expected["bytes"]) is int and expected["bytes"] >= 0,
                        "Wrong original binding record schema")
                inner = name == spec["retained_original291"]["member"]
                if not inner:
                    non_inner_bytes += expected["bytes"]
                    require(expected["bytes"] <= spec["limits"]["small_member_bytes"]
                            and non_inner_bytes <= spec["limits"]["non_inner_total_bytes"],
                            "Bounded non-archive payload exceeds the reviewed limits")
                key_hash = None
                if name in key_routes:
                    module, suffix = key_routes[name]
                    key_order[module].append(suffix)
                    key_hash = key_hashes[module]
                keep = name in raw_by_member or name in projection or name in sources
                if inner:
                    fd = os.open(self.inner, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
                    try:
                        with os.fdopen(fd, "wb", closefd=False) as target:
                            rec, data = self.stream_member(archive, infos[name], expected, sink=target)
                            target.flush()
                            os.fsync(target.fileno())
                    finally:
                        os.close(fd)
                    self.inner.chmod(0o444)
                else:
                    rec, data = self.stream_member(archive, infos[name], expected, keep=keep,
                                                   key_hash=key_hash)
                self.records[name] = rec
                if name in raw_by_member:
                    role = raw_by_member[name]
                    self.raw[role] = data
                    self.write_selected(spec["raw_members"][role]["input_path"], data, expected)
                if name in projection:
                    self.write_selected(projection[name]["input_path"], data, expected)
                if name in sources:
                    self.write_selected(sources[name]["source_input_path"], data, expected)
            for module, digest in key_hashes.items():
                require(key_order[module] == [".olean", ".trace"]
                        and digest.hexdigest() == spec["all46_module_keys"][module],
                        "Actual retained .olean/.trace key differs: " + module)
        self.archive_unchanged()
        require(len(self.records) == 484 and len(key_hashes) == 46,
                "Whole carrier authentication is incomplete")
        self.event("ALL484_PAYLOADS_322_PRODUCTS_46_DESCRIPTORS_AUTHENTICATED",
                   payload_count=484, product_count=322, descriptor_count=46,
                   binding=spec["parent"]["binding"]["record"])

    def read_historical291(self):
        expected = self.spec["retained_original291"]
        require(self.inner.is_file() and not self.inner.is_symlink(), "Missing authenticated inner291 view")
        before = self.path_stat(self.inner)
        require(before[3] == expected["record"]["bytes"], "Temporary historical ZIP size changed")
        historical = {}
        with zipfile.ZipFile(self.inner, "r") as archive:
            infos = self.zip_index(archive, 460)
            for role, row in expected["raw_members"].items():
                require(row["member"] in infos, "Missing explicit historical291 evidence route")
                rec, data = self.stream_member(archive, infos[row["member"]], row["record"], keep=True)
                historical[role] = data
                self.write_selected(row["input_path"], data, row["record"])
        require(before == self.path_stat(self.inner), "Temporary historical ZIP changed during reading")
        # Whole295 still contains the complete unchanged inner archive.
        self.inner.unlink()
        self.inner_dir.rmdir()
        self.event("HISTORICAL291_RAW_EVIDENCE_AUTHENTICATED_LOCALLY",
                   historical_provider_requests=0, temporary_inner_zip_retired=True)
        return historical

    def validate_current_receipts(self, historical):
        s = self.spec
        parsed = {name: self.g.load_json(self.raw[name], "actual295 " + name)
                  for name in ("canonical", "acceptance", "imported", "intake",
                               "after", "bound_manifest", "ledger")}
        c, a, f, intake, after, manifest, ledger = (
            parsed["canonical"], parsed["acceptance"], parsed["imported"], parsed["intake"],
            parsed["after"], parsed["bound_manifest"], parsed["ledger"])
        source, base = s["parent"]["source_commit"], s["parent"]["base_commit"]
        modules = [x["module"] for x in s["exact_target_sources"]]
        registry = s["producer"]["registry_key"]
        require(a["schema"] == "p196-next9-9-first-10-full-acceptance-v1"
                and a["status"] == "NINE_FIRST_AND_TEN_FULL_STATEMENTS_ACCEPTED"
                and a["source_commit"] == source and a["base_commit"] == base,
                "Actual295 acceptance source, schema or status differs")
        require(intake["schema"] == "p196-next9-259-accepted-products-intake-v1"
                and intake["status"] == "ACCEPTED37_259_PRODUCTS_READY_FOR9_FIRSTS"
                and intake["source_commit"] == source and intake["base_commit"] == base,
                "Actual295 historical intake is not its complete259 epoch")
        require(after["schema"] == "p196-next9-final322-preservation-v1"
                and after["status"] == "ALL259_RETAINED_PRODUCTS_PRESERVED_FINAL322_VERIFIED"
                and after["source_commit"] == source and after["base_commit"] == base,
                "Actual295 final product-preservation receipt differs")
        require(f["schema"] == "p196-correlated-zero-prefix9-full-imported-audits-v1"
                and f["status"] == "ALL_TEN_FULL_IMPORTED_EXAMPLES_PASSED"
                and f["source_commit"] == source, "Actual295 complete imported audit is missing")
        for role, field in (("bound_manifest", "manifest"), ("intake", "intake"),
                            ("canonical", "canonical_report"), ("canonical_log", "canonical_log"),
                            ("imported", "full_imported_audits"), ("after", "after")):
            require(same_bytes(a[field], s["raw_members"][role]["record"]),
                    "Actual295 acceptance raw-member join differs: " + role)
            if role != "after":
                require(same_bytes(after[field], a[field]),
                        "Actual295 after/acceptance identity join differs: " + role)
        require(manifest["schema"] == "p196-correlated-zero-prefix9-application-v1"
                and manifest["base_commit"] == base
                and manifest["restorer_source_git_blob"] == s["producer"]["CORE"]["git_blob"]
                and manifest["targets"] == s["exact_target_sources"]
                and manifest["endpoints"] == s["exact_endpoints"]
                and manifest["imported_audit_inputs"] == s["exact_full_audits"],
                "Actual295 bound source/complete audit manifest differs")
        require(manifest["expected_retained_modules"] == 37
                and manifest["expected_retained_products"] == 259
                and manifest["expected_new_modules"] == manifest["expected_new_builds"] == 9
                and manifest["expected_first_replays"] == 9
                and manifest["expected_full_endpoints"] == 10
                and manifest["expected_explicit_arguments"] == 143
                and manifest["expected_final_products"] == 322,
                "Actual295 manifest scope is not37+9/322")
        require(a["target_modules"] == modules and a["accepted_module_keys"] == s["actual9_module_keys"]
                and a["retained_accepted_keys"] == s["old37_module_keys"]
                and a["target_source_blobs"] == {x["module"]: x["git_blob"]
                                                for x in s["exact_target_sources"]},
                "Actual295 source or actual FIRST-key authority differs")
        require(a["complete_source_public_types"] == s["complete_public_types"]
                and a["public_result_types"] == s["complete_result_types"]
                and a["explicit_endpoint_argument_counts"] == s["explicit_argument_counts"],
                "Complete actual295 public types or caller arguments changed")
        require(a["new_builds"] == a["first_same_object_replays"] == 9
                and a["full_source_audits"] == a["full_imported_examples"] == 10
                and a["explicit_arguments"] == 143
                and a["old_source_compilations"] == a["old_kernel_replays"] ==
                    a["synthetic_ledger_entries"] == a["historical_semantic_controller_calls"] == 0,
                "Actual295 native scope or preserved-input accounting differs")
        require(c["schema"] == 1 and c["status"] == "passed" and c["errors"] == []
                and c["source_commit"] == source and c["base"] == base and c["mode"] == "changed"
                and c["toolchain"] == "leanprover/lean4:v4.19.0"
                and c["compiler_version"] == s["producer"]["compiler_version"]
                and c["requested_build_modules"] == sorted(modules)
                and c["requested_audit_projects"] == [registry]
                and c["kernel_replay_batch_size"] == 1, "Canonical actual295 context differs")
        for phase in ("rules", "build", "kernel_replay", "axioms"):
            require(c["phases"][phase]["status"] == "passed",
                    "A real current canonical phase is missing: " + phase)
        require(c["phases"]["build"]["selected_module_count"] == 9
                and c["phases"]["build"]["returncode"] == 0
                and c["phases"]["axioms"]["endpoint_entries_checked"] == 10
                and c["phases"]["rules"]["errors"] == c["phases"]["axioms"]["errors"] == [],
                "Actual295 build/source-audit result differs")
        replay = c["phases"]["kernel_replay"]
        require(replay["module_count"] == replay["requested_replay_count"] == 9
                and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
                and replay["batch_size"] == 1 and replay["errors"] == []
                and replay["accepted_module_keys"] == s["actual9_module_keys"],
                "Actual295 nine FIRST replays were not the measured same objects")
        require(c["allowed_axioms"] == ["Classical.choice", "Quot.sound", "propext"]
                and set(c["endpoint_audits"]) == {registry}, "Actual295 axiom scope changed")
        audit = c["endpoint_audits"][registry]
        require(audit == a["full_source_endpoints"] and audit["requested"] == s["exact_endpoints"]
                and set(audit["observed_axioms"]) == set(s["exact_endpoints"])
                and all(type(x) is list and set(x) <= set(c["allowed_axioms"])
                        for x in audit["observed_axioms"].values()),
                "Full actual295 endpoint or allowed-axiom observations differ")
        for path, row in s["all46_source_records"].items():
            require(same_bytes(self.records[path], row)
                    and c["source_modules_sha256"][row["module"]] == row["sha256"]
                    and same_bytes(intake["protected_sources"]["files"][path], row),
                    "Source/object authority lost an exact canonical source: " + path)
        for path, digest in s["producer"]["control_pins"].items():
            require(self.records[path]["sha256"] == digest, "Historical current control differs")
        require(c["verification_script_sha256"] == self.records["tools/verify.py"]["sha256"]
                and c["verification_support_sha256"] ==
                    {"lean_source.py": self.records["tools/lean_source.py"]["sha256"]},
                "Actual295 canonical engine/parser bytes differ")
        tree = hashlib.sha256(json.dumps({
            "modules": c["source_modules_sha256"], "registry": c["registry_sha256"],
            "toolchain": c["toolchain"]}, sort_keys=True).encode()).hexdigest()
        require(c["source_tree_sha256"] == tree, "Canonical source-tree digest is inconsistent")

        require(len(a["all322_product_fingerprints"]) == 322
                and set(a["all322_product_fingerprints"]) == set(s["all322_product_records"]),
                "The complete322-product set differs")
        require(f["all322_product_fingerprints_before"] ==
                f["all322_product_fingerprints_after"] == a["all322_product_fingerprints"]
                == after["all322_product_fingerprints_after"],
                "The producer's final322 historical fingerprint epoch differs")
        old_epoch = intake["installed_dependency_fingerprints"]
        require(len(old_epoch) == 259
                and old_epoch == after["all259_product_fingerprints_before"]
                    == after["all259_product_fingerprints_after"]
                and old_epoch == {name: a["all322_product_fingerprints"][name] for name in old_epoch},
                "The producer's retained259 before/after epoch differs")
        require(a["all259_retained_bytes_and_stat_fingerprints_unchanged"] is True
                and a["all322_unchanged_across_full_imported_examples"] is True,
                "Actual current preservation was not accepted")
        fingerprint_fields = {"bytes", "sha256", "device", "inode", "size", "mtime_ns", "ctime_ns"}
        for name, fp in a["all322_product_fingerprints"].items():
            require(set(fp) == fingerprint_fields and fp["size"] == fp["bytes"]
                    and all(type(fp[k]) is int for k in ("bytes", "size", "device", "inode",
                                                          "mtime_ns", "ctime_ns"))
                    and same_byte_sha(fp, self.records[name])
                    and same_bytes(self.records[name], s["all322_product_records"][name]),
                    "A current retained product lacks its authentic byte/stat record: " + name)
        old_records = a["original_authority"]["product_records"]
        fresh_records = a["fresh_product_records"]
        require(len(old_records) == 259 and len(fresh_records) == 63
                and not set(old_records) & set(fresh_records)
                and {**old_records, **fresh_records} == s["all322_product_records"]
                and intake["installed_original_product_records"] == old_records
                and intake["accepted_module_keys"] == s["old37_module_keys"],
                "The real259+63 product/key authority join differs")
        require(a["original_authority"] == intake["original_authority"] == after["original_authority"]
                and same_bytes(a["archive"], s["retained_original291"]["record"])
                and same_bytes(intake["acquisition"]["archive"], a["archive"])
                and same_bytes(after["archive"], a["archive"]),
                "Actual295 original291 custody correspondence differs")
        require(intake["retained_modules"] == 37
                and intake["retained_products"] == intake["protected_products"] == 259
                and intake["installed_files_including_ledger"] == 260
                and intake["compiled_only_inputs"] == intake["accepted_input_compilations"] ==
                    intake["accepted_input_replays"] == intake["source_overwrites"] ==
                    intake["ledger_entries_synthesized"] == intake["historical_controller_calls"] == 0,
                "Actual295 retained-input scope differs")
        require(after["retained_modules"] == 37
                and after["retained_products"] == after["protected_products"] == 259
                and after["final_products"] == 322
                and after["new_builds"] == after["new_first_replays"] == 9
                and after["full_source_endpoints"] == after["full_imported_examples"] == 10
                and after["explicit_arguments"] == 143
                and after["compiled_only_inputs"] == after["accepted_input_compilations"] ==
                    after["accepted_input_replays"] == after["ledger_entries_synthesized"] ==
                    after["source_overwrites"] == 0
                and after["unexpected_original_compilations"] == [],
                "Actual295 final-preservation accounting differs")
        require(f["full_example_count"] == 10 and f["accepted_input_compilations"] ==
                f["kernel_replay_invocations"] == 0 and f["inputs"] == s["exact_full_audits"]
                and len(f["results"]) == 9, "Actual295 full imported scope differs")
        for number, row in enumerate(f["results"]):
            expected = s["exact_full_audits"][number]
            source_role, log_role = "audit_" + str(number) + "_source", "audit_" + str(number) + "_log"
            require(row["module"] == expected["module"]
                    and row["endpoints"] == expected["endpoints"]
                    and row["explicit_arguments"] == expected["explicit_arguments"]
                    and row["source_git_blob"] == expected["git_blob"]
                    and same_bytes(row["source"], s["raw_members"][source_role]["record"])
                    and same_bytes(row["log"], s["raw_members"][log_role]["record"])
                    and row["command"] == ["lake", "env", "lean",
                        s["producer"]["imported_directory"] + "/Audit" + str(number) + ".lean"]
                    and row["returncode"] == 0 and row["timeout"] is False,
                    "A complete full imported statement receipt differs")
            cleanup = row["cleanup"]
            require(cleanup["group_absent"] is True and cleanup["output_pipe_complete"] is True
                    and cleanup["parent_reaped"] is True, "A historical full-audit process did not close")
            source_text = self.raw[source_role].decode("utf-8", errors="strict")
            require(all(source_text.count(header + delimiter) == 1
                        for header, delimiter in zip(expected["full_example_headers"],
                                                     expected["proof_delimiters"])),
                    "A complete imported full caller header is absent")
            log_text = self.raw[log_role].decode("utf-8", errors="strict")
            require(re.search(r"(?im)\bwarning\s*:|declaration uses ['\"]sorry", log_text) is None,
                    "The historical full audit contains a warning or admitted proof")
        canonical_log = self.raw["canonical_log"].decode("utf-8", errors="strict")
        require("ALL CHECKS PASSED" in canonical_log
                and "[kernel replay] 9 module(s); 0 unchanged since lean4checker last accepted them; 9 to re-check"
                    in canonical_log, "Actual295 canonical completion/FIRST log differs")
        compiled_lines = [line for line in canonical_log.splitlines()
                          if "Built " in line or "Building " in line]
        require(not any(re.search(r"(?<![A-Za-z0-9_.])" + re.escape(module) +
                                  r"(?![A-Za-z0-9_.])", line)
                        for line in compiled_lines for module in s["old37_module_keys"]),
                "An already accepted parent source was compiled in actual295")
        old_ledger = self.g.load_json(historical["ledger"], "whole genuine historical291 ledger")
        require(type(old_ledger) is dict and type(ledger) is dict
                and not set(old_ledger) & set(s["actual9_module_keys"])
                and ledger == {**old_ledger, **s["actual9_module_keys"]},
                "Current ledger is not the entire genuine parent plus nine actual FIRST keys")
        foundation = s["current_ledger"]["foundation"]
        require(foundation not in old_ledger and foundation not in ledger
                and s["all46_module_keys"][foundation] ==
                    s["current_ledger"]["foundation_descriptor_key"]
                and a["foundation_key_present_in_current_ledger"] is False
                and intake["foundation_key_present_in_genuine_ledger"] is False
                and after["foundation_key_present_in_current_ledger"] is False,
                "The genuine absent Foundation ledger entry was synthesized")
        require(all(ledger.get(module) == key for module, key in s["all46_module_keys"].items()
                    if module != foundation), "A real current accepted key was lost")
        require(same_bytes(a["current_ledger"], s["current_ledger"]["record"])
                and same_bytes(after["current_ledger"], a["current_ledger"])
                and f["ledger_before"] == f["ledger_after"]
                and same_bytes(f["ledger_before"], a["current_ledger"])
                and same_bytes(a["genuine_parent_ledger"], s["current_ledger"]["parent_record"])
                and same_bytes(intake["genuine_parent_ledger"], a["genuine_parent_ledger"])
                and same_bytes(after["genuine_parent_ledger"], a["genuine_parent_ledger"]),
                "Whole current/historical ledger byte authority differs")
        self.validate_compilers(a, after)
        for row in s["standalone_projection"]:
            source_pin = s["all46_source_records"][row["source_member"]]
            require(same_bytes(self.records[row["member"]], row["record"])
                    and row["accepted_key"] == s["all46_module_keys"][row["module"]]
                    and same_bytes(self.selected[row["input_path"]], row["record"])
                    and same_bytes(self.selected[row["source_input_path"]], source_pin),
                    "The exact15-object standalone projection differs")
        self.remaining()
        self.authenticated = {
            "live_token": _LIVE_AUTHORITY, "whole_current_ledger_raw": self.raw["ledger"],
            "historical_ledger_raw": historical["ledger"], "all46_keys": s["all46_module_keys"],
            "all322_products": s["all322_product_records"], "selected": dict(self.selected),
            "archive_record": dict(self.archive_record), "current_receipts": parsed,
        }
        return self.authenticated

    def validate_compilers(self, acceptance, after):
        observations = {}
        for phase in ("before-acquisition", "before-installation", "after-native"):
            receipt_role = "compiler_" + phase + "_receipt"
            stdout_role = "compiler_" + phase + "_stdout"
            stderr_role = "compiler_" + phase + "_stderr"
            receipt_row = self.spec["raw_members"][receipt_role]
            stdout_row = self.spec["raw_members"][stdout_role]
            stderr_row = self.spec["raw_members"][stderr_role]
            obs = self.g.load_json(self.raw[receipt_role], "actual295 compiler " + phase)
            require(set(obs) == set(self.spec["actual_current_compiler_fields"])
                    and obs["schema"] == self.spec["producer"]["compiler_schema"]
                    and obs["status"] == self.spec["producer"]["compiler_status"]
                    and obs["source_commit"] == self.parent["source_commit"] and obs["phase"] == phase
                    and obs["command"] == self.spec["producer"]["compiler_command"]
                    and obs["cwd"] == self.spec["producer"]["compiler_cwd"]
                    and obs["timeout_seconds"] == 30 and obs["returncode"] == 0
                    and obs["expected_version"] == self.spec["producer"]["compiler_version"]
                    and obs["timed_out"] is False and obs["stderr_used_for_version"] is False
                    and obs["acceptance_claimed"] is False,
                    "The actual current295 compiler schema or outcome differs")
            require(obs["stdout"] == {"path": stdout_row["member"], "record": stdout_row["record"]}
                    and obs["stderr"] == {"path": stderr_row["member"], "record": stderr_row["record"]}
                    and self.raw[stdout_role].decode("utf-8", errors="strict").strip() ==
                        self.spec["producer"]["compiler_version"]
                    and type(obs["elapsed_seconds"]) in (int, float)
                    and math.isfinite(obs["elapsed_seconds"]) and obs["elapsed_seconds"] >= 0,
                    "Actual295 separate compiler streams or exact stdout version differ")
            observations[phase] = {"receipt": receipt_row["record"], "stdout": stdout_row["record"],
                                   "stderr": stderr_row["record"], "returncode": 0,
                                   "timeout_seconds": 30}
        require(observations == acceptance["compiler_observations"] == after["compiler_observations"],
                "Compiler raw receipts do not join both complete current acceptance records")

    def prepare_authority(self):
        self.acquire()
        self.authenticate_all_members()
        historical = self.read_historical291()
        authority = self.validate_current_receipts(historical)
        self.remaining()
        self.completed = True
        self.event("ACCEPTED295_WHOLE_CUSTODY_AND_STANDALONE_PROJECTION_READY",
                   preserved_modules=46, preserved_products=322, preserved_ledger_bytes=16516,
                   scoped_key_descriptors=46, scoped_genuine_ledger_memberships=45,
                   selected_standalone_objects=15, accepted_input_compilations=0,
                   accepted_input_replays=0, ledger_entries_synthesized=0)
        self.g.write_new(self.gate.evidence / "original295-input-authority.json", json_bytes({
            "schema": "p196-original18-accepted295-input-authority-v1",
            "status": "EXACT_ACCEPTED295_AUTHORITY_WITH_FIFTEEN_OBJECT_PROJECTION",
            "parent_source": self.parent["source_commit"], "parent_run_id": self.parent["run_id"],
            "parent_job_id": self.parent["job_id"], "parent_attempt": 1,
            "independent_acceptance": self.parent["independent_acceptance"],
            "whole_original295": plain_record(self.archive_record),
            "binding": self.spec["parent"]["binding"]["record"],
            "all46_descriptors": self.spec["all46_module_keys"],
            "all322_product_records": self.spec["all322_product_records"],
            "current_whole_ledger": self.spec["current_ledger"]["record"],
            "historical291_ledger": self.spec["current_ledger"]["parent_record"],
            "historical291_ledger_is_not_a_current_ledger_replacement": True,
            "foundation_descriptor_present": True, "foundation_ledger_entry_absent": True,
            "selected_standalone_objects": self.spec["standalone_projection"],
            "selected_raw_file_records": self.selected,
            "all_nested_originals_retained_inside_whole295": True,
            "temporary_original291_view_retired": not self.inner.exists(),
            "new_native_acceptance_claimed": False,
            "original295_request_attempts": 1, "original291_requests": 0,
            "historical_semantic_controller_calls": 0, "synthetic_ledger_entries": 0,
        }))
        self.gate.remaining()
        return authority

    def require_live(self, authority):
        require(authority is self.authenticated
                and authority.get("live_token") is _LIVE_AUTHORITY
                and self.completed, "No matching live accepted295 authority")
        self.archive_unchanged()
        current = self.gate.inputs / self.g.safe_relative(
            self.spec["raw_members"]["ledger"]["input_path"])
        record = self.g.file_record(current, self.spec["current_ledger"]["record"]["bytes"])
        require(same_bytes(record, self.spec["current_ledger"]["record"])
                and record == self.gate.protected_inputs[str(current)],
                "The whole genuine current295 ledger changed")
        require(authority["all322_products"] == self.spec["all322_product_records"]
                and authority["all46_keys"] == self.spec["all46_module_keys"],
                "Complete accepted295 preservation scope changed")

    def close(self, failure):
        if self.inner.exists():
            require(self.inner.is_file() and not self.inner.is_symlink(),
                    "Unexpected temporary inner path during cleanup")
            self.inner.unlink()
        if self.inner_dir.exists():
            require(not list(self.inner_dir.iterdir()), "Unexpected file in owned temporary inner directory")
            self.inner_dir.rmdir()
        self.event("COMPLETE" if failure is None else "FAILED_NO_CURRENT_ACCEPTANCE",
                   failure=failure,
                   complete_outer_present=self.archive.is_file() and not self.archive.is_symlink(),
                   unverified_partial_present=self.partial.is_file() and not self.partial.is_symlink(),
                   whole_original_custody_requires_no_fallback_copy=True)
