#!/usr/bin/env python3
"""Transport six exact original providers; execute no original proof or validator."""
import argparse, base64, gzip, hashlib, io, json, os, re, resource, stat
import sys, tarfile, traceback, urllib.parse, urllib.request, zipfile
from pathlib import Path, PurePosixPath

sys.dont_write_bytecode = True
MANIFEST_SHA256 = "432c3655d1efe83ba754ca22f9cd5c88969fab9e33b8e8f8fef88ab30d9b8580"
API = "https://api.github.com/repos/taco-jpg/p196-algorithm"
CHUNK = 1048576
REPOSITORY = "taco-jpg/p196-algorithm"

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(CHUNK), b""):
            h.update(block)
    return h.hexdigest()

def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True, ensure_ascii=True) + "\n").encode()

def unique_pairs(items):
    result = {}
    for key, value in items:
        need(key not in result, "duplicate JSON key")
        result[key] = value
    return result

def decode(raw):
    return json.loads(raw, object_pairs_hook=unique_pairs)

def pin(raw):
    return {"blob": git_blob(raw), "bytes": len(raw), "sha256": sha(raw)}

def exact(raw, expected, label):
    need(len(raw) == expected["bytes"] and sha(raw) == expected["sha256"] and
         git_blob(raw) == expected["blob"], "exact original bytes: " + label)

def safe_name(name):
    path = PurePosixPath(name)
    need(name and not path.is_absolute() and path.as_posix() == name and
         all(p not in ("", ".", "..") for p in path.parts) and
         re.fullmatch(r"[A-Za-z0-9_./-]+", name), "confined member path")
    return name

def write_once(path, raw):
    need(not path.exists() and not path.is_symlink(), "output collision")
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(raw)
    path.chmod(0o444)

def no_processes(event, args):
    if event in {"subprocess.Popen", "os.system", "os.fork", "os.forkpty",
                 "os.posix_spawn", "os.spawn", "os.exec", "pty.spawn"}:
        raise RuntimeError("custody stage cannot launch any child process")

class SafeRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, newurl):
        need(urllib.parse.urlsplit(newurl).scheme == "https", "HTTPS redirect required")
        result = super().redirect_request(request, fp, code, message, headers, newurl)
        if result is not None and urllib.parse.urlsplit(request.full_url).netloc != urllib.parse.urlsplit(newurl).netloc:
            result.remove_header("Authorization")
        return result

def request(url, body=None):
    need(url.startswith(API + "/"), "fixed repository API")
    token = os.environ.get("GITHUB_TOKEN")
    need(bool(token), "GITHUB_TOKEN required")
    return urllib.request.Request(url, data=body, headers={
        "Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28", "Content-Type": "application/json"})


def put_exact(path, raw):
    if path.exists():
        need(path.is_file() and not path.is_symlink() and path.read_bytes() == raw,
             "repeated content must be byte-identical")
    else:
        write_once(path, raw)

def expected_bytes(raw, expected, label):
    need(sha(raw) == expected["sha256"], "original SHA256: " + label)
    if expected.get("bytes") is not None:
        need(len(raw) == expected["bytes"], "original byte count: " + label)
    if expected.get("blob") is not None:
        need(git_blob(raw) == expected["blob"], "original Git blob: " + label)

class TransportReader:
    def __init__(self, manifest, work):
        self.manifest, self.work = manifest, work
        self.allowed, self.cache, self.records = {}, {}, []
        for group in manifest["groups"]:
            if group["input_kind"] == "original_actions_compact_zip":
                c = group["transport"]
                for tail in ("/actions/artifacts/" + str(c["artifact_id"]),
                             "/actions/runs/" + str(c["run_id"]),
                             "/actions/jobs/" + str(c["job_id"])):
                    self.allowed[API + tail] = manifest["transport_limits"]["metadata_response_bytes"]
                self.allowed[API + "/actions/artifacts/" + str(c["artifact_id"]) + "/zip"] = c["artifact_bytes"]
            else:
                need(group["input_kind"] == "published_carrier_member_zip",
                     "only the two declared transport forms")
                for p in group["carrier"]["parts"]:
                    self.allowed[API + "/git/blobs/" + p["blob"]] = 4 * CHUNK

    def get(self, url, binary=False):
        need(url in self.allowed, "unlisted original transport request")
        if url in self.cache:
            return self.cache[url]
        maximum = self.allowed[url]
        try:
            with urllib.request.build_opener(SafeRedirect()).open(request(url), timeout=120) as response:
                raw = response.read(maximum + 1)
            need(len(raw) <= maximum, "bounded original transport response")
            record = {"url": url, "status": "received", "bytes": len(raw),
                      "sha256": sha(raw), "original_external_zip": binary}
            if not binary:
                decode(raw)
                rel = "metadata/" + sha(raw) + ".json"
                put_exact(self.work / rel, raw)
                record["saved_response_member"] = rel
            self.cache[url] = raw
            self.records.append(record)
            return raw
        except Exception as error:
            self.records.append({"url": url, "status": "failed",
                                 "error_type": type(error).__name__,
                                 "http_status": getattr(error, "code", None),
                                 "original_external_zip": binary})
            raise

    def compact(self, group):
        c = group["transport"]
        artifact = decode(self.get(API + "/actions/artifacts/" + str(c["artifact_id"])))
        run = decode(self.get(API + "/actions/runs/" + str(c["run_id"])))
        job = decode(self.get(API + "/actions/jobs/" + str(c["job_id"])))
        need(artifact["id"] == c["artifact_id"] and artifact["name"] == c["artifact_name"] and
             artifact["size_in_bytes"] == c["artifact_bytes"] and artifact["expired"] is False and
             artifact["digest"] == "sha256:" + c["artifact_sha256"] and
             artifact["workflow_run"]["id"] == c["run_id"] and
             artifact["workflow_run"]["head_sha"] == c["source_commit"],
             "original compact artifact metadata")
        need(run["id"] == c["run_id"] and run["head_sha"] == c["source_commit"] and
             run["status"] == "completed" and run["conclusion"] == "success" and
             job["id"] == c["job_id"] and job["run_id"] == c["run_id"] and
             job["status"] == "completed" and job["conclusion"] == "success",
             "original compact transport run/job")
        url = API + "/actions/artifacts/" + str(c["artifact_id"]) + "/zip"
        raw = self.get(url, binary=True)
        expected_bytes(raw, {"bytes": c["artifact_bytes"], "sha256": c["artifact_sha256"]},
                       group["id"] + " compact ZIP")
        dest = self.work / "originals" / group["id"] / "original-outputs.zip"
        write_once(dest, raw)
        return raw, {"kind": group["input_kind"], "transport": c,
                     "saved_archive": dest.relative_to(self.work).as_posix(),
                     "archive": pin(raw)}

    def hosted(self, group):
        c = group["carrier"]
        chunks, offset = [], 0
        for p in c["parts"]:
            need(p["offset"] == offset, "contiguous existing carrier parts")
            obj = decode(self.get(API + "/git/blobs/" + p["blob"]))
            need(obj["sha"] == p["blob"] and obj["size"] == p["bytes"] and
                 obj["encoding"] == "base64", "original hosted part metadata")
            raw = base64.b64decode("".join(obj["content"].split()), validate=True)
            exact(raw, p, "original hosted part")
            chunks.append(raw)
            offset += len(raw)
        carrier = b"".join(chunks)
        expected_bytes(carrier, c, "complete existing hosted carrier")
        expected = {x["member"]: x for x in group["hosted_carrier_member_inventory"]}
        need(len(expected) == len(group["hosted_carrier_member_inventory"]),
             "unique original hosted member inventory")
        seen, nested, total = set(), None, 0
        with tarfile.open(fileobj=io.BytesIO(carrier), mode="r:gz") as archive:
            for member in archive:
                name = safe_name(member.name)
                need(member.isfile() and name in expected and name not in seen and
                     member.size == expected[name]["bytes"], "exact existing carrier member table")
                total += member.size
                need(total <= self.manifest["transport_limits"]["expanded_bytes_per_group"],
                     "bounded existing carrier member lengths")
                seen.add(name)
                if name == group["nested_zip"]["member"]:
                    stream = archive.extractfile(member)
                    need(stream is not None, "existing Local18 ZIP member")
                    nested = stream.read(member.size + 1)
                    expected_bytes(nested, group["nested_zip"], "retained Local18 original ZIP")
        need(seen == set(expected) and nested is not None, "complete existing carrier membership")
        dest = self.work / "originals" / group["id"] / "original-outputs.zip"
        write_once(dest, nested)
        return nested, {"kind": group["input_kind"], "carrier": c,
                        "original_nested_member": group["nested_zip"],
                        "saved_archive": dest.relative_to(self.work).as_posix(),
                        "archive": pin(nested), "new_external_Local18_downloads": 0}


class OriginalIndex:
    def __init__(self, manifest, group, work):
        self.limits, self.group, self.work = manifest["transport_limits"], group, work
        self.entries, self.by_sha, self.locations, self.archives = [], {}, {}, {}
        self.total_entries, self.total_declared = 0, 0
        self.selected_objects = {name.rsplit(".", 1)[1] + ".olean" for name in group["providers"]}

    def location_key(self, chain, member):
        return (json.dumps(chain, sort_keys=True), member)

    def raw(self, record):
        need(record.get("saved_content_member") is not None, "original member bytes were retained")
        raw = (self.work / record["saved_content_member"]).read_bytes()
        exact(raw, record["pin"], "saved original member")
        return raw

    def record(self, chain, archive_sha, name, raw, retain):
        record = {"archive_chain": chain, "archive_sha256": archive_sha, "member": name,
                  "pin": pin(raw), "saved_content_member": None}
        if retain:
            rel = "originals/" + self.group["id"] + "/content/" + sha(raw) + ".bin"
            put_exact(self.work / rel, raw)
            record["saved_content_member"] = rel
        self.by_sha.setdefault(sha(raw), []).append(record)
        self.locations[self.location_key(chain, name)] = record
        return record

    def scan(self, raw, chain=None, depth=0):
        chain = [] if chain is None else chain
        need(depth <= self.limits["nested_archive_depth"], "bounded original ZIP nesting")
        archive_sha = sha(raw)
        if archive_sha in self.archives:
            self.archives[archive_sha]["alternate_chains"].append(chain)
            return
        self.archives[archive_sha] = {"pin": pin(raw), "archive_chain": chain, "alternate_chains": []}
        with zipfile.ZipFile(io.BytesIO(raw)) as archive:
            infos = archive.infolist()
            need(len(infos) <= self.limits["archive_entry_count"], "bounded original ZIP table")
            seen = set()
            for info in infos:
                name = info.filename.rstrip("/") if info.is_dir() else info.filename
                safe_name(name)
                need(name not in seen and not info.flag_bits & 1, "unique unencrypted original ZIP member")
                seen.add(name)
                mode = info.external_attr >> 16
                need(not stat.S_ISLNK(mode) and
                     stat.S_IFMT(mode) in (0, stat.S_IFREG, stat.S_IFDIR),
                     "no original ZIP links or special files")
                self.total_entries += 1
                self.total_declared += info.file_size
                need(self.total_entries <= self.limits["archive_entry_count"] and
                     self.total_declared <= self.limits["expanded_bytes_per_group"] and
                     info.file_size <= self.limits["member_bytes"], "bounded original archive expansion")
                if info.is_dir():
                    need(info.file_size == 0, "empty ZIP directory entry")
                    continue
                suffix = PurePosixPath(name).suffix
                is_zip = suffix == ".zip"
                readable = suffix in (".json", ".lean", ".log", ".txt") or \
                    PurePosixPath(name).name == "SHA256SUMS"
                selected = PurePosixPath(name).name in self.selected_objects
                row = {"archive_chain": chain, "archive_sha256": archive_sha, "member": name,
                       "bytes": info.file_size, "compressed_bytes": info.compress_size,
                       "content_sha256": None, "selected_for_read": is_zip or readable or selected}
                self.entries.append(row)
                if not row["selected_for_read"]:
                    continue
                if readable:
                    need(info.file_size <= self.limits["readable_member_bytes"], "bounded original text")
                with archive.open(info) as stream:
                    member_raw = stream.read(info.file_size + 1)
                need(len(member_raw) == info.file_size, "exact original ZIP member length")
                row["content_sha256"] = sha(member_raw)
                self.record(chain, archive_sha, name, member_raw, readable or selected)
                if is_zip:
                    self.scan(member_raw, chain + [{"archive_sha256": archive_sha,
                                                   "member": name, "sha256": sha(member_raw)}], depth + 1)

    def pick(self, expected, label):
        matches = []
        suffix = expected.get("member_suffix")
        for record in self.by_sha.get(expected["sha256"], []):
            if expected.get("bytes") is not None and record["pin"]["bytes"] != expected["bytes"]:
                continue
            if expected.get("blob") is not None and record["pin"]["blob"] != expected["blob"]:
                continue
            if suffix and record["member"] != suffix and not record["member"].endswith("/" + suffix):
                continue
            matches.append(record)
        need(bool(matches), "original member not found: " + label)
        return matches[0]

    def sibling(self, record, filename, required=True):
        path = PurePosixPath(record["member"])
        member = (path.parent / filename).as_posix()
        result = self.locations.get(self.location_key(record["archive_chain"], member))
        if required:
            need(result is not None, "original sibling not found: " + filename)
        return result

    def native_context(self, provider):
        module, candidates = provider["module"], {}
        wanted_run = str(provider["original_target_run"]) if provider["original_target_run"] is not None else None
        for records in self.by_sha.values():
            for record in records:
                if PurePosixPath(record["member"]).name != "execution.json" or record["saved_content_member"] is None:
                    continue
                value = decode(self.raw(record))
                if not isinstance(value, dict) or "run_id" not in value or "policy_sha256" not in value:
                    continue
                contract = value.get("targets", {}).get(module)
                if not isinstance(contract, dict):
                    continue
                if not str(contract.get("receipt", "")).startswith("targets/"):
                    continue
                if wanted_run is not None and str(value["run_id"]) != wanted_run:
                    continue
                if contract.get("receipt_sha256") != provider["expected_receipt"]["sha256"]:
                    continue
                if contract.get("source_sha256") != provider["expected_source"]["sha256"] or \
                   contract.get("object_sha256") != provider["expected_object"]["sha256"]:
                    continue
                candidates[record["pin"]["sha256"]] = (record, value)
        need(len(candidates) == 1, "one exact original native parent for " + module)
        record, execution = next(iter(candidates.values()))
        policy_record = self.pick({"sha256": execution["policy_sha256"], "member_suffix": "policy.json"},
                                  module + " original parent policy")
        runtime_record = self.sibling(record, "runtime.json")
        input_record = self.sibling(record, "accepted_inputs.json", required=False)
        origin_record = self.sibling(record, "accepted_input_origin_receipt.json", required=False)
        need(input_record is not None or origin_record is not None, "original parent input provenance")
        return {"execution_record": record, "execution": execution,
                "policy_record": policy_record, "policy": decode(self.raw(policy_record)),
                "runtime_record": runtime_record, "runtime": decode(self.raw(runtime_record)),
                "accepted_inputs_record": input_record, "input_origin_record": origin_record}

def original_record(index, record):
    return {"origin": record, "pin": record["pin"], "raw": index.raw(record).decode("utf-8")}

def bind_group_context(index, group):
    context = {}
    for expected in group["required_context"]:
        record = index.pick(expected, group["id"] + "/" + expected["role"])
        context[expected["role"]] = original_record(index, record)
    known = {}
    for name, expected in group["known_original_readable_pins"].items():
        record = index.pick(dict(expected, member_suffix=name), group["id"] + "/" + name)
        known[name] = record
    return {"required_original_context": context, "known_original_member_bindings": known}


def select_provider(index, provider, group_context, manifest, work):
    module = provider["module"]
    expected = provider["expected_contract"]
    receipt_record = index.pick(provider["expected_receipt"], module + " receipt")
    receipt_raw = index.raw(receipt_record)
    receipt = decode(receipt_raw)
    need(receipt["status"] == "ISOLATED_ACCEPTANCE" and module in receipt["targets"],
         "literal original isolated acceptance schema")
    target = receipt["targets"][module]
    need(target["status"] == "passed" and
         target["source_sha256"] == provider["expected_source"]["sha256"] and
         target["object_sha256"] == provider["expected_object"]["sha256"] and
         target["endpoints"] == expected["endpoints"] and target["axioms"] == expected["axioms"],
         "same original target source/object/endpoints/axioms")
    package_execution = decode(group_context["required_original_context"]["execution"]["raw"])
    need(package_execution["targets"][module] == expected, "literal retained package acceptance contract")
    source_record = index.pick(provider["expected_source"], module + " source")
    object_record = index.pick(provider["expected_object"], module + " object")
    audit_record = index.pick(provider["expected_full_audit"], module + " full type audit")
    source_raw, object_raw, audit_raw = index.raw(source_record), index.raw(object_record), index.raw(audit_record)
    if provider["selected_source"] is not None:
        exact(source_raw, provider["selected_source"], module + " selected source override")
    if provider["selected_audit"] is not None:
        exact(audit_raw, provider["selected_audit"], module + " selected full audit")
    endpoint_record = index.pick({"sha256": target["audit_source_sha256"],
                                  "member_suffix": "AuditTarget0.lean"}, module + " original endpoint audit")
    parent = index.native_context(provider)
    parent_execution, parent_policy, parent_runtime = parent["execution"], parent["policy"], parent["runtime"]
    if provider["original_parent_status"] is not None:
        need(parent_execution["status"] == provider["original_parent_status"], "preserve actual failed parent")
    parent_contract = parent_execution["targets"][module]
    for key in ("source_sha256", "object_sha256", "receipt_sha256", "full_type_audit_sha256", "endpoints", "axioms"):
        need(parent_contract[key] == expected[key], "same original native contract field: " + key)
    ptarget = parent_policy["targets"][module]
    need(ptarget["source_sha256"] == provider["expected_source"]["sha256"] and
         ptarget["audit_sha256"] == provider["expected_full_audit"]["sha256"] and
         ptarget["imports"] == provider["direct_imports"] and
         ptarget["endpoints"] == expected["endpoints"], "original source/type/import policy")
    for key, value in manifest["fixed_original_runtime"].items():
        need(parent_policy["runtime"][key] == value, "unchanged original policy runtime: " + key)
    for key in ("compiler_sha256", "checker_sha256"):
        need(parent_runtime[key] == manifest["fixed_original_runtime"][key],
             "unchanged original runtime bytes: " + key)
    actions = receipt["actions"]
    need(len(actions) == 3 and [a["name"] for a in actions] ==
         ["strict-build-0", "official-same-object-replay-0", "audit-imported-endpoints-0"],
         "original three target actions")
    need(receipt["full_type_audit"]["name"] == "explicit-full-type-and-axiom-audit",
         "original separate complete type audit")
    original_logs = []
    for action in actions + [receipt["full_type_audit"]]:
        need(action["status"] == "passed" and action["exit_code"] == 0 and
             action["wall_timeout"] is False, "original action status retained")
        log_record = index.pick({"sha256": action["log_sha256"],
                                 "member_suffix": PurePosixPath(action["log"]).name},
                                module + " original " + action["name"] + " log")
        original_logs.append({"action": action, "log": original_record(index, log_record)})
    need(target["object_unchanged"] is True and target["object_unchanged_after_replay"] is True and
         target["strict_object_and_replayed_object_identical"] is True, "original same-object receipt flags")
    files = {}
    for label, suffix, raw in (
            ("source", "sources/" + module.replace(".", "/") + ".lean", source_raw),
            ("object", "lib/" + module.replace(".", "/") + ".olean", object_raw),
            ("full_type_audit", "audits/" + provider["name"] + ".lean", audit_raw)):
        rel = "payload/" + safe_name(suffix)
        write_once(work / rel, raw)
        files[label] = dict(pin(raw), member=rel)
    parent_records = {}
    for key in ("execution_record", "policy_record", "runtime_record",
                "accepted_inputs_record", "input_origin_record"):
        if parent[key] is not None:
            parent_records[key] = original_record(index, parent[key])
    return {"module": module, "proof_evidence_schema": "ISOLATED_ACCEPTANCE",
            "original_descriptor": provider["original_descriptor"],
            "original_package_contract": expected,
            "original_receipt": original_record(index, receipt_record),
            "original_endpoint_audit": original_record(index, endpoint_record),
            "original_full_type_audit": original_record(index, audit_record),
            "original_source": original_record(index, source_record),
            "original_native_parent": parent_records,
            "original_native_run": parent_execution["run_id"],
            "original_parent_status": parent_execution["status"],
            "original_stage_logs": original_logs, "source_origin": source_record,
            "object_origin": object_record, "files": files,
            "original_object_length_previously_known": provider["expected_object"]["bytes"],
            "authenticated_original_object_length": len(object_raw),
            "direct_imports": provider["direct_imports"],
            "selected_source_override": provider["selected_source_override"],
            "canonical_ledger_key": None, "trace": None, "new_mathematical_acceptance": None,
            "original_validator_executions": 0, "proof_processes": 0,
            "integration_status": "ORIGINAL_BYTES_STAGED_CANONICAL_INTEGRATION_SEPARATE"}

def protected_controls(manifest):
    observed = []
    for expected in manifest["protected_native_controls"]:
        path = Path(safe_name(expected["path"]))
        need(path.is_file() and not path.is_symlink(), "protected native control present")
        raw = path.read_bytes()
        exact(raw, expected, "unchanged native control " + expected["path"])
        observed.append(dict(pin(raw), path=expected["path"]))
    return observed

def carrier_files(work):
    files = []
    for folder in ("inputs", "metadata", "originals", "payload"):
        for path in sorted((work / folder).rglob("*")):
            if path.is_file():
                need(not path.is_symlink(), "no carrier symlink")
                files.append((safe_name(path.relative_to(work).as_posix()), path))
    need(len(files) == len({name for name, _ in files}), "unique new carrier members")
    return files

def make_archive(files, output):
    need(not output.exists(), "new original provider carrier")
    with output.open("xb") as raw, gzip.GzipFile(fileobj=raw, mode="wb", mtime=0) as gz:
        with tarfile.open(fileobj=gz, mode="w") as archive:
            for name, path in files:
                info = tarfile.TarInfo(name)
                info.size, info.mode, info.mtime, info.uid, info.gid = path.stat().st_size, 0o444, 0, 0, 0
                info.uname = info.gname = ""
                with path.open("rb") as stream:
                    archive.addfile(info, stream)
    need(output.stat().st_size <= 128 * CHUNK, "bounded provider carrier")
    return {"bytes": output.stat().st_size, "sha256": digest(output), "format": "tar.gz",
            "members": [{"member": name, "bytes": path.stat().st_size, "sha256": digest(path)}
                        for name, path in files]}

def publish_blob(raw):
    need(len(raw) <= 16 * CHUNK, "bounded Git blob")
    body = json_bytes({"encoding": "base64", "content": base64.b64encode(raw).decode()})
    with urllib.request.build_opener(SafeRedirect()).open(
            request(API + "/git/blobs", body), timeout=120) as response:
        result = response.read(4 * CHUNK + 1)
    need(len(result) <= 4 * CHUNK and decode(result)["sha"] == git_blob(raw),
         "published immutable blob identity")
    return pin(raw)

def publish_text(raw):
    need(raw.isascii(), "ASCII JSON permits exact byte part concatenation")
    parts = [dict(publish_blob(raw[offset:offset + CHUNK]), offset=offset)
             for offset in range(0, len(raw), CHUNK)]
    whole = publish_blob(raw) if len(raw) <= 16 * CHUNK else None
    return {"canonical": whole, "bytes": len(raw), "sha256": sha(raw), "parts": parts,
            "encoding": "ASCII_JSON_EXACT_BYTE_CONCATENATION"}


def readable_records(work, indices):
    records = {}
    for index in indices:
        for candidates in index.by_sha.values():
            for record in candidates:
                rel = record["saved_content_member"]
                if rel is None or PurePosixPath(record["member"]).suffix == ".olean":
                    continue
                raw = index.raw(record)
                if rel not in records:
                    records[rel] = {"pin": record["pin"], "raw": raw.decode("utf-8"),
                                    "original_locations": []}
                records[rel]["original_locations"].append(
                    {"group": index.group["id"], "archive_chain": record["archive_chain"],
                     "archive_sha256": record["archive_sha256"], "member": record["member"]})
    return records

def publish_outputs(work, publication_path, report, readables, archive, archive_path):
    report_raw = json_bytes(report)
    readable_raw = json_bytes({"schema": "r94.pb7-first.original-readable-custody.v1",
                              "records": readables, "record_count": len(readables),
                              "new_mathematical_acceptance": None})
    need(len(report_raw) <= 64 * CHUNK and len(readable_raw) <= 64 * CHUNK,
         "bounded complete original readable publication")
    write_once(work / "custody-report.json", report_raw)
    write_once(work / "original-readables.json", readable_raw)
    parts, offset = [], 0
    with archive_path.open("rb") as stream:
        for block in iter(lambda: stream.read(2 * CHUNK), b""):
            parts.append(dict(publish_blob(block), offset=offset))
            offset += len(block)
    need(offset == archive["bytes"], "complete original-byte carrier publication")
    complete = report["authenticated_provider_count"] == 6 and not report["failures"]
    publication = {
        "schema": "r94.pb7-first.original-custody-publication.v1",
        "status": "ORIGINAL_PROVIDER_CUSTODY_PUBLISHED" if complete else "PARTIAL_ORIGINAL_CUSTODY_PUBLISHED",
        "source_commit": os.environ.get("GITHUB_SHA"), "run_id": os.environ.get("GITHUB_RUN_ID"),
        "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"), "repository": REPOSITORY,
        "manifest_sha256": MANIFEST_SHA256, "selected_original_provider_count": 6,
        "authenticated_original_provider_count": report["authenticated_provider_count"],
        "failed_group_or_provider_count": len(report["failures"]),
        "report": publish_text(report_raw), "original_readables": publish_text(readable_raw),
        "archive": {"bytes": archive["bytes"], "sha256": archive["sha256"],
                    "format": "tar.gz", "parts": parts},
        "new_mathematical_acceptance": None, "proof_processes": 0,
        "original_validator_executions": 0, "ref_updates": 0}
    raw = json_bytes(publication)
    published = publish_blob(raw)
    write_once(publication_path, raw)
    print(json.dumps({"publication": published, "status": publication["status"],
                      "authenticated_original_providers": report["authenticated_provider_count"],
                      "new_mathematical_acceptance": None}, sort_keys=True), flush=True)
    return complete

def perform(manifest_path, work, publication_path):
    need(manifest_path.is_file() and not manifest_path.is_symlink(), "regular frozen transport manifest")
    raw = manifest_path.read_bytes()
    need(sha(raw) == MANIFEST_SHA256, "exact frozen transport manifest")
    manifest = decode(raw)
    need(manifest["schema"] == "r94.pb7-first.original-custody-transport-manifest.v1" and
         manifest["repository"] == REPOSITORY and os.environ.get("GITHUB_REPOSITORY") == REPOSITORY and
         os.environ.get("GITHUB_REF_NAME") == manifest["proposed_branch"],
         "dedicated original-custody repository and branch")
    need(len(manifest["providers"]) == 6 and len(manifest["groups"]) == 5 and
         len({x["module"] for x in manifest["providers"]}) == 6 and
         sum(g["input_kind"] == "original_actions_compact_zip" for g in manifest["groups"]) == 4,
         "fixed six objects, four external archives and one retained archive member")
    need(manifest["scope"]["original_validator_executions"] == 0 and
         manifest["scope"]["compiler_checker_audit_processes"] == 0 and
         manifest["scope"]["new_math_endpoints"] == 0, "transport-only scope")
    before = protected_controls(manifest)
    need(not work.exists() and not work.is_symlink(), "fresh transport work directory")
    work.mkdir(parents=True)
    write_once(work / "inputs" / "transport-manifest.json", raw)
    write_once(work / "inputs" / "custody_stage.py", Path(__file__).read_bytes())
    ids = set()
    for original in manifest["inlined_original_context"]:
        name = safe_name(original["id"])
        need(name not in ids, "unique original context id")
        ids.add(name)
        original_raw = original["raw"].encode("utf-8")
        exact(original_raw, original["pin"], "inlined original " + name)
        write_once(work / "inputs" / "original-context" / (name + ".txt"), original_raw)
    reader = TransportReader(manifest, work)
    rows, group_results, failures, indices = {}, {}, [], []
    providers = {x["module"]: x for x in manifest["providers"]}
    for group in manifest["groups"]:
        stage = "transport"
        result = {"id": group["id"], "input_kind": group["input_kind"],
                  "providers": group["providers"], "status": "pending"}
        group_results[group["id"]] = result
        index = None
        try:
            if group["input_kind"] == "original_actions_compact_zip":
                original_zip, transport = reader.compact(group)
            else:
                original_zip, transport = reader.hosted(group)
            result["transport"] = transport
            stage = "original-member-index"
            index = OriginalIndex(manifest, group, work)
            indices.append(index)
            index.scan(original_zip)
            stage = "original-context-binding"
            context = bind_group_context(index, group)
            result["original_context"] = context
            result["status"] = "original-context-bound"
            for name in group["providers"]:
                try:
                    need(name not in rows and providers[name]["group"] == group["id"], "unique selected original provider")
                    rows[name] = select_provider(index, providers[name], context, manifest, work)
                except Exception as error:
                    failures.append({"group": group["id"], "module": name, "stage": "original-provider-binding",
                                     "error_type": type(error).__name__, "message": str(error)[:2000]})
            result["status"] = "complete" if all(name in rows for name in group["providers"]) else "partial"
        except Exception as error:
            result["status"] = "failed"
            failures.append({"group": group["id"], "stage": stage,
                             "error_type": type(error).__name__, "message": str(error)[:2000],
                             "http_status": getattr(error, "code", None)})
        if index is not None:
            result["original_member_inventory"] = index.entries
            result["original_archive_chains"] = list(index.archives.values())
            result["expanded_member_bytes"] = index.total_declared
            result["original_member_count"] = index.total_entries
    after = protected_controls(manifest)
    need(before == after, "all five native controls remain unchanged")
    files = carrier_files(work)
    archive_path = work / "original-provider-carrier.tar.gz"
    archive = make_archive(files, archive_path)
    readables = readable_records(work, indices)
    report = {
        "schema": "r94.pb7-first.original-provider-custody.v1",
        "status": "COMPLETE_ORIGINAL_BYTES_ONLY" if len(rows) == 6 and not failures else "PARTIAL_ORIGINAL_BYTES_ONLY",
        "manifest": pin(raw), "selected_DATA": manifest["selected_DATA"],
        "native2_accepted_handoff": manifest["native2_accepted_handoff"],
        "successful_transport_pattern": manifest["successful_pattern"],
        "original_provider_rows": rows, "selected_provider_count": 6,
        "authenticated_provider_count": len(rows), "groups": group_results, "failures": failures,
        "transport_requests": reader.records,
        "external_original_archives_received": sum(r["status"] == "received" and r["original_external_zip"]
                                                    for r in reader.records),
        "existing_Local18_external_downloads": 0,
        "original_object_lengths": {name: row["authenticated_original_object_length"] for name, row in rows.items()},
        "protected_native_controls_before": before, "protected_native_controls_after": after,
        "historical_seven_provider_schemas": manifest["original_seven_provider_schema_rules"],
        "observed_rlimits": {"address_space": list(resource.getrlimit(resource.RLIMIT_AS)),
                            "stack": list(resource.getrlimit(resource.RLIMIT_STACK)),
                            "cpu_seconds": list(resource.getrlimit(resource.RLIMIT_CPU))},
        "observed_cpu_affinity": sorted(os.sched_getaffinity(0)), "wall_limit_seconds": 1200,
        "carrier": archive, "original_readable_count": len(readables),
        "original_validator_executions": 0, "compiler_invocations": 0, "checker_invocations": 0,
        "audit_processes": 0, "proof_processes": 0, "new_mathematical_acceptance": None,
        "canonical_ledger_keys_created": False, "traces_created": False,
        "receipt_schema_relabelled": False, "native2_records_changed": False,
        "Direct_owned_Fourth_changed": False, "candidate_created": False, "ref_updates": 0,
        "canonical_integration_status": "SEPARATE_NOT_PERFORMED"}
    return 0 if publish_outputs(work, publication_path, report, readables, archive, archive_path) else 2

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--manifest", required=True)
    parser.add_argument("--work", required=True)
    parser.add_argument("--publication", required=True)
    args = parser.parse_args()
    resource.setrlimit(resource.RLIMIT_AS, (8589934592, 8589934592))
    resource.setrlimit(resource.RLIMIT_STACK, (67108864, 67108864))
    resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    sys.addaudithook(no_processes)
    try:
        return perform(Path(args.manifest), Path(args.work), Path(args.publication))
    except Exception as error:
        print(json.dumps({"status": "ORIGINAL_CUSTODY_STAGE_FAILED",
                          "error_type": type(error).__name__, "message": str(error)[:2000],
                          "new_mathematical_acceptance": None, "proof_processes": 0,
                          "original_validator_executions": 0, "ref_updates": 0},
                         sort_keys=True), flush=True)
        traceback.print_exc()
        return 2

if __name__ == "__main__":
    sys.exit(main())
