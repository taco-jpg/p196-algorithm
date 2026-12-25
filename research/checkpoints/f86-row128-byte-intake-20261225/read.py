#!/usr/bin/env python3
"""Audit one completed Row128 artifact as data; never execute archived code."""
import base64
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import sys
import traceback
import zipfile

MAX_ARCHIVE_BYTES = 320 * 1024 * 1024
MAX_ARCHIVE_MEMBERS = 30000
MAX_MEMBER_BYTES = 320 * 1024 * 1024
MAX_UNCOMPRESSED_BYTES = 2 * 1024 * 1024 * 1024
MAX_JSON_BYTES = 8 * 1024 * 1024
MAX_EMITTED_BYTES = 16 * 1024 * 1024
CHUNK_BYTES = 24576
NEW_MODULE_COUNT = 13
OLD_MODULE_COUNT = 352
NEW_EXPORT_COUNT = 365
OLD_LEDGER_COUNT = 244
NEW_LEDGER_COUNT = 257
OLD_REQUIRED_COUNT = 116
ENDPOINT_COUNT = 10
TOOLCHAIN = "leanprover/lean4:v4.19.0"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def need(value, message):
    if not value:
        raise RuntimeError(message)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def identity(data):
    return {"bytes":len(data), "sha256":digest(data)}

def unique_pairs(rows):
    out = {}
    for key, value in rows:
        need(key not in out, "Duplicate JSON key: " + key)
        out[key] = value
    return out

def parse(data):
    return json.loads(data.decode("utf-8"), object_pairs_hook=unique_pairs)

def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode()

def safe_name(name):
    p = PurePosixPath(name)
    need(isinstance(name, str) and name and not p.is_absolute()
         and ".." not in p.parts and "\\" not in name
         and str(p) == name and "\x00" not in name, "Unsafe archive name")
    return name

def emit_files(files):
    need(sum(len(raw) for raw in files.values()) <= MAX_EMITTED_BYTES, "Tagged output bound")
    index = []
    for name, raw in sorted(files.items()):
        safe_name(name)
        count = max(1, (len(raw) + CHUNK_BYTES - 1) // CHUNK_BYTES)
        rec = {"path":name, **identity(raw), "chunks":count}
        index.append(rec)
        print("P196_EVIDENCE_JSON " + json.dumps({"kind":"file", **rec}, separators=(",",":")), flush=True)
        for i in range(count):
            chunk = raw[i*CHUNK_BYTES:(i+1)*CHUNK_BYTES]
            print("P196_EVIDENCE_JSON " + json.dumps({
                "kind":"chunk","path":name,"index":i,"offset":i*CHUNK_BYTES,
                "bytes":len(chunk),"sha256":digest(chunk),
                "base64":base64.b64encode(chunk).decode("ascii")}, separators=(",",":")), flush=True)
    print("P196_EVIDENCE_JSON " + json.dumps({
        "kind":"complete","files":index,"native_proof_processes":0,
        "extractor_network_requests":0,"hosted_same_artifact_downloads":1,
        "original_provider_acquisition_requests":1}, separators=(",",":")), flush=True)

_STRING = re.compile(r'"(?:\\.|[^"\\])*"', re.S)

def strip(src):
    """Remove nested comments and strings, preserving comment newlines."""
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        candidates = ((src.find(t, i), t) for t in (("/-", "-/") if depth else ("/-", "--", '"')))
        j, token = min(((p, t) for p, t in candidates if p >= 0), default=(n, None))
        out.append("\n" * src.count("\n", i, j) if depth else src[i:j])
        if token is None: break
        i = j + len(token)
        if token == "/-": depth += 1
        elif depth: depth -= 1
        elif token == '"':
            string = _STRING.match(src, j)
            out.append('""'); i = string.end() if string else n
        else:  # line comment
            j = src.find("\n", i); i = n if j < 0 else j; continue
    return "".join(out)


def imports(src):
    """Return imported module names after removing comments and strings."""
    return [m for line in re.findall(r"^[ \t]*(?:public[ \t]+)?import[ \t]+([^\n]+)", strip(src), re.M)
            for m in line.split()]

def exact_int(value, expected, label):
    need(type(value) is int and value == expected, label + ": integer differs")

def pin_of(row):
    need(isinstance(row, dict) and type(row.get("bytes")) is int
         and row["bytes"] >= 0 and re.fullmatch("[0-9a-f]{64}", row.get("sha256", "")),
         "Malformed byte pin")
    return {"bytes":row["bytes"], "sha256":row["sha256"]}

def module_path(module, prefix, suffix):
    need(isinstance(module, str) and re.fullmatch(
        r"P196(?:\.[A-Za-z_][A-Za-z0-9_]*)*", module), "Unsafe P196 module")
    return prefix + module.replace(".", "/") + suffix

def project(module):
    return module == "P196" or module.startswith("P196.")

def save(output, name, raw):
    safe_name(name)
    target = output / name
    target.parent.mkdir(parents=True, exist_ok=True)
    with target.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())

class ArchiveIndex:
    """Stream hashes and CRC reads; never extract or import an archived program."""
    def __init__(self, path, expected):
        need(path.is_file() and not path.is_symlink(), "Original ZIP is not a regular file")
        self.path = path
        st = path.stat()
        self.initial_stat = (st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns)
        need(st.st_size <= MAX_ARCHIVE_BYTES, "Compressed archive bound")
        need(self.file_identity() == expected, "Original compressed SHA256/size differs")
        self.zip = zipfile.ZipFile(path)
        infos = self.zip.infolist()
        need(0 < len(infos) <= MAX_ARCHIVE_MEMBERS, "ZIP member count bound")
        need(sum(i.file_size for i in infos) <= MAX_UNCOMPRESSED_BYTES,
             "ZIP total uncompressed bound")
        self.rows, self.infos, self.directories = {}, {}, []
        names = set()
        for info in infos:
            is_dir = info.is_dir()
            name = safe_name(info.filename[:-1] if is_dir else info.filename)
            need(name not in names and not (info.flag_bits & 1),
                 "Duplicate or encrypted ZIP member")
            names.add(name)
            mode = info.external_attr >> 16
            kind = stat.S_IFMT(mode)
            need(info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
                 "Unreviewed ZIP compression kind")
            if is_dir:
                need(kind in (0, stat.S_IFDIR) and info.file_size == 0,
                     "Malformed ZIP directory")
                self.directories.append({"path":name, "mode":stat.S_IMODE(mode)})
                continue
            need(kind in (0, stat.S_IFREG), "Nonregular ZIP member: " + name)
            need(0 <= info.file_size <= MAX_MEMBER_BYTES, "ZIP member byte bound")
            value = hashlib.sha256()
            count = 0
            with self.zip.open(info) as stream:
                for block in iter(lambda:stream.read(1 << 20), b""):
                    count += len(block)
                    need(count <= info.file_size, "ZIP expanded beyond declared size")
                    value.update(block)
            need(count == info.file_size, "ZIP member size differs")
            self.infos[name] = info
            self.rows[name] = {"path":name, "bytes":count, "sha256":value.hexdigest(),
                              "archive_mode":stat.S_IMODE(mode),
                              "zip_crc32":info.CRC, "crc_read_passed":True}
        for name in names:
            need(not any(str(p) in self.rows for p in PurePosixPath(name).parents
                         if str(p) != "."), "ZIP file is also an ancestor")
        self.expected = expected
        self.assert_stable()

    def file_identity(self):
        value = hashlib.sha256()
        count = 0
        with self.path.open("rb") as stream:
            for block in iter(lambda:stream.read(1 << 20), b""):
                count += len(block)
                value.update(block)
        return {"bytes":count, "sha256":value.hexdigest()}

    def assert_stable(self):
        st = self.path.stat()
        need(self.path.is_file() and not self.path.is_symlink()
             and (st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns) == self.initial_stat,
             "Original ZIP changed during read")

    def row(self, name):
        safe_name(name)
        need(name in self.rows, "Missing original archive member: " + name)
        return self.rows[name]

    def checked(self, name, pin):
        need(pin_of(self.row(name)) == pin_of(pin), "Original byte pin differs: " + name)
        return self.row(name)

    def read(self, name, maximum=MAX_JSON_BYTES):
        row = self.row(name)
        need(row["bytes"] <= maximum, "Bounded metadata read exceeded: " + name)
        raw = self.zip.read(self.infos[name])
        need(identity(raw) == pin_of(row), "Repeated original byte read differs: " + name)
        return raw

    def json(self, name):
        return parse(self.read(name))

    def replay_key(self, prefix, module):
        base = module_path(module, "lean/.lake/build/lib/lean/", "")
        value = hashlib.sha256(TOOLCHAIN.encode())
        for suffix in (".olean", ".trace"):
            name = prefix + base + suffix
            if suffix == ".trace" and name not in self.rows:
                continue
            self.row(name)
            with self.zip.open(self.infos[name]) as stream:
                for block in iter(lambda:stream.read(1 << 20), b""):
                    value.update(block)
        return value.hexdigest()

    def finish(self):
        self.assert_stable()
        need(self.file_identity() == self.expected, "Original ZIP changed after validation")
        self.zip.close()

def fingerprint(report):
    material = {"modules":report["source_modules_sha256"],
                "registry":report["registry_sha256"], "toolchain":report["toolchain"]}
    return digest(json.dumps(material, sort_keys=True).encode())

def export_view(archive, prefix, module_count, own_count, policy):
    safe_name(prefix.rstrip("/"))
    raw = archive.read(prefix + "FILE_MANIFEST.json")
    manifest = parse(raw)
    need(manifest.get("schema_version") == 2
         and manifest.get("status") == "ACCEPTED_SOURCE_AND_IMPORT_OBJECTS_PRESERVED"
         and manifest.get("receipt_kind") == "incremental_official_only",
         "Original export schema/status differs")
    need(manifest.get("toolchain") == TOOLCHAIN
         and manifest.get("official_ledger_copied_unchanged") is True
         and manifest.get("ledger_entries_created_or_modified") is False,
         "Original ledger provenance differs")
    for field in ("new_build", "new_kernel_replay", "new_axiom_audit", "new_native_query",
                  "separate_full_build_performed", "main_publication", "cap_witness",
                  "P196_resolved", "native_executables_or_uninventoried_cache_payloads_included"):
        need(manifest.get(field) is False, "Export scope differs: " + field)
    exact_int(manifest.get("official_verify_invocations"), 1, "Export original invocation count")
    rows = manifest.get("files")
    need(isinstance(rows, list), "Missing export inventory")
    files = {}
    for row in rows:
        name = safe_name(row["path"])
        need(name not in files and type(row.get("mode")) is int
             and 0 <= row["mode"] <= 0o777, "Duplicate path or invalid declared mode")
        archive.checked(prefix + name, row)
        files[name] = row
    exact_int(manifest.get("file_count"), len(files), "Export file count")
    need(sum(r["bytes"] for r in files.values()) == manifest["total_bytes"],
         "Export total bytes differ")
    actual = {name[len(prefix):] for name in archive.rows if name.startswith(prefix)}
    need(actual == set(files) | {"FILE_MANIFEST.json"}, "Export file set differs")
    modules = {}
    for row in manifest.get("P196_import_closure", []):
        module = row["module"]
        need(module not in modules, "Duplicate exported module")
        source = module_path(module, "lean/", ".lean")
        obj = module_path(module, "lean/.lake/build/lib/lean/", ".olean")
        need(row["source"] == source and row["olean"] == obj
             and source in files and obj in files, "Canonical exported module paths differ")
        associated = row["associated_files"]
        need(isinstance(associated, list) and len(associated) == len(set(associated))
             and obj in associated and set(associated) <= set(files),
             "Export associated-file inventory differs")
        raw_source = archive.read(prefix + source)
        need(digest(raw_source) == row["source_sha256"] == files[source]["sha256"],
             "Export source hash differs")
        need(imports(raw_source.decode("utf-8")) == row["imports"],
             "Original accepted lexical import list differs")
        key = archive.replay_key(prefix, module)
        need(key == row["official_replay_key"], "Object/trace replay key differs: " + module)
        modules[module] = row
    exact_int(len(modules), module_count, "Export module count")
    own = manifest.get("own_modules")
    need(isinstance(own, list) and len(own) == len(set(own)) == own_count
         and set(own) <= set(modules), "Export own module count/set differs")
    for module, row in modules.items():
        for dep in row["imports"]:
            if project(dep):
                need(dep in modules, "Export P196 dependency closure is incomplete")
            else:
                need(dep in ("Init", "Std", "Lean")
                     or dep.startswith(("Init.", "Std.", "Lean.")),
                     "Unbound external import namespace")
    for relative in ("tools/verify.py", "tools/lean_source.py",
                     "lean/lean-toolchain", "lean/lakefile.toml"):
        need(pin_of(files[relative]) == pin_of(policy[relative]), "Export policy bytes differ")
    need(archive.read(prefix + "lean/lean-toolchain").decode().strip() == TOOLCHAIN,
         "Export toolchain literal differs")
    ledger_raw = archive.read(prefix + "lean/.lake/kernel-replay-ok.json")
    ledger = parse(ledger_raw)
    need(isinstance(ledger, dict), "Original raw ledger is not a mapping")
    receipts = {name:archive.json(prefix + "receipts/" + name + ".json") for name in (
        "acceptance_receipt", "verification", "source_receipt", "verification_exit")}
    acceptance, report, source, finish = (receipts[n] for n in (
        "acceptance_receipt", "verification", "source_receipt", "verification_exit"))
    need(report.get("status") == "passed" and report.get("mode") == "changed"
         and report.get("errors") == [] and report.get("toolchain") == TOOLCHAIN,
         "Original official report is not a changed-only PASS")
    need(acceptance.get("status") == "ACTUAL_FIXED_SOURCE_CANONICAL_PASS_PUBLICATION_PENDING",
         "Original canonical acceptance missing")
    need(manifest["source_commit"] == acceptance["commit"] == report["source_commit"]
         == source["commit"] == finish["source_commit"], "Original source commit binding differs")
    need(manifest["source_tree"] == acceptance["tree"] == source["tree"],
         "Original source tree binding differs")
    need(manifest["bootstrap"] == acceptance["bootstrap"] == source["bootstrap"]
         and manifest["base"] == acceptance["base"] == report["base"],
         "Original bootstrap/base binding differs")
    need(manifest["verification_report_sha256"] == acceptance["verification_report_sha256"]
         == files["receipts/verification.json"]["sha256"], "Original report digest differs")
    need(acceptance["verification_report_bytes"] == files["receipts/verification.json"]["bytes"]
         and manifest["acceptance_receipt_sha256"] ==
             files["receipts/acceptance_receipt.json"]["sha256"], "Receipt identity differs")
    need(manifest["verification_source_tree_sha256"] == acceptance["source_tree_sha256"]
         == report["source_tree_sha256"] == fingerprint(report),
         "Original complete source fingerprint differs")
    need(report["verification_script_sha256"] == policy["tools/verify.py"]["sha256"]
         and report["verification_support_sha256"]["lean_source.py"] ==
             policy["tools/lean_source.py"]["sha256"], "Original verifier identity differs")
    need(set(report["allowed_axioms"]) == ALLOWED_AXIOMS, "Original axiom policy differs")
    need(finish["exit_code"] == 0 and finish["operation"] == "official_verify"
         and finish["timed_out"] is False and finish["termination_reason"] is None,
         "Original official process failed")
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        need(report["phases"][phase]["status"] == "passed", "Original phase incomplete: " + phase)
        need(not report["phases"][phase].get("errors", []), "Original phase reports errors")
    replay = report["phases"]["kernel_replay"]
    need(replay["incomplete_count"] == 0, "Original replay is incomplete")
    selected = replay["accepted_module_keys"]
    need(set(selected) == set(own) == set(acceptance["own_source_modules"]),
         "Original selected module set differs")
    for module, row in modules.items():
        key = row["official_replay_key"]
        need(report["source_modules_sha256"][module] == row["source_sha256"],
             "Object source is not the reported source")
        if module in selected:
            need(row["replay_scope"] == "EXACT_SELECTED_REPORT_AND_ORIGINAL_LEDGER_MATCH"
                 and selected[module] == ledger.get(module) == key
                 and acceptance["own_source_modules"][module] == row["source_sha256"],
                 "Selected key/ledger/source scope differs")
        elif ledger.get(module) == key:
            need(row["replay_scope"] == "EXACT_ORIGINAL_LEDGER_MATCH_NOT_SELECTED_IN_THIS_REPORT",
                 "Inherited ledger replay scope differs")
        else:
            need(row["replay_scope"] == "IMPORT_DEPENDENCY_OBJECT_NO_SELECTED_REPLAY_CLAIM",
                 "Import-only object scope was promoted")
    return {"prefix":prefix, "manifest_raw":raw, "manifest":manifest,
            "files":files, "modules":modules, "ledger_raw":ledger_raw, "ledger":ledger,
            "acceptance":acceptance, "report":report, "source":source, "finish":finish}

def process_receipt(archive, directory, operation, source_commit, old_modules, limits):
    receipt = archive.json(directory + "/exit_receipt.json")
    log_name = directory + "/output.log"
    log_pin = pin_of(archive.row(log_name))
    need(receipt.get("status") == "ACTUAL_PROCESS_EXIT"
         and receipt.get("operation") == operation
         and receipt.get("source_commit") == source_commit
         and type(receipt.get("exit_code")) is int and receipt["exit_code"] == 0
         and receipt.get("error") is None and receipt.get("timed_out") is False
         and receipt.get("termination_reason") is None, "Original process receipt failed")
    need({"bytes":receipt["log_bytes"], "sha256":receipt["log_sha256"]} == log_pin,
         "Original process log identity differs")
    if limits:
        need(receipt.get("lean_limits") == {"rss_bytes":8 << 30, "wall_seconds":1200},
             "Recorded per-Lean limits differ")
    old_paths = {m.replace(".", "/") + ".lean" for m in old_modules}
    lean_rows = receipt.get("lean_processes")
    need(isinstance(lean_rows, list), "Recorded process observations missing")
    for row in lean_rows:
        peak, wall = row.get("peak_rss_bytes"), row.get("observed_wall_seconds")
        need(type(peak) is int and 0 <= peak <= (8 << 30)
             and type(wall) in (int, float) and 0 <= wall <= 1200,
             "Observed Lean process exceeded original bounds")
        command = row["command"]
        need(isinstance(command, list) and command, "Missing observed Lean command")
        for arg in command[1:]:
            need(isinstance(arg, str), "Invalid observed Lean argument")
            normalized = arg.replace("\\", "/")
            need(not any(normalized == p or normalized.endswith("/" + p) for p in old_paths),
                 "Recorded forbidden old-source compilation")
    elapsed = receipt.get("elapsed_seconds")
    need(type(elapsed) in (int, float) and 0 <= elapsed < float("inf"),
         "Invalid original elapsed time")
    return receipt

def compare_original_inventory(archive, before, after):
    need(after.get("unchanged") is True and before["files"] == after["files"],
         "Original downloaded artifact was not preserved")
    rows = before["files"]
    need(isinstance(rows, list), "Original inventory missing")
    seen = set()
    for row in rows:
        name = safe_name(row["path"])
        need(name not in seen and type(row.get("mode")) is int
             and 0 <= row["mode"] <= 0o777, "Original inventory duplicate or mode")
        seen.add(name)
        archive.checked("original/" + name, row)
    actual = {name[len("original/"):] for name in archive.rows if name.startswith("original/")}
    need(actual == seen, "Original retained artifact inventory changed")
    return {"files":len(rows), "bytes":sum(r["bytes"] for r in rows),
            "all_original_payload_hashes_equal":True,
            "recorded_original_modes_before_after_equal":True,
            "outer_zip_modes_are_separate_from_recorded_modes":True}

def verify_pair(archive, cfg, activation, profile, registry, expected_imports, old, new):
    old_manifest, manifest = old["manifest"], new["manifest"]
    old_modules, modules = old["modules"], new["modules"]
    own = set(profile["source_modules"])
    need(len(own) == NEW_MODULE_COUNT and profile["module_count"] == NEW_MODULE_COUNT
         and profile["endpoint_count"] == ENDPOINT_COUNT, "Frozen Row128 profile scope differs")
    need(set(modules) == set(old_modules) | own and not (set(old_modules) & own)
         and set(manifest["own_modules"]) == own, "Export is not original352 plus exact13")
    need(manifest["parent_import_manifest_sha256"] == activation["upstream"]["manifest"]["sha256"]
         and manifest["original_import_modules_preserved"] == sorted(old_modules),
         "Original352 export ancestry differs")
    need(manifest["P196_import_closure_roots"] == sorted(set(old_modules) | own),
         "New export root inventory differs")
    need(manifest["source_commit"] == cfg["original_source_commit"]
         and manifest["source_tree"] == cfg["original_source_tree"]
         and manifest["bootstrap"] == cfg["original_bootstrap"]
         and manifest["base"] == activation["source_equivalent_base"],
         "Original Row128 source/bootstrap/base differs")
    need(manifest["helper_sha256"] == old_manifest["helper_sha256"] ==
         activation["runtime"]["preserver"]["sha256"],
         "Original unchanged exporter source differs")
    u = activation["upstream"]
    archive.checked("original/accepted_objects/FILE_MANIFEST.json", u["manifest"])
    for name in ("verification", "acceptance", "source_receipt", "build_or_verification_exit"):
        archive.checked("original/accepted_objects/" + u[name]["path"], u[name])
    need(old_manifest["source_commit"] == u["source_commit"]
         and old_manifest["source_tree"] == u["source_tree"]
         and old_manifest["bootstrap"] == u["bootstrap"], "Original Row129 authority differs")
    old_report, report = old["report"], new["report"]
    need({m:v for m,v in report["source_modules_sha256"].items() if m not in own}
         == old_report["source_modules_sha256"], "Any original source fingerprint changed")
    need(set(report["source_modules_sha256"]) == set(old_report["source_modules_sha256"]) | own,
         "Unexpected new source fingerprint")
    need(set(report["requested_build_modules"]) == own
         and set(report["requested_audit_projects"]) == set(registry),
         "Original official selection differs")
    need(report["registered_projects"] == old_report["registered_projects"] + len(registry)
         and report["registered_endpoint_entries"] ==
             old_report["registered_endpoint_entries"] + ENDPOINT_COUNT,
         "Original registry cardinality differs")
    build, replay, axioms = (report["phases"][n] for n in ("build","kernel_replay","axioms"))
    exact_int(build["selected_module_count"], NEW_MODULE_COUNT, "Original build count")
    exact_int(build["returncode"], 0, "Original build exit")
    for field, value in (("module_count",13), ("requested_replay_count",13),
                         ("accepted_unchanged_count",0), ("batch_size",1),
                         ("incomplete_count",0)):
        exact_int(replay[field], value, "Original replay " + field)
    exact_int(report["kernel_replay_batch_size"], 1, "Original report replay batch")
    exact_int(axioms["endpoint_entries_checked"], ENDPOINT_COUNT, "Original endpoint count")
    need(set(report["endpoint_audits"]) == set(registry), "Endpoint audit project set differs")
    endpoints = []
    for name, project_row in registry.items():
        need(set(project_row["modules"]) == own and
             set(project_row["endpoint_modules"]) == set(project_row["endpoints"]),
             "Frozen registry source/endpoint mapping differs")
        observed = report["endpoint_audits"][name]
        need(set(observed["requested"]) == set(project_row["endpoints"])
             == set(observed["observed_axioms"]), "Original endpoint coverage differs")
        for endpoint, allowed in observed["observed_axioms"].items():
            need(set(allowed) <= ALLOWED_AXIOMS, "Original endpoint has forbidden axioms")
            need(project_row["endpoint_modules"][endpoint] in own,
                 "An endpoint audit selected an old source")
        endpoints.extend(project_row["endpoints"])
    need(len(endpoints) == len(set(endpoints)) == ENDPOINT_COUNT, "Endpoint collision")
    for module, row in profile["source_modules"].items():
        need(row["path"] == modules[module]["source"]
             and row["sha256"] == modules[module]["source_sha256"],
             "Original selected source does not match frozen profile")
        archive.checked("accepted_objects/" + row["path"], row)
    for module, pin in profile["required_prior_selected_modules"].items():
        need(old["acceptance"]["own_source_modules"].get(module) == pin
             and old["report"]["phases"]["kernel_replay"]["accepted_module_keys"].get(module)
                 == old_modules[module]["official_replay_key"],
             "A prior-selected dependency lacks its original Row129 acceptance")
    exact_int(len(profile["required_prior_selected_modules"]), 6, "Prior-selected dependency count")
    old_ledger, ledger = old["ledger"], new["ledger"]
    exact_int(len(old_ledger), OLD_LEDGER_COUNT, "Original raw ledger count")
    exact_int(len(ledger), NEW_LEDGER_COUNT, "New raw ledger count")
    need(digest(old["ledger_raw"]) == cfg["upstream_raw_ledger_sha256"]
         and not (set(old_ledger) & own), "Original244 ledger identity/selection differs")
    need(all(ledger.get(m) == v for m,v in old_ledger.items())
         and set(ledger) - set(old_ledger) == own, "Original ledger keys changed or were synthesized")
    for module in own:
        need(ledger[module] == replay["accepted_module_keys"][module]
             == modules[module]["official_replay_key"], "New ledger key lacks original replay")
    identities = []
    compared_files = set()
    for module, row in modules.items():
        source_pin = new["files"][row["source"]]
        object_pin = new["files"][row["olean"]]
        trace_rel = row["olean"][:-6] + ".trace"
        trace_pin = new["files"].get(trace_rel)
        if module in old_modules:
            previous = old_modules[module]
            for field in ("source", "olean", "imports", "associated_files",
                          "source_sha256", "official_replay_key"):
                need(row[field] == previous[field], "Original352 module binding changed: " + module)
            for relative in {row["source"], *row["associated_files"]}:
                current_file, prior_file = new["files"][relative], old["files"][relative]
                need(pin_of(current_file) == pin_of(prior_file)
                     and current_file["mode"] == prior_file["mode"],
                     "Original import bytes or recorded modes changed: " + relative)
                compared_files.add(relative)
        identities.append({"module":module,"selected_in_this_report":module in own,
            "source":pin_of(source_pin),"olean":pin_of(object_pin),
            "trace":pin_of(trace_pin) if trace_pin is not None else None,
            "source_declared_mode":source_pin["mode"],"object_declared_mode":object_pin["mode"],
            "replay_key":row["official_replay_key"],"replay_scope":row["replay_scope"],
            "original_key_unchanged":module in old_modules})
    visited, required, pending = set(), set(), list(own)
    while pending:
        module = pending.pop()
        if module in visited:
            continue
        visited.add(module)
        if module not in own:
            need(module in old_modules, "Missing original required import")
            required.add(module)
        for dep in modules[module]["imports"]:
            if project(dep):
                pending.append(dep)
    exact_int(expected_imports["required_accepted_imports"], OLD_REQUIRED_COUNT,
              "Frozen required accepted import count")
    expected_names = [row["module"] for row in
                      expected_imports["required_accepted_import_rows"]]
    need(len(expected_names) == len(set(expected_names)) == OLD_REQUIRED_COUNT
         and required == set(expected_names) and len(required) == OLD_REQUIRED_COUNT,
         "Exact116 import closure differs")
    for row in expected_imports["required_accepted_import_rows"]:
        need(old_modules.get(row["module"]) == row, "Frozen original import authority differs")
    need("P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.Pilot129" not in visited,
         "Original Pilot129 became an import or selected target")
    return {"module_rows":identities, "original_files_compared":len(compared_files),
            "required_imports":sorted(required),"endpoints":sorted(endpoints)}

RAW_EMISSIONS = {
    "original/FILE_MANIFEST.json":"accepted_objects/FILE_MANIFEST.json",
    "original/acceptance_receipt.json":"acceptance_receipt.json",
    "original/verification.json":"round_0001/verification.json",
    "original/source_receipt.json":"round_0001/source_receipt.json",
    "original/verification_exit.json":"round_0001/verification_exit.json",
    "original/kernel-replay-ok.json":"accepted_objects/lean/.lake/kernel-replay-ok.json",
    "original/IMPORT_RESTORE.json":"IMPORT_RESTORE.json",
    "original/IMPORT_COMPARE_PREFLIGHT.json":"IMPORT_COMPARE_PREFLIGHT.json",
    "original/IMPORT_COMPARE_AFTER.json":"IMPORT_COMPARE_AFTER.json",
    "original/COMPLETE.json":"COMPLETE.json",
    "original/accepted_objects_receipt.json":"accepted_objects_receipt.json",
    "original/BOOTSTRAP.json":"BOOTSTRAP.json",
    "original/RUN_INTENT.json":"RUN_INTENT.json",
    "original/bundle_receipt.json":"round_0001/bundle_receipt.json",
    "original/official_verify.log":"processes/official_verify/output.log",
    "original/official_verify_intent.json":"processes/official_verify/intent.json",
    "original/cache_preflight_exit.json":"processes/cache_only_preflight/exit_receipt.json",
    "original/cache_preflight.log":"processes/cache_only_preflight/output.log",
    "original/preservation_exit.json":"processes/preserve_accepted/exit_receipt.json",
    "original/preservation.log":"processes/preserve_accepted/output.log",
    "upstream/FILE_MANIFEST.json":"original/accepted_objects/FILE_MANIFEST.json",
    "upstream/verification.json":"original/accepted_objects/receipts/verification.json",
    "upstream/acceptance_receipt.json":"original/accepted_objects/receipts/acceptance_receipt.json",
    "upstream/source_receipt.json":"original/accepted_objects/receipts/source_receipt.json",
    "upstream/verification_exit.json":"original/accepted_objects/receipts/verification_exit.json",
    "upstream/kernel-replay-ok.json":"original/accepted_objects/lean/.lake/kernel-replay-ok.json"
}
DERIVED_EMISSIONS = (
    "AUDIT_REPORT.json", "SOURCE_OBJECT_IDENTITIES.json", "ORIGINAL_PROCESS_AUDIT.json",
    "ARCHIVE_AND_PRESERVATION_SUMMARY.json", "original/checked_source.bundle.json",
    "provider/run.json", "provider/artifact.json"
)
EMITTED_FILE_COUNT = 33

def main():
    need(len(sys.argv) == 6,
         "Usage: read.py PACKET ORIGINAL_ZIP PROVIDER_RUN_JSON PROVIDER_ARTIFACT_JSON OUTPUT")
    packet, zip_path, run_meta_path, artifact_meta_path, output = map(Path, sys.argv[1:])
    output.mkdir(parents=True, exist_ok=False)
    cfg = parse((packet / "INPUTS.json").read_bytes())
    need(cfg["enabled"] is True and cfg["new_native_proof_processes"] == 0
         and cfg["hosted_same_artifact_downloads"] == 1
         and cfg["original_connector_acquisitions"] == 1,
         "Data-only intake is disabled or has wrong scope")
    expected_raw = (packet / "EXPECTED_ACTIVATION.json").read_bytes()
    profile_raw = (packet / "EXPECTED_PROFILE.json").read_bytes()
    registry_raw = (packet / "EXPECTED_REGISTRY.json").read_bytes()
    imports_raw = (packet / "EXPECTED_IMPORTS.json").read_bytes()
    printed_raw = (packet / "authority/PRINTED_ACCEPTANCE.json").read_bytes()
    for name, raw in (("activation",expected_raw),("profile",profile_raw),
                      ("registry",registry_raw),("imports",imports_raw),
                      ("printed_acceptance",printed_raw)):
        need(identity(raw) == cfg["authority_pins"][name], "Frozen authority differs: " + name)
    activation, profile, registry, expected_imports, printed = map(
        parse, (expected_raw, profile_raw, registry_raw, imports_raw, printed_raw))
    need(activation["ready"] is True and activation["enabled"] is True
         and activation["profile_name"] == "row128"
         and activation["branch"] == cfg["original_branch"]
         and pin_of(activation["profile"]) == identity(profile_raw),
         "Original activated profile identity differs")
    need(len(profile["registries"]) == 1
         and pin_of(profile["registries"][0]) == identity(registry_raw),
         "Original registry byte authority differs")
    provider_run_raw, provider_artifact_raw = run_meta_path.read_bytes(), artifact_meta_path.read_bytes()
    provider_run, provider_artifact = parse(provider_run_raw), parse(provider_artifact_raw)
    need(provider_run["id"] == 51740217666 and provider_run["run_attempt"] == 1
         and provider_run["head_sha"] == cfg["original_bootstrap"]
         and provider_run["head_branch"] == cfg["original_branch"]
         and provider_run["path"] == cfg["original_workflow"]
         and provider_run["repository"]["full_name"] == "taco-jpg/p196-algorithm"
         and provider_run["status"] == "completed" and provider_run["conclusion"] == "success"
         and provider_run["event"] == "push", "Original completed Row128 provider run differs")
    need(provider_artifact["id"] == 17832842359
         and provider_artifact["name"] == "f86-sparse-incremental-51740217666-1"
         and provider_artifact["size_in_bytes"] == 305797066
         and provider_artifact["digest"] == "sha256:" + cfg["original_archive"]["sha256"]
         and provider_artifact["expired"] is False
         and provider_artifact["workflow_run"]["id"] == 51740217666
         and provider_artifact["workflow_run"]["head_sha"] == cfg["original_bootstrap"]
         and provider_artifact["workflow_run"]["head_branch"] == cfg["original_branch"],
         "Original Row128 artifact metadata differs")
    archive = ArchiveIndex(zip_path, cfg["original_archive"])
    inventory = {"schema":"p196-row128-streamed-archive-inventory-v1",
        "original_archive":cfg["original_archive"],
        "files":[archive.rows[n] for n in sorted(archive.rows)],
        "directories":archive.directories,
        "regular_files":len(archive.rows),
        "total_uncompressed_bytes":sum(r["bytes"] for r in archive.rows.values()),
        "all_member_crc_size_sha_checked":True,
        "nested_archives_hashed_as_opaque_members":True,
        "archive_mode_is_not_a_claim_of_original_Lake_file_mode":True}
    inventory_raw = json_bytes(inventory)
    save(output, "ARCHIVE_INVENTORY.json", inventory_raw)
    old = export_view(archive, "original/accepted_objects/", 352, 7, activation["policy"])
    new = export_view(archive, "accepted_objects/", 365, 13, activation["policy"])
    details = verify_pair(archive, cfg, activation, profile, registry, expected_imports, old, new)
    need(new["acceptance"] == printed, "Original raw acceptance differs from original job-log record")
    need(pin_of(archive.row("round_0001/verification.json")) == cfg["original_report"],
         "Original raw report differs from its already observed digest")
    for relative, exported in (
        ("acceptance_receipt.json","receipts/acceptance_receipt.json"),
        ("round_0001/verification.json","receipts/verification.json"),
        ("round_0001/source_receipt.json","receipts/source_receipt.json"),
        ("round_0001/verification_exit.json","receipts/verification_exit.json"),
        ("IMPORT_RESTORE.json","receipts/IMPORT_RESTORE.json"),
        ("IMPORT_COMPARE_AFTER.json","receipts/IMPORT_COMPARE_AFTER.json")):
        need(archive.read(relative) == archive.read("accepted_objects/" + exported),
             "Exported original receipt copy differs: " + relative)
    restored = archive.json("IMPORT_RESTORE.json")
    own = set(profile["source_modules"])
    need(restored.get("status") == "EXACT_AUTHENTIC_OLD_IMPORTS_RESTORED"
         and restored["original_manifest_sha256"] == activation["upstream"]["manifest"]["sha256"]
         and restored["original_source_fingerprint"] == old["report"]["source_tree_sha256"]
         and restored["toolchain"] == TOOLCHAIN
         and restored["required_modules"] == details["required_imports"]
         and restored["preserved_modules"] == sorted(old["modules"]),
         "Original authenticated-import receipt differs")
    need(restored["ledger"] == old["ledger"]
         and restored["ledger_sha256"] == digest(old["ledger_raw"])
         and restored["keys"] == {m:r["official_replay_key"] for m,r in old["modules"].items()}
         and restored["module_replay_scopes"] == {m:r["replay_scope"] for m,r in old["modules"].items()},
         "Original restoration key/ledger/scope binding differs")
    restored_rows = restored["files"]
    restored_names = {row["path"] for row in restored_rows}
    need(len(restored_names) == len(restored_rows), "Duplicate restored input")
    for row in restored_rows:
        name = row["path"]
        need(name in old["files"] and pin_of(row) == pin_of(old["files"][name])
             and row["mode"] == old["files"][name]["mode"],
             "Original restoration byte/mode binding differs")
    for module, row in old["modules"].items():
        need({row["olean"], *row["associated_files"]} <= restored_names,
             "Original restoration omitted a retained object")
    need("lean/.lake/kernel-replay-ok.json" in restored_names,
         "Original restoration omitted raw ledger")
    pre = archive.json("IMPORT_COMPARE_PREFLIGHT.json")
    post = archive.json("IMPORT_COMPARE_AFTER.json")
    for value, after in ((pre,False),(post,True)):
        need(value["status"] == "OLD_IMPORT_BYTES_MODES_AND_KEYS_UNCHANGED"
             and value["old_import_modules"] == 352 and value["old_ledger_entries"] == 244
             and value["after_official_verification"] is after,
             "Original old-import comparison did not pass")
    need(pre["new_ledger_modules"] == [] and post["new_ledger_modules"] == sorted(own),
         "Original ledger comparison additions differ")
    before_raw, after_raw = archive.read("ORIGINAL_ARTIFACT_BEFORE.json"), archive.read("ORIGINAL_ARTIFACT_AFTER.json")
    before, after = parse(before_raw), parse(after_raw)
    preservation = compare_original_inventory(archive, before, after)
    old_provider, old_run = before["github_artifact"], before["github_run"]
    old_artifact = activation["upstream"]["artifact"]
    need(old_provider["id"] == old_artifact["id"]
         and old_provider["size_in_bytes"] == old_artifact["bytes"]
         and old_provider["digest"] == old_artifact["github_digest"]
         and old_provider["workflow_run"]["id"] == old_artifact["run_id"]
         and old_provider["workflow_run"]["head_sha"] == activation["upstream"]["bootstrap"]
         and old_run["id"] == old_artifact["run_id"]
         and old_run["head_sha"] == activation["upstream"]["bootstrap"]
         and old_run["conclusion"] == "success" and old_run["run_attempt"] == 1,
         "Original retained Row129 artifact authority differs")
    need(before["compressed_zip_digest_independently_checked_by_this_controller"] is False,
         "Original download provenance was relabelled")
    bootstrap = archive.json("BOOTSTRAP.json")
    need(bootstrap["bootstrap"] == cfg["original_bootstrap"]
         and bootstrap["tree"] == cfg["original_bootstrap_tree"]
         and bootstrap["base"] == activation["source_equivalent_base"]
         and bootstrap["added_paths"] == sorted(activation["added_paths"])
         and bootstrap["ready_configuration_sha256"] == digest(expected_raw),
         "Original source/control bootstrap receipt differs")
    intent = archive.json("RUN_INTENT.json")
    need(intent["configuration_sha256"] == digest(expected_raw)
         and intent["official_verify_invocations_maximum"] == 1
         and intent["separate_full_build"] is False and intent["ready_value"] is True,
         "Original one-invocation intent differs")
    original_source = cfg["original_source_commit"]
    cache = process_receipt(archive, "processes/cache_only_preflight",
                            "lake_no_build_import_preflight", original_source, old["modules"], True)
    need(cache["command"][:3] == ["lake","--no-build","build"]
         and set(cache["command"][3:]) == set(details["required_imports"])
         and len(cache["command"][3:]) == 116, "Original no-build import preflight differs")
    official = process_receipt(archive, "processes/official_verify",
                               "official_verify", original_source, old["modules"], True)
    need(official == new["finish"] and official["timeout_seconds"] == 19800
         and official["command"][:5] ==
             ["python3","tools/verify.py","--changed",activation["source_equivalent_base"],"--report-json"]
         and len(official["command"]) == 6
         and official["command"][5].endswith("/round_0001/verification.json"),
         "Original official command/scope differs")
    need(archive.json("processes/official_verify/intent.json")["command"] == official["command"],
         "Original official intent differs")
    preserve = process_receipt(archive, "processes/preserve_accepted",
                               "preserve_accepted_objects", original_source, old["modules"], False)
    need(preserve["lean_limits"] is None and preserve["lean_processes"] == [],
         "Original data exporter observed a Lean process")
    complete = archive.json("COMPLETE.json")
    export_receipt = archive.json("accepted_objects_receipt.json")
    need(complete["status"] == "INCREMENTAL_CANONICAL_PASS_AND_OBJECTS_PRESERVED"
         and complete["profile"] == "row128" and complete["official_verify_invocations"] == 1
         and complete["separate_full_build"] is False
         and complete["new_source_modules"] == 13 and complete["new_endpoints"] == 10
         and complete["P196_resolved"] is False
         and complete["acceptance_sha256"] == archive.row("acceptance_receipt.json")["sha256"]
         and complete["accepted_export_receipt_sha256"] ==
             archive.row("accepted_objects_receipt.json")["sha256"],
         "Original completed gate/export receipt differs")
    need(export_receipt["status"] == "ACCEPTED_SOURCE_AND_IMPORT_OBJECTS_PRESERVED"
         and export_receipt["source_commit"] == original_source
         and export_receipt["source_tree"] == cfg["original_source_tree"]
         and export_receipt["manifest_path"] == "accepted_objects/FILE_MANIFEST.json"
         and {"bytes":export_receipt["manifest_bytes"],"sha256":export_receipt["manifest_sha256"]}
             == identity(new["manifest_raw"])
         and export_receipt["module_count"] == 365 and export_receipt["selected_own_modules"] == 13
         and export_receipt["file_count"] == new["manifest"]["file_count"]
         and export_receipt["total_bytes"] == new["manifest"]["total_bytes"]
         and export_receipt["new_build_or_replay"] is False and export_receipt["P196_resolved"] is False,
         "Original accepted-export identity/count differs")
    bundle = archive.read("round_0001/checked_source.bundle", maximum=4 << 20)
    bundle_receipt = archive.json("round_0001/bundle_receipt.json")
    need(pin_of(bundle_receipt) == identity(bundle)
         and bundle_receipt["prerequisite"] == activation["source_equivalent_base"]
         and bundle_receipt["head"] == original_source
         and bundle_receipt["remote_ref_write"] is False,
         "Original prepared source bundle binding differs")
    for forbidden in ("FAILURE.json","accepted_objects_failure.json"):
        need(forbidden not in archive.rows, "Original gate retained an unresolved failure")
    report = {"schema":"p196-row128-data-only-original-audit-v1",
        "status":"PASS_ACTUAL_ROW128_13_MODULES_10_ENDPOINTS_AND_365_EXPORT",
        "original_run":51740217666,"original_job":159949137304,"original_attempt":1,
        "original_bootstrap":cfg["original_bootstrap"],"original_source_commit":original_source,
        "original_source_tree":cfg["original_source_tree"],"original_artifact_id":17832842359,
        "original_archive":cfg["original_archive"],
        "original_report":cfg["original_report"],
        "original_acceptance":pin_of(archive.rows["acceptance_receipt.json"]),
        "original_export_manifest":identity(new["manifest_raw"]),
        "original_raw_ledger":identity(new["ledger_raw"]),
        "upstream_export_manifest":identity(old["manifest_raw"]),
        "upstream_raw_ledger":identity(old["ledger_raw"]),
        "actual_phases":new["report"]["phases"],
        "selected_modules":sorted(own),"selected_endpoints":details["endpoints"],
        "actual_new_modules":13,"actual_endpoint_count":10,
        "export_modules":365,"original_import_modules_unchanged":352,
        "old_raw_ledger_entries":244,"new_raw_ledger_entries":257,
        "required_old_import_count":116,"prior_selected_dependencies":6,
        "original_file_comparisons":details["original_files_compared"],
        "observed_Lean_process_limits":{"rss_bytes":8 << 30,"wall_seconds":1200},
        "stack_bytes":"UNATTESTED_IN_ORIGINAL_RECIPE",
        "archive_inventory":identity(inventory_raw),
        "original_download_preservation":preservation,
        "native_proof_processes":0,"extractor_network_requests":0,
        "original_connector_acquisitions":1,"hosted_same_artifact_downloads":1,
        "total_original_archive_transfers_after_hosted_read":2,
        "existing_connector_file_id":cfg["original_connector_file_id"],
        "source_or_object_writes_to_project":False,"ledger_updates_by_reader":False,
        "new_canonical_acceptance_created_by_reader":False,
        "main_publication":False,"P196_resolved":False,"full_checkB_claimed":False,
        "library_save_performed_by_reader":False,
        "scope":"Audit of the already completed original row128 gate and its original export; no proof or predicate is run.",
        "mode_scope":"ZIP modes are retained separately. Original Lake modes are checked through two original manifests and the original restoration/postcomparison receipts.",
        "source_bundle_decoded_or_imported":False,
        "nested_archives_opened_or_executed":False}
    selected = {name:archive.read(member) for name,member in RAW_EMISSIONS.items()}
    selected.update({
        "AUDIT_REPORT.json":json_bytes(report),
        "SOURCE_OBJECT_IDENTITIES.json":json_bytes({"schema":"p196-row128-source-object-audit-v1",
            "modules":details["module_rows"],"new_modules":13,"unchanged_modules":352,
            "complete_export":365,"original_replay_keys_recomputed_from_object_trace_bytes":True}),
        "ORIGINAL_PROCESS_AUDIT.json":json_bytes({"schema":"p196-row128-original-process-audit-v1",
            "cache_preflight":cache,"official_verify":official,"preservation":preserve,
            "recorded_invocations":1,"reader_native_invocations":0,
            "original_352_bytes_modes_keys_unchanged":True,"recorded_phases":new["report"]["phases"]}),
        "ARCHIVE_AND_PRESERVATION_SUMMARY.json":json_bytes({
            "inventory":identity(inventory_raw),"regular_files":inventory["regular_files"],
            "uncompressed_bytes":inventory["total_uncompressed_bytes"],
            "current_export_files":new["manifest"]["file_count"],
            "upstream_export_files":old["manifest"]["file_count"],
            "original_before":identity(before_raw),"original_after":identity(after_raw),
            "original_retained_tree":preservation}),
        "original/checked_source.bundle.json":json_bytes({"encoding":"base64",
            **identity(bundle),"base64":base64.b64encode(bundle).decode("ascii"),
            "source_bundle_executed_or_imported":False}),
        "provider/run.json":provider_run_raw,"provider/artifact.json":provider_artifact_raw})
    need(len(RAW_EMISSIONS) == 26 and len(selected) == EMITTED_FILE_COUNT == 33
         and set(selected) == set(RAW_EMISSIONS) | set(DERIVED_EMISSIONS),
         "Exact emitted evidence inventory differs")
    need(sum(len(raw) for raw in selected.values()) <= MAX_EMITTED_BYTES,
         "Total emitted original metadata exceeds frozen bound")
    archive.finish()
    for name,raw in selected.items():
        raw.decode("utf-8")
        save(output, name, raw)
    save(output, "retained_inventory/ORIGINAL_ARTIFACT_BEFORE.json", before_raw)
    save(output, "retained_inventory/ORIGINAL_ARTIFACT_AFTER.json", after_raw)
    emit_files(selected)
    return 0

if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        record = {"status":"DATA_ONLY_VALIDATION_FAILED","error_type":type(exc).__name__,
                  "error":str(exc),"native_proof_processes":0,"traceback":traceback.format_exc()}
        if len(sys.argv) == 6:
            root = Path(sys.argv[5])
            root.mkdir(parents=True, exist_ok=True)
            failure = root / "FAILURE.json"
            if not failure.exists():
                with failure.open("xb") as stream:
                    stream.write(json_bytes(record))
                    stream.flush()
                    os.fsync(stream.fileno())
        print("P196_EVIDENCE_JSON " + json.dumps({"kind":"failure",**record},separators=(",",":")),flush=True)
        raise
