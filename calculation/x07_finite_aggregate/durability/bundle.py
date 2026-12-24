"""Content-addressed durable proof packages; no theorem verification or ledger edits."""
from __future__ import annotations
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import zipfile

SHA = re.compile(r"[0-9a-f]{64}")
PARTS = ("accepted-base.zip", "accepted-base-verification.zip", "proofs.zip")
OUTPUTS = frozenset((*PARTS, "report.json"))

def require(value, message):
    if not value:
        raise ValueError(message)

def canonical(value):
    return (json.dumps(value, sort_keys=True, indent=2, ensure_ascii=True) + "\n").encode()

def sha_bytes(value):
    return hashlib.sha256(value).hexdigest()

def sha_file(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def parse_json(value):
    def pairs(rows):
        result = {}
        for key, item in rows:
            require(key not in result, "Duplicate JSON key")
            result[key] = item
        return result
    def constant(_):
        raise ValueError("Non-finite JSON value")
    return json.loads(value, object_pairs_hook=pairs, parse_constant=constant)

def safe_name(name):
    path = PurePosixPath(name)
    require(isinstance(name, str) and name and not path.is_absolute()
            and path.as_posix() == name and ".." not in path.parts
            and "\\" not in name and "\x00" not in name,
            "Unsafe or noncanonical package path")
    return path

def zip_members(path, max_bytes=4_000_000_000):
    result, seen, total = {}, set(), 0
    with zipfile.ZipFile(path) as archive:
        for member in archive.infolist():
            safe_name(member.filename.rstrip("/"))
            normalized = member.filename.rstrip("/")
            require(normalized not in seen, "Duplicate archive member")
            seen.add(normalized)
            require(stat.S_IFMT(member.external_attr >> 16) in
                    (0, stat.S_IFREG, stat.S_IFDIR), "Archive symlink or special file")
            require(not member.flag_bits & 1, "Encrypted archive member")
            if member.is_dir():
                continue
            total += member.file_size
            require(total <= max_bytes, "Excessive uncompressed archive size")
            with archive.open(member) as stream:
                digest = hashlib.file_digest(stream, "sha256").hexdigest()
            result[member.filename] = {"sha256": digest, "bytes": member.file_size}
    return result

def validate_native_base(base_zip, verification_zip, base, native):
    require(sha_file(base_zip) == base["zip_sha256"], "Accepted-base ZIP changed")
    require(sha_file(verification_zip) == base["report_zip_sha256"],
            "Accepted-base verification ZIP changed")
    members = zip_members(base_zip)
    reports = zip_members(verification_zip)
    expected = {
        "manifest.json": native["manifest_sha256"],
        "verification.json": base["verification_sha256"],
        native["ledger_member"]: native["ledger_sha256"],
        native["binding_member"]: native["binding_sha256"],
    }
    require(all(SHA.fullmatch(value or "") for value in expected.values()),
            "Native accepted-base pins are incomplete")
    for name, digest in expected.items():
        require(members.get(name, {}).get("sha256") == digest,
                "Native accepted-base member changed: " + name)
    require(reports.get(native["report_member"], {}).get("sha256")
            == base["verification_sha256"], "Original report ZIP/member mismatch")
    with zipfile.ZipFile(base_zip) as archive:
        manifest = parse_json(archive.read("manifest.json"))
        report = parse_json(archive.read("verification.json"))
        binding = parse_json(archive.read(native["binding_member"]))
    for key in ("source_commit", "run_id", "run_attempt"):
        require(str(manifest.get(key)) == str(base[key]), "Base manifest origin mismatch")
    require(manifest.get("gate_status") == "passed"
            and manifest.get("report_sha256") == base["verification_sha256"]
            and manifest.get("source_closure_complete") is True
            and manifest.get("object_closure_complete") is True,
            "Accepted-base manifest is incomplete")
    require(report.get("status") == "passed"
            and report.get("source_commit") == base["source_commit"], "Base report did not pass")
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        require(report.get("phases", {}).get(phase, {}).get("status") == "passed",
                "Base report has an incomplete phase")
    require(binding.get("status") == "EXACT_OFFICIAL_LEDGER_COPY"
            and binding.get("entries_created_or_modified") is False
            and binding.get("ledger_sha256") == native["ledger_sha256"]
            and binding.get("report_sha256") == base["verification_sha256"]
            and binding.get("source_commit") == base["source_commit"]
            and str(binding.get("run_id")) == str(base["run_id"]),
            "Native ledger binding does not describe the unchanged original ledger")
    # Preserve all three files as opaque evidence. Never parse a native ledger as
    # authority for a new leaf, aggregate, or independently reconstructed key.
    return members, reports

class Builder:
    def __init__(self, base_zip, verification_zip, base, native):
        self.archives = {"accepted-base.zip": Path(base_zip),
                         "accepted-base-verification.zip": Path(verification_zip)}
        base_members, report_members = validate_native_base(base_zip, verification_zip, base, native)
        self.available, self.files, self.new = {}, {}, {}
        for archive, members in (("accepted-base.zip", base_members),
                                 ("accepted-base-verification.zip", report_members)):
            for member, row in sorted(members.items()):
                location = {"archive": archive, "member": member}
                self.available.setdefault(row["sha256"], {**row, "storage": location})
                prefix = "accepted-base" if archive == "accepted-base.zip" else "accepted-base-verification"
                self.files[prefix + "/" + member] = {**row, "storage": location}

    def add(self, logical, path, expected=None):
        safe_name(logical)
        path = Path(path)
        require(path.is_file() and not path.is_symlink(), "Missing or symbolic input file")
        digest = sha_file(path)
        require(expected is None or digest == expected, "Input differs from its accepted digest")
        size = path.stat().st_size
        if digest in self.available:
            row = self.available[digest]
            require(row["bytes"] == size, "Digest/size inconsistency")
        else:
            row = {"sha256": digest, "bytes": size,
                   "storage": {"archive": "proofs.zip", "member": "blobs/sha256/" + digest}}
            self.available[digest] = row
            self.new[digest] = path
        require(logical not in self.files or self.files[logical] == row,
                "Logical package path conflicts")
        self.files[logical] = dict(row)

    def add_tree(self, logical, path, expected=None):
        safe_name(logical)
        path = Path(path)
        require(path.is_dir() and not path.is_symlink(), "Missing evidence directory")
        expected_by_path = None
        if expected is not None:
            expected_by_path = {row["path"]: row for row in expected}
            require(len(expected_by_path) == len(expected), "Repeated evidence snapshot path")
        seen = set()
        for child in sorted(path.rglob("*")):
            require(not child.is_symlink(), "Symbolic evidence path")
            if child.is_file():
                relative = child.relative_to(path).as_posix()
                seen.add(relative)
                pin = expected_by_path.get(relative) if expected_by_path is not None else None
                if expected_by_path is not None:
                    require(pin is not None and child.stat().st_size == pin["bytes"],
                            "Evidence file set/size differs from validated snapshot")
                self.add(logical + "/" + relative, child, pin["sha256"] if pin is not None else None)
        if expected_by_path is not None:
            require(seen == set(expected_by_path), "Evidence file set differs from validated snapshot")

    def write(self, destination, scope, closure, evidence, max_archive_bytes=90_000_000):
        destination = Path(destination)
        destination.mkdir(parents=True, exist_ok=True)
        require(not destination.is_symlink(), "Symbolic package output")
        require(all(p.name in OUTPUTS or p.name in {x + ".partial" for x in OUTPUTS}
                    for p in destination.iterdir()), "Output directory contains unrelated files")
        manifest = {"schema": 1, "scope": scope, "closure": closure,
                    "evidence": evidence, "files": dict(sorted(self.files.items())),
                    "native_ledger_policy": "Opaque unchanged original evidence; never installed or extended",
                    "closure_scope": "Complete P196 source/object import closure; pinned Lean toolchain remains external"}
        encoded = canonical(manifest)
        for name, source in self.archives.items():
            target = destination / name
            if not target.is_file() or sha_file(target) != sha_file(source):
                temporary = target.with_suffix(target.suffix + ".partial")
                shutil.copyfile(source, temporary)
                require(sha_file(temporary) == sha_file(source), "Original archive changed while copying")
                temporary.replace(target)
        temporary = destination / "proofs.zip.partial"
        with zipfile.ZipFile(temporary, "w", compression=zipfile.ZIP_DEFLATED,
                             compresslevel=9, allowZip64=True) as archive:
            def info(name):
                item = zipfile.ZipInfo(name, (1980, 1, 1, 0, 0, 0))
                item.compress_type = zipfile.ZIP_DEFLATED
                item.external_attr = (stat.S_IFREG | 0o644) << 16
                return item
            archive.writestr(info("manifest.json"), encoded, compress_type=zipfile.ZIP_DEFLATED,
                             compresslevel=9)
            for digest, source in sorted(self.new.items()):
                current = hashlib.sha256()
                with source.open("rb") as reader, archive.open(info("blobs/sha256/" + digest), "w") as writer:
                    while block := reader.read(1024 * 1024):
                        current.update(block)
                        writer.write(block)
                require(current.hexdigest() == digest, "Input changed during package creation")
        temporary.replace(destination / "proofs.zip")
        parts = {}
        for name in PARTS:
            path = destination / name
            require(path.stat().st_size <= max_archive_bytes, "Archive exceeds reviewed publication size cap")
            parts[name] = {"sha256": sha_file(path), "bytes": path.stat().st_size}
        report = {"schema": 1, "status": "passed", "scope": scope,
                  "manifest_sha256": sha_bytes(encoded), "archives": parts,
                  "logical_files": len(self.files), "new_unique_blobs": len(self.new),
                  "ledger_entries_created_or_modified": False,
                  "lean_processes_started": 0,
                  "scope_note": "Durable packaging of pre-existing accepted evidence; no new theorem verification"}
        (destination / "report.json").write_bytes(canonical(report))
        verify(destination, expected_source=scope["aggregate_source_commit"])
        return report

def verify(directory, *, expected_source):
    directory = Path(directory)
    require(directory.is_dir() and not directory.is_symlink(), "Missing package directory")
    require({p.name for p in directory.iterdir()} == OUTPUTS, "Unexpected or missing publication file")
    for path in directory.iterdir():
        require(path.is_file() and not path.is_symlink(), "Unsafe publication file")
    report = parse_json((directory / "report.json").read_bytes())
    require(report.get("schema") == 1 and report.get("status") == "passed"
            and report.get("ledger_entries_created_or_modified") is False
            and report.get("lean_processes_started") == 0, "Invalid packaging receipt")
    require(report.get("scope", {}).get("aggregate_source_commit") == expected_source,
            "Package source differs from the externally pinned source")
    require(set(report.get("archives", {})) == set(PARTS), "Missing or extra package archive")
    indices = {}
    for name in PARTS:
        pin = report["archives"][name]
        path = directory / name
        require(SHA.fullmatch(pin.get("sha256", "")) and sha_file(path) == pin["sha256"]
                and path.stat().st_size == pin["bytes"], "Publication archive changed")
        indices[name] = zip_members(path)
    with zipfile.ZipFile(directory / "proofs.zip") as archive:
        encoded = archive.read("manifest.json")
    require(sha_bytes(encoded) == report.get("manifest_sha256"), "Package manifest changed")
    manifest = parse_json(encoded)
    require(manifest.get("scope") == report["scope"], "Report/manifest scope differs")
    files = manifest.get("files", {})
    require(files and len(files) == report.get("logical_files"), "Incomplete file index")
    used = {"manifest.json"}
    for logical, row in files.items():
        safe_name(logical)
        location = row.get("storage", {})
        name, member = location.get("archive"), location.get("member")
        require(name in PARTS and isinstance(member, str), "Unknown blob storage")
        require(indices[name].get(member) == {"sha256": row.get("sha256"), "bytes": row.get("bytes")},
                "Stored blob does not match logical file")
        if name == "proofs.zip":
            require(member == "blobs/sha256/" + row["sha256"], "Noncanonical new blob name")
            used.add(member)
    require(set(indices["proofs.zip"]) == used, "Unused or missing proof blob")
    require(len(used) - 1 == report.get("new_unique_blobs"), "Deduplication count mismatch")
    closure = manifest.get("closure", [])
    names = {row["module"] for row in closure}
    require(len(names) == len(closure) and names, "Duplicate or empty closure")
    for row in closure:
        require(all(item in names for item in row["imports"]), "Incomplete P196 dependency closure")
        for kind in ("source", "object"):
            logical = row[kind + "_path"]
            require(files.get(logical, {}).get("sha256") == row[kind + "_sha256"],
                    "Closure source/object is absent or changed")
        trace = row.get("trace_path")
        require((trace is None) == (row.get("trace_sha256") is None), "Missing trace metadata")
        if trace is not None:
            require(files.get(trace, {}).get("sha256") == row["trace_sha256"], "Closure trace changed")
    scope = manifest["scope"]
    bindings = {
        "evidence/aggregate/summary.json": "aggregate_summary_sha256",
        "evidence/aggregate/prepare/receipt.json": "aggregate_preparation_sha256",
        "evidence/aggregate/prepare/finite_intake.json": "historical_intake_sha256",
        "configuration/aggregate-manifest.json": "aggregate_manifest_sha256",
        "configuration/durability-policy.json": "durability_policy_sha256",
    }
    for logical, key in bindings.items():
        require(files.get(logical, {}).get("sha256") == scope.get(key), "Acceptance evidence binding changed")
    receipts = manifest.get("evidence", {}).get("receipts", [])
    require(scope.get("historical_leaf_modules") == 61 and scope.get("historical_common_modules") == 2
            and scope.get("historical_receipt_copies") == 77
            and len(scope.get("fresh_aggregate_modules", [])) == 4,
            "Durable proof scope is incomplete")
    require(len(receipts) == 81 and len({row["receipt_path"] for row in receipts}) == 81,
            "Original module receipt inventory is incomplete")
    require(sum(row["kind"] == "historical" for row in receipts) == 77
            and sum(row["kind"] == "fresh_aggregate" for row in receipts) == 4,
            "Wrong historical/fresh receipt inventory")
    for row in receipts:
        require(files.get(row["receipt_path"], {}).get("sha256") == row["receipt_sha256"],
                "Original module receipt is absent or changed")
    validate_native_base(directory / "accepted-base.zip", directory / "accepted-base-verification.zip",
                         scope["accepted_base"], scope["native_evidence"])
    return report, manifest

def materialize(directory, destination, *, expected_source):
    """Export logical files into a new directory; never install a replay ledger."""
    _, manifest = verify(directory, expected_source=expected_source)
    destination = Path(destination)
    require(not destination.exists(), "Recovery destination already exists")
    destination.mkdir(parents=True)
    archives = {name: zipfile.ZipFile(Path(directory) / name) for name in PARTS}
    try:
        for logical, row in manifest["files"].items():
            target = destination.joinpath(*safe_name(logical).parts)
            target.parent.mkdir(parents=True, exist_ok=True)
            storage = row["storage"]
            with archives[storage["archive"]].open(storage["member"]) as source, target.open("xb") as output:
                shutil.copyfileobj(source, output)
            require(sha_file(target) == row["sha256"], "Recovered logical file differs")
    finally:
        for archive in archives.values():
            archive.close()
    return manifest
