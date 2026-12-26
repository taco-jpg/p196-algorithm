#!/usr/bin/env python3
"""Read-only original-archive collection. No native, subprocess, network or refs."""
import argparse
import hashlib
import json
import re
import stat
import sys
import zipfile
from pathlib import Path, PurePosixPath


def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def whole_file_pin(path):
    n = path.stat().st_size
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(n).encode() + b"\0")
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b""):
            sha.update(chunk)
            git.update(chunk)
    return {"bytes": n, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}


def imports(source):
    # Remove nested Lean block comments and line comments before literal imports.
    out = []
    depth = 0
    i = 0
    while i < len(source):
        if source.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and source.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            if source[i] == "\n":
                out.append("\n")
            i += 1
        elif source.startswith("--", i):
            j = source.find("\n", i)
            i = len(source) if j < 0 else j
        else:
            out.append(source[i])
            i += 1
    if depth:
        raise ValueError("Unclosed Lean comment in saved source")
    result = []
    for line in "".join(out).splitlines():
        if re.match(r"^\s*import\s+", line):
            result.extend(line.strip().split()[1:])
    return result


def collect(workspace):
    root = workspace / "original_artifacts/actual_suffix15_original_full"
    archive = workspace / "original_artifacts/P196_ActualPairedSuffix15_52005758547_Original.zip"
    extraction = workspace / "recovery/ACTUAL20_SUFFIX15_ORIGINAL_EXTRACTION.json"
    authorities = workspace / "research_cache/suffix15_prefix2_review/authorities"
    archive_pin = whole_file_pin(archive)
    if archive_pin["bytes"] != 111059718 or archive_pin["sha256"] != "95e83fd72057669fad09c62ce79792e9a257e51d93bb5cf4dbef1fcbefa75331":
        raise ValueError("Existing original ZIP pin differs")
    members = {}
    with zipfile.ZipFile(archive) as z:
        entries = z.infolist()
        for info in entries:
            name = info.filename
            p = PurePosixPath(name)
            if (not name or p.is_absolute() or ".." in p.parts or "\\" in name
                    or name in members or info.is_dir()
                    or stat.S_ISLNK(info.external_attr >> 16)):
                raise ValueError("Unsafe, duplicate or non-file ZIP path: " + name)
            local = root / name
            if local.is_symlink() or not local.resolve().is_relative_to(root.resolve()):
                raise ValueError("Unsafe extracted path: " + name)
            raw = z.read(info)  # Reads complete member and checks original ZIP CRC.
            zipped = pin(raw)
            actual = whole_file_pin(local)
            if zipped != actual or len(raw) != info.file_size:
                raise ValueError("ZIP and extracted original differ: " + name)
            members[name] = {"zip": zipped, "extracted": actual,
                             "zip_crc32": info.CRC, "compressed_bytes": info.compress_size,
                             "zip_external_attr": info.external_attr, "crc_verified_by_full_read": True}
    actual_names = sorted(p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file())
    if sorted(members) != actual_names or len(members) != 640:
        raise ValueError("Whole original extraction membership differs")

    texts = {}
    aliases = {}

    def add(alias, raw):
        pp = pin(raw)
        text = raw.decode("utf-8")
        old = texts.get(pp["git_blob"])
        if old is not None and old["content"] != text:
            raise ValueError("Text identity collision")
        texts[pp["git_blob"]] = {**pp, "content": text}
        aliases[alias] = pp["git_blob"]

    selected = {
        "ORIGINAL_FILE_INVENTORY.json", "prepare-result.json", "job-outcomes.json",
        "preflight/result.json", "preflight/control.json", "run/result.json", "run/control.json",
        "packet/control.json", "runtime-hydration.json", "runtime-provenance/export_receipt.json",
        "runtime-provenance/runtime_manifest.json", "runtime-provenance/job_outcomes.json",
        "frozen-inputs/payload_manifest.json", "packet/evidence/OLD62_COPY_RECEIPT.json",
        "packet/evidence/FROZEN_INPUT_VALIDATION.json",
        "packet/provenance/ACCEPTED_OLD57_INPUTS.json",
        "packet/provenance/ACCEPTED_LOCAL_PREFIX5.json",
        "packet/provenance/CURRENT_ELEVEN_ACCEPTED_API_BINDINGS.json",
        "packet/provenance/ROOT_INPUT_CHECKS.json", "packet/provenance/RUNTIME_AUTHORITY.json",
    }
    selected.update(n for n in members if n.startswith("frozen-inputs/") and n.endswith(".py"))
    control = json.loads((root / "packet/control.json").read_text())
    for i, module in enumerate(control["modules"][:3]):
        leaf = module["module"].split(".")[-1]
        prefix = "run/modules/" + f"{i:02d}-" + leaf + "/"
        selected.update(n for n in members if n.startswith(prefix))
        selected.update({"packet/" + module["source_path"], "packet/" + module["audit_path"],
                         "packet/" + module["metadata_path"], "run/" + module["source_path"]})
    for name in sorted(selected):
        if name not in members:
            raise ValueError("Required saved text is absent: " + name)
        add("original/" + name, (root / name).read_bytes())
    add("root/EXTRACTION_REPORT.json", extraction.read_bytes())
    for path in sorted(authorities.glob("*.json")):
        add("authority/" + path.name, path.read_bytes())

    sources = {}
    for module in control["old_order"] + control["new_order"]:
        name = "packet/work/" + module.replace(".", "/") + ".lean"
        raw = (root / name).read_bytes()
        sources[module] = {"path": name, "pin": pin(raw), "literal_imports": imports(raw.decode())}

    absence = {}
    for i, module in enumerate(control["modules"]):
        leaf = module["module"].split(".")[-1]
        for suffix in [".olean", ".trace"]:
            name = "run/work/" + module["module"].replace(".", "/") + suffix
            absence[name] = name in members
        prefix = "run/modules/" + f"{i:02d}-" + leaf + "/"
        for name in ["result.json", "evidence/compile.json", "evidence/replay.json", "evidence/audit.json"]:
            absence[prefix + name] = prefix + name in members

    return {
        "schema": "p196-independent-hosted-suffix15-prefix2-input-v1",
        "collection": {
            "method": "Read existing original ZIP once locally; fully read all 640 members for CRC/hash and compare extracted bytes",
            "python_version": sys.version.split()[0], "archive": archive_pin,
            "library_file_id": "libfile_17f4cb8453e48191a106188b481d3e8b", "library_version": 0,
            "original_provider_acquisitions_by_reviewer": 0,
            "original_provider_counters_from_root": {"zip_acquisitions": 1, "log_acquisitions": 0, "closed": True},
            "file_count": len(members), "uncompressed_bytes": sum(x["zip"]["bytes"] for x in members.values()),
            "all_members_crc_verified": True, "complete_extracted_membership_matches": True,
            "local_new_object_full_reads": 2,
            "runtime_executables_present_in_this_archive": False,
            "native_processes": 0, "network_requests": 0, "ref_actions": 0,
        },
        "observations": members, "text_aliases": aliases, "texts": texts,
        "source_imports": sources, "presence": absence,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("workspace", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    data = collect(args.workspace)
    raw = (json.dumps(data, ensure_ascii=False, indent=2) + "\n").encode()
    args.output.write_bytes(raw)
    print(json.dumps({"output": str(args.output), **pin(raw), "members": len(data["observations"]),
                      "raw_text_aliases": len(data["text_aliases"]), "distinct_raw_texts": len(data["texts"])}))
