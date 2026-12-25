"""Data custody only: exact original35 ZIP, three accepted objects, original incoming2."""
import hashlib
import os
import stat
import zipfile
from pathlib import Path, PurePosixPath
import restore_imports as original


def need(ok, message):
    original.need(ok, "Original242 materialization: " + message)


def empty_root(value):
    root = original.clean_root(value)
    need(not root.exists(), "Output root already exists")
    return root


def materialize(packet, pins, cache_root, evidence):
    """No native commands, proof replay, source generation, or ledger mutation."""
    packet = original.clean_root(packet)
    config = original.parse_json(original.pinned_file(
        packet, "PREREQUISITE_MATERIALIZATION.json", pins))
    future = original.parse_json(original.pinned_file(packet, "FUTURE_INPUTS.json", pins))
    custody = original.parse_json(original.pinned_file(packet, future["custody"]["file"], pins))
    carrier = future["original_carrier"]
    members = custody["receipts"]["ARCHIVE_MEMBER_BINDINGS.json"]
    need(len(members) == 695 and len(config["original_git_objects"]) == 3,
         "Exact original inventory differs")
    raw_root = empty_root(os.environ[carrier["local_extracted_env"]])
    pending_root = empty_root(os.environ["P196_K3_PREREQUISITE_PAYLOAD_ROOT"])
    incoming_root = empty_root(os.environ["P196_K3_INCOMING_PAYLOAD_ROOT"])
    roots = (raw_root, pending_root, incoming_root, original.clean_root(cache_root), packet)
    need(not any(a == b or a in b.parents or b in a.parents
                 for i, a in enumerate(roots) for b in roots[i + 1:]),
         "Original custody authorities overlap")
    for root in (raw_root, pending_root, incoming_root):
        original.mkdir(root)
    providers = {"original35": {"kind": "artifact", "repository": original.REPOSITORY,
        "artifact_id": carrier["artifact_id"], "sha256": carrier["sha256"],
        "bytes": carrier["bytes"], "format": "zip"}}
    resolver = original.Resolver({"repository": original.REPOSITORY, "providers": providers},
                                 Path(cache_root))
    record = {"schema": 1, "status": "materializing", "old_native_processes": 0,
              "ledger_writes": 0, "original35": [], "prerequisites": [], "incoming2": [],
              "provider_transfers": []}
    try:
        archive = resolver.materialize(providers["original35"])
        os.environ[carrier["local_archive_env"]] = str(archive)
        with zipfile.ZipFile(archive) as z:
            entries = z.infolist()
            need(len(entries) == 695 and len({x.filename for x in entries}) == 695
                 and {x.filename for x in entries} == set(members),
                 "Complete original35 member names differ")
            need(sum(x.file_size for x in entries) == sum(x["bytes"] for x in members.values()),
                 "Complete original expanded-byte bound differs")
            for entry in entries:
                name = original.relative(entry.filename)
                need(name == entry.filename == PurePosixPath(name).as_posix()
                     and not entry.is_dir()
                     and stat.S_IFMT(entry.external_attr >> 16) in (0, stat.S_IFREG),
                     "Unsafe or nonregular original member")
                spec = members[name]
                need(entry.file_size == spec["bytes"]
                     and stat.S_IMODE(entry.external_attr >> 16) == spec["mode"],
                     "Original member size/mode differs")
                dest = raw_root / name
                original.mkdir(dest.parent)
                h, count = hashlib.sha256(), 0
                with z.open(entry) as src, dest.open("xb") as out:
                    for block in iter(lambda: src.read(1048576), b""):
                        count += len(block)
                        need(count <= spec["bytes"], "Original member exceeds exact bound")
                        h.update(block)
                        out.write(block)
                need(count == spec["bytes"] and h.hexdigest() == spec["sha256"],
                     "Original member bytes differ")
                dest.chmod(spec["mode"])
                record["original35"].append({"path": name, **spec})
        for spec in config["packet_copies"]:
            raw = original.pinned_file(packet, spec["packet_file"], pins)
            need(len(raw) == spec["bytes"] and hashlib.sha256(raw).hexdigest() == spec["sha256"],
                 "Original prerequisite text differs")
            target = pending_root / original.relative(spec["file"])
            original.copy_exact(packet / spec["packet_file"], target, spec["sha256"], spec["bytes"])
            record["prerequisites"].append({"path": spec["file"], "sha256": spec["sha256"],
                                            "bytes": spec["bytes"], "mode": 0o444})
        for spec in config["original_git_objects"]:
            source = resolver.materialize(spec)
            target = pending_root / original.relative(spec["file"])
            original.copy_exact(source, target, spec["sha256"], spec["bytes"])
            record["prerequisites"].append({"path": spec["file"], "sha256": spec["sha256"],
                                            "bytes": spec["bytes"], "mode": 0o444,
                                            "original_mode": spec["original_filesystem_mode"]})
        added = original.parse_json(original.pinned_file(
            packet, "incoming_authority/ADDED_ORIGINAL_INPUTS.json", pins))
        need(len(added["imports"]) == 2, "Original incoming2 scope differs")
        for row in added["imports"]:
            old = row["object"]
            provider = {"kind": "repository_file", "repository": old["repository"],
                        **{k: old[k] for k in ("commit", "path", "git_blob", "sha256", "bytes")}}
            source = resolver.materialize(provider)
            target = incoming_root / original.relative(old["path"])
            original.copy_exact(source, target, old["sha256"], old["bytes"])
            record["incoming2"].append({"module": row["module"], "provider": provider,
                "path": str(target), "installed_mode": 0o444,
                "original_filesystem_mode": old["original_filesystem_mode"]})
        record["provider_transfers"] = resolver.downloads
        record["status"] = "passed"
        return record
    except Exception as error:
        record.update(status="failed", error_type=type(error).__name__, error=str(error))
        record["provider_transfers"] = resolver.downloads
        raise
    finally:
        original.write_json(evidence, record)
        resolver.close()
