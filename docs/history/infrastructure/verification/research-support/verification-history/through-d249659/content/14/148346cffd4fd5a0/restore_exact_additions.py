#!/usr/bin/env python3
"""Restore selected, already accepted source/object bytes. No Lean process is run."""
import argparse, base64, hashlib, json, os, re, stat, zipfile, zlib
from pathlib import Path, PurePosixPath

def pin(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def exact(data, expected, label):
    got = pin(data)
    require(got["bytes"] == expected["bytes"], label + ": byte count")
    require(got["sha256"] == expected["sha256"], label + ": SHA256")
    wanted = expected.get("git_blob", expected.get("blob"))
    if wanted is not None:
        require(got["git_blob"] == wanted, label + ": Git blob identity")
    return got

def read_blob(root, expected, label):
    sha = expected.get("git_blob", expected.get("blob"))
    path = root / "blobs" / sha
    require(path.is_file() and not path.is_symlink(), label + ": missing owned blob")
    data = path.read_bytes()
    exact(data, expected, label)
    return data

def write_exact(root, relative, data, expected):
    path = root / relative
    require(not path.is_symlink(), "refuse symlink output " + str(path))
    path.parent.mkdir(parents=True, exist_ok=True)
    for ancestor in (path.parent, *path.parent.parents):
        if ancestor == root.parent:
            break
        require(not ancestor.is_symlink(), "refuse symlink parent " + str(ancestor))
    exact(data, expected, "prepared output " + relative)
    if path.exists():
        require(path.is_file(), "existing non-file output")
        exact(path.read_bytes(), expected, "existing output " + relative)
        require(path.read_bytes() == data, "existing output exact bytes differ")
        return {"path": str(path), "pin": pin(data), "written": False}
    with path.open("xb") as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())
    exact(path.read_bytes(), expected, "written output " + relative)
    return {"path": str(path), "pin": pin(data), "written": True}

def open_archive(root, desc):
    path = root / "archives" / desc["file_name"]
    require(path.is_file() and not path.is_symlink(), "missing exact archive " + str(path))
    raw = path.read_bytes()
    exact(raw, desc, "archive " + desc["file_name"])
    archive = zipfile.ZipFile(path)
    infos = archive.infolist()
    require(len(infos) == desc["member_count"], "archive member count")
    require(len({item.filename for item in infos}) == len(infos), "duplicate archive members")
    require(sum(item.file_size for item in infos) <= 512 * 1024 * 1024,
            "archive declared uncompressed bound")
    for item in infos:
        name = PurePosixPath(item.filename)
        require(not name.is_absolute() and ".." not in name.parts and "\\" not in item.filename,
                "unsafe archive member")
        require(not stat.S_ISLNK(item.external_attr >> 16), "archive symlink")
        require(not (item.flag_bits & 1), "encrypted archive member")
    require(archive.testzip() is None, "archive CRC failure")
    return archive, {"path": str(path), "identity": pin(raw), "members": len(infos),
                     "all_members_crc": "PASS",
                     "library_file_id": desc["library_file_id"],
                     "file_id": desc["file_id"], "version": desc["version"]}

def decode_packet(root, module, entry):
    route, row = entry["route"], entry["original_row"]
    source = read_blob(root, route["source_blob"], "source " + module)
    packet_bytes = read_blob(root, route["carrier"], "physical carrier " + module)
    packet = json.loads(packet_bytes)
    require(packet["schema"] == "p196.native-olean-transport.v1", "carrier schema")
    require(packet["module"] == module and packet["role"] == "object", "carrier module/role")
    require(packet["compression"] == "zlib" and packet["encoding"] == "base64", "carrier codec")
    for key, selected in [("source", row["source"]), ("raw", row["object"])]:
        recorded = packet[key]
        require(recorded["bytes"] == selected["bytes"] and
                recorded["sha256"] == selected["sha256"] and
                recorded["blob"] == selected["git_blob"], "carrier selected tuple " + key)
    exact(source, row["source"], "selected source " + module)
    encoded = packet["payload"].encode("ascii")
    exact(encoded, packet["encoded"], "encoded layer " + module)
    compressed = base64.b64decode(encoded, validate=True)
    exact(compressed, packet["compressed"], "compressed layer " + module)
    expected_size = row["object"]["bytes"]
    require(0 < expected_size <= 16 * 1024 * 1024, "raw object bound")
    decoder = zlib.decompressobj()
    raw = decoder.decompress(compressed, expected_size + 1)
    require(decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail,
            "zlib stream termination")
    exact(raw, row["object"], "raw layer " + module)
    return source, raw, {"physical_carrier": pin(packet_bytes),
                         "encoded": pin(encoded), "compressed": pin(compressed),
                         "raw": pin(raw)}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--group", choices=("both", "71110"), default="both")
    args = parser.parse_args()
    root = args.root.absolute()
    require(root.is_dir() and not root.is_symlink(), "owned root missing")
    manifest_path = root / "restoration_manifest.json"
    manifest_bytes = manifest_path.read_bytes()
    exact(manifest_bytes, {"bytes": 18419, "sha256": "158520c8e4f523ebdaa1da61d6fb7fca67cb139de7491d6f6928a23b1b06e88a", "git_blob": "321b26f7fa31ca211ff0fc9b81750fae9f39bf73"}, "owned restoration manifest")
    manifest = json.loads(manifest_bytes)
    require(manifest["schema"] == "p196.root125.next-independent.exact-additions.v1",
            "manifest schema")
    plan = json.loads(read_blob(root, manifest["source_plan"], "frozen132 source plan"))
    second = json.loads(read_blob(root, manifest["second_plan"], "frozen125 source plan"))
    require(len(plan["providers"]) == 132 and len(second["providers"]) == 125,
            "original provider counts")
    require(plan["pending_provider_count"] == second["pending_provider_count"] == 0,
            "unexpected pending source-plan provider")
    selected = manifest["groups"][args.group]
    require(len(selected) == (8 if args.group == "both" else 1), "selected count")
    require(len(set(selected)) == len(selected), "duplicate selected module")
    for module in selected:
        require(re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", module) is not None, "module spelling")
        require(manifest["records"][module]["original_row"] == plan["providers"][module],
                "original full source-plan row differs")
    first = "P196.Actual196FourteenSourceEighteenOneGrowing"
    for key in ("source", "object"):
        a, b = plan["providers"][first][key], second["providers"][first][key]
        require(all(a[k] == b[k] for k in ("bytes", "sha256", "git_blob")),
                "71110 shared exact tuple")
    require(plan["providers"][first]["imports"] == second["providers"][first]["imports"],
            "71110 shared imports")
    archive_handles, archive_records = {}, {}
    try:
        for name in sorted({manifest["records"][m]["route"]["archive"] for m in selected
                            if manifest["records"][m]["route"]["kind"] == "zip_members"}):
            archive_handles[name], archive_records[name] = open_archive(root, manifest["archives"][name])
        prepared = []
        for module in selected:
            entry = manifest["records"][module]
            row, route = entry["original_row"], entry["route"]
            if route["kind"] == "zip_members":
                archive = archive_handles[route["archive"]]
                for key in ("source_member", "object_member"):
                    require(route[key] in archive.namelist(), "missing named original archive member")
                source, raw = archive.read(route["source_member"]), archive.read(route["object_member"])
                custody = dict(route)
            else:
                require(route["kind"] == "zlib_base64_json", "unknown route")
                source, raw, custody = decode_packet(root, module, entry)
            exact(source, row["source"], "source " + module)
            exact(raw, row["object"], "object " + module)
            prepared.append((module, row, source, raw, custody))
        # No destination pair is written until all selected inputs/layers have verified.
        output = root / "restored"
        output.mkdir(exist_ok=True)
        require(not output.is_symlink(), "restoration root symlink")
        rows = []
        for module, row, source, raw, custody in prepared:
            relative = module.replace(".", "/")
            source_result = write_exact(output, "sources/" + relative + ".lean", source, row["source"])
            object_result = write_exact(output, "lib/" + relative + ".olean", raw, row["object"])
            rows.append({"module": module, "original_row": row,
                         "source": source_result, "object": object_result, "custody": custody})
        report = {"schema": "p196.root125.next-independent.actual-byte-restoration.v1",
                  "status": "RESTORED_EXACT_SELECTED_PAIRS", "group": args.group,
                  "manifest": pin(manifest_bytes), "source_plan": manifest["source_plan"],
                  "second_plan": manifest["second_plan"], "archives": archive_records,
                  "pair_count": len(rows), "rows": rows,
                  "historical_authority": "Original source-plan rows are preserved literally. This receipt grants no new proof acceptance or gate credit.",
                  "native_actions": 0, "accepted_provider_rebuilds": 0,
                  "accepted_provider_replays": 0}
        data = (json.dumps(report, indent=2, ensure_ascii=False) + "\n").encode()
        report_path = output / ("restoration_" + args.group + ".json")
        if report_path.exists():
            require(report_path.read_bytes() == data, "do not replace an existing restoration receipt")
        else:
            report_path.write_bytes(data)
        print(json.dumps({"report": str(report_path), "identity": pin(data),
                          "pair_count": len(rows), "native_actions": 0}))
    finally:
        for archive in archive_handles.values():
            archive.close()

if __name__ == "__main__":
    main()
