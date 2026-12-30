#!/usr/bin/env python3
"""Byte-only restoration of nine existing providers. No network or proof tools."""
import base64
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import struct
import sys
import zipfile
import zlib

ROOT = Path("/workspace/library-files/p196-root94-extra-provider-recovery-5c8c105226cc")
INDEX = {"bytes": 70724, "sha256": "27632acacf9c0982e033b8874a504b49fc07556e3016425812e69f904f6a66f2",
         "git_blob": "bca56895017b331712f4820667154c6a73520bb0"}

def check(ok, why):
    if not ok:
        raise ValueError(why)

def norm(p):
    return {"bytes": p["bytes"], "sha256": p["sha256"], "git_blob": p.get("git_blob", p.get("blob"))}

def pin(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}

def verify(data, expected, label):
    actual = pin(data)
    check(all(v is None or actual[k] == v for k, v in norm(expected).items()), label + ": pin mismatch")
    return actual

def same(a, b):
    return norm(a) == norm(b)

def safe_path(path):
    path = Path(os.path.abspath(path))
    for p in (path, *path.parents):
        check(not p.is_symlink(), "Symlink forbidden: " + str(p))
    return path

def safe_relative(name):
    check(isinstance(name, str) and name and "\\" not in name, "Invalid relative path")
    p = PurePosixPath(name)
    check(not p.is_absolute() and ".." not in p.parts, "Unsafe relative path: " + name)
    return p

def read_file(path):
    path = safe_path(path)
    check(path.is_file() and stat.S_ISREG(path.stat().st_mode), "Missing regular file: " + str(path))
    return path.read_bytes()

def verify_file(path, expected, label):
    path = safe_path(path)
    check(path.is_file() and stat.S_ISREG(path.stat().st_mode), label + ": missing regular file")
    size = path.stat().st_size
    check(size == expected["bytes"], label + ": size")
    h = hashlib.sha256()
    g = hashlib.sha1(b"blob " + str(size).encode() + b"\0")
    with path.open("rb") as f:
        for part in iter(lambda: f.read(1024 * 1024), b""):
            h.update(part)
            g.update(part)
    actual = {"bytes": size, "sha256": h.hexdigest(), "git_blob": g.hexdigest()}
    check(all(v is None or actual[k] == v for k, v in norm(expected).items()), label + ": file pin")
    return actual

def decode64(data):
    return base64.b64decode(data.translate(None, b" \t\r\n\v\f"), validate=True)

def inflate(data, wbits, size, label):
    z = zlib.decompressobj(wbits)
    raw = z.decompress(data, size + 1)
    check(len(raw) <= size and not z.unconsumed_tail, label + ": inflated size")
    raw += z.flush()
    check(z.eof and not z.unused_data and len(raw) == size, label + ": compressed stream boundary")
    return raw

def serial(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode("utf-8")

class SparseZip:
    """Unprovided raw ZIP ranges are errors; the complete archive is not claimed."""
    def __init__(self, descriptor, selected, blob):
        self.size = descriptor["archive"]["bytes"]
        self.parts = []
        for p in selected:
            check(p == descriptor["parts"][p["index"]], "Raw-part descriptor mismatch")
            raw = decode64(blob(p["encoded"]))
            verify(raw, p["raw"], "Root88 raw part")
            self.parts.append((p["raw_offset"], raw))
        self.parts.sort(key=lambda x: x[0])
        for (s, b), (t, _) in zip(self.parts, self.parts[1:]):
            check(s + len(b) <= t, "Overlapping raw chunks")
        endstart, tail = self.parts[-1]
        check(endstart + len(tail) == self.size, "Missing final ZIP chunk")
        at = tail.rfind(b"PK\x05\x06")
        check(at >= 0 and len(tail) - at >= 22, "ZIP end record absent")
        _, disk, cddisk, diskcount, count, length, offset, comment = struct.unpack("<4s4H2IH", tail[at:at+22])
        check(disk == cddisk == 0 and diskcount == count == descriptor["member_count"], "ZIP disk/count")
        check(endstart + at + 22 + comment == self.size and offset + length == endstart + at, "ZIP end bounds")
        directory = self.read(offset, length)
        self.entries = {}
        cursor = 0
        while cursor < len(directory):
            check(cursor + 46 <= len(directory), "Central header truncated")
            f = struct.unpack("<4s6H3I5H2I", directory[cursor:cursor+46])
            check(f[0] == b"PK\x01\x02", "Central signature")
            n, x, c = f[10:13]
            end = cursor + 46 + n + x + c
            check(end <= len(directory), "Central name truncated")
            name = directory[cursor+46:cursor+46+n].decode("utf-8")
            safe_relative(name)
            check(name not in self.entries and not (f[3] & 1) and not stat.S_ISLNK(f[15] >> 16),
                  "Duplicate, encrypted, or symlink ZIP entry")
            self.entries[name] = (f[3], f[4], f[7], f[8], f[9], f[16])
            cursor = end
        check(cursor == len(directory) and len(self.entries) == count, "Central-directory count")

    def read(self, offset, size):
        check(0 <= offset <= self.size and 0 <= size <= self.size-offset, "Sparse range bounds")
        out = []
        while size:
            match = next(((s, b) for s, b in self.parts if s <= offset < s+len(b)), None)
            check(match is not None, "Unprovided ZIP chunk at " + str(offset))
            start, raw = match
            take = min(size, start+len(raw)-offset)
            out.append(raw[offset-start:offset-start+take])
            offset += take
            size -= take
        return b"".join(out)

    def member(self, name, expected):
        check(name in self.entries, "Missing ZIP member")
        flag, method, crc, compressed, size, offset = self.entries[name]
        check(flag == 0 and size == expected["bytes"], "ZIP member flags/size")
        f = struct.unpack("<4s5H3I2H", self.read(offset, 30))
        check(f[0] == b"PK\x03\x04" and (f[2],f[3],f[6],f[7],f[8]) == (flag,method,crc,compressed,size),
              "Local/central header mismatch")
        n, x = f[9:11]
        check(self.read(offset+30, n).decode("utf-8") == name, "Local member name")
        data = self.read(offset+30+n+x, compressed)
        check(method in (0,8), "Unsupported ZIP compression")
        raw = inflate(data, -15, size, name) if method == 8 else data
        check(zlib.crc32(raw) & 0xffffffff == crc, "ZIP member CRC")
        verify(raw, expected, name)
        return raw

def main():
    index_bytes = read_file(ROOT / "input/priority9_index.json")
    verify(index_bytes, INDEX, "Priority9 index")
    index = json.loads(index_bytes)
    check(index["destination"] == str(ROOT) and index["status"] == "PREPARED_NOT_EXECUTED", "Index destination/status")
    check(index["additional_provider_count"] == 9 and index["result_provider_count"] == 129, "Index scope")
    cache = {}
    for item in index["required_physical_inputs"]:
        p = norm(item["pin"])
        check(item["path"] == "input/blobs/" + p["git_blob"] + ".txt", "Input naming")
        data = read_file(ROOT.joinpath(*safe_relative(item["path"]).parts))
        verify(data, p, item["path"])
        check(p["git_blob"] not in cache, "Duplicate physical input")
        cache[p["git_blob"]] = data

    def blob(p):
        key = norm(p)["git_blob"]
        check(key in cache, "Unlisted physical input: " + str(key))
        verify(cache[key], p, key)
        return cache[key]

    def metadata(name):
        return json.loads(blob(index["metadata"][name]))

    base, current = metadata("base140"), metadata("current120_report")
    rows = base["providers"]
    check(current["status"] == "RESTORED_EXACT120" and len(current["records"]) == 120, "Existing120 scope")
    old, portable = {}, {}
    for r in current["records"]:
        m = r["module"]
        check(m not in old and m in rows, "Existing120 module duplicate/unknown")
        original = rows[m]
        check(same(original["source"], r["original_source"]) and same(original["object"], r["original_object"]),
              "Existing120 source/object join: " + m)
        check(original["imports"] == r["imports"], "Existing120 imports: " + m)
        sp, op = r["source"]["restored_path"], r["object"]["restored_path"]
        verify_file(sp, original["source"], m + " existing source")
        verify_file(op, original["object"], m + " existing object")
        old[m] = r
        portable[m] = {"module": m, "imports": original["imports"],
                       "source": dict(norm(original["source"]), path=sp),
                       "object": dict(norm(original["object"]), path=op),
                       "original_provider_record_key": m, "location_origin": "existing120_report"}

    visited, active, order = set(), set(), []
    def visit(m):
        check(m not in active, "Provider cycle")
        if m in visited:
            return
        check(m in rows, "Missing provider: " + m)
        active.add(m)
        for dep in rows[m]["imports"]:
            if dep.startswith("P196."):
                visit(dep)
        active.remove(m)
        visited.add(m)
        order.append(m)
    visit("P196.Direct196Overflow.BSixteenThirteenTripleReturn")
    check(len(visited) == 129 and visited == set(index["closure_modules"]), "Exact129 closure")
    extra = {r["module"] for r in index["providers"]}
    check(len(extra) == 9 and extra == visited - set(old), "Priority9 set difference")

    planned, evidence = {}, []
    def plan(name, data):
        safe_relative(name)
        check(isinstance(data, bytes), "Output type")
        check(name not in planned or planned[name] == data, "Output collision")
        planned[name] = data
    def retain(data, expected, origin, role, original_path=None):
        p = verify(data, expected, "Retained evidence " + role)
        name = "evidence/" + p["git_blob"] + ".bin"
        plan(name, data)
        evidence.append({"origin": origin, "role": role, "path": str(ROOT / name),
                         "pin": p, "original_path": original_path})
        return str(ROOT / name)

    dd, di = metadata("D_descriptor"), metadata("D_index")
    check(same(dd["acceptance_index"], index["metadata"]["D_index"]), "D acceptance-index binding")
    drow = next(r for r in index["providers"] if r["module"].endswith("BSixteenThirteenTripleReturn"))
    accepted = [a for a in di["accepted"] if a["module"] == drow["module"]]
    check(len(accepted) == 1, "D acceptance selection")
    accepted = accepted[0]
    check(same(accepted["record"]["source"], drow["source"]) and
          same(accepted["record"]["object"], drow["object"]), "D accepted tuple")
    check(len(accepted["actions"]) == 4 and
          all(a["exit_code"] == 0 and not a.get("wall_timeout", False) for a in accepted["actions"]),
          "D original four actions")
    dzip = decode64(b"".join(blob(p) for p in dd["parts"]))
    verify(dzip, dd["archive"], "Complete D archive")
    d_raw, d_checked = None, 0
    with zipfile.ZipFile(io.BytesIO(dzip)) as archive:
        names = archive.namelist()
        check(len(names) == len(set(names)), "D duplicate ZIP names")
        listed = set()
        for f in di["files"]:
            name = f["path"]
            safe_relative(name)
            check(name in names and name not in listed, "D missing/duplicate indexed member")
            info = archive.getinfo(name)
            check(not stat.S_ISLNK(info.external_attr >> 16) and not (info.flag_bits & 1), "D ZIP member kind")
            listed.add(name)
            data = archive.read(info)
            verify(data, f, "D member " + name)
            d_checked += 1
            if same(f, drow["object"]):
                check(d_raw is None, "Duplicate D object index")
                d_raw = data
            if not name.endswith(".olean"):
                retain(data, f, "D_original_archive", name, f.get("original_path"))
        d_unlisted = sorted(set(names) - listed)
    check(d_raw is not None, "D accepted object absent")
    retain(blob(index["metadata"]["D_index"]), index["metadata"]["D_index"],
           "D_original_acceptance_index", "acceptance_index.json")

    rd, rm, ri = metadata("Root88_descriptor"), metadata("Root88_manifest"), metadata("Root88_index")
    spec = index["root88_sparse"]
    check(same(rd["archive"], spec["archive"]), "Root88 archive binding")
    sparse = SparseZip(rd, spec["selected_parts"], blob)
    r1530 = [r for r in ri["rows"] if r["module"] == spec["original_native_index_row"]]
    check(len(r1530) == 1 and r1530[0]["all_actions"] == 4 and
          r1530[0]["acceptance_kind"] == "FOUR_NEW_PASSED_ACTIONS", "1530 original acceptance")
    actions1530 = [a for a in ri["actions"] if a["module"] == r1530[0]["module"]]
    check(len(actions1530) == 4 and all(a["exit_code"] == 0 for a in actions1530), "1530 original four actions")
    object1530 = None
    for item in spec["selected_members"]:
        matches = [m for m in rm["members"] if m["archive_path"] == item["member"] and same(m, item["pin"])]
        check(len(matches) == 1, "Root88 manifest member join")
        data = sparse.member(item["member"], item["pin"])
        if item["role"] == "object":
            object1530 = data
        else:
            retain(data, item["pin"], "1530_original_Root88_archive", item["role"], item["original_path"])
            if item["role"].endswith(".json"):
                receipt = json.loads(data)
                check(receipt.get("exit_code") == 0 and not receipt.get("wall_timeout", False),
                      "1530 original receipt not passed")
    check(object1530 is not None, "1530 object absent")
    retain(blob(index["metadata"]["Root88_index"]), index["metadata"]["Root88_index"],
           "Root88_original_acceptance_index", "acceptance_index.json")

    restored = []
    for record in index["providers"]:
        module = record["module"]
        original = rows[module]
        check(same(original["source"], record["source"]) and same(original["object"], record["object"]) and
              original["imports"] == record["imports"], "Literal base140 tuple: " + module)
        source = blob(record["source"])
        actual_imports = [m for m in re.findall(r"^import[ \t]+([A-Za-z0-9_.]+)", source.decode("utf-8"), re.MULTILINE)
                          if m.startswith("P196.")]
        check(actual_imports == [m for m in record["imports"] if m.startswith("P196.")], "Source imports: " + module)
        t = record["object_transport"]
        kind = t["kind"]
        origin = {"kind": kind}
        if "catalog" in t:
            catalogue = json.loads(blob(t["catalog"]))
            original_transports = [q for q in catalogue["objects"] if q["module"] == module]
            check(len(original_transports) == 1 and same(original_transports[0]["source"], record["source"]) and
                  same(original_transports[0]["raw_object"], record["object"]), "Historical catalogue tuple")
        if "authority" in t:
            authority = json.loads(blob(t["authority"]))
            check(authority["module"] == module and same(authority["source"], record["source"]) and
                  same(authority["raw_object"], record["object"]), "Historical transport authority")
        if kind == "gzip_base64":
            raw = inflate(decode64(blob(t["physical"])), 31, record["object"]["bytes"], module)
            origin["physical"] = t["physical"]
        elif kind == "zlib_base64_json":
            packet = json.loads(blob(t["physical"]))
            check(packet["schema"] == "p196.native-olean-transport.v1" and packet["module"] == module and
                  packet["role"] == "object" and packet["compression"] == "zlib" and packet["encoding"] == "base64",
                  "Historical JSON schema")
            check(same(packet["source"], record["source"]) and same(packet["raw"], record["object"]),
                  "Historical JSON source/object")
            encoded = packet["payload"].encode("ascii")
            verify(encoded, t["encoded"], "Historical encoded payload")
            check(same(packet["encoded"], t["encoded"]) and same(packet["compressed"], t["compressed"]),
                  "Historical JSON compressed metadata")
            compressed = decode64(encoded)
            verify(compressed, t["compressed"], "Historical compressed payload")
            raw = inflate(compressed, 15, record["object"]["bytes"], module)
            origin["physical"] = t["physical"]
        elif kind == "concatenated_base64":
            pieces, offset = [], 0
            for part in t["parts"]:
                check(part["offset"] == offset, "Encoded-part offset mismatch")
                data = blob(part["pin"])
                pieces.append(data)
                offset += len(data)
            encoded = b"".join(pieces)
            verify(encoded, t["encoded_whole"], "Combined encoded object")
            raw = decode64(encoded)
            origin.update({"parts": [p["pin"] for p in t["parts"]], "encoded_whole": t["encoded_whole"]})
        elif kind == "existing_local_original335_zip":
            verify_file(t["archive_path"], t["archive"], "Already-local Original335 ZIP")
            matching, raw = [], None
            with zipfile.ZipFile(safe_path(t["archive_path"])) as archive:
                for member in archive.infolist():
                    if PurePosixPath(member.filename).name != t["candidate_basename"] or member.file_size != record["object"]["bytes"]:
                        continue
                    safe_relative(member.filename)
                    check(not stat.S_ISLNK(member.external_attr >> 16) and not (member.flag_bits & 1), "Original335 member kind")
                    candidate = archive.read(member)
                    if same(pin(candidate), record["object"]):
                        matching.append(member.filename)
                        if raw is None:
                            raw = candidate
            check(raw is not None and matching, "Exact Agent107 object absent from existing Original335 ZIP")
            origin.update({"archive_path": t["archive_path"], "archive": t["archive"],
                           "observed_matching_members": sorted(matching)})
        elif kind == "root88_sparse_zip":
            check(same(r1530[0]["source"], record["source"]) and same(r1530[0]["object"], record["object"]),
                  "1530 accepted source/object binding")
            raw = object1530
            origin.update({"descriptor": index["metadata"]["Root88_descriptor"],
                           "selected_part_indices": [p["index"] for p in spec["selected_parts"]],
                           "whole_archive_newly_verified": False})
        elif kind == "complete_accepted_zip":
            check(t["role"] == "D", "Unexpected accepted archive")
            raw = d_raw
            origin.update({"descriptor": index["metadata"]["D_descriptor"], "archive": dd["archive"],
                           "member": t["member"]["path"]})
        else:
            raise ValueError("Unknown transport kind: " + kind)
        verify(raw, record["object"], module + " decoded object")
        sr = "stage/sources/" + module.replace(".", "/") + ".lean"
        ob = "stage/lib/" + module.replace(".", "/") + ".olean"
        plan(sr, source)
        plan(ob, raw)
        sp, op = str(ROOT / sr), str(ROOT / ob)
        restored.append({"module": module, "imports": record["imports"],
                         "source": dict(record["source"], restored_path=sp),
                         "object": dict(record["object"], restored_path=op),
                         "original_provider_record_key": module, "transport_origin": origin})
        portable[module] = {"module": module, "imports": record["imports"],
                            "source": dict(record["source"], path=sp), "object": dict(record["object"], path=op),
                            "original_provider_record_key": module, "location_origin": "priority9_restore"}

    check(len(restored) == 9 and len(portable) == 129 and set(portable) == visited, "Final provider count")
    check(any(e["origin"] == "D_original_archive" and e["role"] == "stage/accepted.json" for e in evidence),
          "D original registry absent from archive")
    check(any(e["origin"] == "D_original_archive" and same(e["pin"], accepted["original_outcome"]) for e in evidence),
          "D original outcome absent from archive")
    check({"outcome", "registry"}.issubset({e["role"] for e in evidence if e["origin"] == "1530_original_Root88_archive"}),
          "1530 original outcome/registry missing")
    inventory = {"schema": "p196.portable-existing-provider-locations.v1", "status": "RESTORED_EXISTING_ACCEPTED_BYTES",
                 "provider_count": 129, "original_authority": index["metadata"]["base140"], "restoration_index": INDEX,
                 "original_records_and_qualifications_unchanged": True, "topological_order": order,
                 "providers": {m: portable[m] for m in order},
                 "new_compilations": 0, "new_replays": 0, "new_admissions": 0}
    plan("portable129.json", serial(inventory))
    report = {"schema": "p196.priority9.restore-report.v1", "status": "RESTORED_PRIORITY9_EXACT_BYTES",
              "index": INDEX, "verified_existing120": len(old), "restored_provider_count": len(restored),
              "resulting_provider_count": len(portable), "physical_inputs_verified": len(cache), "records": restored,
              "original_authority": index["metadata"]["base140"], "historical_fourth_gate_imputed": False,
              "canonical_adoption_imputed": False, "new_compilations": 0, "new_replays": 0, "new_admissions": 0,
              "new_target_native_actions": 0, "native_evidence": evidence,
              "D_archive": {"descriptor": index["metadata"]["D_descriptor"], "whole_archive_verified": True,
                            "indexed_members_verified": d_checked, "unlisted_members": d_unlisted},
              "Root88": {"descriptor": index["metadata"]["Root88_descriptor"],
                         "verified_selected_parts": [p["index"] for p in spec["selected_parts"]],
                         "verified_selected_members": len(spec["selected_members"]),
                         "whole_archive_assembled": False, "whole_archive_newly_verified": False},
              "portable_inventory": {"path": str(ROOT / "portable129.json"), "pin": pin(planned["portable129.json"])},
              "qualification": "Only existing accepted bytes restored. No new target acceptance, proof replay, or upgrade of historical gates."}
    plan("restoration_report.json", serial(report))

    # All decoding, pin checks, and evidence joins precede any output write.
    for relative, data in planned.items():
        path = safe_path(ROOT.joinpath(*safe_relative(relative).parts))
        if path.exists():
            verify_file(path, pin(data), "Existing owned output")
    written, reused = 0, 0
    for relative, data in planned.items():
        path = safe_path(ROOT.joinpath(*safe_relative(relative).parts))
        if path.exists():
            reused += 1
            continue
        path.parent.mkdir(parents=True, exist_ok=True)
        safe_path(path.parent)
        flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_NOFOLLOW", 0)
        with os.fdopen(os.open(path, flags, 0o644), "wb") as stream:
            stream.write(data)
        written += 1
    for relative, data in planned.items():
        verify_file(ROOT.joinpath(*safe_relative(relative).parts), pin(data), "Restored owned output")
    print(json.dumps({"status": report["status"], "restored_provider_count": 9, "provider_count": 129,
                      "written_files": written, "already_exact_files": reused,
                      "report": {"path": str(ROOT / "restoration_report.json"), "pin": pin(planned["restoration_report.json"])},
                      "portable_inventory": report["portable_inventory"],
                      "new_compilations": 0, "new_replays": 0, "new_admissions": 0}, indent=2))

if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        print(json.dumps({"status": "RESTORE_FAILED", "error": str(error),
                          "new_compilations": 0, "new_replays": 0, "new_admissions": 0}), file=sys.stderr)
        raise
