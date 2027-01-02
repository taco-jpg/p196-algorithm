#!/usr/bin/env python3
"""Acquire only the two selected new WidthOne products, retaining complete original ZIPs."""
from pathlib import Path, PurePosixPath
import argparse
import base64
import copy
import hashlib
import importlib.util
import json
import os
import re
import signal
import stat
import struct
import sys
import time
import urllib.error
import urllib.request
import zipfile

PACKAGE = Path(__file__).resolve().parent
LEGACY_PIN = {"bytes":43564,"sha256":"7977e6a47f4b8c0d55ea924840dda63b14f5afb6328103ed27910b186ef9574e","git_blob":"958524473d3e71fc201797ec59848b6bc91696e6"}
SELECTION_PIN = {"bytes":40945,"sha256":"9cb60e29f4bff46d0158589c0a3c675fee1e9f15de988a695c611af32f68846f","git_blob":"03dfafdb849e1d921f44094bb72c5aaf94eb5ecd"}
WORKFLOW_TEMPLATE = "name: Width-one complete product custody\non:\n  push:\n    branches: [organization/physical-reorganization-checkpoint-35]\n    paths:\n      - '.github/public-p196-width-one-product-custody/**'\n      - '.github/workflows/public-p196-width-one-product-custody.yml'\npermissions:\n  contents: read\n  actions: read\nconcurrency:\n  group: p196-width-one-product-custody-${{ github.ref }}\n  cancel-in-progress: false\njobs:\n  custody:\n    runs-on: ubuntu-24.04\n    timeout-minutes: 20\n    steps:\n      - name: Check out exact custody controls\n        uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262\n        with:\n          ref: ${{ github.sha }}\n          fetch-depth: 1\n          persist-credentials: false\n          sparse-checkout-cone-mode: false\n          sparse-checkout: |\n            /.github/public-p196-width-one-product-custody/\n            /.github/workflows/public-p196-width-one-product-custody.yml\n      - name: Test and acquire only the two new selected products once\n        env:\n          P196_RECOVERY_TOKEN: ${{ github.token }}\n          P196_RECOVERY_ROOT_SHA256: '__ROOT_SHA256__'\n        run: |\n          set -eu\n          printf '%s  %s\\n' '__DRIVER_SHA256__' '.github/public-p196-width-one-product-custody/custody_width_one.py' | sha256sum --check --strict\n          printf '%s  %s\\n' \"$P196_RECOVERY_ROOT_SHA256\" '.github/public-p196-width-one-product-custody/ROOT.json' | sha256sum --check --strict\n          python3 -I -B .github/public-p196-width-one-product-custody/custody_width_one.py --root-sha256 \"$P196_RECOVERY_ROOT_SHA256\" --out \"$RUNNER_TEMP/p196-width-one-product-custody\"\n      - name: Retain complete custody evidence on every outcome\n        if: always()\n        uses: actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02\n        with:\n          name: p196-width-one-custody-${{ github.run_id }}-${{ github.run_attempt }}\n          path: ${{ runner.temp }}/p196-width-one-product-custody\n          if-no-files-found: warn\n          include-hidden-files: true\n          compression-level: 6\n          overwrite: false\n          retention-days: 30\n"
STATIC_NAMES = {"public_common.py","recover_common04.py","selection.json","test_recover_common04.py",
                "width-one-selection.json","custody_width_one.py","test_custody_width_one.py"}
ROOT_KEYS = {"schema","author","action","repository","branch","base","base_providers","controls",
             "selection","source_review","independent_review","counter_observation","expected_run_number",
             "expected_attempt","archive_grants","historical_requests","native_acceptance","source_changes","main_changes"}

def load_legacy():
    p = PACKAGE/"recover_common04.py"
    if p.is_symlink() or not stat.S_ISREG(p.lstat().st_mode) or p.stat().st_size != LEGACY_PIN["bytes"]:
        raise ValueError("Exact ordinary retained transport source")
    raw = p.read_bytes()
    identity = {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
                "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if identity != LEGACY_PIN:
        raise ValueError("Literal retained transport identity")
    spec = importlib.util.spec_from_file_location("width_one_retained_transport",p)
    value = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(value)
    return value

D = load_legacy()
C = D.C
equal = D.equal

def artifact_profile(selection, role):
    C.need(role in ("evidence","objects"),"Only two selected new artifact roles")
    value = copy.deepcopy(selection)
    value["original"]["artifact"] = copy.deepcopy(selection["artifacts"][role])
    value["bounds"] = {"metadata_bytes":selection["limits"]["metadata_bytes"],
                       "socket_seconds":selection["limits"]["socket_seconds"]}
    value["role"] = role
    return value

def validate_run(value, selection):
    want = selection["original"]
    for key,expected in {"id":want["run"],"run_number":want["run_number"],"run_attempt":want["attempt"],
                         "head_sha":want["head"],"head_branch":want["branch"],"path":want["workflow"],
                         "workflow_id":want["workflow_id"],"status":"completed","conclusion":"success"}.items():
        equal(value.get(key),expected,"Exact successful producer run "+key)
    equal(value.get("repository",{}).get("full_name"),selection["repository"],"Producer repository")
    equal(value.get("head_commit",{}).get("id"),want["head"],"Producer head")
    equal(value.get("head_commit",{}).get("tree_id"),want["tree"],"Producer native tree")
    return True

def validate_job(value, selection):
    want = selection["original"]
    for key,expected in {"id":want["job"],"run_id":want["run"],"run_attempt":want["attempt"],
                         "head_sha":want["head"],"head_branch":want["branch"],"name":want["job_name"],
                         "status":"completed","conclusion":"success"}.items():
        equal(value.get(key),expected,"Exact successful producer job "+key)
    equal(value.get("run_url"),D.API+"/repos/"+selection["repository"]+"/actions/runs/"+str(want["run"]),
          "Producer job run URL")
    C.need(type(value.get("steps")) is list,"Whole producer step list")
    equal([{k:x[k] for k in ("name","number","status","conclusion")} for x in value["steps"]],
          want["expected_steps"],"All original successful job steps")
    return True

class Acquisition(D.Acquisition):
    def event(self, name, detail):
        self.state["events"].append({"index":len(self.state["events"]),"event":name,"detail":detail,"time":C.now()})
        self.save()
        emit_line("P196_WIDTH_ONE_CUSTODY_NETWORK_EVENT "+json.dumps(
            {"role":self.selection["role"],"event":name,"detail":detail,"journal":C.file_pin(self.journal)},
            sort_keys=True,separators=(",",":")))

    def metadata(self, role):
        original = self.selection["original"]
        routes = {"run":"/repos/"+self.selection["repository"]+"/actions/runs/"+str(original["run"]),
                  "job":"/repos/"+self.selection["repository"]+"/actions/jobs/"+str(original["job"]),
                  "artifact":"/repos/"+self.selection["repository"]+"/actions/artifacts/"+str(original["artifact"]["id"])}
        C.need(role in routes and role not in self.state["metadata"] and len(self.state["metadata"]) < 3,
               "Exactly three metadata requests per independently selected product")
        self.state["metadata"][role] = {"route":routes[role],"status":"INTENT"}
        self.event("METADATA_INTENT",{"role":role,"route":routes[role]})
        try:
            with self.open_once(self.api_request(routes[role])) as response:
                C.need(response.code == 200,"Metadata HTTP200 only")
                identity = D.stream_response(response,self.directory/(role+"-metadata.json"),
                                             self.selection["bounds"]["metadata_bytes"])
            value = C.strict((self.directory/(role+"-metadata.json")).read_bytes())
            {"run":validate_run,"job":validate_job,"artifact":D.validate_artifact}[role](value,self.selection)
            self.state["metadata"][role].update(status="COMPLETE_VALIDATED",identity=identity)
            self.event("METADATA_COMPLETE",{"role":role,"identity":identity})
            return value
        except BaseException as error:
            self.state["metadata"][role]["status"] = "FAILED_OR_UNCERTAIN"
            self.state["status"] = "FAILED_OR_UNCERTAIN"
            self.event("METADATA_FAILED",{"role":role,"type":type(error).__name__})
            raise


def zip_layout(raw, archive, infos):
    """Check every physical ZIP record, not only zipfile's last central directory."""
    def need_range(at, n):
        C.need(type(at) is int and type(n) is int and at >= 0 and n >= 0 and at+n <= len(raw),
               "Complete bounded ZIP structure")
    def u16(at):
        need_range(at,2)
        return struct.unpack_from("<H",raw,at)[0]
    def u32(at):
        need_range(at,4)
        return struct.unpack_from("<I",raw,at)[0]
    def u64(at):
        need_range(at,8)
        return struct.unpack_from("<Q",raw,at)[0]
    C.need(len(raw) >= 22 and raw[-22:-18] == b"PK\x05\x06" and archive.comment == b"",
           "Single final ZIP EOCD, no comment or trailing bytes")
    eocd = len(raw)-22
    C.need(u16(eocd+4) == u16(eocd+6) == 0 and u16(eocd+20) == 0,"Single-disk exact ZIP")
    cursor = archive.start_dir
    central = cursor
    for info in infos:
        need_range(cursor,46)
        C.need(raw[cursor:cursor+4] == b"PK\x01\x02","Complete central file header")
        n,x,c = u16(cursor+28),u16(cursor+30),u16(cursor+32)
        need_range(cursor+46,n+x+c)
        name = raw[cursor+46:cursor+46+n].decode("utf-8")
        C.need(name == info.filename and u16(cursor+8) == info.flag_bits
               and u16(cursor+10) == info.compress_type and u32(cursor+16) == info.CRC,
               "Exact central member spelling, flags, method and CRC")
        C.need(u16(cursor+34) == 0,"No member on another disk")
        cursor += 46+n+x+c
    central_end = cursor
    if cursor != eocd:
        C.need(raw[cursor:cursor+4] == b"PK\x06\x06","Only exact ZIP64 end records")
        need_range(cursor,56)
        C.need(u64(cursor+4) == 44 and u32(cursor+16) == u32(cursor+20) == 0,
               "Bounded single-disk ZIP64 end")
        C.need(u64(cursor+24) == u64(cursor+32) == len(infos)
               and u64(cursor+40) == central_end-central and u64(cursor+48) == central,
               "Whole ZIP64 central domain")
        cursor += 56
        C.need(raw[cursor:cursor+4] == b"PK\x06\x07" and u32(cursor+4) == 0
               and u64(cursor+8) == central_end and u32(cursor+16) == 1,"Exact ZIP64 locator")
        cursor += 20
    C.need(cursor == eocd,"No unaccounted bytes after central directory")
    C.need(u16(eocd+8) == u16(eocd+10) == min(len(infos),65535)
           and u32(eocd+12) in (central_end-central,0xffffffff)
           and u32(eocd+16) in (central,0xffffffff),"EOCD matches complete actual central directory")
    cursor = 0
    for info in sorted(infos,key=lambda x:x.header_offset):
        C.need(info.header_offset == cursor,"No prefix, gap, overlap or hidden local member")
        need_range(cursor,30)
        C.need(raw[cursor:cursor+4] == b"PK\x03\x04","Complete local member header")
        flags,method = u16(cursor+6),u16(cursor+8)
        C.need(flags == info.flag_bits and method == info.compress_type and flags & ~0x080e == 0,
               "Exact supported local flags and method")
        n,x = u16(cursor+26),u16(cursor+28)
        need_range(cursor+30,n+x)
        C.need(raw[cursor+30:cursor+30+n].decode("utf-8") == info.filename,"Exact local/central filename")
        crc,compressed,size = u32(cursor+14),u32(cursor+18),u32(cursor+22)
        extra = raw[cursor+30+n:cursor+30+n+x]
        extras = {}
        pos = 0
        while pos < len(extra):
            C.need(pos+4 <= len(extra),"Complete ZIP extra header")
            tag,count = struct.unpack_from("<HH",extra,pos)
            C.need(pos+4+count <= len(extra) and tag not in extras,"Complete unique ZIP extra field")
            extras[tag] = extra[pos+4:pos+4+count]
            pos += 4+count
        z = extras.get(1,b"")
        zp = 0
        for label,value in (("size",size),("compressed",compressed)):
            if value == 0xffffffff:
                C.need(zp+8 <= len(z),"Required local ZIP64 length")
                actual = struct.unpack_from("<Q",z,zp)[0]
                zp += 8
                if label == "size":
                    size = actual
                else:
                    compressed = actual
        start = cursor+30+n+x
        end = start+info.compress_size
        need_range(start,info.compress_size)
        if flags & 8:
            C.need(crc in (0,info.CRC) and size in (0,info.file_size)
                   and compressed in (0,info.compress_size),"Exact streaming local declarations")
            cursor = end
            signed = raw[cursor:cursor+4] == b"PK\x07\x08"
            if signed:
                cursor += 4
            C.need(u32(cursor) == info.CRC,"Exact data descriptor CRC")
            cursor += 4
            wide = bool(zp)
            if wide:
                C.need(u64(cursor) == info.compress_size and u64(cursor+8) == info.file_size,"Exact ZIP64 descriptor")
                cursor += 16
            else:
                C.need(u32(cursor) == info.compress_size and u32(cursor+4) == info.file_size,"Exact ZIP descriptor")
                cursor += 8
        else:
            C.need(crc == info.CRC and size == info.file_size and compressed == info.compress_size,
                   "Exact local member lengths and CRC")
            cursor = end
    C.need(cursor == central,"All physical local records end exactly at the central directory")
    return {"single_archive":True,"trailing_bytes":0,"hidden_local_members":0,"prefix_bytes":0}

def preflight_members(infos, role, selection):
    limit = selection["limits"]
    C.need(role in ("evidence","objects") and 0 < len(infos) <= limit["archive_members"],
           "Only the complete bounded selected member domain")
    seen,regular,directories = set(),{},[]
    diagnostic_bytes = total = 0
    for info in infos:
        member_limit = limit["diagnostic_member_bytes"] if role == "evidence" else limit["object_member_bytes"]
        name = D.safe_member(info,member_limit)
        logical = name.rstrip("/")
        C.need(logical not in seen,"No duplicate file or directory member")
        seen.add(logical)
        if role == "evidence":
            C.need(name.startswith("p196-width-one-evidence/") or name in
                   ("p196-width-one-runtime/","p196-width-one-runtime/diagnostic-census.json"),
                   "Exact complete evidence upload roots")
            if name == "p196-width-one-runtime/diagnostic-census.json":
                C.need(info.file_size <= limit["census_bytes"],"Diagnostic census preflight bound")
            else:
                diagnostic_bytes += info.file_size
                C.need(diagnostic_bytes <= limit["diagnostic_total_bytes"],
                       "Complete evidence aggregate before any member stream")
        else:
            C.need(name == "manifest.json" or name.startswith("payload/"),"Exact retained object upload roots")
        total += info.file_size
        C.need(total <= (limit["diagnostic_total_bytes"]+limit["census_bytes"] if role == "evidence"
                         else limit["object_total_bytes"]),"Separate complete original aggregate bounds")
        if info.is_dir():
            directories.append(logical)
        else:
            regular[name] = info
            C.need(len(regular) <= (limit["diagnostic_files"] if role == "evidence" else limit["object_files"]),
                   "Complete bounded file count")
    for name in seen:
        for parent in PurePosixPath(name).parents:
            C.need(str(parent) not in regular,"No ordinary file used as a directory")
    return regular,sorted(directories),total

def inspect_product(path, role, selection):
    want = selection["artifacts"][role]
    before = C.file_pin(path,want["bytes"])
    C.need(before["bytes"] == want["bytes"] and before["sha256"] == want["sha256"],"Exact new ZIP bytes")
    raw = path.read_bytes()
    equal(C.pin(raw),before,"Complete exact ZIP before layout parsing")
    files,details = {},[]
    with zipfile.ZipFile(path) as archive:
        infos = archive.infolist()
        regular,directories,total = preflight_members(infos,role,selection)
        layout = zip_layout(raw,archive,infos)
        for info in infos:
            sha = hashlib.sha256()
            git = hashlib.sha1(b"blob "+str(info.file_size).encode()+b"\0")
            amount = 0
            with archive.open(info) as stream:
                while True:
                    block = stream.read(1048576)
                    if not block:
                        break
                    amount += len(block)
                    C.need(amount <= info.file_size,"Running exact member length")
                    sha.update(block)
                    git.update(block)
            C.need(amount == info.file_size,"Complete EOF and CRC for every member")
            identity = {"bytes":amount,"sha256":sha.hexdigest(),"git_blob":git.hexdigest()}
            if not info.is_dir():
                files[info.filename] = identity
            details.append({"path":info.filename,"directory":info.is_dir(),"identity":identity,
                            "crc32":info.CRC,"compressed_bytes":info.compress_size,
                            "compression_method":info.compress_type,"flags":info.flag_bits,
                            "external_attr":info.external_attr,"local_header_offset":info.header_offset})
    equal(C.file_pin(path,want["bytes"]),before,"Original ZIP immutable across every-member read")
    index = {"schema":"p196.width-one.complete-artifact-members.v1","archive":before,
             "files":files,"directories":directories,"file_count":len(files),"total_bytes":total}
    return index,{"schema":"p196.width-one.complete-zip-scan.v1","archive":before,"members":details,
                  "layout":layout,"all_members_crc_checked":True,"all_members_read_to_EOF":True}

def read_member(archive, index, path, cap=16777216):
    C.need(path in index["files"] and index["files"][path]["bytes"] <= cap,"Bounded declared complete semantic member")
    expected = index["files"][path]
    with archive.open(path) as stream:
        raw = stream.read(expected["bytes"]+1)
        C.need(len(raw) == expected["bytes"] and stream.read(1) == b"","Complete semantic member EOF")
    equal(C.pin(raw),expected,"Exact complete semantic member bytes")
    return raw


def successful_receipt(receipt, files, path):
    C.need(receipt.get("status") == "PASSED" and type(receipt.get("returncode")) is int
           and receipt["returncode"] == 0 and receipt.get("complete_streams") is True
           and receipt.get("overflow") is False and receipt.get("interrupted_signal") is None
           and receipt.get("cleanup") == {"killed":[],"remaining":{}},
           "Complete successful original command, never a selected failure")
    parent = path.rsplit("/",1)[0]+"/"
    total = 0
    for name in ("stdout","stderr"):
        row = receipt["streams"][name]
        C.need(row["path"] == name+".log","Exact original stream name")
        p = {key:row[key] for key in ("bytes","sha256","git_blob")}
        equal(files.get(parent+name+".log"),p,"Complete original stream/receipt identity")
        total += p["bytes"]
    return total

def validate_evidence(path, index, selection):
    ep = "p196-width-one-evidence/"
    cp = "p196-width-one-runtime/diagnostic-census.json"
    files = {name[len(ep):]:p for name,p in index["files"].items() if name.startswith(ep)}
    C.need(len(files)+1 == len(index["files"]) and cp in index["files"],"Exact two upload root layouts")
    for name,pin in selection["selected_evidence"].items():
        equal(files.get(name),pin,"All closed LOG bodies equal complete archive members")
    with zipfile.ZipFile(path) as archive:
        def value(name):
            return C.strict(read_member(archive,index,ep+name))
        census = C.strict(read_member(archive,index,cp))
        C.need(census["schema"] == "p196.public-full.complete-diagnostics.v1"
               and census["native_scope"] == "PASSED_FRESH_WIDTH_ONE_FIVE_MODULE_CHECK_ONLY"
               and census["Root_acceptance"] is None,"Complete original diagnostic scope")
        equal(census["files"],files,"Every diagnostic retained in the complete original archive")
        equal(census["file_count"],len(files),"Complete diagnostic file count")
        equal(census["total_bytes"],sum(p["bytes"] for p in files.values()),"Complete diagnostic byte count")
        C.need(census["total_bytes"] <= selection["limits"]["diagnostic_total_bytes"],"Original diagnostic aggregate")
        execution,proof,runtime = value("execution.json"),value("width-one-native-proof.json"),value("runtime-preparation.json")
        C.need(execution["status"] == "PASSED_FRESH_WIDTH_ONE_FIVE_MODULE_CHECK_ONLY"
               and proof["status"] == "PASSED_FIVE_SOURCE_PROOF_CHECK_ONLY"
               and execution["Root_acceptance"] is None and proof["Root_acceptance"] is None,
               "Successful narrow scope retains external acceptance")
        equal(execution["snapshot"],selection["source"],"Exact immutable corrected canonical source")
        equal(execution["phases"],selection["phases"],"Every original phase selected literally")
        actual_phases = sorted(p for p in files if re.fullmatch(r"phases/[^/]+/receipt\.json",p))
        equal(actual_phases,sorted(p["receipt"] for p in execution["phases"]),"All37 process phases")
        C.need(len(actual_phases) == 37,"Exact original phase count")
        phase_bytes = 0
        for phase in execution["phases"]:
            equal(files[phase["receipt"]],phase["identity"],"Original phase receipt identity")
            phase_bytes += successful_receipt(value(phase["receipt"]),files,phase["receipt"])
        equal(phase_bytes,proof["phases"]["complete_stream_bytes"],"Complete original process stream bytes")
        calls,state = value("native-call-index.json"),value("calls.json")
        equal(calls,selection["native_call_index"],"Literal complete17-call original index")
        actual_calls = sorted(p for p in files if re.fullmatch(r"calls/call-[0-9]{5}/receipt\.json",p))
        equal(actual_calls,[r["path"] for r in calls["calls"]],"All original native call receipts")
        C.need(calls["count"] == state["count"] == 17 and state["reserved"] == 0
               and files.get("calls.lock",{}).get("bytes") == 0,"Closed complete native call state")
        call_bytes = 0
        compiled,replayed = [],[]
        sources = {m["module"]:m["source"] for m in selection["modules"]}
        for number,row in enumerate(calls["calls"],1):
            name = row["path"]
            equal(name,"calls/call-%05d/receipt.json"%number,"Gap-free original native call sequence")
            equal(files[name],row["identity"],"Original native call identity")
            receipt = value(name)
            call_bytes += successful_receipt(receipt,files,name)
            C.need(receipt["wall_seconds"] == 1205 and receipt["cpu_seconds"] == 1200,
                   "Original unchanged per-call limits")
            meta = receipt["metadata"]
            C.need(meta["per_module_wall_seconds"] == 1200 and meta["per_module_address_space"] == 8589934592,
                   "Original unchanged native resource scope")
            equal(meta["effective_arguments"],meta["original_arguments"],"No rewritten native arguments")
            equal(meta["native"],runtime["checker_native"] if meta["kind"] == "checker" else proof["runtime_key"]["compiler_native"],
                  "Exact native binary identity")
            module = meta["compilation_module"]
            if module is not None:
                C.need(module in sources and meta["kind"] == "lean","Selected current compilation only")
                equal(meta["compilation_source_before"],sources[module],"Exact source before compilation")
                equal(meta["compilation_source_after"],sources[module],"Exact source after compilation")
                equal(meta["context"],runtime["context"],"Same current compilation runtime")
                compiled.append(module)
            if meta["kind"] == "checker" and meta["original_arguments"] and meta["original_arguments"][0].startswith("P196."):
                module = meta["original_arguments"][0]
                C.need(meta["original_arguments"] == [module] and module not in replayed
                       and module in selection["expected_objects"],"One official same-object replay")
                equal(meta["context"],runtime["context"],"Same official replay runtime")
                equal(meta["object_before"],selection["expected_objects"][module],"Original exact replay input")
                equal(meta["object_after"],selection["expected_objects"][module],"Unchanged replay output")
                replayed.append(module)
        equal(call_bytes,state["bytes"],"Complete native stream state bytes")
        equal(call_bytes,calls["stream_bytes"],"Complete native stream index bytes")
        equal(sorted(compiled),sorted(selection["topological_order"]),"Five fresh original compilations")
        equal(sorted(replayed),sorted(selection["topological_order"]),"Five original fresh official replays")
        equal(proof["objects"],selection["expected_objects"],"Exact original object and trace identities")
        for name,expected in (("official-library-inventory.json",runtime["official_libraries"]),
                              ("fresh-replay-ledger.json",execution["fresh_replay_ledger"]),
                              ("public-types-and-axioms.json",execution["public_type_and_axiom_queries"])):
            equal(files[name],expected,"Whole original library/replay/query member")
        equal(execution["source_before"],selection["source_before"],"Original source-before")
        equal(execution["source_after"],selection["source_after"],"Original source-after")
    return {"original_execution":files["execution.json"],"original_native_proof":files["width-one-native-proof.json"],
            "complete_phases":len(actual_phases),"complete_native_calls":len(actual_calls),
            "complete_phase_stream_bytes":phase_bytes,"complete_native_stream_bytes":call_bytes,
            "source":selection["source"],"native_acceptance":False}

def validate_objects(path, index, selection):
    equal(index["files"].get("manifest.json"),selection["object_manifest"],"Whole original object manifest")
    with zipfile.ZipFile(path) as archive:
        manifest = C.strict(read_member(archive,index,"manifest.json"))
        C.need(manifest["schema"] == "p196.width-one.objects.v1"
               and manifest["status"] == "COMPLETE_CURRENT_FIVE_SOURCE_CLOSURE"
               and manifest["no_inherited_replay_credit"] is True
               and manifest["historical_endpoint_requests"] == 0
               and manifest["whole_repository_native_acceptance"] is False
               and manifest["Root_acceptance"] is None,"Only original current five-source object custody")
        equal(manifest["source"]["snapshot"],selection["source"],"Immutable original object source")
        equal(manifest["selection"],selection["profile"],"Exact original five-module selection")
        equal(manifest["objects"],selection["expected_objects"],"Exact original object tuples")
        files = manifest["files"]
        C.need(type(files) is dict and manifest["file_count"] == len(files)
               and 0 < len(files) <= selection["limits"]["object_files"],"Original complete generated file count")
        total,expected = 0,{"manifest.json"}
        for name,row in files.items():
            C.need(type(name) is str and name and not name.startswith("/") and "\\" not in name
                   and all(p not in ("",".","..") for p in name.split("/"))
                   and row["mode"] == "100644" and D.is_pin(row["identity"]),"Ordinary exact generated file")
            module = None
            for prefix,suffixes in (("lib/lean/",(".olean.hash",".ilean.hash",".olean",".ilean",".trace")),
                                    ("ir/",(".c.hash",".bc.hash",".c",".bc"))):
                if name.startswith(prefix):
                    for suffix in suffixes:
                        if name.endswith(suffix):
                            module = name[len(prefix):-len(suffix)].replace("/",".")
                            break
                if module is not None:
                    break
            C.need(module in selection["topological_order"],"No generated files outside original five modules")
            full = "payload/"+name
            equal(index["files"].get(full),row["identity"],"Every exact retained generated byte")
            expected.add(full)
            total += row["identity"]["bytes"]
            C.need(row["identity"]["bytes"] <= selection["limits"]["object_member_bytes"]
                   and total <= selection["limits"]["object_total_bytes"],"Original separate object limits")
        equal(set(index["files"]),expected,"No omitted or extra original object member")
        equal(total,manifest["total_bytes"],"Complete original generated byte sum")
        for module in selection["topological_order"]:
            base = "lib/lean/"+module.replace(".","/")
            item = selection["expected_objects"][module]
            digest = hashlib.sha256(selection["toolchain"].encode())
            for suffix,key in ((".olean","olean"),(".trace","trace")):
                full = "payload/"+base+suffix
                equal(files[base+suffix]["identity"],item[key],"Same original object/trace pair")
                with archive.open(full) as stream:
                    while True:
                        block = stream.read(1048576)
                        if not block:
                            break
                        digest.update(block)
            equal(digest.hexdigest(),item["replay_key"],"Actual same-byte original replay key")
    return {"object_manifest":selection["object_manifest"],"generated_files":len(files),
            "generated_bytes":total,"objects":copy.deepcopy(selection["expected_objects"]),
            "native_acceptance":False,"no_object_restoration":True}



def render_workflow(root_sha, driver_sha):
    C.need(re.fullmatch(r"[0-9a-f]{64}",root_sha) and re.fullmatch(r"[0-9a-f]{64}",driver_sha),
           "Complete Root and driver workflow pins")
    C.need(WORKFLOW_TEMPLATE.count("__ROOT_SHA256__") == 1
           and WORKFLOW_TEMPLATE.count("__DRIVER_SHA256__") == 1,"Two exact workflow placeholders")
    return WORKFLOW_TEMPLATE.replace("__ROOT_SHA256__",root_sha).replace("__DRIVER_SHA256__",driver_sha).encode()

def validate_root(root, selection, environment):
    equal(set(root),ROOT_KEYS,"Exact new custody Root fields")
    C.need(root["schema"] == "p196.width-one.custody-root.v1" and root["author"] == "Root"
           and root["action"] == "RECOVER_NEW_WIDTH_ONE_PRODUCTS_ONCE","External genuine bounded custody action")
    equal(root["repository"],selection["repository"],"Exact existing repository")
    equal(root["branch"],selection["branch"],"Exact existing checkpoint branch")
    equal(root["selection"],SELECTION_PIN,"Exact fixed original products/source selection")
    C.need(type(root["base"]) is dict and set(root["base"]) == {"commit","tree","files"}
           and re.fullmatch(r"[0-9a-f]{40}",root["base"]["commit"])
           and re.fullmatch(r"[0-9a-f]{40}",root["base"]["tree"])
           and type(root["base"]["files"]) is int and root["base"]["files"] > 0,
           "External actual current CI parent")
    equal(set(root["controls"]),STATIC_NAMES,"All seven static source controls")
    C.need(all(D.is_pin(p) for p in root["controls"].values()),"All whole static source pins")
    equal(root["controls"]["recover_common04.py"],LEGACY_PIN,"Literal prior bounded transport source")
    equal(root["controls"]["public_common.py"],D.COMMON_PIN,"Literal process/hash/common source")
    equal(root["controls"]["selection.json"],selection["antecedent"],"Literal prior fixture selection")
    equal(root["controls"]["width-one-selection.json"],SELECTION_PIN,"Literal new two-product selection")
    C.need(all(D.is_pin(root[k]) for k in ("source_review","independent_review","counter_observation")),
           "Separate complete source reviews and prospective counter observation")
    equal(root["expected_run_number"],1,"First new workflow run only")
    equal(root["expected_attempt"],1,"First new attempt only")
    grants = [{"role":role,"artifact_id":selection["artifacts"][role]["id"],"prior_original_requests":0,
               "maximum_original_requests":1,"maximum_signed_requests":1,"original_log_requests":0,"retries":0}
              for role in ("evidence","objects")]
    equal(root["archive_grants"],grants,"Two separately authorized new once-only originals")
    equal(root["historical_requests"],0,"No old original endpoints")
    equal(root["source_changes"],0,"No mathematical source edits")
    equal(root["main_changes"],0,"No main changes")
    equal(root["native_acceptance"],False,"Custody is not a new native acceptance")
    required = {"GITHUB_REPOSITORY":selection["repository"],"GITHUB_REF":"refs/heads/"+selection["branch"],
                "GITHUB_EVENT_NAME":"push","GITHUB_RUN_NUMBER":"1","GITHUB_RUN_ATTEMPT":"1",
                "GITHUB_JOB":"custody","GITHUB_WORKFLOW":selection["workflow_name"]}
    for key,value in required.items():
        equal(environment.get(key),value,"Exact new custody execution environment "+key)
    C.need(re.fullmatch(r"[0-9a-f]{40}",environment.get("GITHUB_SHA",""))
           and re.fullmatch(r"[1-9][0-9]*",environment.get("GITHUB_RUN_ID","")),"Actual new custody run/head")
    equal(set(root["base_providers"]),{"",".github",".github/workflows"},"Complete sparse actual CI basis")
    top = D.checked_provider(root["base_providers"][""],root["base"]["tree"])
    gh_sha = next(x["sha"] for x in top if x["path"] == ".github" and x["type"] == "tree")
    gh = D.checked_provider(root["base_providers"][".github"],gh_sha)
    wf_sha = next(x["sha"] for x in gh if x["path"] == "workflows" and x["type"] == "tree")
    wf = D.checked_provider(root["base_providers"][".github/workflows"],wf_sha)
    C.need(not any(x["path"] == selection["control_directory"].split("/")[-1] for x in gh)
           and not any(x["path"] == selection["workflow"].split("/")[-1] for x in wf),
           "Both new paths absent in complete current CI providers")
    return True

def proposed_tree(root, root_pin, selection):
    files = dict(root["controls"])
    files["ROOT.json"] = root_pin
    rows = [{"path":name,"mode":"100644","type":"blob","sha":pin["git_blob"],"size":pin["bytes"]}
            for name,pin in files.items()]
    package_sha = D.native_tree(rows)
    workflow = render_workflow(root_pin["sha256"],root["controls"]["custody_width_one.py"]["sha256"])
    workflow_pin = C.pin(workflow)
    wf = copy.deepcopy(root["base_providers"][".github/workflows"]["tree"])
    wf.append({"path":selection["workflow"].split("/")[-1],"mode":"100644","type":"blob",
               "sha":workflow_pin["git_blob"],"size":workflow_pin["bytes"]})
    wf_sha = D.native_tree(wf)
    gh = copy.deepcopy(root["base_providers"][".github"]["tree"])
    for row in gh:
        if row["path"] == "workflows":
            row["sha"] = wf_sha
    gh.append({"path":selection["control_directory"].split("/")[-1],"mode":"040000","type":"tree","sha":package_sha})
    gh_sha = D.native_tree(gh)
    top = copy.deepcopy(root["base_providers"][""]["tree"])
    for row in top:
        if row["path"] == ".github":
            row["sha"] = gh_sha
    return {"tree":D.native_tree(top),"files":root["base"]["files"]+9,"new_files":9,
            "workflow":workflow_pin,"package_tree":package_sha,"github_tree":gh_sha,"workflows_tree":wf_sha}

def control_observation(root, root_pin, selection):
    equal({p.name for p in PACKAGE.iterdir()},STATIC_NAMES|{"ROOT.json"},"Exact eight-file source package")
    for name,pin in root["controls"].items():
        C.match(PACKAGE/name,pin,16777216)
    C.match(PACKAGE/"ROOT.json",root_pin,1048576)
    expected = render_workflow(root_pin["sha256"],root["controls"]["custody_width_one.py"]["sha256"])
    C.match(PACKAGE.parent/"workflows"/selection["workflow"].split("/")[-1],C.pin(expected),65536)
    return {"controls":copy.deepcopy(root["controls"]),"ROOT.json":root_pin,"workflow":C.pin(expected)}

def git_observation(directory, name, root, root_pin, selection, environment, clean_env):
    repo = PACKAGE.parent.parent
    dest = directory/("git-"+name)
    dest.mkdir(mode=0o700)
    command = ["git","--no-replace-objects","--no-lazy-fetch","--no-optional-locks","-C",str(repo)]
    observations = {}
    for label,args in (("commit",["cat-file","-p","HEAD"]),("status",["status","--porcelain=v1","--untracked-files=all"])):
        phase = C.run(command+args,repo,clean_env,dest/label,20,log_cap=65536,cpu=20)
        C.successful(phase)
        observations[label] = (dest/label/"stdout.log").read_bytes()
        equal((dest/label/"stderr.log").read_bytes(),b"","No Git observation stderr")
    raw = observations["commit"]
    head = hashlib.sha1(b"commit "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
    equal(head,environment["GITHUB_SHA"],"Actual immutable new custody CI commit")
    headers = raw.split(b"\n\n",1)[0].decode().splitlines()
    target = proposed_tree(root,root_pin,selection)
    equal([x[5:] for x in headers if x.startswith("tree ")],[target["tree"]],"Exact9A complete CI tree")
    equal([x[7:] for x in headers if x.startswith("parent ")],[root["base"]["commit"]],"Exact current sole CI parent")
    equal(observations["status"],b"","Unchanged CI working tree")
    return {"commit":head,"tree":target["tree"],"parents":[root["base"]["commit"]],"files":target["files"],
            "nine_additions_only":True,"working_tree_clean":True,"whole_commit":C.pin(raw)}

def run_cases(directory, selection, clean_env):
    out = {}
    for role,script,methods in (("antecedent","test_recover_common04.py",selection["antecedent_cases"]),
                                ("current","test_custody_width_one.py",selection["owned_case_methods"])):
        target = directory/(role+"-cases.json")
        phase = C.run([sys.executable,"-I","-B",str(PACKAGE/script),"--out",str(target)],
                      PACKAGE,clean_env,directory/(role+"-cases"),selection["limits"]["case_wall_seconds"],
                      log_cap=2097152,cpu=120)
        C.successful(phase)
        report = C.strict(target.read_bytes())
        equal(report["methods"],methods,"Complete unfiltered "+role+" case domain")
        C.need(report["status"] == "PASSED" and report["ran"] == report["expected"] == len(methods)
               and all(report[key] == [] for key in
                       ("failures","errors","skipped","expectedFailures","unexpectedSuccesses")),
               "All real bounded offline cases before either original request")
        out[role] = {"report":C.file_pin(target),"phase":phase,"methods":methods}
    return out

LOG_EMITTED = 0
LOG_LIMIT = 16777216

def emit_line(line):
    global LOG_EMITTED
    raw = (line+"\n").encode("utf-8")
    C.need(LOG_EMITTED+len(raw) <= LOG_LIMIT, "Strict complete 16MiB recovery log envelope")
    sys.stdout.buffer.write(raw)
    sys.stdout.buffer.flush()
    LOG_EMITTED += len(raw)

def framed_delivery(files, limit=16777216, chunk=12288):
    C.need(type(limit) is int and 0 < limit <= 16777216 and chunk == 12288, "Exact complete framing bounds")
    names = set()
    manifest = []
    for name,body in files:
        C.need(type(name) is str and name and name not in names and not name.startswith("/")
               and all(x not in ("",".","..") for x in name.split("/")) and "\\" not in name,
               "Unique relative delivery role")
        C.need(type(body) is bytes, "Exact binary delivery body")
        names.add(name)
        manifest.append({"path":name,"identity":C.pin(body),"parts":max(1,(len(body)+chunk-1)//chunk),"encoding":"base64"})
    manifest_raw = C.encoded(manifest)
    lines = ["P196_WIDTH_ONE_CUSTODY_BEGIN "+json.dumps({"schema":"p196.width-one.custody-complete-framing.v1",
             "files":manifest,"manifest":C.pin(manifest_raw)},sort_keys=True,separators=(",",":"))]
    count = 0
    for (name,body),row in zip(files,manifest):
        for index in range(row["parts"]):
            piece = body[index*chunk:(index+1)*chunk]
            value = {"path":name,"index":index,"bytes":len(piece),"sha256":hashlib.sha256(piece).hexdigest(),
                     "data":base64.b64encode(piece).decode("ascii")}
            lines.append("P196_WIDTH_ONE_CUSTODY_PART "+json.dumps(value,sort_keys=True,separators=(",",":")))
            count += 1
    prefix = "".join(line+"\n" for line in lines).encode()
    lines.append("P196_WIDTH_ONE_CUSTODY_END "+json.dumps({"schema":"p196.width-one.custody-complete-framing-end.v1",
        "files":len(manifest),"parts":count,"body_bytes":sum(len(raw) for name,raw in files),
        "manifest":C.pin(manifest_raw),"preceding_frames":C.pin(prefix)},sort_keys=True,separators=(",",":")))
    raw = "".join(line+"\n" for line in lines).encode()
    C.need(len(raw) <= limit, "Whole complete framing fits before any body frame is emitted")
    return lines,{"files":len(manifest),"parts":count,"frame_bytes":len(raw),"body_bytes":sum(len(x[1]) for x in files),
                  "manifest":C.pin(manifest_raw)}



def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root-sha256",required=True)
    parser.add_argument("--out",required=True)
    args = parser.parse_args()
    directory = None
    acquisitions = {}
    token = os.environ.pop("P196_RECOVERY_TOKEN","")
    result = {"schema":"p196.width-one.product-custody-result.v1","status":"FAILED_OR_INCOMPLETE",
              "native_acceptance":False,"source_changes":0,"main_changes":0,"original_log_requests":0,
              "historical_requests":0,"new_compilation":False,"new_replay":False,"restored_objects":False}
    def deadline(signum,frame):
        raise TimeoutError("Bounded complete new-product custody interrupted")
    for sig in (signal.SIGALRM,signal.SIGTERM,signal.SIGINT,signal.SIGHUP):
        signal.signal(sig,deadline)
    signal.alarm(780)
    C.limits(cpu=780,address=8589934592)()
    C.enable_reaping()
    allowed = os.sched_getaffinity(0)
    C.need(bool(allowed),"Available CPU affinity")
    os.sched_setaffinity(0,{min(allowed)})
    environment = {key:os.environ.get(key,"") for key in
                   ("GITHUB_REPOSITORY","GITHUB_REF","GITHUB_EVENT_NAME","GITHUB_RUN_NUMBER","GITHUB_RUN_ATTEMPT",
                    "GITHUB_JOB","GITHUB_WORKFLOW","GITHUB_SHA","GITHUB_RUN_ID")}
    try:
        C.need(re.fullmatch(r"[0-9a-f]{64}",args.root_sha256),"Independent whole genuine Root pin")
        temp = Path(os.environ["RUNNER_TEMP"]).resolve()
        candidate = Path(args.out)
        C.need(candidate == temp/"p196-width-one-product-custody" and not candidate.exists()
               and not candidate.is_symlink(),"Fresh owned quarantine and result directory")
        candidate.mkdir(mode=0o700)
        directory = candidate
        selection_raw,selection = D.read_json(PACKAGE/"width-one-selection.json",65536)
        equal(C.pin(selection_raw),SELECTION_PIN,"Exact new immutable product selection")
        root_raw,root = D.read_json(PACKAGE/"ROOT.json",1048576)
        root_pin = C.pin(root_raw)
        equal(root_pin["sha256"],args.root_sha256,"Exact independently selected Root bytes")
        validate_root(root,selection,environment)
        before = control_observation(root,root_pin,selection)
        C.atomic(directory/"controls-before.json",before,initial=True)
        (directory/"ROOT.json").write_bytes(root_raw)
        (directory/"width-one-selection.json").write_bytes(selection_raw)
        clean_env = C.clean_environment(temp,temp,os.environ["PATH"])
        ci_before = git_observation(directory,"before",root,root_pin,selection,environment,clean_env)
        cases = run_cases(directory,selection,clean_env)
        equal(control_observation(root,root_pin,selection),before,"Sources unchanged after all34 offline cases")
        C.need(bool(token) and len(token) <= 8192 and not any(c in token for c in "\r\n\0"),
               "Ephemeral repository read token")
        for role in ("evidence","objects"):
            place = directory/role
            place.mkdir(mode=0o700)
            acquisitions[role] = Acquisition(place,artifact_profile(selection,role),token)
        token = ""
        for role in ("evidence","objects"):
            for name in ("run","job","artifact"):
                acquisitions[role].metadata(name)
        indexes,summaries,custodies = {},{},{}
        for role in ("evidence","objects"):
            acq = acquisitions[role]
            archive_path = acq.archive()
            index,scan = inspect_product(archive_path,role,selection)
            summary = validate_evidence(archive_path,index,selection) if role == "evidence" else validate_objects(archive_path,index,selection)
            C.atomic(acq.directory/"MEMBERS.json",index,initial=True)
            C.atomic(acq.directory/"SCAN.json",scan,initial=True)
            C.atomic(acq.directory/"SEMANTICS.json",summary,initial=True)
            if role == "objects":
                with zipfile.ZipFile(archive_path) as archive:
                    original = read_member(archive,index,"manifest.json")
                with (acq.directory/"original-object-manifest.json").open("xb") as stream:
                    stream.write(original)
                    stream.flush()
                    os.fsync(stream.fileno())
            C.need(acq.state["original_archive_requests"] == 1 and acq.state["signed_requests"] in (0,1)
                   and acq.state["original_log_requests"] == 0 and acq.state["retries"] == 0
                   and acq.state["status"] == "ORIGINAL_ARCHIVE_CLOSED","Exact once-only closed new artifact journal")
            custody = {"schema":"p196.width-one.new-artifact-custody.v1","status":"CLOSED",
                       "artifact_id":selection["artifacts"][role]["id"],"run_id":selection["original"]["run"],
                       "job_id":selection["original"]["job"],"head_sha":selection["original"]["head"],
                       "archive":index["archive"],"member_index":C.file_pin(acq.directory/"MEMBERS.json"),
                       "original_requests":1,"signed_materializations":acq.state["signed_requests"],"retries":0,
                       "all_members_crc_checked":True,"all_members_regular_or_directories":True,
                       "trailing_bytes":0,"duplicate_members":0,"symlinks":0,"encrypted_members":0}
            C.atomic(acq.directory/"CUSTODY.json",custody,initial=True)
            indexes[role] = C.file_pin(acq.directory/"MEMBERS.json")
            summaries[role] = summary
            custodies[role] = C.file_pin(acq.directory/"CUSTODY.json")
        after = control_observation(root,root_pin,selection)
        equal(after,before,"All source controls remain literal after full custody")
        C.atomic(directory/"controls-after.json",after,initial=True)
        ci_after = git_observation(directory,"after",root,root_pin,selection,environment,clean_env)
        equal(ci_after,ci_before,"Exact immutable custody CI before and after")
        result.update(status="RECOVERED_COMPLETE_CURRENT_WIDTH_ONE_PRODUCTS",Root_input=root_pin,
                      selection=SELECTION_PIN,recovery_environment=environment,original=selection["original"],
                      source=selection["source"],cases=cases,ci_before=ci_before,ci_after=ci_after,
                      member_indexes=indexes,custody=custodies,complete_semantic_observations=summaries,
                      original_archives={role:copy.deepcopy(a.state["archive"]) for role,a in acquisitions.items()},
                      request_counts={"metadata":6,"original_archives":2,
                                      "signed":sum(a.state["signed_requests"] for a in acquisitions.values()),
                                      "original_logs":0,"historical_requests":0,"retries":0})
    except BaseException as error:
        result["error"] = {"type":type(error).__name__,
                           "message":str(error) if not isinstance(error,(urllib.error.HTTPError,urllib.error.URLError))
                           else "One bounded selected transport failed; no retry"}
    finally:
        token = ""
        for acquisition in acquisitions.values():
            acquisition.token = ""
        result["acquisitions"] = {role:copy.deepcopy(a.state) for role,a in acquisitions.items()}
        result["cleanup"] = C.cleanup_owned()
        if result["cleanup"]["killed"] or result["cleanup"]["remaining"]:
            result["status"] = "FAILED_OR_INCOMPLETE"
        signal.alarm(0)
    if directory is None:
        emit_line("P196_WIDTH_ONE_CUSTODY_REFUSED "+json.dumps(result,sort_keys=True,separators=(",",":")))
        return 1
    C.atomic(directory/"RESULT.json",result,initial=True)
    files = []
    for path in sorted(directory.rglob("*")):
        if path.is_dir():
            C.need(not path.is_symlink(),"No delivery directory symlink")
            continue
        C.regular(path)
        C.need(path.stat().st_size <= 16777216,"Complete delivered file within original envelope")
        before_pin = C.file_pin(path,16777216)
        raw = path.read_bytes()
        equal(C.pin(raw),before_pin,"Whole delivery bytes unchanged while reading")
        equal(C.file_pin(path,16777216),before_pin,"Whole delivery file unchanged after reading")
        files.append((str(path.relative_to(directory)),raw))
    lines,summary = framed_delivery(files,LOG_LIMIT-LOG_EMITTED)
    terminal = "P196_WIDTH_ONE_CUSTODY_TERMINAL "+json.dumps(
        {"result":C.file_pin(directory/"RESULT.json"),"status":result["status"],"framing":summary,
         "native_acceptance":False},sort_keys=True,separators=(",",":"))
    C.need(LOG_EMITTED+sum(len((line+"\n").encode()) for line in lines)+len((terminal+"\n").encode()) <= LOG_LIMIT,
           "Complete binary ZIP framing and terminal fit before first body frame")
    for line in lines:
        emit_line(line)
    emit_line(terminal)
    return 0 if result["status"] == "RECOVERED_COMPLETE_CURRENT_WIDTH_ONE_PRODUCTS" else 1

if __name__ == "__main__":
    raise SystemExit(main())
