#!/usr/bin/env python3
"""prefix83 preflight: exact data guards, then Boolean-only active copy. No native call."""
import sys
sys.dont_write_bytecode = True
import argparse, base64, hashlib, importlib.util, json, os, stat
from pathlib import Path
COMMON_SHA = "bd55ec974d1d37bf364bd3272c80da5cf0a2905a1d8f92ae8a649f17113d03ff"
def load_common():
    path = Path(__file__).resolve().with_name("prefix83_transport_common.py")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, "rb") as stream:
        info = os.fstat(stream.fileno())
        if not stat.S_ISREG(info.st_mode) or info.st_size > 1048576:
            raise ValueError("Exact regular transport helper required")
        raw = stream.read(1048577)
    if hashlib.sha256(raw).hexdigest() != COMMON_SHA:
        raise ValueError("Transport helper bytes changed")
    spec = importlib.util.spec_from_file_location("prefix83_transport_common", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module
c = load_common()

def safe_name(name):
    c.need(isinstance(name,str) and name and not name.startswith('/') and '\\' not in name
           and all(p not in ('','.','..') for p in name.split('/')),'Unsafe core member path')
    return name

def rows_to_bytes(rows,body_key):
    table={}
    for r in rows:
        name=safe_name(r['path']);body=r[body_key].encode('utf-8')
        c.need(name not in table and len(body)==r['bytes'] and c.digest(body)==r['sha256'],
               'Duplicate or changed complete core body')
        table[name]=body
    return table

CORE_TUPLE_SCHEMA = "manager257-exact000-complete-native-entry-source-packet-v1"

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("config","core-tuple","delta6-carrier","destination","receipt"):
        p.add_argument("--"+name,type=Path,required=True)
    p.add_argument("--expected-config",required=True)
    a=p.parse_args()
    config=c.load_config(a.config,a.expected_config,True)
    result={"schema":"manager257-hosted-exact000-materialization-v1","status":"PREPARING",
            "native_calls":0,"activation_enabled":False,"source_edits":False}
    try:
        c.need(a.destination.is_absolute() and a.destination.resolve()==a.destination
               and not a.destination.exists() and not a.destination.is_symlink()
               and a.destination.parent.is_dir(),"Absolute fresh exact000 materialization root")
        raw=c.read_file(a.core_tuple,c.CORE_PAYLOAD_SHA)
        value=c.decode_json(raw)
        c.need(value["schema"]==CORE_TUPLE_SCHEMA and value["native_calls"]==0,
               "Exact complete source-only core carrier required")
        table=rows_to_bytes(value["files"],"content")
        manifest_raw=table["input-manifest.json"];manifest=c.decode_json(manifest_raw)
        c.need(len(table)==c.PACKET_MEMBER_COUNT
               and c.digest(manifest_raw)==c.CORE_MANIFEST_SHA
               and len(manifest_raw)==c.CORE_MANIFEST_BYTES
               and manifest["activation_enabled"] is False
               and (manifest["accepted_input_count"],manifest["new_module_count"],manifest["endpoint_count"],
                    manifest["full_audit_argument_count"],manifest["new_native_stage_count_max"])==(83,1,2,28,3)
               and {r["path"] for r in manifest["files"]}|{"input-manifest.json"}==set(table),
               "Exact closed83/1/2/28/3 source carrier differs")
        for row in manifest["files"]:
            body=table[row["path"]]
            c.need(len(body)==row["bytes"] and c.digest(body)==row["sha256"],
                   "Complete exact000 manifest source row differs")
        c.need(c.digest(table["gate.py"])==c.GATE_SHA
               and c.digest(table["native_authority_adapter.py"])==c.AUTHORITY_SHA,
               "Frozen source control identities differ")
        carrier_raw=c.exact_record(a.delta6_carrier,config["delta6_carrier"])
        carrier=c.decode_json(carrier_raw)
        c.need(carrier["schema"]=="manager82.original_delta6_portable_bytes.v1"
               and carrier["encoding"]=="base64" and carrier["bytes"]==c.DELTA6_ZIP_BYTES
               and carrier["sha256"]==c.DELTA6_ZIP_SHA,"Exact original delta6 carrier fields differ")
        archive=base64.b64decode(carrier["base64"].encode("ascii"),validate=True)
        c.need(len(archive)==c.DELTA6_ZIP_BYTES and c.digest(archive)==c.DELTA6_ZIP_SHA,
               "Original delta6 archive bytes differ")
        a.destination.mkdir(mode=0o700)
        packet=a.destination/"packet";packet.mkdir(mode=0o700)
        for name,body in sorted(table.items()):
            if name=="input-manifest.json":continue
            path=packet/name;path.parent.mkdir(parents=True,exist_ok=True)
            c.write_new(path.parent,path.name,body)
        c.write_new(packet,"input-manifest.json",manifest_raw)
        zip_pin=c.write_new(a.destination,"original_delta6.zip",archive)
        gate=c.import_gate(packet)
        args=c.args_for(packet,a.destination/"unused-state","exact000_data",c.CORE_MANIFEST_SHA)
        got=gate.packet(args);owner=gate.native_authority.allocation(args,got,True)
        c.need(got==manifest and owner["authority"]==manifest["execution_authority"],
               "Actual complete exact000 source/allocation consumer differs")
        result.update(status="INACTIVE_EXACT000_PACKET_PREPARED",inactive_packet=str(packet),
            inactive_manifest_sha256=c.CORE_MANIFEST_SHA,controller_sha256=c.GATE_SHA,
            core_payload_sha256=c.CORE_PAYLOAD_SHA,source_member_count=len(table),
            accepted_input_count=83,new_module_count=1,endpoint_count=2,full_audit_argument_count=28,
            new_native_stages_max=3,delta6_original_archive=zip_pin,
            current_packet_data_reader_completed=True,source_allocation_bound=True,
            execution_authority=owner["authority"],native_scope_sha256=manifest["native_scope_sha256"],
            scope_projection_canonical_sha256=manifest["scope_projection_canonical_sha256"])
    except BaseException as exc:
        result.update(status="FAILED_INCOMPLETE_NOT_NATIVE_READY",error_type=type(exc).__name__,error=str(exc)[:2048])
        raise
    finally:c.write_new(a.receipt.parent,a.receipt.name,c.canonical(result))
    print(json.dumps(result,sort_keys=True));return 0
if __name__=="__main__":raise SystemExit(main())
