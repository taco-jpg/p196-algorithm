#!/usr/bin/env python3
"""prefix83 preflight: exact data guards, then Boolean-only active copy. No native call."""
import sys
sys.dont_write_bytecode = True
import argparse, base64, hashlib, importlib.util, json, os, stat
from pathlib import Path
COMMON_SHA = 'a03b1828310282b72619ecead5c529a5a498239a5b55f5fe42d816fe085bac06'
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

def materialize_packet(original_path,delta_path,destination,is_original83=False):
    c.need(type(is_original83) is bool,"Explicit packet reconstruction role required")
    expected_delta="3e23cb2809991f0ba7d4abaa3336a31b4c094d3c9c5727b1cc9c1e5bca897350" if is_original83 else c.CORE_PAYLOAD_SHA
    expected_manifest="85975fd3c774999b2484d78794ab0a11756bc31ad57644a4597972a09732cbea" if is_original83 else c.CORE_MANIFEST_SHA
    expected_schema="manager231-ng9-source-transport-delta-v1" if is_original83 else "manager231-ng9-remaining3-source-transport-delta-v1"
    original_raw=c.read_file(original_path,c.ORIGINAL_CORE_SHA)
    original=c.decode_json(original_raw)
    c.need(original['schema']=='manager181-c3-prefix83-disabled-native-preparation-capsule-v1'
           and original['native_calls']==0,'Exact original inactive core capsule required')
    originals=rows_to_bytes(original['files'],'body')
    table={name[7:]:body for name,body in originals.items() if name.startswith('packet/')}
    c.need(len(table)==25 and c.digest(table['input-manifest.json'])==c.ORIGINAL_CORE_MANIFEST_SHA,
           'Original25-member source packet changed')
    delta_raw=c.read_file(delta_path,expected_delta);delta=c.decode_json(delta_raw)
    c.need(delta['schema']==expected_schema
           and delta['original_core_sha256']==c.ORIGINAL_CORE_SHA
           and delta['original_manifest_sha256']==c.ORIGINAL_CORE_MANIFEST_SHA
           and delta['native_calls']==0 and delta['activation_enabled'] is False,
           'Exact actual source-allocation amendment required')
    replacements=rows_to_bytes(delta['replacements'],'utf8')
    before=delta['before'];removals=delta['removals']
    c.need(isinstance(removals,list) and len(removals)==len(set(removals))
           and set(before)==set(replacements)|set(removals)
           and not set(replacements)&set(removals),'Complete inverse pins and disjoint removals required')
    for name in removals:
        safe_name(name);prior=before[name]
        c.need(isinstance(prior,dict) and name in table and len(table[name])==prior['bytes']
               and c.digest(table[name])==prior['sha256'],'Exact removed preimage differs')
        del table[name]
    for name,body in replacements.items():
        prior=before[name]
        if prior is None:c.need(name not in table,'New core path already exists')
        else:c.need(name in table and len(table[name])==prior['bytes']
                    and c.digest(table[name])==prior['sha256'],'Core preimage differs')
        table[name]=body
    raw=table['input-manifest.json'];manifest=c.decode_json(raw)
    c.need(c.digest(raw)==expected_manifest and manifest['activation_enabled'] is False
           and {r['path'] for r in manifest['files']}|{'input-manifest.json'}==set(table),
           'Closed final core inventory differs')
    for row in manifest['files']:
        body=table[row['path']]
        c.need(len(body)==row['bytes'] and c.digest(body)==row['sha256'],'Final core member differs')
    c.need(not destination.exists() and not destination.is_symlink()
           and destination.parent.is_dir(),'Fresh packet destination required')
    destination.mkdir(mode=0o700)
    for name,body in sorted(table.items()):
        if name=='input-manifest.json':continue
        path=destination/name;path.parent.mkdir(parents=True,exist_ok=True)
        c.write_new(path.parent,path.name,body)
    c.write_new(destination,'input-manifest.json',raw)
    return manifest,raw

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('config','original-core','core-delta','original83-delta','delta6-carrier','destination','receipt'):
        p.add_argument('--'+name,type=Path,required=True)
    p.add_argument('--expected-config',required=True);a=p.parse_args()
    config=c.load_config(a.config,a.expected_config,True)
    result={'schema':'manager231-hosted-ng9-remaining3-materialization-v1','status':'PREPARING',
            'native_calls':0,'activation_enabled':False,'source_edits':False}
    try:
        c.need(a.destination.is_absolute() and a.destination.resolve()==a.destination
               and not a.destination.exists(),'Absolute fresh materialization root')
        a.destination.mkdir(mode=0o700)
        packet=a.destination/'packet'
        manifest,raw=materialize_packet(a.original_core,a.core_delta,packet)
        original83_packet=a.destination/'original83-packet'
        original83_manifest,original83_raw=materialize_packet(a.original_core,a.original83_delta,original83_packet,True)
        c.need(len(original83_manifest['files'])+1==43 and original83_manifest['accepted_input_count']==83
               and next(r['sha256'] for r in original83_manifest['files'] if r['path']=='gate.py')=='e7a5e33a88dd3f47c0a9f017291b2ecad1a5c4d6bd2920f742a396456ceaacc1',
               'Exact prior43-file original83 packet required')
        carrier_raw=c.exact_record(a.delta6_carrier,config['delta6_carrier'])
        carrier=c.decode_json(carrier_raw)
        c.need(carrier['schema']=='manager82.original_delta6_portable_bytes.v1'
               and carrier['encoding']=='base64' and carrier['bytes']==c.DELTA6_ZIP_BYTES
               and carrier['sha256']==c.DELTA6_ZIP_SHA,'Exact original6 carrier fields differ')
        archive=base64.b64decode(carrier['base64'].encode('ascii'),validate=True)
        c.need(len(archive)==c.DELTA6_ZIP_BYTES and c.digest(archive)==c.DELTA6_ZIP_SHA,
               'Original6 archive bytes differ')
        zip_pin=c.write_new(a.destination,'original_delta6.zip',archive)
        gate=c.import_gate(packet)
        args=c.args_for(packet,a.destination/'unused-state','ng9r3_data',c.CORE_MANIFEST_SHA)
        got=gate.packet(args);owner=gate.native_authority.allocation(args,got,True)
        c.need(got==manifest,'Exact packet reader changed materialized values')
        result.update(status='INACTIVE_EXACT_NG9_REMAINING3_PACKET_PREPARED',inactive_packet=str(packet),
            inactive_manifest_sha256=c.digest(raw),controller_sha256=c.GATE_SHA,
            original83_packet=str(original83_packet),original83_inactive_manifest_sha256=c.digest(original83_raw),
            original83_controller_sha256='e7a5e33a88dd3f47c0a9f017291b2ecad1a5c4d6bd2920f742a396456ceaacc1',
            original83_core_delta_sha256='3e23cb2809991f0ba7d4abaa3336a31b4c094d3c9c5727b1cc9c1e5bca897350',
            original83_source_member_count=43,
            original_core_sha256=c.ORIGINAL_CORE_SHA,core_delta_sha256=c.CORE_PAYLOAD_SHA,
            source_member_count=len(manifest['files'])+1,accepted_input_count=89,
            new_module_count=3,endpoint_count=12,full_audit_argument_count=154,
            delta6_original_archive=zip_pin,current_packet_data_reader_completed=True,
            source_allocation_bound=True,execution_authority=owner['authority'],
            native_scope_sha256=manifest['native_scope_sha256'])
    except BaseException as exc:
        result.update(status='FAILED_INCOMPLETE_NOT_NATIVE_READY',error_type=type(exc).__name__,error=str(exc)[:2048])
        raise
    finally:c.write_new(a.receipt.parent,a.receipt.name,c.canonical(result))
    print(json.dumps(result,sort_keys=True));return 0
if __name__=='__main__':raise SystemExit(main())
