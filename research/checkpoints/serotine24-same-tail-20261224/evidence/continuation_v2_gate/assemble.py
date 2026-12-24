#!/usr/bin/env python3
"""Assemble five unchanged source bodies and prepare exact inputs; no native job."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path('/workspace/scratch/ee28969dc423')
OUT = ROOT / 'evidence/continuation_v2_gate'
OVERLAY = OUT / 'overlay'
OLD = ROOT / 'evidence/continuation_gate'
MODULE = 'P196.NeutralNineCap.EightBulkCompleteWidthContinuationV2'
NEW = ROOT / 'completewidth/P196/NeutralNineCap/EightBulkCompleteWidthContinuationV2.lean'
OLD_MAP = ROOT / 'evidence/runtime_recovery/completewidth_continuation_assembly.json'
OLD_SOURCE = ROOT / 'completewidth/P196/NeutralNineCap/EightBulkCompleteWidthContinuation.lean'
TWO = ROOT / 'completewidth/two_step_terminal_control/P196/NeutralNineCap/EightBulkTwoStepTerminalCounterexample.lean'
PINS = {
    OLD_MAP:'60190ac33bfc1d386af45f551ba540fac612fbecc708c892d2ac2e8d6ced51b4',
    OLD_SOURCE:'05a5c3d75b0919c8c05c5b41a0400cb684bad41f114e6067bd266cf47fc3f3e9',
    TWO:'174f8fe88685f65752d084ae46020f080dad2332cd07225add3d4bbe588c009b',
    OLD/'gate.py':'b64ac4b91e1f8317b3d19befb95e6cce3d0089aa49436a476821ec4ba8907ff3',
    OLD/'prepared.json':'971b3a49bb0cd0bfb3798d28965da9a4470e3d63336dbb62711ac54efdd6dd88',
    OLD/'input_manifest.json':'5375659159485709251f667d17629959510abd83f22e99019e96075d2d435980',
    ROOT/'evidence/short_gate/run.py':'d32eeca7e27ab541e7bf79cde193d090c9d77e26c127075b6e49525ca67808c0'}

def digest(data):
    return hashlib.sha256(data).hexdigest()

def sha(path):
    return digest(Path(path).read_bytes())

def put(path, data):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        assert not path.is_symlink() and path.read_bytes() == data, str(path)
    else:
        path.write_bytes(data)
    assert path.is_file() and not path.is_symlink() and path.read_bytes() == data

def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True)+'\n').encode()

def strip_imports(data):
    body, imports, removed = [], [], []
    offset = 0
    for index, line in enumerate(data.splitlines(keepends=True)):
        found = re.fullmatch(rb'import ([A-Za-z0-9_.]+)\r?\n?', line)
        if found:
            name = found.group(1).decode()
            imports.append(name)
            removed.append({'line_number':index+1,'start_byte':offset,
                            'end_byte_exclusive':offset+len(line),
                            'line_sha256':digest(line),'module':name})
        else:
            body.append(line)
        offset += len(line)
    return b''.join(body), imports, removed

def main():
    OUT.mkdir(parents=True, exist_ok=True)
    for path, expected in PINS.items():
        assert sha(path) == expected, str(path)
    old_map = json.loads(OLD_MAP.read_text())
    old_source = OLD_SOURCE.read_bytes()
    config = json.loads((OLD/'input_manifest.json').read_text())
    fragments = []
    for prior in old_map['original_fragments']:
        data = Path(prior['snapshot']).read_bytes()
        assert digest(data) == prior['source_sha256'] == sha(prior['source'])
        body, imports, removed = strip_imports(data)
        assert body == old_source[prior['aggregate_start_byte']:prior['aggregate_end_byte_exclusive']]
        fragments.append({'source':prior['source'],'snapshot':prior['snapshot'],
            'source_sha256':digest(data),'source_bytes':len(data),
            'imports':imports,'removed_import_lines':removed,'namespace':prior['namespace'],
            'endpoints':prior['endpoints'],'body_sha256':digest(body),'body_bytes':len(body),
            'v1_aggregate_start_byte':prior['aggregate_start_byte'],
            'v1_aggregate_end_byte_exclusive':prior['aggregate_end_byte_exclusive'],'_body':body})
    data = TWO.read_bytes()
    body, imports, removed = strip_imports(data)
    namespace = re.findall(r'^namespace (\S+)',body.decode(),re.M)
    assert namespace == ['NeutralNineCap.EightBulkTwoStepTerminalCounterexample']
    snapshot = OUT/'sources/TwoStepOriginal.lean'
    put(snapshot,data)
    fragments.append({'source':str(TWO),'snapshot':str(snapshot),'source_sha256':digest(data),
        'source_bytes':len(data),'imports':imports,'removed_import_lines':removed,
        'namespace':namespace[0],
        'endpoints':[namespace[0]+'.'+s for s in re.findall(r'^#print axioms (\S+)',body.decode(),re.M)],
        'body_sha256':digest(body),'body_bytes':len(body),'_body':body})
    internal = {'P196.'+f['namespace'] for f in fragments}
    external = []
    for fragment in fragments:
        for name in fragment['imports']:
            if name not in internal and name not in external:
                external.append(name)
        for record in fragment['removed_import_lines']:
            record['kind']='internal_draft_import' if record['module'] in internal else 'moved_to_import_union'
    output = ''.join('import '+name+'\n' for name in external).encode()
    output += (b'\n/-! SOURCE ONLY: prospective V2 assembly of five unchanged source bodies.\n'
               b'No theorem receives proof credit from this assembly.\n'
               b'Strict compilation, same-object official replay and imported audits remain pending.\n-/\n')
    for fragment in fragments:
        output += ('\n/-! Frozen body: '+fragment['namespace']+' -/\n').encode()
        fragment['aggregate_start_byte']=len(output)
        output += fragment['_body']
        fragment['aggregate_end_byte_exclusive']=len(output)
        assert digest(output[fragment['aggregate_start_byte']:fragment['aggregate_end_byte_exclusive']])==fragment['body_sha256']
        del fragment['_body']
    endpoints = [e for f in fragments for e in f['endpoints']]
    assert len(fragments)==5 and len(endpoints)==len(set(endpoints))==31
    assert [len(f['endpoints']) for f in fragments]==[5,5,3,4,14]
    put(NEW,output)
    history = []
    for path, expected in PINS.items():
        destination = OUT/'history'/(expected[:12]+'-'+path.name)
        put(destination,path.read_bytes())
        assert sha(path)==expected
        history.append({'original':str(path),'snapshot':str(destination),'sha256':expected})
    for target in old_map['frozen4_before'].values():
        assert sha(target['source'])==target['source_sha256']
        assert sha(target['object'])==target['object_sha256']
    mapping = {'schema':'p196-mechanical-completewidth-continuation-v2',
        'status':'SOURCE_ONLY_NOT_COMPILED','module':MODULE,'source':str(NEW),
        'source_sha256':digest(output),'source_bytes':len(output),'original_draft_count':5,
        'external_import_union':external,'original_fragments':fragments,'endpoints':endpoints,
        'body_identity_check':'Each body equals its exact original source after removal of import lines only. The first four also equal the old05a5c3d7 byte ranges.',
        'original_hypotheses_edited':False,'original_proof_bodies_edited':False,
        'original_namespaces_changed':False,'original_draft_snapshots_unchanged':True,
        'frozen4_before':old_map['frozen4_before'],'frozen4_after':old_map['frozen4_before'],
        'preserved_history':history,'native_processes_launched':0,
        'assembly_proof_credit':0,'compiler_or_checker_run':False}
    mapping_path = OUT/'assembly.json';put(mapping_path,json_bytes(mapping))
    endpoint_path = OUT/'endpoints.json'
    put(endpoint_path,json_bytes({'module':MODULE,'source_sha256':digest(output),
        'assembly_sha256':sha(mapping_path),'endpoints':endpoints}))
    imports = []
    for entry in config['imports']:
        stem=Path(*entry['module'].split('.'))
        source,obj=OVERLAY/stem.with_suffix('.lean'),OVERLAY/stem.with_suffix('.olean')
        for old,new,key in [(entry['source'],source,'source_sha256'),(entry['object'],obj,'object_sha256')]:
            assert sha(old)==entry[key]
            put(new,Path(old).read_bytes())
        replacement=dict(entry)
        replacement.update(source=str(source),object=str(obj))
        imports.append(replacement)
    assert len(imports)==155 and len({i['module'] for i in imports})==155
    assert all(name in {i['module'] for i in imports} for name in external)
    target_stem=Path(*MODULE.split('.'))
    compile_source=OVERLAY/target_stem.with_suffix('.lean');put(compile_source,output)
    target={'module':MODULE,'source':str(NEW),'compile_source':str(compile_source),
            'source_sha256':digest(output),'object':str(OVERLAY/target_stem.with_suffix('.olean')),
            'endpoints':endpoints}
    assert not Path(target['object']).exists(), 'V2 target must still be uncompiled'
    for kind in ['lean','checker']:
        assert sha(config['runtime'][kind])==config['runtime'][kind+'_sha256']
    manifest=dict(config)
    manifest.update(schema='p196-one-module-continuation-v2-inputs-v1',
        status='PROSPECTIVE_PREPARED_INPUTS_NO_NATIVE_PROCESS',target=target,
        overlay=str(OVERLAY),imports=imports,
        limits={'address_space_bytes':3*1024**3,'cpu_seconds':1200,'wall_seconds':1200,'threads':1},
        assembly_manifest={'path':str(mapping_path),'sha256':sha(mapping_path)},
        endpoint_manifest={'path':str(endpoint_path),'sha256':sha(endpoint_path)},
        prospective_only=True,slot_assigned=False,slot_claimed=False,assembly_proof_credit=0,
        preserved_history=history,native_processes_launched=0)
    manifest_path=OUT/'input_manifest.json';put(manifest_path,json_bytes(manifest))
    for path,expected in PINS.items():assert sha(path)==expected
    print(json.dumps({'status':'SOURCE_ONLY_V2_ASSEMBLED','source':str(NEW),
        'source_sha256':sha(NEW),'source_bytes':len(output),'namespaces':5,'endpoints':31,
        'assembly_sha256':sha(mapping_path),'input_manifest_sha256':sha(manifest_path),
        'endpoint_manifest_sha256':sha(endpoint_path),'old_history_unchanged':True,
        'native_processes':0}))

if __name__=='__main__':main()
