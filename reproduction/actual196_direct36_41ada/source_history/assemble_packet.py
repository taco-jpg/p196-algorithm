#!/usr/bin/env python3
"""Freeze source-only36 payloads; no constructor, proof guard, or control import."""
from pathlib import Path
import ast, hashlib, json, subprocess
import yaml

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
PACKET=HERE/'packet'
OLD=ROOT/'first37_anchored_constructor/packet'
PROOF=ROOT/'anchored_reachable_constructor/native_binding'
OPS=HERE/'operations'
OLD_MANIFEST='f8b73d9b75894de5412b802593e8aa1ba4acf67d09c51ebd880f2f4bd3ff554b'
DELTA='470678b4c2c3cb645e27e9bc164c1d35100cfa15b97bf836e68b1b0799fa05a2'
ACTUAL_READBACK='979f52035272c34d4d5df83f1c1e6a80a7387132b30040f5ad3c632c00e7de1d'
PREDECESSOR='edbe0442996443146c20429421edf769b6c2d4a0d3a25fe9d45f3303aadaf7e1'
REPLACED={'dfa196_search/'+x for x in ('direct37_binding.json','direct37_records.py',
    'prefix_exclusion_direct37.py','run_actual196_direct37.py')}

def need(ok,message):
    if not ok:raise ValueError(message)

def sha(raw):return hashlib.sha256(raw).hexdigest()
def enc(value):return (json.dumps(value,indent=2)+'\n').encode()
def bound(path,expected):
    need(path.is_file() and not path.is_symlink(),'Regular input required: '+str(path))
    raw=path.read_bytes();need(sha(raw)==expected,'Source binding changed: '+str(path));return raw

def install(path,raw):
    need(not path.is_symlink(),'Symlink destination')
    need(not path.exists() or path.read_bytes()==raw,'Different frozen file: '+str(path))
    path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(raw)

def source_overlay():
    old_raw=bound(OLD/'manifest.json',OLD_MANIFEST);old=json.loads(old_raw)
    delta_raw=bound(PACKET/'source_derivation.json',DELTA);delta=json.loads(delta_raw)
    proof_raw=bound(PROOF/'readback/attempt_0001/readback.json',ACTUAL_READBACK);proof=json.loads(proof_raw)
    need(proof['status']=='PASS_ACTUAL_REACHABLE_CUTOFF_COPY_READBACK' and
         proof['source_file_count']==57 and proof['copied_file_count']==59 and proof['original_inputs_unchanged'] is True,
         'Actual accepted4/10 readback required')
    proof_rows=[{'path':k,**v}for k,v in proof['source_files'].items()]
    groups=[('unchanged37',OLD/'source',[r for r in old['files']if r['path']not in REPLACED]),
            ('distinct36',PACKET/'source',delta['files']),('accepted_reachable4_10',PROOF/'source',proof_rows)]
    union={};origins={};duplicates=[]
    for label,base,rows in groups:
        need(len(rows)==len({r['path']for r in rows}),'Duplicate input path')
        for row in rows:
            rel=Path(row['path']);need(not rel.is_absolute() and '..'not in rel.parts,'Unsafe source path')
            raw=bound(base/rel,row['sha256']);need(len(raw)==row['bytes'],'Source length mismatch')
            if str(rel).endswith('.py'):ast.parse(raw,filename=str(rel))
            if row['path']in union:
                need(union[row['path']]==raw,'Different overlapping source');duplicates.append(row['path'])
            union[row['path']]=raw;origins.setdefault(row['path'],[]).append(label)
    need([len(g[2])for g in groups]==[103,6,57] and len(union)==165 and
         duplicates==['dfa196_search/reachable_cutoff_gate.py'],'Exact165-source union differs')
    for name,raw in union.items():install(PACKET/'source'/name,raw)
    actual={p.relative_to(PACKET/'source').as_posix()for p in(PACKET/'source').rglob('*')if p.is_file()}
    need(actual==set(union),'Unexpected source payload')
    rows=[{'path':k,'bytes':len(union[k]),'sha256':sha(union[k]),'origins':origins[k]}for k in sorted(union)]
    prior=bound(HERE/'original37/original_terminal_readback.json',PREDECESSOR)
    install(PACKET/'predecessor_readback.json',prior)
    receipt={'schema':'p196-first36-source-overlay-assembly-v1','status':'PASS_EXACT_DISTINCT36_SOURCE_OVERLAY',
        'original37_manifest_sha256':sha(old_raw),'source_derivation_sha256':sha(delta_raw),
        'reachable_evidence_readback_sha256':sha(proof_raw),'predecessor_readback_sha256':sha(prior),
        'unchanged_original37_payloads':103,'distinct36_source_payloads':6,'accepted_reachable_proof_payloads':57,
        'identical_overlap_paths':duplicates,'source_files':165,'source_bytes':sum(r['bytes']for r in rows),
        'driver_source_manifest_entries':33,'files':rows,'source_imports':0,'constructor_queries':0,
        'solver_calls':0,'compiler_calls':0,'kernel_replays':0,'controls_repeated':False,'p196_status':'UNRESOLVED'}
    install(PACKET/'source_overlay_readback.json',enc(receipt))
    return old,receipt


def operations():
    d=json.loads((OPS/'source_derivation.json').read_bytes());checks=[];bash_count=0
    need(d['status']=='SOURCE_ONLY_NOT_EXECUTED' and d['reachable_proof_context']['readback_sha']==ACTUAL_READBACK,
         'Actual-readback operational derivation required')
    for row in d['files']:
        name=row['path'];raw=bound(OPS/name,row['sha256']);need(len(raw)==row['bytes'],'Wrapper length mismatch')
        text=raw.decode();inverse=text
        for e in reversed(row['edits']):
            i=e['offset'];need(inverse[i:i+len(e['after'])]==e['after'],'Operational inverse offset differs')
            inverse=inverse[:i]+e['before']+inverse[i+len(e['after']):]
        original=bound(HERE/'original37/operations'/name.replace('direct36','direct37'),row['original_sha256'])
        need(inverse.encode()==original,'Exact original37 operational inverse differs')
        if name.endswith('.py'):ast.parse(raw,filename=name)
        else:
            y=yaml.load(text,Loader=yaml.BaseLoader)
            need(y['on']['push']['branches']==['research/41ada-actual196-direct36-reachable'] and
                 y['concurrency']['cancel-in-progress']=='false','Owned branch or concurrency changed')
            for job in y['jobs'].values():
                need(job['if']=='github.run_attempt == 1','First-attempt guard changed')
                for step in job['steps']:
                    if 'run'in step:
                        subprocess.run(['bash','-n'],input=step['run'].encode(),check=True,capture_output=True);bash_count+=1
            need('            reproduction/actual196_direct37_41ada\n'in text and
                 '            reproduction/actual196_direct36_41ada\n'in text,'Parent checkout omitted')
        target=PACKET/('workflow_drafts/'+name if name.endswith('.yml')else name)
        install(target,raw);install(PACKET/'operations_history/original37'/name.replace('direct36','direct37'),original)
        install(PACKET/'operations_history/diffs'/(name+'.diff'),(OPS/(name+'.diff')).read_bytes())
        checks.append({k:row[k]for k in('path','bytes','sha256','original_sha256','inverse_recovery')})
    need(len(checks)==5,'Five operational files required')
    report={'schema':'p196-direct36-operations-static-readback-v1','status':'PASS_SOURCE_ONLY_SYNTAX_AND_EXACT_INVERSES',
        'files':checks,'bash_syntax_blocks':bash_count,'python_source_files':3,'yaml_workflows':2,
        'actual_readback_interface':{'source_files':'57 path-to-identity records','copied_files':'59 run records retained in original readback',
            'constructor_uses':'source_files','original_readback_bytes_unchanged':True},
        'wrapper_executions':0,'proof_guard_calls':0,'solver_calls':0,'Lean_calls':0,'control_replays':0}
    install(PACKET/'operations_static_checks.json',enc(report));install(PACKET/'operations_derivation.json',(OPS/'source_derivation.json').read_bytes())
    return report


def provenance():
    copies={
        'incoming_profile_pin.json':OLD/'incoming_profile_pin.json',
        'incoming_profile_proof_readback.json':OLD/'incoming_profile_proof_readback.json',
        'anchored_successor_pin.json':OLD/'anchored_successor_pin.json',
        'anchored_successor_proof_readback.json':OLD/'anchored_successor_proof_readback.json',
        'reachable_cutoff_pin.json':PROOF/'reachable_cutoff_pin.json',
        'reachable_cutoff_proof_readback.json':PROOF/'readback/attempt_0001/readback.json',
        'reachable_run_copy/reachable_cutoff_gate_pin.json':PROOF/'readback/attempt_0001/copied_run/reachable_cutoff_gate_pin.json',
        'reachable_run_copy/reachable_cutoff_gate_identity.json':PROOF/'readback/attempt_0001/copied_run/reachable_cutoff_gate_identity.json',
        'reviews/reachable_cutoff_guard.json':PROOF/'independent_source_review.json',
        'reviews/reachable_cutoff_adapter.json':ROOT/'post_v13_defect_delta/reachable_cutoff_adapter_source_review.json',
        'theorem_map.json':ROOT/'anchored_reachable_constructor/theorem_map.json',
        'accounting.json':ROOT/'anchored_reachable_constructor/accounting.json',
        'source_history/derive_direct36.py':HERE/'derive_direct36.py',
        'source_history/derive_operations.py':HERE/'derive_operations.py',
        'source_history/assemble_packet.py':Path(__file__),
        'history/original37/manifest.json':OLD/'manifest.json',
        'history/original37/preparation_pass.json':OLD/'preparation_pass.json',
        'history/original37/source_review.json':OLD/'source_review.json',
    }
    for f in(HERE/'original37/dfa196_search').iterdir():
        if f.is_file():copies['history/original37/sources/'+f.name+'.snapshot']=f
    for f in(HERE/'controls').iterdir():
        if f.is_file():copies['new_adapter_controls/'+f.name]=f
    for name,path in copies.items():install(PACKET/name,path.read_bytes())
    need(sha((PACKET/'new_adapter_controls/result.json').read_bytes())==
         '3070ba821e8ebe86724d3ac2ee9748eb40e4ec6a44be5f4bb41109059e5890d9','Original new-control result changed')
    need(sha((PACKET/'new_adapter_controls/independent_controls_review.json').read_bytes())==
         'a5803fb05cf1c4371c35e601654e8d1d1729ecac9e919a9880a3049d6a508719','Control source review changed')
    return copies


def main():
    need(not(PACKET/'manifest.json').exists(),'Preserve the already frozen packet')
    old,assembly=source_overlay();ops=operations();provenance()
    manifest={k:v for k,v in old.items()if k!='files'}
    manifest.update(schema='p196-reachable-cutoff-direct36-v1',states=36,parent_states=37,
        parent_source_commit='8d91d3b8cb0c5ff5a715035e8bdcfba575d3b26a',
        closure_clauses=15247441,global_safety_clauses=97633,
        anchored_clauses=23956,anchored_new_variables=6096,
        reachable_cutoff_order=True,reachable_cutoff_lean_status='FULL_PASS_4_SOURCE_10_ENDPOINTS',
        reachable_clauses=12951,reachable_new_variables=16,reachable_literals=2460166,
        reachable_maximum_clause_length=685,
        prepare_source_sha256=sha((PACKET/'prepare.py').read_bytes()),
        source_derivation_sha256=DELTA,predecessor_readback_sha256=PREDECESSOR,
        reachable_proof_pin_sha256=sha((PACKET/'reachable_cutoff_pin.json').read_bytes()),
        reachable_proof_readback_sha256=ACTUAL_READBACK,
        new_adapter_controls={'path':'new_adapter_controls/result.json',
            'sha256':sha((PACKET/'new_adapter_controls/result.json').read_bytes()),
            'source_review_path':'new_adapter_controls/independent_controls_review.json',
            'source_review_sha256':sha((PACKET/'new_adapter_controls/independent_controls_review.json').read_bytes()),
            'program_sha256':sha((PACKET/'new_adapter_controls/test_reachable_cutoff.py').read_bytes()),
            'executed_once_by_root':True,'repeated_here':False},
        files=[{k:r[k]for k in('path','bytes','sha256')}for r in assembly['files']])
    need(manifest['prepare_source_sha256']=='a7d9831b2bbc39cadf4b9a5cf084f237b59b4a8cd0a627211acf9a0f935f934c',
         'Unexpected exact preparation wrapper')
    install(PACKET/'manifest.json',enc(manifest))
    note=('# Distinct36 original-DFA constructor source packet\n\n'
        'This inert packet retains every original seed, global-safety, full-closure, recovered-evidence, fixed-anchor and candidate check from the completed37 constructor. '
        'It changes the state count to36 and adds the reviewed reachable-cutoff adapter after the unchanged first380 anchored-successor block. '
        'An unknown cutoff20<=K<=36 restricts only reachable-prefix rows; unused tail rows remain unconstrained by the new block. '
        'The bridge proves that one original-language-preserving representative satisfies both order conditions.\n\n'
        'Separate accepted scopes are incoming-profile9/62, anchored-successor4/16, and reachable-cutoff4/10 (the latter is the accepted3/7 plus Bridge1/3). '
        'No current-main or whole-repository acceptance is asserted. The165 source/evidence payloads consist of103 unchanged37 paths,6 new source files and57 reachable proof files, with one identical guard overlap.\n\n'
        'The new block has12951 clauses,16 variables,2460166 literals and maximum width685. Original closure is15247441 clauses; global safety97633. '
        'All6805 recovered refinements remain unchanged. Root performed the newly reviewed adapter-only controls once; this packet copies their result without repeating them.\n\n'
        'The complete37 query ended UNKNOWN and is preserved by the exact original readback edbe0442996443146c20429421edf769b6c2d4a0d3a25fe9d45f3303aadaf7e1. '
        'It supplies neither an exclusion theorem nor reusable native search state. The36 constructor has not run.\n\n'
        'Both workflow drafts use research/41ada-actual196-direct36-reachable. Root owns independent final review, immutable publication, runtime preparation, original-artifact intake and the single future construction dispatch. '
        'There is no fabricated preparation_pass.json, dispatch.json, successful run, candidate, or Lean certificate. The36 candidate consumer remains a separate pending task.\n')
    install(PACKET/'README.md',note.encode())
    summary={'schema':'p196-first36-complete-inert-packet-freeze-v1','status':'FROZEN_FOR_COMPLETE_INDEPENDENT_REVIEW',
        'manifest_sha256':sha((PACKET/'manifest.json').read_bytes()),'source_files':165,'source_bytes':assembly['source_bytes'],
        'prepare_source_sha256':manifest['prepare_source_sha256'],
        'launch_source_sha256':sha((PACKET/'launch.py').read_bytes()),
        'intake_source_sha256':sha((PACKET/'intake_preparation.py').read_bytes()),
        'workflow_sha256':{r['path']:r['sha256']for r in ops['files']if r['path'].endswith('.yml')},
        'separate_proof_scopes':[[9,62],[4,16],[4,10]],'reachable_proof_pin_sha256':manifest['reachable_proof_pin_sha256'],
        'reachable_readback_sha256':ACTUAL_READBACK,'predecessor_readback_sha256':PREDECESSOR,
        'branch':'research/41ada-actual196-direct36-reachable','source_imports':0,'preparation_executions':0,
        'constructor_queries':0,'solver_calls':0,'compiler_calls':0,'kernel_replays':0,'controls_repeated':False,
        'independent_constructor_review':'PENDING_ROOT','p196_status':'UNRESOLVED'}
    install(PACKET/'source_freeze_summary.json',enc(summary))
    files=[]
    for path in sorted(PACKET.rglob('*')):
        if path.is_file():
            need(not path.is_symlink(),'No symlinks in frozen packet')
            raw=path.read_bytes();files.append({'path':path.relative_to(PACKET).as_posix(),
                'bytes':len(raw),'sha256':sha(raw),
                'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()})
    inventory={'schema':'p196-first36-complete-inert-packet-inventory-v1','status':'EXACT_LOCAL_BYTES_FROZEN_PENDING_REVIEW',
        'files':files,'file_count':len(files),'total_bytes':sum(r['bytes']for r in files),'manifest_sha256':summary['manifest_sha256'],
        'source_files':165,'proof_or_native_execution':False}
    install(HERE/'packet_inventory.json',enc(inventory));install(HERE/'packet_freeze_readback.json',enc(summary))
    print(json.dumps({**summary,'packet_files':len(files),'packet_bytes':inventory['total_bytes']}))


if __name__=='__main__':main()
