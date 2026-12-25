#!/usr/bin/env python3
"""Preserve actual NativeWitness acceptance and both original compile histories; no proof invocation."""
from pathlib import Path
import base64, gzip, hashlib, io, json, os, re, shutil, zipfile

ROOT = Path('/workspace/scratch/41adaf5a294f')
D = ROOT/'inactive_tail_canonicalization/native_witness'
G = D/'official_gate'
OUT = D/'accepted_result'
PLAN = '58f159c4103d66706d506bd76bafefeb96ee285b1373d7e26b5fbeebf5f4b05a'
WRAPPER = 'df3f3cd557496c8efde5638d4cebf864e96bdcf4234d00fc172e287c649a1c71'
HELPER = '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'
PACKET = 'cce26e02126a45f0a21f6da377111910d47e4973'
OFFICIAL_RECEIPT = 'dfc646156b2af2b6f26a24fd4c62ea3340251ccc10c721ae264f392a0e1376d0'
INVOCATION = '3e200edc0a210d55b084546efc3fea97b7bbc340d71a6629d606b55c186b58b3'
EXECUTION_REVIEW = '95b6c2ea3a358a3051f79cac3c83cf624e0ee9b9a79084abc88b87c2e67ab937'
HISTORY = 'f66907226df3ef39a097eda1ef320818f608b9cb9a5f40c65e9c134a9001e84d'
ALLOWED = {'propext','Classical.choice','Quot.sound'}
NAMES = ['InactiveTailNativeWitness']

def need(ok, message):
    if not ok: raise ValueError(message)
def digest(raw): return hashlib.sha256(raw).hexdigest()
def sha(path):
    with path.open('rb') as stream: return hashlib.file_digest(stream,'sha256').hexdigest()
def load(path): return json.loads(path.read_bytes())
def encoded(obj): return (json.dumps(obj,indent=2)+'\n').encode()
def pin(path): return {'sha256':sha(path),'bytes':path.stat().st_size}
def audit(raw, expected):
    text=raw.decode(); pos=0; out={}
    pattern=re.compile(r"\s*'([^'\r\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*")
    while pos<len(text):
        match=pattern.match(text,pos); need(match is not None,'Unexpected audit output')
        name,values=match.groups()
        values=[] if values is None else [s.strip() for s in values.split(',') if s.strip()]
        need(name not in out and len(values)==len(set(values)) and set(values)<=ALLOWED,'Audit name/axioms')
        out[name]=values; pos=match.end()
    need(list(out)==expected,'Ordered complete audits')
    return out
def put(rel, raw):
    path=OUT/rel; path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('xb') as stream: stream.write(raw)
    need(path.read_bytes()==raw,'Written evidence mismatch')
    return {'path':rel,**pin(path)}

def history_payload():
    path=D/'result_preparation/compile_histories_manifest.json'
    need(sha(path)==HISTORY,'Exact two-compile-history manifest')
    raw=path.read_bytes(); manifest=json.loads(raw); members={}
    need([x['attempt'] for x in manifest['attempts']]==['attempt_0001','attempt_0002'],'Both original compile attempts')
    need([x['status'] for x in manifest['attempts']]==['COMPILER_ERROR','COMPILER_SUCCESS'],'Original compile states remain distinct')
    need(sorted(x.name for x in (D/'compile_history/native_witness').iterdir() if x.is_dir())==['attempt_0001','attempt_0002'],'No extra compile attempt')
    for row in manifest['files']:
        source=D/row['path']
        need(source.is_file() and not source.is_symlink() and pin(source)=={'sha256':row['sha256'],'bytes':row['bytes']},'Original compile-history bytes')
        need(row['path'] not in members,'Duplicate compile-history member')
        members[row['path']]=source.read_bytes()
    stream=io.BytesIO()
    with zipfile.ZipFile(stream,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as archive:
        for name,data in sorted(members.items()):
            info=zipfile.ZipInfo(name,date_time=(1980,1,1,0,0,0)); info.compress_type=zipfile.ZIP_DEFLATED
            archive.writestr(info,data)
    packed=stream.getvalue()
    with zipfile.ZipFile(io.BytesIO(packed)) as archive:
        need(archive.testzip() is None and set(archive.namelist())==set(members),'Compile-history archive')
        for name,data in members.items():need(archive.read(name)==data,'Lossless compile-history preservation')
    return raw,manifest,packed

def main():
    need(not OUT.exists() and not (D/'verification.json').exists(),'Result already exists')
    need(sha(G/'plan.json')==PLAN and sha(G/'run_first_replay.py')==WRAPPER and sha(G/'replay_owned_module.py')==HELPER,'Execution sources')
    p=load(G/'plan.json'); review=load(G/'independent_replay_review.json')
    need(p['source_packet_commit']==PACKET and p['source_packet_subdirectory']=='reproduction/actual196_inactive_tail_41ada/native_witness_compile/repaired_execution' and p['module_count']==1 and p['endpoint_count']==5,'Source packet')
    need([r['name'] for r in p['modules']]==NAMES,'Target order')
    need(sha(G/'independent_replay_review.json')==EXECUTION_REVIEW and review['status']=='PASS_INACTIVE_TAIL_NATIVE_WITNESS_FIRST_REPLAY_SOURCE_REVIEW' and review['plan_sha256']==PLAN and review['wrapper_sha256']==WRAPPER and review['helper_sha256']==HELPER,'Independent review')
    need(p['accepted_import_module_count']==66 and p['accepted_imports_compiled']==p['accepted_imports_replayed']==0 and p['source_recompile'] is False,'Old import boundary')
    freeze=load(G/'freeze_receipt.json')
    need(p['per_step_seconds']==1200 and p['address_space_limit_bytes']==8*1024**3,'Limits')
    for path, identity in p['files'].items():
        need(pin(ROOT/path)==identity,'Frozen plan file: '+path)
    need(sorted(x.stem for x in (G/'invocations').glob('*.json'))==sorted(NAMES),'Exact invocation set')
    protected=None; rows=[]; pending=[]; closure_union={}
    for row in p['modules']:
        name=row['name']; module=row['module']; eps=[row['namespace']+'.'+e for e in row['endpoints']]
        ip=G/'invocations'/f'{name}.json'; inv=load(ip)
        rp=ROOT/inv['official_receipt']; rec=load(rp)
        need(sha(ip)==INVOCATION and sha(rp)==OFFICIAL_RECEIPT,'Exact actual first replay and invocation receipt')
        need(rp==G/'transport_kernel_verification'/name/'attempt_0001'/'receipt.json','Owned first receipt path')
        need([x.name for x in rp.parent.parent.glob('attempt_*')]==['attempt_0001'],'No additional official attempt')
        need(inv['status']==rec['status']=='PASS' and inv['module']==rec['module']==module,'Actual successful scope')
        need(inv['plan_sha256']==PLAN and inv['wrapper_sha256']==WRAPPER and inv['helper_sha256']==HELPER,'Actual invocation sources')
        need(inv['official_receipt_sha256']==sha(rp),'Original official receipt identity')
        need(inv['official_replays']==1 and inv['fresh_endpoint_audits']==len(eps) and inv['accepted_import_replays']==0 and inv['source_recompile'] is False,'Actual invocation counts')
        closure=p['closures'][name]
        need(inv['expected_closure']==rec['before']==rec['after']==closure,'Before/after closure')
        need(inv['protected_before']==inv['protected_after'],'Protected evidence changed')
        if protected is None: protected=inv['protected_before']
        need(inv['protected_before']==protected,'NativeWitness replay uses different frozen evidence')
        for m,identity in closure.items():
            need(m not in closure_union or closure_union[m]==identity,'Inconsistent shared module')
            closure_union[m]=identity
        need(rec['compiler_sha256']==p['compiler_sha256'] and rec['checker_sha256']==p['checker_sha256'],'Runtime pins')
        need(rec['endpoints']==eps and rec['source_recompile'] is False and rec['timeout_per_step']==1200 and rec['address_space_limit_bytes']==8*1024**3,'Actual limits and endpoints')
        steps=rec['steps']; need([s['stage'] for s in steps]==['official_kernel_replay','imported_axiom_audit'] and all(s['returncode']==0 for s in steps),'Completed stages')
        for step in steps: need(sha(rp.parent/(step['stage']+'.log'))==step['log_sha256'],'Stage log pin')
        need((rp.parent/'official_kernel_replay.log').read_text().strip()=='replaying '+module,'Exact replay target')
        expected_query='import '+module+'\n'+'\n'.join('#print axioms '+e for e in eps)+'\n'
        need((rp.parent/'AxiomAudit.lean').read_text()==expected_query,'Exact fresh audit query')
        axioms=audit((rp.parent/'imported_axiom_audit.log').read_bytes(),eps)
        need(axioms==inv['ordered_axiom_audit'],'Recorded axiom audit')
        cp=ROOT/row['compile_receipt']; cr=load(cp); sp=ROOT/row['source']; op=ROOT/row['object']; log=ROOT/row['compile_log']; snap=ROOT/row['source_snapshot']
        need(sha(cp)==row['compile_receipt_sha256'] and sha(log)==row['compile_log_sha256'],'Compile evidence identity')
        need(cr['status']=='COMPILER_SUCCESS' and cr['returncode']==0 and cr['module']==module,'Actual successful compile')
        need(sha(sp)==sha(snap)==cr['source_sha256']==row['source_sha256'],'Source identity')
        need(sha(op)==cr['object_sha256']==row['object_sha256'] and op.stat().st_size==cr['object_bytes']==row['object_bytes'],'Same compiled object')
        need(op.read_bytes()[:5]==b'olean' and sha(cp.parent/'module.olean')==sha(op),'Original compiled object retained')
        need(cr['compiler_log_sha256']==sha(log) and cr['compiler_sha256']==p['compiler_sha256'] and cr['harness_sha256']==row['compile_harness_sha256'],'Compile source/tool/log pins')
        need(cr['protected_inputs_unchanged'] is True and cr['protected_inputs_before']==cr['protected_inputs_after'],'Compile protected inputs')
        need(cr['official_replay'] is False and cr['old_import_build'] is False and cr['virtual_memory_limit_bytes']==8*1024**3 and cr['timeout_seconds']<=1200,'Compile scope and caps')
        native=ROOT/'anchored_successor_normalization/native/lean'
        for m,identity in closure.items():
            src=native.joinpath(*m.split('.')).with_suffix('.lean'); obj=src.with_suffix('.olean')
            need(sha(src)==identity['source'] and sha(obj)==identity['object'],'Current exact closure')
            need(cr['protected_inputs_before'][str(src)]==identity['source'],'Compile-time imported source')
            if m!=module: need(cr['protected_inputs_before'][str(obj)]==identity['object'],'Compile-time imported object')
        files=[('sources/'+module.replace('.','/')+'.lean.txt',sp),('evidence/'+name+'/compile_receipt.json',cp),('evidence/'+name+'/compiler.log',log),('evidence/'+name+'/source.lean.snapshot',snap),('evidence/'+name+'/invocation.json',ip)]
        for leaf in ['receipt.json','official_kernel_replay.log','imported_axiom_audit.log','AxiomAudit.lean']:
            files.append(('evidence/'+name+'/official/'+(leaf+'.txt' if leaf.endswith('.lean') else leaf),rp.parent/leaf))
        pending.append((row,files,op))
        rows.append({'name':name,'module':module,'source_sha256':sha(sp),'object_sha256':sha(op),'object_bytes':op.stat().st_size,'endpoints':eps,'ordered_axiom_audit':axioms,'compile_receipt_sha256':sha(cp),'official_receipt_sha256':sha(rp),'invocation_receipt_sha256':sha(ip),'first_official_replay':True,'compile_seconds':cr['wall_seconds'],'replay_seconds':steps[0]['seconds'],'audit_seconds':steps[1]['seconds'],'closure_modules':len(closure),'source_recompiles_during_official_gate':0,'old_import_replays':0})
    need(len(protected)==627 and len(closure_union)==67,'Complete protected and transitive scope')
    for path,h in protected.items(): need(sha(ROOT/path)==h,'Post-proof changed protected input: '+path)
    need({m:h for m,h in closure_union.items() if m not in {r['module'] for r in rows}}==p['accepted_module_pins'],'Exact66 imported module identities')
    history_raw,history_manifest,history_zip=history_payload()
    OUT.mkdir()
    all_files=[put('assembly/assembler.py',Path(__file__).read_bytes()),put('assembly/derivation.json',(D/'result_preparation/assembler_derivation.json').read_bytes()),put('assembly/accepted_inactive_tail_assembler.py.txt',(D/'result_preparation/accepted_inactive_tail_assembler.py.txt').read_bytes())]
    all_files.append(put('history/compile_histories_manifest.json',history_raw))
    all_files.append(put('history/compile_histories.zip.b64',base64.b64encode(history_zip)+b'\n'))
    preparation=G/'source_checkpoint/P196_InactiveTail_NativeWitness_First_Replay_Preparation.zip'
    need(sha(preparation)=='e9aebad994fa177a831db465c92f7b571a1323158e13ba8085a51fcc8a7f662d','Original first-gate preparation archive')
    all_files.append(put('history/first_official_preparation.zip.b64',base64.b64encode(preparation.read_bytes())+b'\n'))
    for (row,files,op),record in zip(pending,rows,strict=True):
        record['files']=[put(rel,path.read_bytes()) for rel,path in files]
        raw=op.read_bytes(); packed=gzip.compress(raw,mtime=0)
        need(gzip.decompress(packed)==raw,'Lossless object transport')
        rel='objects/'+row['module'].replace('.','/')+'.olean.gz.b64'
        rec=put(rel,base64.b64encode(packed)+b'\n')
        rec.update(encoding='gzip-mtime0-base64',decoded_sha256=digest(raw),decoded_bytes=len(raw),gzip_sha256=digest(packed),gzip_bytes=len(packed))
        record['object_transport']=rec
        all_files.extend(record['files']); all_files.append({k:v for k,v in rec.items() if k in ['path','sha256','bytes']})
    for leaf in ['plan.json','freeze_receipt.json','independent_replay_review.json','run_first_replay.py','replay_owned_module.py','freeze_actual_plan.py','source_scope.py.inc','wrapper_derivation.json','run_first_replay.py.template','independent_freezer_review.json','source_packet_manifest.json','publication_readback.json']:
        all_files.append(put('execution/'+leaf,(G/leaf).read_bytes()))
    for leaf in ['endpoint_plan.json','import_inventory.json']:
        all_files.append(put('source_packet/'+leaf,(D/'proof_repair_0001'/leaf).read_bytes()))
    inherited=ROOT/'anchored_successor_normalization/verification.json'
    reachable=ROOT/'anchored_reachable_normalization/verification.json'
    all_files.append(put('inherited/reachable_3_7_verification.json',reachable.read_bytes()))
    all_files.append(put('inherited/anchored_successor_4_16_verification.json',inherited.read_bytes()))
    bridge=ROOT/'anchored_reachable_constructor/verification.json'
    need(sha(bridge)=='a7b9167590a9506ccf8d00cdaaacf8cdfe3f772383b870c7a1ab381007866713','Separate accepted Bridge1/3')
    all_files.append(put('inherited/bridge_1_3_verification.json',bridge.read_bytes()))
    inactive=ROOT/'inactive_tail_canonicalization/verification.json'
    need(sha(inactive)=='f490018cad21be841f4dec3f3247c93e1f191073d840bb992f884d8332bd79b0','Separate accepted InactiveTail1/14')
    all_files.append(put('inherited/inactive_tail_1_14_verification.json',inactive.read_bytes()))
    restored=D/'import_recovery/accepted_imports_restoration.json'
    need(sha(restored)=='4237c852bb3d982af77f886a47f90e2a032c071eb4141998a90fde467593f79b','Exact additional15 imported source/object restoration')
    all_files.append(put('inherited/additional_15_imports_restoration.json',restored.read_bytes()))
    report={'schema':'p196-inactive-tail-native-witness-full-verification-v1','status':'PASS','scope':'The sole new NativeWitness module and five endpoints. Existing ReachableNormal plus original native closure and global safety witnesses transport to resetTail with active entries preserved and inactive entries false; no concrete DIMACS map, full-CNF equivalence or decimal196 conclusion','source_packet_commit':PACKET,'source_packet_subdirectory':p['source_packet_subdirectory'],'compile_histories':history_manifest['attempts'],'compile_history_manifest_sha256':HISTORY,'compile_history_zip_sha256':digest(history_zip),'module_count':1,'fresh_kernel_replays':1,'fresh_endpoint_audits':5,'axiom_free_endpoints':sum(not a for r in rows for a in r['ordered_axiom_audit'].values()),'incomplete_modules':0,'accepted_dependency_modules':66,'accepted_dependency_compiles':0,'accepted_dependency_replays':0,'source_recompiles_during_official_gate':0,'protected_file_count':627,'logical_module_count':67,'compiler_sha256':p['compiler_sha256'],'checker_sha256':p['checker_sha256'],'plan_sha256':PLAN,'wrapper_sha256':WRAPPER,'helper_sha256':HELPER,'independent_execution_review_sha256':sha(G/'independent_replay_review.json'),'source_endpoint_plan_sha256':p['source_endpoint_plan_sha256'],'published_endpoint_plan_sha256':p['published_endpoint_plan_sha256'],'import_inventory_sha256':p['import_inventory_sha256'],'address_space_limit_bytes':8*1024**3,'timeout_per_step':1200,'allowed_axioms':p['allowed_axioms'],'inherited_valid_pair_letter_language_preservation':True,'all_raw_Word_language_equivalence':False,'requires_reachable_normal_and_existing_native_witnesses':True,'all_states_reachable_assumption':False,'tail_labels_required_reachable':False,'inherited_joint_reachable_and_anchor_prefix_normal_form':True,'canonical_inactive_tail_preserved':True,'native_existing_witness_transport_proved':True,'original_native_closure_rows_preserved':True,'original_four_state_global_safety_preserved':True,'active_Rc_X_safety_entries_unchanged':True,'inactive_Rc_X_safety_entries_false':True,'concrete_dimacs_map_claimed':False,'full_native_cnf_equivalence_claimed':False,'invariant_existence_asserted':False,'all_time_196_claim':False,'native_queries':0,'arithmetic_trajectories':0,'assembly_compiler_calls':0,'assembly_checker_calls':0,'assembly_controls':0,'refs_changed':False,'main_changed':False,'modules':rows,'accepted_module_pins':p['accepted_module_pins'],'protected_inputs':protected,'inherited_proof_groups':[{'name':'AnchoredReachableOrder','module_count':3,'endpoint_count':7,'verification_sha256':sha(reachable),'replayed_here':False},{'name':'AnchoredSuccessorOrder','module_count':4,'endpoint_count':16,'verification_sha256':sha(inherited),'replayed_here':False},{'name':'AnchorPrefixBridge','module_count':1,'endpoint_count':3,'verification_sha256':sha(bridge),'replayed_here':False},{'name':'InactiveTail','module_count':1,'endpoint_count':14,'verification_sha256':sha(inactive),'replayed_here':False}],'separate_uncombined_groups':['IncomingProfile 9/62 remains independently bound by its own prior receipt.','The prior3/7,4/16,Bridge1/3 and InactiveTail1/14 remain separately accepted imports. This1/5 report transports the original existing native Rc/X and safety witnesses; it does not identify a concrete DIMACS variable map.'],'assembler_sha256':sha(Path(__file__))}
    raw=encoded(report)
    all_files.append(put('verification.json',raw))
    with (D/'verification.json').open('xb') as stream: stream.write(raw)
    manifest={'schema':'p196-inactive-tail-native-witness-accepted-result-files-v1','status':'EXACT_EXISTING_PROOF_EVIDENCE_ASSEMBLED','verification_sha256':digest(raw),'source_packet_commit':PACKET,'files':all_files,'object_transports':[r['object_transport'] for r in rows],'compiler_calls':0,'checker_calls':0,'native_queries':0,'accepted_import_replays':0}
    put('accepted_result_manifest.json',encoded(manifest))
    before={path:sha(ROOT/path) for path in protected}
    need(before==protected,'Assembly altered a protected input')
    readback={'schema':'p196-inactive-tail-native-witness-accepted-result-readback-v1','status':'PASS','verification_sha256':digest(raw),'manifest_sha256':sha(OUT/'accepted_result_manifest.json'),'modules':1,'endpoints':5,'protected_files':627,'source_packet_commit':PACKET,'files_verified':len(all_files),'all_bytes_match':all(pin(OUT/x['path'])=={'sha256':x['sha256'],'bytes':x['bytes']} for x in all_files),'proof_calls':0,'assembler_sha256':sha(Path(__file__))}
    need(readback['all_bytes_match'],'Result readback')
    put('readback.json',encoded(readback))
    checkpoint=D/'accepted_result_checkpoint'; checkpoint.mkdir(exist_ok=False)
    archive_path=checkpoint/'P196_InactiveTailNativeWitness_1_Module_5_Endpoints_PASS.zip'
    payload={f.relative_to(OUT).as_posix():f.read_bytes() for f in OUT.rglob('*') if f.is_file()}
    with zipfile.ZipFile(archive_path,'x',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as archive:
        for name,data in sorted(payload.items()):archive.writestr(name,data)
    with zipfile.ZipFile(archive_path) as archive:
        need(archive.testzip() is None and set(archive.namelist())==set(payload),'Accepted archive member/CRC readback')
        for name,data in payload.items():need(archive.read(name)==data,'Accepted archive bytes')
    archive_receipt={'schema':'p196-inactive-tail-native-witness-accepted-library-archive-v1','status':'PASS_EXISTING_PROOF_EVIDENCE_PRESERVATION','archive':str(archive_path),'bytes':archive_path.stat().st_size,'sha256':sha(archive_path),'members':len(payload),'verification_sha256':digest(raw),'proof_calls':0}
    with (checkpoint/'archive_readback.json').open('xb') as stream:stream.write(encoded(archive_receipt))
    print(json.dumps({'readback':readback,'archive':archive_receipt},indent=2))

if __name__=='__main__': main()
