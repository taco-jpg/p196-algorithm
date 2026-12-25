#!/usr/bin/env python3
"""Preserve actual ProfileRcLeastWitness first acceptance and original compile history; no proof invocation."""
from pathlib import Path
import base64, gzip, hashlib, io, json, os, re, shutil, zipfile

ROOT = Path('/workspace/scratch/41adaf5a294f')
D = ROOT/'profile_rc_least_witness'
G = D/'official_gate'
OUT = D/'accepted_result'
PLAN = 'e1829364783888bdb399d4da56a652d0092f35e6da00bd45e3aafa1104ee66d3'
WRAPPER = '910616907cc6184e67d84ae92873a1ca74bee5ab3076c7ee2a961baf048f4c92'
HELPER = '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'
PACKET = '90eaa8963758490b92819069974f0bab7a39214a'
OFFICIAL_RECEIPT = '5648eca9cd6fb7637c1f700b9e609711f2bee5d0928642c808dbf9560505b622'
INVOCATION = '3a5a22996bf0b29dd07d2c874d3005fe58f50b15f65f2add3130e5a2e43b1a77'
EXECUTION_REVIEW = 'e9ae60b64c4da6aba48362f1e5939df701cb1deb68d7e8f7b8721ce53c7852fa'
HISTORY = '67ea273d23c60d2a405fc85023a7508d63b6b7995b4d2e2960626ead76baeb37'
PROTECTED_COUNT = 968
ALLOWED = {'propext','Classical.choice','Quot.sound'}
NAMES = ['ProfileRcLeastWitness']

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
    need(sha(path)==HISTORY,'Exact original successful compile-history manifest')
    raw=path.read_bytes(); manifest=json.loads(raw); members={}
    need([x['attempt'] for x in manifest['attempts']]==['attempt_0001'],'Original compile attempts')
    need([x['status'] for x in manifest['attempts']]==['COMPILER_SUCCESS'],'Original compile states retained')
    need(sorted(x.name for x in (D/'compile_history/ProfileRcLeastWitness').iterdir() if x.is_dir())==['attempt_0001'],'No extra compile attempt')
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
    need(all(re.fullmatch(r'[0-9a-f]{64}',v) for v in [OFFICIAL_RECEIPT,INVOCATION,EXECUTION_REVIEW])
         and isinstance(PROTECTED_COUNT,int) and PROTECTED_COUNT>0,'Actual original successful proof receipts must be bound first')
    need(not OUT.exists() and not (D/'verification.json').exists(),'Result already exists')
    need(sha(G/'plan.json')==PLAN and sha(G/'run_first_replay.py')==WRAPPER and sha(G/'replay_owned_module.py')==HELPER,'Execution sources')
    p=load(G/'plan.json'); review=load(G/'independent_replay_review.json')
    need(p['source_packet_commit']==PACKET and p['source_packet_subdirectory']=='reproduction/actual196_profile_rc_least_witness_41ada/source_packet' and p['module_count']==1 and p['endpoint_count']==8,'Source packet')
    need([r['name'] for r in p['modules']]==NAMES,'Target order')
    need(sha(G/'independent_replay_review.json')==EXECUTION_REVIEW and review['status']=='PASS_PROFILE_RC_LEAST_WITNESS_FIRST_REPLAY_SOURCE_REVIEW' and review['plan_sha256']==PLAN and review['wrapper_sha256']==WRAPPER and review['helper_sha256']==HELPER,'Independent review')
    need(p['accepted_import_module_count']==78 and p['accepted_imports_compiled']==p['accepted_imports_replayed']==0 and p['source_recompile'] is False,'Old import boundary')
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
        need(inv['protected_before']==protected,'Least-witness replay uses different frozen evidence')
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
    need(len(protected)==PROTECTED_COUNT and len(closure_union)==79,'Complete protected and transitive scope')
    for path,h in protected.items(): need(sha(ROOT/path)==h,'Post-proof changed protected input: '+path)
    need({m:h for m,h in closure_union.items() if m not in {r['module'] for r in rows}}==p['accepted_module_pins'],'Exact78 imported module identities')
    history_raw,history_manifest,history_zip=history_payload()
    ancillary=[D/'first_compile_installation.json',D/'first_compile_operations_review.json',D/'source_api_review.json',D/'compiled_export/strict_compile_readback.json',D/'compiled_export/compiled_export_manifest.json',G/'root_review_populated_boundary.py',ROOT/'inactive_tail_concrete_witness/import_recovery/accepted_imports_restoration.json',ROOT/'inactive_tail_concrete_witness/source_packet/accepted_api/incoming_profile_pin.json',ROOT/'inactive_tail_concrete_witness/verification.json']
    for extra in history_manifest['extra_files']:
        need(pin(D/extra['path'])=={'sha256':extra['sha256'],'bytes':extra['bytes']},'Original compile/review metadata: '+extra['path'])
    ancillary += [G/leaf for leaf in ['plan.json','freeze_receipt.json','independent_replay_review.json','run_first_replay.py','replay_owned_module.py','freeze_actual_plan.py','source_scope.py.inc','wrapper_derivation.json','run_first_replay.py.template','independent_freezer_review.json','source_preparation.json','freezer_derivation.json','scope_derivation.json']]
    need(all(path.is_file()for path in ancillary),'Complete retained preparation inputs')
    OUT.mkdir()
    all_files=[put('assembly/assembler.py',Path(__file__).read_bytes()),put('assembly/derivation.json',(D/'result_preparation/assembler_derivation.json').read_bytes()),put('assembly/accepted_reverse_assembler.py.txt',(D/'result_preparation/accepted_reverse_assembler.py.txt').read_bytes())]
    all_files.append(put('history/compile_histories_manifest.json',history_raw))
    all_files.append(put('history/compile_histories.zip.b64',base64.b64encode(history_zip)+b'\n'))
    for extra in history_manifest['extra_files']:
        all_files.append(put('reviews/'+extra['path'],(D/extra['path']).read_bytes()))
    for folder,prefix in [(G/'history','execution/history'),(D/'compiled_export/prepared_source','compiled_preparation')]:
        for path in sorted(folder.rglob('*')):
            if path.is_file(): all_files.append(put(prefix+'/'+path.relative_to(folder).as_posix(),path.read_bytes()))
    for (row,files,op),record in zip(pending,rows,strict=True):
        record['files']=[put(rel,path.read_bytes()) for rel,path in files]
        raw=op.read_bytes(); packed=gzip.compress(raw,mtime=0)
        need(gzip.decompress(packed)==raw,'Lossless object transport')
        rel='objects/'+row['module'].replace('.','/')+'.olean.gz.b64'
        rec=put(rel,base64.b64encode(packed)+b'\n')
        rec.update(encoding='gzip-mtime0-base64',decoded_sha256=digest(raw),decoded_bytes=len(raw),gzip_sha256=digest(packed),gzip_bytes=len(packed))
        record['object_transport']=rec
        all_files.extend(record['files']); all_files.append({k:v for k,v in rec.items() if k in ['path','sha256','bytes']})
    for leaf in ['plan.json','freeze_receipt.json','independent_replay_review.json','run_first_replay.py','replay_owned_module.py','freeze_actual_plan.py','source_scope.py.inc','wrapper_derivation.json','run_first_replay.py.template','independent_freezer_review.json','source_preparation.json','freezer_derivation.json','scope_derivation.json']:
        all_files.append(put('execution/'+leaf,(G/leaf).read_bytes()))
    for leaf in ['endpoint_plan.json','import_inventory.json']:
        all_files.append(put('execution/harness/'+leaf,(D/'harness'/leaf).read_bytes()))
    for path in sorted((D/'source_packet').rglob('*')):
        if path.is_file(): all_files.append(put('source_packet/'+path.relative_to(D/'source_packet').as_posix(),path.read_bytes()))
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
    restored=ROOT/'inactive_tail_concrete_witness/import_recovery/accepted_imports_restoration.json'
    need(sha(restored)=='4393563b6ac518e91965acf7b91d0822f8d44e25bdeb5526f9f8efc0a519e677','Exact additional9 imported source/object restoration')
    all_files.append(put('inherited/additional_9_imports_restoration.json',restored.read_bytes()))
    native=ROOT/'inactive_tail_canonicalization/native_witness/verification.json'
    need(sha(native)=='177d67d95525e0fdd38e277a21019f57ee9b965e0d55fc333c56878478516a38','Separate accepted NativeWitness1/5')
    all_files.append(put('inherited/native_witness_1_5_verification.json',native.read_bytes()))
    profile_pin=ROOT/'inactive_tail_concrete_witness/source_packet/accepted_api/incoming_profile_pin.json'
    need(sha(profile_pin)=='2d29824216af8a8b13b9bee7176493d33464cc6fea4a21478ca913f66d513c78','Separate accepted incoming-profile9/62 pin')
    all_files.append(put('inherited/incoming_profile_9_62_pin.json',profile_pin.read_bytes()))
    profile=ROOT/'inactive_tail_concrete_witness/verification.json'
    need(sha(profile)=='b37586a340671fb9ee2326552162bc09349ea8f4411a0e267246d86b026a31ee','Separate accepted ProfileWitness1/9')
    all_files.append(put('inherited/profile_witness_1_9_verification.json',profile.read_bytes()))
    reverse=ROOT/'collector_reverse_correspondence/verification.json'
    need(sha(reverse)=='7a3e06edd01f9f77114beb782e1e7776dacd6e0eb22d37903cd90a6eac968e8b','Separate accepted CollectorReverse1/4')
    all_files.append(put('inherited/collector_reverse_1_4_verification.json',reverse.read_bytes()))
    report={
        'schema':'p196-profile-rc-least-witness-full-verification-v1','status':'PASS',
        'scope':'The sole new ProfileRcLeastWitness module and eight endpoints. The inductive Reach relation is contained in the prior chosen witness, has exactly the seed at INIT, and supplies quotient Rows, support, the same raw-safety witness and canonical collectors. Every true Reach state has an explicit seed or full route predecessor. The final theorem retains the same normalized DFA and all 45 finish sources. Numerical CNF correspondence and exclusion of arbitrary cyclic witnesses are not claimed.',
        'source_packet_commit':PACKET,'source_packet_subdirectory':p['source_packet_subdirectory'],
        'strict_compile_result_commit':'b98ecd24c66282a1a695067c65c89c3e62c44ecc',
        'official_template_preparation_commit':'d940de1bea0be6575e81c77f32777712ac80320d',
        'official_populated_preparation_commit':'b7ff9d92d9bbff639a9624eeb3cc9b34df0da7ce',
        'official_populated_plan_sha256':PLAN,'official_populated_wrapper_sha256':WRAPPER,
        'compile_histories':history_manifest['attempts'],'compile_history_manifest_sha256':HISTORY,'compile_history_zip_sha256':digest(history_zip),
        'module_count':1,'fresh_kernel_replays':1,'fresh_endpoint_audits':8,
        'axiom_free_endpoints':sum(not a for r in rows for a in r['ordered_axiom_audit'].values()),
        'incomplete_modules':0,'accepted_dependency_modules':78,'accepted_dependency_compiles':0,'accepted_dependency_replays':0,
        'source_recompiles_during_official_gate':0,'protected_file_count':PROTECTED_COUNT,'logical_module_count':79,
        'compiler_sha256':p['compiler_sha256'],'checker_sha256':p['checker_sha256'],'plan_sha256':PLAN,'wrapper_sha256':WRAPPER,'helper_sha256':HELPER,
        'independent_execution_review_sha256':sha(G/'independent_replay_review.json'),
        'source_endpoint_plan_sha256':p['source_endpoint_plan_sha256'],'published_endpoint_plan_sha256':p['published_endpoint_plan_sha256'],'import_inventory_sha256':p['import_inventory_sha256'],
        'address_space_limit_bytes':8*1024**3,'timeout_per_step':1200,'allowed_axioms':p['allowed_axioms'],
        'least_relation_subset_chosen_witness_proved':True,'reach_unfold_proved':True,'INIT_only_seed_proved':True,
        'same_DFA_least_rows_and_support_proved':True,'full_seed_or_route_predecessor_proved':True,
        'canonical_reverse_rows_preserved':True,'all_45_finish_sources_preserved':True,'singleton_aliases_preserved':True,
        'same_DFA_last_raw_safety_preserved':True,'canonical_collectors_rebuilt_for_least_Rc':True,'canonical_inactive_tail_preserved':True,
        'arbitrary_cyclic_witness_elimination_claimed':False,'chosen_witness_only':True,
        'original_native_closure_rows_preserved':True,'original_four_state_global_safety_preserved':True,
        'arbitrary_collector_assignment_equivalence_claimed':False,'concrete_dimacs_map_claimed':False,'full_native_cnf_equivalence_claimed':False,
        'invariant_existence_asserted':False,'all_time_196_claim':False,'native_queries':0,'arithmetic_trajectories':0,
        'assembly_compiler_calls':0,'assembly_checker_calls':0,'assembly_controls':0,'refs_changed':False,'main_changed':False,
        'modules':rows,'accepted_module_pins':p['accepted_module_pins'],'protected_inputs':protected,
        'inherited_proof_groups':[
            {'name':name,'module_count':mc,'endpoint_count':ec,'verification_sha256':sha(path),'replayed_here':False}
            for name,mc,ec,path in [('AnchoredReachableOrder',3,7,reachable),('AnchoredSuccessorOrder',4,16,inherited),('AnchorPrefixBridge',1,3,bridge),('InactiveTail',1,14,inactive),('InactiveTailNativeWitness',1,5,native),('InactiveTailProfileWitness',1,9,profile),('ProfileCollectorReverse',1,4,reverse)]],
        'separate_uncombined_groups':['IncomingProfile9/62 remains independently bound by its own prior receipt.','All prior groups remain separately accepted imports. This1/8 report constructs a chosen least Rc witness and does not identify a concrete DIMACS map.'],
        'saved_tables_recomputed_here':False,'assembler_sha256':sha(Path(__file__))}
    raw=encoded(report)
    all_files.append(put('verification.json',raw))
    with (D/'verification.json').open('xb') as stream: stream.write(raw)
    manifest={'schema':'p196-profile-rc-least-witness-accepted-result-files-v1','status':'EXACT_EXISTING_PROOF_EVIDENCE_ASSEMBLED','verification_sha256':digest(raw),'source_packet_commit':PACKET,'files':all_files,'object_transports':[r['object_transport'] for r in rows],'compiler_calls':0,'checker_calls':0,'native_queries':0,'accepted_import_replays':0}
    put('accepted_result_manifest.json',encoded(manifest))
    before={path:sha(ROOT/path) for path in protected}
    need(before==protected,'Assembly altered a protected input')
    readback={'schema':'p196-profile-rc-least-witness-accepted-result-readback-v1','status':'PASS','verification_sha256':digest(raw),'manifest_sha256':sha(OUT/'accepted_result_manifest.json'),'modules':1,'endpoints':8,'protected_files':PROTECTED_COUNT,'source_packet_commit':PACKET,'files_verified':len(all_files),'all_bytes_match':all(pin(OUT/x['path'])=={'sha256':x['sha256'],'bytes':x['bytes']} for x in all_files),'proof_calls':0,'assembler_sha256':sha(Path(__file__))}
    need(readback['all_bytes_match'],'Result readback')
    put('readback.json',encoded(readback))
    checkpoint=D/'accepted_result_checkpoint'; checkpoint.mkdir(exist_ok=False)
    archive_path=checkpoint/'P196_ProfileRcLeastWitness_1_Module_8_Endpoints_PASS.zip'
    payload={f.relative_to(OUT).as_posix():f.read_bytes() for f in OUT.rglob('*') if f.is_file()}
    with zipfile.ZipFile(archive_path,'x',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as archive:
        for name,data in sorted(payload.items()):archive.writestr(name,data)
    with zipfile.ZipFile(archive_path) as archive:
        need(archive.testzip() is None and set(archive.namelist())==set(payload),'Accepted archive member/CRC readback')
        for name,data in payload.items():need(archive.read(name)==data,'Accepted archive bytes')
    archive_receipt={'schema':'p196-profile-rc-least-witness-accepted-library-archive-v1','status':'PASS_EXISTING_PROOF_EVIDENCE_PRESERVATION','archive':str(archive_path),'bytes':archive_path.stat().st_size,'sha256':sha(archive_path),'members':len(payload),'verification_sha256':digest(raw),'proof_calls':0}
    with (checkpoint/'archive_readback.json').open('xb') as stream:stream.write(encoded(archive_receipt))
    print(json.dumps({'readback':readback,'archive':archive_receipt},indent=2))

if __name__=='__main__': main()
