from pathlib import Path
import json,hashlib,datetime,re
R=Path(__file__).resolve().parent;I=R/'inner_members';W=I/'r64-k3-scalar-head-repair1';B=I/'r64-k3-bootstrap'
def H(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def pin(p):return {'path':str(p.relative_to(R)),'bytes':p.stat().st_size,'sha256':H(p)}
P=R/'P196_K3_Scalar_Repair1_51734759374_Original_Artifact.zip';IP=R/'r64-k3-scalar-head-repair1-evidence.zip'
assert P.stat().st_size==4731242 and H(P)=='9835b89ff7bad2e407cfb33bf2615fee6172499a3a7c4f31e54c3d3f72f705e7'
assert IP.stat().st_size==4857696 and H(IP)=='3b4f84ed887466c76ca86cd1a750e68e5606d5743fabbcd0328edc3636e9e5b7'
inv=json.loads((R/'ZIP_MEMBER_INVENTORY.json').read_text());im={x['path']:x for x in inv};assert len(im)==len(inv)==523
ep=I/'r64-k3-scalar-head-repair1-export-manifest.json';export=json.loads(ep.read_text());assert set(export['members'])==set(im)-{ep.name}
for n,v in export['members'].items():assert v['bytes']==im[n]['bytes']==(I/n).stat().st_size and v['sha256']==im[n]['sha256']==H(I/n),n
pins=json.loads((B/'gate_pins.json').read_text())
for n,h in pins['files'].items():assert H(B/n)==h,n
rp=W/'evidence/run.json';run=json.loads(rp.read_text());assert run['status']=='failed' and run['source_commit']=='6969b8170e4e92d139f4efbdb0dbbd400fc3ec97'
assert run['pins_sha256']==H(B/'gate_pins.json') and run['native_processes_started']==run['native_launch_attempts']==3 and run['targets']==[]
assert [(s['stage'],s['returncode'],s['status']) for s in run['stages']]==[('compile',0,'passed'),('official_replay',0,'passed'),('imported_audit',1,'failed')]
obj=W/'objects/P196/Direct196Nongrowth/K3NotNineScalarHeadRefinement.olean';oh=H(obj);assert oh=='8762559a9ab0e1d98eeda03b7052043f2ec280a86bd7c2d46c572b2dadfc46e5'
objrel=str(obj.relative_to(W/'objects'));assert list(I.rglob('*.olean'))==[obj]
guards=[run['latest_postcheck'],run['failure_postcheck']]+[s['postcheck'] for s in run['stages']]
for g in guards:assert g['status']=='passed' and g['accepted_import_count']==g['actual_link_count']==210 and g['new_object_hashes']=={objrel:oh} and not g['failures']
runtime=[run['runtime_inventory_before_native'],run['failure_runtime_postcheck']]+[g['runtime'] for g in guards if 'runtime' in g]
for g in runtime:
 assert g['status']=='passed' and g['declared_records']==5145 and g['actual_entries']==5151 and g['declared_regular_files']==4672
 assert g['expected_records_sha256']==g['actual_records_sha256']=='8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229'
 assert g['manifest_sha256']==H(B/'runtime_manifest.json') and not any(g[k] for k in ['missing','extra','changed'])
 assert g['hydrator_parent_directories']==runtime[0]['hydrator_parent_directories'] and len(g['hydrator_parent_directories'])==6
assert run['runtime']==pins['runtime']
assert pins['limits']=={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864}
assert pins['new_scope']=={'accepted_inputs':210,'new_modules':1,'new_endpoints':1,'native_stages':3}
flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
for j in [0,2]:assert run['stages'][j]['command'][1:6]==flags
assert run['stages'][1]['command']==['/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker','P196.Direct196Nongrowth.K3NotNineScalarHeadRefinement']
for stage in run['stages']:assert H(W/'evidence'/stage['log'])==stage['log_sha256'] and not stage.get('timeout',False)
old=json.loads((W/'evidence/imports/intake.json').read_text());add=json.loads((W/'evidence/additional-inputs/intake.json').read_text())
assert len(old['modules'])==207 and len(add['modules'])==3 and old['native_commands_run']==add['native_commands_run']==0
assert H(W/'evidence/imports/intake.json')==run['intake_sha256'] and H(W/'evidence/additional-inputs/intake.json')==run['additional_intake_sha256']
assert len(run['accepted_import_snapshot'])==207 and len(run['additional_import_snapshot'])==3 and not(set(run['accepted_import_snapshot'])&set(run['additional_import_snapshot']))
merged={**run['accepted_import_snapshot'],**run['additional_import_snapshot']};assert set(merged)==set(run['accepted_import_links'])
source_rows=[]
for row in old['modules']+add['modules']:
 rel=row['module'].replace('.','/')+'.olean';assert merged[rel]==run['accepted_import_links'][rel]['object_sha256']==row['object_sha256']
 parts=Path(row['source_path']).parts;path=I.joinpath(*parts[parts.index('r64-k3-scalar-head-repair1'):])
 assert H(path)==row['source_sha256'] and path.stat().st_size==row['source_bytes']
 source_rows.append({'module':row['module'],'source_sha256':row['source_sha256'],'source_bytes':row['source_bytes'],'object_sha256':row['object_sha256'],'old_object_payload_in_archive':False})
assert len({x['module'] for x in source_rows})==210
target=pins['targets'][0];source=W/'lean/P196/Direct196Nongrowth/K3NotNineScalarHeadRefinement.lean';audit=W/'lean/Audits/K3NotNineScalarHeadRefinement.lean'
assert H(source)==H(B/target['source_file'])==target['source_sha256']=='f3e4bfdda1f655c11ac794db5528fe3f875978418d63eab1295ab2154b2822d4'
assert H(audit)==H(B/target['audit_file'])==target['audit_sha256']=='2129f80ecac531a06621845857f315bfa83abdd556d0c836c373302e5669ecb0'
src=source.read_text();aud=audit.read_text();body=src.split('def HeadCases (a b x z y : Nat) : Prop :=\n')[1].split('\n\nprivate theorem')[0]
binders=src.split('theorem scalar_head_cases\n')[1].split(' :\n    HeadCases a b x z y := by')[0];assert aud.split('example\n')[1].split(' :\n  (a = 10')[0]==binders
expanded=aud.split(binders+' :\n')[1].split(' :=\n  Direct196')[0];assert re.sub(r'\s+','',expanded)==re.sub(r'\s+','',body)
lp=W/'evidence/K3NotNineScalarHeadRefinement.imported_audit.log';errors=[x for x in lp.read_text().splitlines() if ': error:' in x]
assert errors==["Audits/K3NotNineScalarHeadRefinement.lean:24:24: error: unknown identifier 'DoubleLowGuard'"]
assert H(lp)=='0806fbe1a16a4acfa35ad1517233bec061128a069ed231cf0fe5bc41f1a19031'
axioms=[x.strip() for x in re.search(r'depends on axioms: \[([^\]]*)\]',lp.read_text(),re.S)[1].split(',')];assert axioms==['propext','Classical.choice','Quot.sound']
pr=json.loads((R/'run.json').read_text());assert pr['id']==51734759374 and pr['head_sha']==run['source_commit'] and pr['run_attempt']==1 and pr['conclusion']=='failure'
lib=json.loads((R/'LIBRARY_READBACK.json').read_text());assert lib['status']=='PASS_FRESH_LIBRARY_BYTES_AND_ALL_XATTRS' and lib['sha256']==H(P)
out={'schema':1,'status':'ACTUAL_COMPILE_AND_REPLAY_PASSED_IMPORTED_TYPE_AUDIT_FAILED','collected_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'run_id':51734759374,'job_id':159931729616,'attempt':1,'bootstrap':run['source_commit'],'source_ancestry':run['source_ancestry'],'original_archive':pin(P),'inner_archive':pin(IP),'member_inventory':pin(R/'ZIP_MEMBER_INVENTORY.json'),'inner_members_crc_and_sha256_checked':523,'export_manifest_exact_members':522,'export_manifest':pin(ep),'all_frozen_packet_files_hash_bound':len(pins['files']),'actual_runtime_receipt':pin(rp),'source':pin(source),'full_literal_type_audit_source':pin(audit),'preserved_new_object':pin(obj),'same_object_compile_and_replay':True,'stages':[{k:s[k] for k in ['stage','command','returncode','status','seconds','log','log_sha256']} for s in run['stages']],'exact_error':errors[0],'imported_audit_log':pin(lp),'full_literal_type_source_bindings_exact':True,'full_literal_type_audit_accepted':False,'axioms_printed_in_failed_audit':axioms,'printed_axioms_do_not_override_strict_audit_exit':True,'native_processes_started':3,'completed_accepted_targets':0,'preserved_partial_objects':1,'new_canonical_replay_key':None,'canonical_replay_key_note':'This standalone controller records same-object official checker execution; it creates no canonical verify.py replay key. No key is invented.','timeout':False,'guard_kill':False,'all210_input_and_runtime_postchecks_passed':True,'old_source_members_verified':210,'old207_and_additional3_authorities_distinct':True,'old_binary_scope':'The exact run receipts report all210 imported object hashes unchanged. Their source/provenance/guard records are archived, but old binary payloads are excluded. No fresh byte audit of absent binaries is claimed.','runtime_scope':'All six preserved guards match the pinned5145-record/5151-entry inventory, without missing/extra/changed records. Runtime binary payloads are excluded.','Library':lib,'source_repaired_by_collector':False,'native_rerun':False,'new_fully_accepted_object_export':False,'P196_resolved':False}
(R/'OLD_INPUT_SOURCE_AUDIT.json').write_text(json.dumps(source_rows,indent=2)+'\n')
(R/'OUTCOME.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
print(json.dumps({'outcome':pin(R/'OUTCOME.json'),'run_receipt':pin(rp),'object':pin(obj),'old_sources':len(source_rows),'frozen_files':len(pins['files']),'exact_error':errors[0],'Library':lib['library_file_id']}))
