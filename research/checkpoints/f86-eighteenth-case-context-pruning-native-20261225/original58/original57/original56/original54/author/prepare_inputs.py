"""Author DATA assembly only. No project program or proof is executed."""
from pathlib import Path
import json,hashlib,re,copy,shutil,os,errno
R=Path('/home/agent/uniform_three_zero_cut54_gate_0001');P=R/'packet'
B=Path('/home/agent/uniform_four_fifteenth53_gate_0001/packet')
C=Path('/workspace/scratch/f86b97150128/current-recovery/fourteen-three-zero-cut')
def read(p):return json.loads(p.read_text())
def fp(b):return {'mode':'100644','bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def save(n,x):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
def cp(a,n,link=False):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==a.read_bytes();return
 if link:
  try:os.link(a,p);return
  except OSError as e:
   if e.errno!=errno.EXDEV:raise
 shutil.copyfile(a,p)
P.mkdir(parents=True,exist_ok=True)
for p in sorted((B/'original51').rglob('*')):
 if p.is_file():cp(p,'original51/'+p.relative_to(B/'original51').as_posix(),True)
for n in ['runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py','runtime_manifest.json']:cp(B/n,n)
for p in sorted((B/'admitted_fourth_pruning').rglob('*')):
 if p.is_file():cp(p,'admitted_three/'+p.relative_to(B/'admitted_fourth_pruning').as_posix())
for dirname,prefix in [('audit-corrected-source','source_current'),('source-context','source_context')]:
 pub=read(C/dirname/'PUBLICATION.json')
 for n,g in pub['blobs'].items():
  raw=(C/dirname/n).read_bytes();assert fp(raw)['git_blob_sha1']==g
  cp(C/dirname/n,prefix+'/'+n)
for role,old in [('sources','RetainedFifthSource.lean.txt'),('audits','RetainedFifthAudit.lean.txt')]:cp(C/'audit-corrected-source'/old,'admitted_three/'+role+'/Fifth.lean.txt')
ctx=read(P/'source_context/CURRENT_SOURCE_CLOSURE.json');A=read(P/'admitted_three/ROOT_NATIVE_ACCEPTANCE.json');run=read(P/'admitted_three/run.json')
old=read(P/'original51/accepted_imports.json');oldpins=read(P/'original51/gate_pins.json')
assert ctx['accepted_inputs']==54 and ctx['new_modules']==ctx['endpoints']==2 and ctx['native_stages']==6
assert (ctx['total_nodes'],ctx['project_edges'],ctx['standard_edges'])==(56,93,5)
scope={'accepted_inputs':54,'new_modules':2,'new_endpoints':2,'native_stages':6}
receipt={'kind':'repository_file','repository':'taco-jpg/p196-algorithm','commit':'f2127f41d18ac88a128ac2e1d67f8c4a5ad375d3','path':'research/checkpoints/f86-fourteen-fourth-pruning-fifth-original-native-acceptance-20261225/ROOT_NATIVE_ACCEPTANCE.json','bytes':94096,'sha256':fp((P/'admitted_three/ROOT_NATIVE_ACCEPTANCE.json').read_bytes())['sha256'],'git_blob':'a62ef905c681d33d67980dc23022aeb107843101'}
rows=[]
for i,a in enumerate(A['targets']):
 for role in ['source','audit']:
  p=P/'admitted_three'/('sources' if role=='source' else 'audits')/(a['label']+'.lean.txt')
  f=fp(p.read_bytes());assert all(f[k]==a[role][k] for k in ['bytes','sha256','git_blob_sha1','mode'])
 provenance={'cohort':'ROOT_THREE_TARGET_ORIGINAL_ALL_THREE','commit':receipt['commit'],'sha256':receipt['sha256'],'receipt':receipt,'accepted_modules':3,'accepted_endpoints':3,'selected_target_index':i,'source_control_authorities':A['source_control_authorities'],'original_run':A['original_run'],'original_selected_custody':A['original_selected_custody'],'original_target':run['targets'][i],'stages':run['stages'][i*3:i*3+3],'full_public_type':a['complete_source_type'],'full_audit_type':a['complete_literal_audit_type'],'public_telescope':a['public_telescope'],'audit':a['audit'],'endpoint_axioms':a['endpoint_axioms'],'trace_sha256':None,'canonical_replay_key':None,'qualifications':A['qualifications']}
 rows.append({'module':a['module'],'imports':a['source_imports'],'source':a['source'],'object':a['object'],'original_acceptance':provenance})
extension={'status':'GENUINE_ROOT_ADMITTED_THREE_RESTORE_ONLY','root_acceptance_commit':receipt['commit'],'root_acceptance_sha256':receipt['sha256'],'original_custody_commit':'995217f497f6863b875322cf1db2f0be5c6da6e3','selected_modules':[r['module'] for r in rows],'genuine_receipt_module_count':3,'genuine_receipt_endpoint_count':3,'selected_dependency_count':3,'old_source_compilations':0,'old_replays':0}
save('THREE_ACCEPTED_COMPONENTS.json',{'schema':1,'status':'GENUINE_ACCEPTED_FOURTH_PRUNING_FIFTH_RESTORE_ONLY','root_acceptance_commit':receipt['commit'],'root_acceptance':A,'receipt_provider':receipt,'selected_modules':[r['module'] for r in rows],'rows':rows,'authority':extension})
manifest=copy.deepcopy(old);manifest.update(purpose='Restore exact existing51 plus accepted Fourth/Pruning/Fifth for one generic supplier and one complete ThreeZeroCut specialization; no accepted proof is compiled or replayed.',accepted_roots=[rows[-1]['module']],imports=old['imports']+rows,authority={**old['authority'],'historical51_authority_unchanged':True,'current_extension':'three_extension_authority'},three_extension_authority=extension)
save('accepted_imports.json',manifest)
targets=[];contracts=[]
for t in ctx['targets']:
 src=(P/'source_current'/t['source_file']).read_text();aud=(P/'source_current'/t['audit_file']).read_text();short=t['endpoint'].split('.')[-1]
 assert fp(src.encode())==t['source'] and fp(aud.encode())==t['audit']
 st=src.split('theorem '+short)[1].split(' := by')[0];at=aud.split('\nexample')[1].split(' := by')[0]
 assert st==t['complete_source_type'] and at==t['complete_literal_audit_type']
 tel=st.split(' :\n')[0];atel=at.split(' :\n')[0];assert tel==atel
 names=[name for group in re.findall(r'\(([^()\n:]+)\s*:',tel) for name in group.strip().split()]
 assert len(names)==t['explicit_arguments'],(t['label'],names)
 assert len([n for n in names if n.startswith('h')])==t['proof_premises']
 prints=re.findall(r'(?m)^#print axioms\s+(\S+)\s*$',aud);assert len(prints)==1
 targets.append({'label':t['label'],'module':t['module'],'source_file':'source_current/'+t['source_file'],'source_bytes':t['source']['bytes'],'source_sha256':t['source']['sha256'],'audit_file':'source_current/'+t['audit_file'],'audit_bytes':t['audit']['bytes'],'audit_sha256':t['audit']['sha256'],'source_imports':t['source_imports'],'audit_imports':t['audit_imports'],'endpoints':[t['endpoint']],'audit_print_names':{t['endpoint']:prints[0]}})
 contracts.append({'label':t['label'],'module':t['module'],'endpoint':t['endpoint'],'source_sha256':t['source']['sha256'],'audit_sha256':t['audit']['sha256'],'literal_type':st,'literal_type_sha256':hashlib.sha256(st.encode()).hexdigest(),'audit_literal_type':at,'audit_literal_type_sha256':hashlib.sha256(at.encode()).hexdigest(),'full_declaration':'theorem '+short+st,'public_telescope':tel,'explicit_argument_names':names,'explicit_arguments':t['explicit_arguments'],'proof_premises':t['proof_premises'],'conclusion_implications':t['conclusion_implications'],'source_print_names':re.findall(r'(?m)^#print axioms\s+(\S+)\s*$',src),'audit_print_names':prints,'native_acceptance':None})
save('SELECTED_TARGETS.json',targets);save('ENDPOINTS.json',{'schema':1,'scope':scope,'explicit_arguments':33,'endpoints':contracts})
graph={r['module']:r['imports'] for r in manifest['imports']};tg={t['module']:t['source_imports'] for t in targets}
assert graph==dict(ctx['accepted_graph']) and tg==dict(ctx['target_graph']) and {**graph,**tg}==dict(ctx['graph'])
save('EXACT_SOURCE_CLOSURE.json',{'schema':1,'status':'EXACT54_ACCEPTED_TWO_NEW_SOURCE_CLOSURE','accepted_inputs':54,'pending_inputs':0,'pending_admission_inputs':0,'new_modules':2,'endpoints':2,'explicit_arguments':33,'native_stages':6,'total_nodes':56,'project_edges':93,'standard_edges':5,'accepted_graph':graph,'target_graph':tg,'graph':{**graph,**tg},'topological_order':ctx['topological_order'],'source_context_commit':'71e55aad60f3b8c26dd03ad7d1184a0469f1d754','source_history_unchanged':True,'current_dependency_admission':receipt['commit'],'native_acceptance':None,'new_object':None})
claim=read(C/'GENERIC_NATIVE_OWNERSHIP.json')['claim'];assert claim['taskId']=='p196-r64-fourteen-three-zero-cut-native-54-2-2' and claim['fence']==1 and claim['updatedAt']==1798324565606 and claim['expiresAt']==1798325465606
save('ACTUAL_NATIVE_CLAIM.json',{'schema':1,'task':claim})
save('PREPARATION_STATUS.json',{'schema':1,'status':'INACTIVE_DATA_PREPARATION_PENDING_CURRENT_SOURCE_REVIEW','scope':scope,'branch':'research/f86-fourteen-three-zero-cut-native-20261225','workflow':'.github/workflows/research-f86-fourteen-three-zero-cut-native-20261225.yml','native_task':claim['taskId'],'actual_full_native_claim_snapshot':claim,'live_claim_inferred':False,'source_candidate':'82c2649cc94a021cc34a76c3a9a6e56c414fdda9','source_context':'71e55aad60f3b8c26dd03ad7d1184a0469f1d754','current_source_review':None,'current_control_review':None,'new_native_acceptance':None,'source_authorship':{'GenericMirrorTail':179,'ThreeZeroCut':'Root64'},'generic_native_delegation_event':9935,'generic_review_qualification':'The unchanged external generic was genuinely reviewed with a distinct original18 consumer. That consumer is absent from this target graph; its known failing f2aad dependency and original review labels stay unchanged historical evidence. No current source approval is synthesized.','resource_limits':oldpins['limits'],'baseline_actual51_commit':'cfda06fa3779c6067bacbcefa00816abbfbdb824','baseline_actual51_packet_tree':'08972354fc6233d505e7478869e0ecee3512d046','old_binary_omissions_preserved':4,'root_only_finalization_activation_intake':True,'execution':{'Lean':0,'native':0,'controller':0,'project_helper':0,'AST':0,'model':0,'provider':0,'ref':0}})
print(json.dumps({'status':'DATA_PREPARATION_PASS','scope':scope,'target_pins':[{'module':t['module'],'source':t['source_sha256'],'audit':t['audit_sha256']} for t in targets],'argument_counts':[c['explicit_arguments'] for c in contracts],'proof_premises':[c['proof_premises'] for c in contracts],'graph_nodes':len(graph)+len(tg),'native_execution':0}))
