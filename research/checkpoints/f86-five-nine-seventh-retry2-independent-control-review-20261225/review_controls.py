from pathlib import Path
import ast,hashlib,json,re,stat,textwrap
P=Path('/home/agent/uniform_five_nine37_retry2_gate_0001/packet')
A=Path('/workspace/scratch/f86b97150128/root_five_nine37_retry1_activation')
O=Path('/home/agent/root_five_nine37_retry2_control_review_0001')
M=json.loads((O/'ACTUAL_GIT_METADATA.json').read_text())
REMOTE=json.loads((O/'FULL_REMOTE_BODIES.json').read_text())
checks=[]
def sha(b):return hashlib.sha256(b).hexdigest()
def info(b):return {'bytes':len(b),'sha256':sha(b),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def need(x,label):
 checks.append({'check':label,'passed':bool(x)})
 if not x:raise AssertionError(label)
def raw(n):return (P/n).read_bytes()
def obj(n):return json.loads(raw(n))
def txt(n):return raw(n).decode()
actual={}
for p in sorted(P.rglob('*')):
 need(not p.is_symlink(),'no symlink '+p.relative_to(P).as_posix())
 if p.is_file():
  n=p.relative_to(P).as_posix();actual[n]={'path':n,**info(p.read_bytes())}
tree={r['path']:r for r in M['candidate_packet']['tree'] if r['type']=='blob'}
need(len(actual)==len(tree)==732 and set(actual)==set(tree) and not M['candidate_packet']['truncated'],'exact732 actual file inventory')
for n,r in actual.items():
 t=tree[n];need((r['git_blob_sha1'],r['bytes'],r['mode'])==(t['sha'],t['size'],t['mode']),'actual Git blob and mode '+n)
need(M['candidate_commit']['sha']=='7107f48585ca1e112233d1616c69aa8a65112388' and [p['sha'] for p in M['candidate_commit']['parents']]==['8a732aa73457b76f1a8453530c7eeeaecdaf4117'],'exact candidate single parent')
need(M['actual_delta']['only_new_checkpoint'] and M['actual_delta']['inherited_workflows_unchanged'],'actual root/research/checkpoint sole-addition proof')
full_remote=[]
prefix='research/checkpoints/f86-five-nine-seventh-retry2-native-20261225/'
for r in REMOTE:
 n=r['path'];n=n[len(prefix):] if n.startswith(prefix) else n
 need(r['content'].encode()==raw(n) and r['sha']==actual[n]['git_blob_sha1'],'fresh complete remote body '+n)
 full_remote.append({'path':n,**{k:actual[n][k] for k in ['bytes','sha256','git_blob_sha1']}})
need(len(full_remote)==23,'23 fresh complete critical body readbacks')
pins=obj('gate_pins.json');req=obj('CONTROL_REVIEW_REQUIREMENTS.json')
scope={'accepted_inputs':37,'new_modules':1,'new_endpoints':1,'native_stages':3}
limits={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864}
need(pins['enabled'] is False and len(pins['activation_blockers'])==2 and obj('INDEPENDENT_CONTROL_REVIEW.json')['status']=='PENDING_INDEPENDENT_RETRY2_CONTROL_REVIEW','honest disabled pending candidate')
need(pins['new_scope']==req['approved_scope']==scope and pins['limits']==req['approved_limits']==limits,'exact37/1/1/3 and unchanged limits')
need(set(pins['files'])==set(actual)-{'gate_pins.json'} and len(pins['files'])==731,'exact731 operative file pins')
for n,h in pins['files'].items():need(h==actual[n]['sha256'],'operative pin '+n)
approved={n:h for n,h in pins['files'].items() if n!='INDEPENDENT_CONTROL_REVIEW.json'}
need(len(approved)==730,'exact730 immutable review approvals')
need(pins['control_review']=={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':pins['files']['INDEPENDENT_CONTROL_REVIEW.json']},'literal two-field control descriptor')
need(pins['closure']==req['approved_operative_closure']=={'file':'accepted_imports.json','sha256':pins['files']['accepted_imports.json'],'expected_import_count':37},'literal operative closure')
for filename,field in [('BODY_BINDINGS.json','excluded'),('SOURCE_MANIFEST.json','excluded_self_describing_files')]:
 v=obj(filename);rows={r['path']:r for r in v['rows']}
 need(len(rows)==len(v['rows']) and set(rows)==set(actual)-set(v[field]),'exact self-cycle exclusions '+filename)
 for n,r in rows.items():need(r==actual[n],'actual metadata body binding '+filename+' '+n)
oldtree={r['path']:r for r in M['old_retry1_packet']['tree'] if r['type']=='blob'}
pres=obj('BASELINE_PRESERVATION.json')['original37_retry1_files']
need(len(oldtree)==len(pres)==684 and {r['original_path'] for r in pres}==set(oldtree),'all684 original baseline inventory')
for r in pres:
 n=r['original_path'];p=r['preserved_path'];b=(A/n).read_bytes();it=info(b);t=oldtree[n]
 need((it['git_blob_sha1'],it['bytes'],it['mode'])==(t['sha'],t['size'],t['mode']),'original684 actual Git binding '+n)
 need(raw(p)==b and all(r[k]==it[k] for k in ['bytes','sha256','git_blob_sha1','mode']),'exact684 preserved body '+n)
oldpins=json.loads((A/'gate_pins.json').read_bytes());oldreview=json.loads((A/'INDEPENDENT_CONTROL_REVIEW.json').read_bytes())
need(oldpins['enabled'] is True and oldreview['status']==req['required_status'] and oldreview['approved_immutable_input_sha256']=={n:h for n,h in oldpins['files'].items() if n!='INDEPENDENT_CONTROL_REVIEW.json'},'genuine prior independent controls preserved')
need(len({n for n in actual if n.startswith('original36/')})==550,'all550 original36 files preserved')
for n in ['accepted_imports.json','INPUTS37_HANDOFF.json','INTAKE37_INTERFACE.json','EXACT_SOURCE_CLOSURE.json','runtime_manifest.json','runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py']:
 need(raw(n)==(A/n).read_bytes(),'unchanged accepted/input/runtime/helper authority '+n)
need(pins['runtime']==oldpins['runtime'] and pins['limits']==oldpins['limits'],'all original runtime and resource config unchanged')
failure=obj('ORIGINAL_RETRY1_FAILURE_BINDINGS.json');F=Path('/home/agent/root_five_nine37_retry1_original_51859275536/publication')
need(len(failure['rows'])==17,'all17 original failure evidence files')
for r in failure['rows']:
 b=(F/r['original_path']).read_bytes();p=r['preserved'];need(raw(p['file'])==b and all(p[k]==info(b)[k] for k in ['bytes','sha256','git_blob_sha1']),'exact original timeout evidence '+r['original_path'])
need(failure['authority']['compile_returncode']==124 and failure['authority']['precise_Lean_hotspot']=='UNKNOWN' and failure['authority']['new_object'] is None and failure['authority']['reacquire_original'] is False,'empty timeout not falsely localized or accepted')
def substitutions(filename,current,expected_count):
 d=obj(filename);before=txt(d['baseline']['file']);after=txt(current)
 need(info(before.encode())['sha256']==d['baseline']['sha256'] and info(after.encode())['sha256']==d['current']['sha256'],'delta byte authorities '+filename)
 s=before;need(len(d['substitutions'])==expected_count,'exact group count '+filename)
 for i,g in enumerate(d['substitutions']):
  need(s.count(g['before'])==g['count'],'forward occurrence '+filename+' '+str(i))
  need(all(g['before_binding'][k]==info(g['before'].encode())[k] and g['after_binding'][k]==info(g['after'].encode())[k] for k in ['bytes','sha256','git_blob_sha1']),'literal substitution binding '+filename+' '+str(i))
  s=s.replace(g['before'],g['after'])
 need(s==after,'full exact forward '+filename)
 for i,g in reversed(list(enumerate(d['substitutions']))):
  need(s.count(g['after'])==g['count'],'inverse occurrence '+filename+' '+str(i));s=s.replace(g['after'],g['before'])
 need(s==before,'full exact inverse '+filename)
 return before,after
old,new=substitutions('CONTROLLER_DELTA.json','run_gate.py',11)
wold,wnew=substitutions('WORKFLOW_DELTA.json','WORKFLOW.yml',3)
need(old==(A/'run_gate.py').read_text() and wold==(A/'WORKFLOW.yml').read_text(),'direct baseline script identities')
def fns(s):
 ls=s.splitlines(True);return {n.name:''.join(ls[n.lineno-1:n.end_lineno]) for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
of,nf=fns(old),fns(new);need(of.keys()==nf.keys(),'all function names retained')
for name in of:
 if name!='preflight':need(of[name]==nf[name],'entire unchanged non-preflight function '+name)
native=lambda s:s[s.index('        def stage('):s.index('        need(len(record["targets"])')]
need(native(old)==native(new) and len(native(new).encode())==3921 and sha(native(new).encode())=='cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4','unchanged3921 native stage/launch body')
cd=obj('CONFIG_DELTA.json');before={k:v for k,v in oldpins.items() if k!='files'};after={k:v for k,v in pins.items() if k!='files'};c=dict(before)
need(len(cd['nonfiles_changes'])==10,'exact10 non-file config groups')
for x in cd['nonfiles_changes']:
 k=x['key'];need((k in c)==x['before_present'] and c.get(k)==x['before'],'config forward precondition '+k)
 if x['after_present']:c[k]=x['after']
 else:c.pop(k,None)
need(c==after,'exact complete config forward')
for x in reversed(cd['nonfiles_changes']):
 k=x['key'];need((k in c)==x['after_present'] and c.get(k)==x['after'],'config inverse precondition '+k)
 if x['before_present']:c[k]=x['before']
 else:c.pop(k,None)
need(c==before,'exact complete config inverse')
claim=obj('ACTUAL_NATIVE_CLAIM.json')['task']
need(claim['taskId']=='p196-r64-five-nine-seventh-native-37-1-1' and claim['agentNumber']==64 and claim['owner']=='bowen' and claim['fence']==pins['native_task_fence']==3 and claim['status']=='active' and claim['resultEventId'] is None and claim['expiresAt']-claim['updatedAt']==900000,'genuine fence3 issuance snapshot; separate live recheck remains')
need('claim.get("fence") == 3' in nf['preflight'] and 'pins.get("native_task_fence") == 3' in nf['preflight'],'both operative fence comparisons')
target=pins['targets'][0];source=txt(target['source_file']);audit=txt(target['audit_file']);sr=obj('source_reviews/SEVENTH_INDEPENDENT_SOURCE_REVIEW.json');sb=obj('source_reviews/SEVENTH_INDEPENDENT_BINDINGS.json')
need(len(pins['targets'])==1 and target['source_sha256']==sha(source.encode())=='6b3393c4689d0007ead2fb9500e0b1aa4c72e881d800f4b077437b102afa3b4b' and target['audit_sha256']==sha(audit.encode())=='83040f531a997512de1d63a0d102e748a81199361f82cb7744d3405fbecb803c','one exact new repaired source and unchanged audit')
need(sr['status']=='PASS_UNCOMPILED' and sr['candidate']['commit']=='526cf36166337259f0cc64c71f959fdff0282453' and sr['source_blockers']==[] and sr['source']['sha256']==target['source_sha256'] and sr['audit']['sha256']==target['audit_sha256'],'genuine Cap source review exact candidate')
need(sr['static_verification']['companion']['sha256']==actual['source_reviews/SEVENTH_INDEPENDENT_BINDINGS.json']['sha256']== 'f611ec714e316a90bcb1014455b927c439a30f77494ba5cc2f213bf7aaf55b74' and sb['candidate']==sr['candidate'] and sb['complete_candidate_source']==source and sb['complete_literal_audit']==audit,'genuine companion schema and complete source/audit strings')
api=obj('source_provenance/PUBLIC_API_TYPES.json');ep=target['endpoints'][0];short=ep.split('.')[-1]
start=source.index('theorem '+short+'\n')+len('theorem '+short+'\n');literal=source[start:source.index(':= by',start)].rstrip()
audit_literal=audit[audit.index('example\n')+len('example\n'):audit.index(' :=\n')].rstrip()
predicate=source.split('def FiveNineSeventhSupport (p x q : Nat) : Prop :=\n',1)[1].split('\n\n',1)[0]
exp={'p':'(Q (columnSum d L) L 5)','x':'(columnSum d L 6)','q':'(Q (columnSum d L) L 6)'}
expanded=re.sub(r'\b(p|x|q)\b',lambda m:exp[m[0]],predicate)
prior=txt('accepted_five_nine/OuterElevenFiveNineFuture.lean');priorname='actual196_0001000_eleven_five_nine_future';pst=prior.index('theorem '+priorname+'\n')+len('theorem '+priorname+'\n');prior_binders=prior[pst:prior.index(' :\n',pst)+2]
need(api['original_binders']==prior_binders==sb['extracted_preserved_contract']['public_binder_text']+' :' and api['binders']==sr['full_type_preservation']['public_binders']==19 and api['premises']==sr['full_type_preservation']['public_premises']==16,'complete literal19/16 telescope and genuine schema')
need(literal==api['source_type'].replace('    FiveNineSeventhSupport (','    FiveNineSeventhSupport\n      (',1) and predicate==api['conclusion_predicate'] and audit_literal==api['literal_expanded_type']==prior_binders+'\n'+expanded==sb['extracted_preserved_contract']['audit_literal_type'],'full literal source type/predicate expansion/audit joins')
need(sr['full_type_preservation']['literal_audit_bytes']==len(audit.encode()) and sr['full_type_preservation']['literal_audit_sha256']==sha(audit.encode()),'literal audit size and digest genuine fields')
eps=obj('ENDPOINTS.json')['endpoints'];need(len(eps)==1 and eps[0]['endpoint']==ep and eps[0]['source_type']==literal and eps[0]['literal_type']==audit_literal and eps[0]['full_literal_audit']==audit,'operative endpoint full types exact')
need(re.findall(r'(?m)^#print axioms\s+(\S+)\s*$',audit)==[ep] and len(re.findall(r'(?m)^theorem ',source))==1,'one full audited public endpoint')
need(not re.search(r'\b(sorry|admit|native_decide|axiom|unsafe)\b|#eval|run_cmd|run_tac',source),'no admissions or alternate native execution')
need(target['source_imports']==['P196.Actual196NongrowthAdjacency.OuterElevenFiveNineFuture'] and target['audit_imports']==[target['module']],'sole accepted source dependency and new-module audit')
module=target['module'];manifest=obj('accepted_imports.json');graph={r['module']:r['imports'] for r in manifest['imports']};full={**graph,module:target['source_imports']};seen=set();active=set()
def visit(n):
 if n=='Std':return
 need(n in full and n not in active,'closed acyclic graph '+n)
 if n in seen:return
 active.add(n)
 for d in full[n]:visit(d)
 active.remove(n);seen.add(n)
visit(module);closure=obj('EXACT_SOURCE_CLOSURE.json')
need(len(graph)==37 and len(full)==38 and seen==set(full) and closure['graph']==full,'exact closed38-node source graph')
need(sum(d.startswith('P196.') for ds in full.values() for d in ds)==67 and sum(d=='Std' for ds in full.values() for d in ds)==5,'exact67 project/5 standard edges')
need(not manifest['pending_roots'] and not manifest['context_conflicts'],'no pending producer accepted')
runtime=obj('runtime_manifest.json');rrows=runtime['files'];by={r['path']:r for r in rrows}
need(len(by)==len(rrows)==5145 and {k:sum(r['type']==k for r in rrows) for k in ['file','directory','symlink']}=={'file':4672,'directory':461,'symlink':12} and pins['runtime']['actual_runtime_entry_count']==5151,'exact full5151 runtime inventory')
need(sha(json.dumps(by,sort_keys=True,separators=(',',':')).encode())=='8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229' and all('mode' not in r for r in rrows if r['type']=='symlink'),'original runtime identity and12 unknown historical symlink modes')
need(req['approved_code_sha256']=={n:actual[n]['sha256'] for n in req['approved_code_sha256']} and len(req['approved_code_sha256'])==6 and req['approved_workflow_sha256']==actual['WORKFLOW.yml']['sha256'] and req['approved_input_handoff_sha256']==actual['INPUTS37_HANDOFF.json']['sha256'],'six executable/workflow/input review approvals exact')
parts=[];ls=wnew.splitlines();i=0
while i<len(ls):
 if "<<'PY'" in ls[i]:
  j=i+1
  while j<len(ls) and ls[j].strip()!='PY':j+=1
  s=textwrap.dedent('\n'.join(ls[i+1:j]))+'\n';ast.parse(s);parts.append(info(s.encode()));i=j
 i+=1
need(len(parts)==3,'all three workflow Python heredocs parse; none executed')
need(wnew.index("with zipfile.ZipFile(out,'w',zipfile.ZIP_DEFLATED)")<wnew.index("with zipfile.ZipFile(out,'r') as saved:") and "'native_acceptance_claimed':False" in wnew and "'extractor_network_requests':0" in wnew,'archive sealed before truthful lossless projection')
wb=obj('INHERITED_WORKFLOW_BINDINGS.json');wt=obj('PARENT_WORKFLOWS.json');wtm={'.github/workflows/'+r['path']:r for r in wt['tree'] if r['type']=='blob'}
need(len(wb['files'])==len(wtm)==92,'all92 inherited workflow bindings')
for r in wb['files']:
 need((r['git_blob_sha1'],r['mode'],r['bytes'])==(wtm[r['path']]['sha'],wtm[r['path']]['mode'],wtm[r['path']]['size']),'inherited workflow exact '+r['path'])
need(all(pins['proposed_branch'] not in r['branches'] and not r['create'] and not r['workflow_run'] and not any(c in x for x in r['branches'] for c in '*?[') for r in wb['files']),'no literal inherited branch trigger; default-main hook separately live checked')
review={'schema':1,'status':req['required_status'],'reviewer':'/root','candidate':{'commit':M['candidate_commit']['sha'],'tree':M['candidate_commit']['tree']['sha'],'packet_root':prefix.rstrip('/'),'packet_tree':M['candidate_packet']['sha'],'sole_parent':'8a732aa73457b76f1a8453530c7eeeaecdaf4117'},'independence':{'control_author':'/root/uniform_gluing','current_control_reviewer_authored_current_controls':False,'source_author':'/root','genuine_source_reviewer':'/root/cap_continuation','earlier_role':'Root authored the prior retry1 controls and current arithmetic source repair. This review independently examines Uniform retry2 control changes; it reuses the exact genuine Cap source review and prior genuine control acceptance, and does not claim independent mathematical authorship review of root source.'},'approved_scope':scope,'approved_limits':limits,'approved_code_sha256':req['approved_code_sha256'],'approved_immutable_input_sha256':dict(sorted(approved.items())),'approved_workflow_sha256':actual['WORKFLOW.yml']['sha256'],'approved_input_handoff_sha256':actual['INPUTS37_HANDOFF.json']['sha256'],'approved_operative_closure':pins['closure'],'operative_control_review_descriptor':'Exactly {file,sha256}.','source_review':pins['source_authorities']['SeventhSupport'],'native_body':info(native(new).encode()),'delta':{'controller_groups':11,'workflow_groups':3,'config_groups':10,'forward_and_inverse_exact':True,'all_nonpreflight_functions_and_main_exact':True},'full_contract':{'binders':19,'premises':16,'full_source_type':literal,'literal_audit_type':audit_literal,'full_audit':audit,'25_correlated_support_triples_unchanged':True},'historical_preservation':{'original_retry1_bodies':684,'original36_bodies':550,'original_retry1_failure_files':17,'original_timeout_hotspot':'UNKNOWN','old_proof_processes_reexecuted':0,'runtime_entries':5151,'historical_symlink_modes_unknown':12,'original_trace_and_key_nulls_unchanged':True},'independent_evidence':{'static_checks':len(checks),'failed_checks':0,'actual_git_body_bindings':732,'fresh_complete_remote_readbacks':23,'only_new_checkpoint_added':True},'blocking_findings':[],'allowed_finalization':req['allowed_root_finalization'],'live_boundary_pending':{'fence':3,'route_ref_and_original_run_absence':True,'current_main_default_workflow_handler':True,'no_blanket_workflow_isolation_claim':True},'actions':{'packet_controller_imports':0,'packet_controller_invocations':0,'Lean_processes':0,'checker_processes':0,'native_stages':0,'provider_or_artifact_acquisitions':0,'finite_model_reexecutions':0,'refs_changed':0},'acceptance_status':'SOURCE_CONTROL_REVIEW_ONLY_UNCOMPILED','P196_status':'UNDECIDED'}
bindings={'schema':1,'candidate':review['candidate'],'checks':checks,'actual_files':list(actual.values()),'fresh_complete_remote_readbacks':full_remote,'actual_shallow_delta':M['actual_delta'],'baseline_actual_git_file_count':len(oldtree),'complete_source_review':sr,'workflow_python_heredocs':parts,'no_native_execution':True}
for n,v in [('INDEPENDENT_CONTROL_REVIEW.json',review),('INDEPENDENT_BINDINGS.json',bindings)]:(O/n).write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'status':review['status'],'checks':len(checks),'files':len(actual),'full_remote':len(full_remote),'output':[{'file':n,**info((O/n).read_bytes())} for n in ['INDEPENDENT_CONTROL_REVIEW.json','INDEPENDENT_BINDINGS.json']]}))
