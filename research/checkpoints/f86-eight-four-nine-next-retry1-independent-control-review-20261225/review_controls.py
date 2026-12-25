from pathlib import Path
import ast, hashlib, json, re, textwrap
P=Path('/home/agent/cap_eight49_retry1_gate_0001/packet')
A=Path('/home/agent/root_eight49_activation')
F=Path('/home/agent/root_eight49_original_51863714156/publication')
O=Path('/home/agent/root_eight49_retry1_control_review_0001')
M=json.loads((O/'ACTUAL_GIT_METADATA.json').read_text())
REMOTE=json.loads((O/'FULL_REMOTE_BODIES.json').read_text())
CHAINS=json.loads((O/'TREE_CHAINS.json').read_text())
checks=[]
def sha(b): return hashlib.sha256(b).hexdigest()
def info(b): return {'bytes':len(b),'sha256':sha(b),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def need(v,label):
 checks.append({'check':label,'passed':bool(v)})
 if not v:
  (O/'REVIEW_FAILURE.json').write_text(json.dumps({'label':label,'checks':checks},indent=2)+'\n')
  raise AssertionError(label)
def raw(n): return (P/n).read_bytes()
def txt(n): return raw(n).decode()
def obj(n): return json.loads(raw(n))
prefix='research/checkpoints/f86-eight-four-nine-next-native-20261225/'
candidate='83f8f306fa3643368d711ab2115d1a45c8f393fb'
parent='7c781becfb411f52af829323358cbfa79c222123'
actual={}
for p in sorted(P.rglob('*')):
 need(not p.is_symlink(),'regular path '+p.relative_to(P).as_posix())
 if p.is_file():
  n=p.relative_to(P).as_posix();actual[n]={'path':n,**info(p.read_bytes())}
tree={r['path']:r for r in M['candidate_packet']['tree'] if r['type']=='blob'}
oldtree={r['path']:r for r in M['parent_packet']['tree'] if r['type']=='blob'}
need(len(actual)==len(tree)==750 and set(actual)==set(tree) and not M['candidate_packet']['truncated'],'750 exact complete actual bodies')
need(len(oldtree)==717 and not M['parent_packet']['truncated'],'717 complete parent bodies')
for n,r in actual.items():
 t=tree[n];need((r['git_blob_sha1'],r['bytes'],r['mode'])==(t['sha'],t['size'],t['mode']),'actual Git identity '+n)
need(M['candidate_commit']['sha']==candidate and [p['sha'] for p in M['candidate_commit']['parents']]==[parent] and M['candidate_commit']['tree']['sha']==CHAINS[0]['chain'][0]['tree'],'actual sole-parent commit')
need(CHAINS[0]['packet']==M['candidate_packet']['sha'] and CHAINS[1]['packet']==M['parent_packet']['sha'],'both real root-to-packet tree chains')
delta=M['actual_delta'];ds=delta['files']
need(delta['total_commits']==1 and len(ds)==54 and sum(r['status']=='modified' for r in ds)==21 and sum(r['status']=='added' for r in ds)==33 and all(r['filename'].startswith(prefix) for r in ds),'exact21 modifications33 additions only within packet')
calculated={n:('added' if n not in oldtree else 'modified') for n,t in tree.items() if n not in oldtree or t['sha']!=oldtree[n]['sha'] or t['mode']!=oldtree[n]['mode']}
need(set(oldtree)<=set(tree) and calculated=={r['filename'][len(prefix):]:r['status'] for r in ds},'independent recursive delta matches complete repository comparison')
for r in ds:need(tree[r['filename'][len(prefix):]]['sha']==r['sha'],'actual comparison blob '+r['filename'])
remote=[]
for r in REMOTE:
 n=r['path'];need(r['content'].encode()==raw(n) and r['sha']==actual[n]['git_blob_sha1'],'fresh full remote body '+n)
 remote.append(actual[n])
need(len(remote)==22,'22 full critical remote reads')
pins=obj('gate_pins.json');req=obj('CONTROL_REVIEW_REQUIREMENTS.json')
scope={'accepted_inputs':42,'new_modules':1,'new_endpoints':1,'native_stages':3}
limits={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864}
need(pins['enabled'] is False and len(pins['activation_blockers'])==2 and obj('INDEPENDENT_CONTROL_REVIEW.json')['status']=='PENDING_INDEPENDENT_CONTROL_REVIEW','honest disabled pending review')
need(pins['new_scope']==req['approved_scope']==scope and pins['limits']==req['approved_limits']==limits,'exact42/1/1/3 and process limits')
need(len(pins['files'])==749 and set(pins['files'])==set(actual)-{'gate_pins.json'},'749 complete operative file pins')
for n,h in pins['files'].items():need(h==actual[n]['sha256'],'operative pin '+n)
approved={n:h for n,h in pins['files'].items() if n!='INDEPENDENT_CONTROL_REVIEW.json'}
need(len(approved)==748 and pins['control_review']=={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':pins['files']['INDEPENDENT_CONTROL_REVIEW.json']},'748 immutable approvals and exact two-field descriptor')
need(pins['closure']==req['operative_closure_spec']=={'file':'accepted_imports.json','sha256':pins['files']['accepted_imports.json'],'expected_import_count':42},'exact accepted42 operative closure')
for fn in ['BODY_BINDINGS.json','SOURCE_MANIFEST.json']:
 d=obj(fn);rows={r['path']:r for r in d['files']};need(len(rows)==747 and set(rows)==set(actual)-set(d['excluded_recursive_bindings']),'complete cycle exclusions '+fn)
 for n,r in rows.items():need(r==actual[n],'complete author binding '+fn+' '+n)
recovery=obj('RETRY1_BASELINE_RECOVERY.json')['recovery']
need(len(recovery)==717 and {r['original_path'] for r in recovery}==set(oldtree),'all717 parent recovery rows')
for r in recovery:
 n=r['original_path'];b=raw(r['current_preserved_path']);it=info(b);t=oldtree[n]
 need((it['git_blob_sha1'],it['bytes'],it['mode'])==(t['sha'],t['size'],t['mode']) and all(r[k]==it[k] for k in it),'actual full parent recovery '+n)
 base=A/n
 if base.is_file():need(base.read_bytes()==b,'actual original bootstrap body '+n)
 else:
  marker='actual_51863714156_1/';need(n.startswith(marker) and (F/n[len(marker):]).read_bytes()==b,'actual original failed evidence body '+n)
need(sum((A/r['original_path']).is_file() for r in recovery)==702,'exact702 original bootstrap plus15 failure bodies')
oldpins=json.loads((A/'gate_pins.json').read_bytes());oldreview=json.loads((A/'INDEPENDENT_CONTROL_REVIEW.json').read_bytes())
need(oldpins['enabled'] is True and oldreview['status']==req['required_status'] and oldreview['approved_immutable_input_sha256']=={n:h for n,h in oldpins['files'].items() if n!='INDEPENDENT_CONTROL_REVIEW.json'},'genuine prior complete controls remain exact')
for n in ['accepted_imports.json','ACCEPTED42_HANDOFF.json','INTAKE42_INTERFACE.json','EXACT_SOURCE_CLOSURE.json','runtime_manifest.json','runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py','ENDPOINTS.json']:
 need(raw(n)==(A/n).read_bytes(),'unchanged accepted/runtime/endpoint authority '+n)
need(pins['runtime']==oldpins['runtime'] and pins['limits']==oldpins['limits'],'unchanged whole runtime and resources')
def substitutions(fn,current):
 d=obj(fn);before=(A/current).read_text();after=txt(current)
 need(all(d['old'][k]==info(before.encode())[k] and d['new'][k]==info(after.encode())[k] for k in info(b'')),'delta full body identities '+fn)
 need(len(d['groups'])==5,'five precise groups '+fn);s=before
 for i,g in enumerate(d['groups']):
  need(s.count(g['old'])==g['occurrences'],'forward count '+fn+str(i));s=s.replace(g['old'],g['new'])
 need(s==after,'exact full forward '+fn)
 for i,g in reversed(list(enumerate(d['groups']))):
  need(s.count(g['new'])==g['occurrences'],'inverse count '+fn+str(i));s=s.replace(g['new'],g['old'])
 need(s==before,'exact full inverse '+fn)
 return before,after
old,new=substitutions('CONTROLLER_DELTA.json','run_gate.py');wold,wnew=substitutions('WORKFLOW_DELTA.json','WORKFLOW.yml')
def functions(s):
 lines=s.splitlines(True);return {n.name:''.join(lines[n.lineno-1:n.end_lineno]) for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)}
of,nf=functions(old),functions(new);need(of.keys()==nf.keys(),'unchanged function inventory')
for name in of:
 if name!='preflight':need(of[name]==nf[name],'entire non-preflight function exact '+name)
native=lambda s:s[s.index('        def stage('):s.index('        need(len(record["targets"])')]
need(native(old)==native(new) and len(native(new).encode())==3921 and sha(native(new).encode())=='cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4','complete3921 native body unchanged')
cfg=obj('CONFIG_DELTA.json');need(len(cfg['files'])==9,'nine metadata body inverses')
for d in cfg['files']:
 name=d['path'];before=(A/name).read_text();after=txt(name)
 need(all(d['old'][k]==info(before.encode())[k] and d['new'][k]==info(after.encode())[k] for k in info(b'')),'metadata full identities '+name)
 s=before
 for g in reversed(d['groups']):
  need(s[g['old_start']:g['old_end']]==g['old'],'metadata forward preimage '+name);s=s[:g['old_start']]+g['new']+s[g['old_end']:]
 need(s==after,'metadata full forward '+name)
 for g in reversed(d['groups']):
  need(s[g['new_start']:g['new_end']]==g['new'],'metadata inverse preimage '+name);s=s[:g['new_start']]+g['old']+s[g['new_end']:]
 need(s==before,'metadata full inverse '+name)
diff={k for k in set(pins)|set(oldpins) if k!='files' and pins.get(k)!=oldpins.get(k)}
need(diff=={'enabled','activation_blockers','control_review','native_task_fence','proposed_branch','proposed_workflow','source_authorities','targets','current_source_commit'},'exact nine nonfiles pin changes')
claim=obj('ACTUAL_NATIVE_CLAIM.json')['task']
need(claim['taskId']=='p196-r64-eight-four-nine-next-native-42-1-1' and claim['agentNumber']==64 and claim['owner']=='bowen' and claim['fence']==pins['native_task_fence']==2 and claim['status']=='active' and claim['resultEventId'] is None and claim['expiresAt']-claim['updatedAt']==900000,'exact genuine frozenf2; live recheck separate')
need('claim["fence"] == pins.get("native_task_fence")' in nf['preflight'] and 'claim["fence"] > 0' in nf['preflight'],'unchanged strict positive equality guards')
target=pins['targets'][0];source=txt(target['source_file']);audit=txt(target['audit_file']);sr=obj('source_reviews/OuterElevenTenEightFourNineNext.json')
need(len(pins['targets'])==1 and target['source_sha256']==sha(source.encode())=='3958670674a0c3f9eaa7baebaed5c886ff5e1d3f4843d21acdee75f3c739021c' and target['source_bytes']==len(source.encode())==51474 and target['audit_sha256']==sha(audit.encode())=='f956eb5278430cd5e40943ce81867596d200cda689c0bce9311ca3cc453113d6' and target['audit_bytes']==len(audit.encode())==3528,'one exact corrected source and full audit')
need(sr['status']=='PASS_UNCOMPILED' and sr['candidate']['commit']=='317fe7cd8a85cec7da572cc311bfff54b411a808' and sr['original_public_binders']==17 and sr['original_telescope_premises']==14 and sr['source']['sha256']==target['source_sha256'] and sr['audit']['sha256']==target['audit_sha256'],'genuine source review schema')
for k in ['full_forward_inverse_exact','source_audit_literal_type_exact','imports_exact','options_exact']:need(sr['preservation'][k] is True,'genuine preservation field '+k)
need(sr['static_verification']['all_pass'] is True and not any(sr['limitations'][k] for k in ['source_compilation_performed','old_finite_evaluation_performed','full_module_native_acceptance']),'actual source-only limitations')
ep=target['endpoints'][0];marker='theorem '+ep.rsplit('.',1)[1];literal=source.split(marker,1)[1].split(' := by',1)[0];audit_literal=audit.split('\nexample',1)[1].split(' :=',1)[0];ends=obj('ENDPOINTS.json')['endpoints']
need(len(ends)==1 and ends[0]['endpoint']==sr['endpoint']==ep and ends[0]['literal_type']==literal==sr['literal_full_type'] and literal=='\n'+audit_literal and ends[0]['audit_literal_type']==audit_literal,'full literal17/14 source and audit with exact leading newline')
need(ends[0]['literal_type_sha256']==sha(literal.encode()) and ends[0]['audit_literal_type_sha256']==sha(audit_literal.encode()) and ends[0]['original_binders']==17 and ends[0]['original_premises']==14 and ends[0]['predicate_expansion'] is None,'both literal type digest bindings')
need(re.findall(r'(?m)^#print axioms\s+(\S+)\s*$',audit)==[ep] and target['source_imports']==['P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation'] and target['audit_imports']==[target['module']],'exact source imports and axiom audit')
need(not re.search(r'\b(sorry|admit|native_decide|axiom|unsafe)\b|#eval|run_cmd|run_tac',source),'no prohibited admissions or alternate execution')
manifest=obj('accepted_imports.json');graph={r['module']:r['imports'] for r in manifest['imports']};full={**graph,target['module']:target['source_imports']};seen=set();active=set()
def visit(n):
 if n=='Std':return
 need(n in full and n not in active,'closed acyclic dependency '+n)
 if n in seen:return
 active.add(n)
 for d in full[n]:visit(d)
 active.remove(n);seen.add(n)
visit(target['module']);closure=obj('EXACT_SOURCE_CLOSURE.json')
need(len(graph)==42 and len(full)==43 and seen==set(full) and closure['accepted_graph']==graph and sum(d.startswith('P196.') for ds in full.values() for d in ds)==79 and sum(d=='Std' for ds in full.values() for d in ds)==5,'complete43nodes79project5Std graph')
need(not manifest['pending_roots'] and not manifest['context_conflicts'],'no pending producer admitted')
runtime=obj('runtime_manifest.json');rr=runtime['files'];by={r['path']:r for r in rr}
need(len(by)==len(rr)==5145 and {k:sum(r['type']==k for r in rr) for k in ['file','directory','symlink']}=={'file':4672,'directory':461,'symlink':12} and pins['runtime']['actual_runtime_entry_count']==5151,'entire5151 runtime')
need(sha(json.dumps(by,sort_keys=True,separators=(',',':')).encode())=='8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229' and all('mode' not in r for r in rr if r['type']=='symlink'),'runtime identity and honest12 historical symlink unknown modes')
need(req['approved_code_sha256']=={n:actual[n]['sha256'] for n in req['approved_code_sha256']} and len(req['approved_code_sha256'])==4 and req['approved_workflow_sha256']==actual['WORKFLOW.yml']['sha256'] and req['approved_input_handoff_sha256']==actual['ACCEPTED42_HANDOFF.json']['sha256'],'all executable and input approval hashes')
parts=[];ls=wnew.splitlines();i=0
while i<len(ls):
 if "<<'PY'" in ls[i]:
  j=i+1
  while j<len(ls) and ls[j].strip()!='PY':j+=1
  body=textwrap.dedent('\n'.join(ls[i+1:j]))+'\n';ast.parse(body);parts.append(info(body.encode()));i=j
 i+=1
need(len(parts)==3,'three workflow Python heredocs parse without execution')
need(wnew.index("with zipfile.ZipFile(out,'w',zipfile.ZIP_DEFLATED)")<wnew.index("with zipfile.ZipFile(out,'r') as saved:") and "'native_acceptance_claimed':False" in wnew and "'extractor_network_requests':0" in wnew,'sealed before truthful projection')
projection=obj('ORIGINAL_BYTE_PROJECTION.json');need(projection['members']==9 and projection['new_source']['sha256']==target['source_sha256'] and projection['new_source']['bytes']==target['source_bytes'] and projection['new_audit']['sha256']==target['audit_sha256'] and projection['accepted_objects_exported'] is False,'nine exact projection members new object only')
need(pins['proposed_branch']=='research/f86-eight-four-nine-next-retry1-native-20261225' and pins['proposed_workflow']=='.github/workflows/research-f86-eight-four-nine-next-retry1-native-20261225.yml' and wnew.count(pins['proposed_branch'])==2 and wnew.count(pins['proposed_workflow'])==1 and 'BRANCH = "'+pins['proposed_branch']+'"' in new,'unique exact retry route')
review={'schema':1,'status':req['required_status'],'reviewer':'/root','candidate':{'commit':candidate,'tree':M['candidate_commit']['tree']['sha'],'packet_root':prefix.rstrip('/'),'packet_tree':M['candidate_packet']['sha'],'sole_parent':parent},'independence':{'current_control_author':'/root/cap_continuation','current_control_reviewer_authored_current_controls':False,'source_repair_author':'/root','source_repair_reviewer':'/root/cap_continuation','original_controls_reviewer':'/root/uniform_gluing','qualification':'Root independently reviews Cap current control changes and consumes the separate genuine bounded source review; root does not claim independent review of its own source repair.'},'approved_scope':scope,'approved_limits':limits,'approved_code_sha256':req['approved_code_sha256'],'approved_immutable_input_sha256':dict(sorted(approved.items())),'approved_workflow_sha256':actual['WORKFLOW.yml']['sha256'],'approved_input_handoff_sha256':actual['ACCEPTED42_HANDOFF.json']['sha256'],'approved_operative_closure':pins['closure'],'operative_control_review_descriptor':'Exactly {file,sha256}.','source_authorities':pins['source_authorities'],'full_contract':{'binders':17,'premises':14,'literal_source_type':literal,'literal_audit_type':audit_literal,'full_audit':audit,'one_leading_newline_difference':True},'preservation':{'all717_parent_bodies':True,'original_bootstrap':702,'original_failure':15,'history591_and_source85_exact_or_recoverable':True,'all_non_preflight_functions_and_main_exact':True,'native_body':info(native(new).encode()),'controller_groups':5,'workflow_groups':5,'metadata_files_inversed':9,'nonfiles_config_changes':sorted(diff),'accepted_inputs':42,'runtime_entries':5151,'historical_unknown_symlink_modes':12},'independent_evidence':{'checks':len(checks),'failed_checks':0,'actual_git_bodies':750,'full_critical_remote_reads':22,'actual_delta':{'modified':21,'added':33,'deleted':0,'outside_packet_changes':0}},'blocking_findings':[],'allowed_root_finalization':req['allowed_root_finalization'],'current_task_snapshot':claim,'pending_live_checks':['Current root owner64/fence2 lease','Exact branch absence and no original retry1 run','Current main administrative handlers','Final exact metadata-only --check'],'qualifications':['Static control approval only; no Lean acceptance.','Full original failed evidence and original accepted inputs remain immutable; no provider or original acquisition repeated.','No controlled-code import/invocation, native compile/replay/audit, finite-model reevaluation, or ref mutation occurred during this review.','No blanket workflow isolation claim: default-branch workflow_run handling must be checked separately.'],'actions':{'controller_imports':0,'controller_invocations':0,'Lean_processes':0,'checker_processes':0,'native_stages':0,'provider_or_artifact_acquisitions':0,'finite_model_reexecutions':0,'ref_mutations':0},'acceptance_status':'SOURCE_CONTROL_REVIEW_ONLY_UNCOMPILED','P196_status':'UNDECIDED'}
bindings={'schema':1,'candidate':review['candidate'],'checks':checks,'actual_files':list(actual.values()),'complete_remote_reads':remote,'actual_repository_delta':delta,'actual_tree_chains':CHAINS,'complete_source_review':sr,'workflow_python_heredocs':parts,'no_controlled_execution':True}
for n,v in [('INDEPENDENT_CONTROL_REVIEW.json',review),('INDEPENDENT_BINDINGS.json',bindings)]: (O/n).write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'status':review['status'],'checks':len(checks),'actual_files':len(actual),'full_remote':len(remote),'output':[{'file':n,**info((O/n).read_bytes())} for n in ['INDEPENDENT_CONTROL_REVIEW.json','INDEPENDENT_BINDINGS.json']]}))
