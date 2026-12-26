#!/usr/bin/env python3
"""Independent data-only review: no candidate code imports or execution."""
import ast, hashlib, json, re
from pathlib import Path
P=Path('/home/agent/root_five_nine38_recovery/packet')
O=Path('/home/agent/root_five_nine38_control_review')
C='819a1dab24369b0776ce72595ae4cd40f7a79919'
R='research/checkpoints/f86-five-nine-eighth-first-native-20261225'
S={'accepted_inputs':38,'new_modules':1,'new_endpoints':1,'native_stages':3}
L={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864}
checks=[]
def ck(label,value):
 checks.append({'check':label,'pass':bool(value)})
 if not value: raise AssertionError(label)
def sha(b):return hashlib.sha256(b).hexdigest()
def git(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def data(n):return (P/n).read_bytes()
def obj(n):return json.loads(data(n))
def jb(v):return (json.dumps(v,indent=2)+'\n').encode()
def spec(n):
 b=data(n);return {'path':n,'bytes':len(b),'sha256':sha(b),'git_blob_sha1':git(b),'mode':'100644'}
def funcs(s):return {n.name:ast.get_source_segment(s,n) for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)}
def delta(n,old,new,count):
 d=obj(n)
 ck(n+' exact hashes/sizes',d['baseline_bytes']==len(old) and d['current_bytes']==len(new) and d['baseline_sha256']==sha(old) and d['current_sha256']==sha(new))
 ck(n+' complete groups',d['groups']==len(d['changes'])==count)
 a,b=old.decode().splitlines(keepends=True),new.decode().splitlines(keepends=True);f=a.copy();v=b.copy()
 for i,c in enumerate(d['changes']):ck(n+' exact slices '+str(i),''.join(a[c['old_start']:c['old_end']])==c['old'] and ''.join(b[c['new_start']:c['new_end']])==c['new'])
 for c in reversed(d['changes']):
  f[c['old_start']:c['old_end']]=c['new'].splitlines(keepends=True);v[c['new_start']:c['new_end']]=c['old'].splitlines(keepends=True)
 ck(n+' independent forward/inverse',''.join(f).encode()==new and ''.join(v).encode()==old)
def run():
 pins=obj('gate_pins.json');req=obj('CONTROL_REVIEW_REQUIREMENTS.json')
 tree=json.loads(Path('/home/agent/root_five_nine38_actual_tree.json').read_text());meta=json.loads(Path('/home/agent/root_five_nine38_review_metadata.json').read_text())
 leaves={x['path']:x for x in tree['tree'] if x['type']=='blob'}
 ck('actual complete855 packet tree',tree['sha']=='39a6e7fc414d41b70eccab9616613433343aea19' and tree['truncated'] is False and len(leaves)==855)
 local={str(x.relative_to(P)) for x in P.rglob('*') if x.is_file()}
 ck('exact local/actual set without symlinks',local==set(leaves) and not any(x.is_symlink() for x in P.rglob('*')))
 bindings=[]
 for n,r in sorted(leaves.items()):
  s=spec(n);ck('whole Git body '+n,s['git_blob_sha1']==r['sha'] and s['bytes']==r['size'] and r['mode']=='100644');bindings.append(s)
 ck('complete68048330 packet bytes',sum(x['bytes'] for x in bindings)==68048330)
 ck('disabled scope/resources/blockers',pins['enabled'] is False and pins['new_scope']==S and pins['limits']==L and len(pins['activation_blockers'])==2)
 ck('854 operative pins plus config',set(pins['files'])==local-{'gate_pins.json'} and len(pins['files'])==854)
 for n,v in pins['files'].items():ck('operative pin '+n,sha(data(n))==v)
 immutable={k:v for k,v in pins['files'].items() if k!='INDEPENDENT_CONTROL_REVIEW.json'}
 ck('853 immutable approval rows',len(immutable)==853)
 ck('pending review not genuine',obj('INDEPENDENT_CONTROL_REVIEW.json').get('status')!=req['required_status'])
 ck('exact review descriptor',pins['control_review']=={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':pins['files']['INDEPENDENT_CONTROL_REVIEW.json']})
 ck('exact38 closure descriptor',pins['closure']=={'file':'accepted_imports.json','sha256':pins['files']['accepted_imports.json'],'expected_import_count':38})
 ck('candidate sole outage parent',meta['commits'][0]['sha']==C and [x['sha'] for x in meta['commits'][0]['parents']]==['ac4c9ce218529dee6738726a858c38202fc98a4c'])
 ck('outage sole genuine source-review parent',[x['sha'] for x in meta['commits'][1]['parents']]==['1b88acf86417a96b955fc70460da485df5f308b3'])
 for level in meta['shallow']:
  a={x['path']:x for x in level['candidate']['tree']};b={x['path']:x for x in level['parent']['tree']}
  changed={k for k in set(a)|set(b) if a.get(k)!=b.get(k)};allowed={level['key']} if level['key']!='__packets' else {R.split('/')[-1]}
  ck('actual sole shallow change '+level['key'],changed==allowed and not level['candidate']['truncated'] and not level['parent']['truncated'])
 bt=meta['baseline'];oldleaves={x['path']:x for x in bt['tree'] if x['type']=='blob'}
 ck('actual accepted753 baseline',bt['sha']=='fdb70e2fe91d50a683c833089404546e765d305e' and bt['truncated'] is False and len(oldleaves)==753)
 rows=obj('BASELINE_PRESERVATION.json')['original37_files'];ck('exact753 baseline ledger',{r['path'] for r in rows}==set(oldleaves))
 for r in rows:
  s=spec('original37/'+r['path']);a=oldleaves[r['path']]
  ck('original37 exact body '+r['path'],s['git_blob_sha1']==a['sha']==r['git_blob_sha1'] and s['bytes']==a['size']==r['bytes'] and s['sha256']==r['sha256'] and a['mode']==r['mode']=='100644')
 oldpins=obj('original37/gate_pins.json');ck('732 bootstrap plus21 original evidence',len(oldpins['files'])+1==732 and len(rows)==753)
 for n,v in oldpins['files'].items():ck('original37 operative pin '+n,sha(data('original37/'+n))==v)
 sbind=obj('source_reviews/EIGHTH_INDEPENDENT_BINDINGS.json');ck('genuine65 source bodies',len(sbind['actual_files'])==65)
 for r in sbind['actual_files']:
  s=spec('source_packet/'+r['path']);ck('genuine source body '+r['path'],all(s[k]==r[k] for k in ['bytes','sha256','git_blob_sha1','mode']))
 for r in obj('SOURCE_MANIFEST.json')['rows']:
  s=spec(r['path']);ck('source manifest '+r['path'],all(s[k]==r[k] for k in ['bytes','sha256','git_blob_sha1','mode']))
 for n,v in req['approved_code_sha256'].items():
  ck('exact code '+n,sha(data(n))==v==pins['files'][n]);ast.parse(data(n).decode(),filename=n)
 ck('seven AST-parsed code authorities',len(req['approved_code_sha256'])==7)
 src=data('run_gate.py').decode();oldsrc=data('original37/run_gate.py').decode();fs=funcs(src);ofs=funcs(oldsrc)
 for n in ['digest','load_helper','need','read_json','regular','relative','unique_object']:ck('unchanged function '+n,fs[n]==ofs[n])
 for n in ['runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py','runtime_manifest.json']:ck('unchanged helper/runtime '+n,data(n)==data('original37/'+n))
 ck('full5151 runtime contract',pins['runtime']==oldpins['runtime'] and pins['runtime']['actual_runtime_entry_count']==5151)
 native=src[src.index('        def stage('):src.index('        need(len(record["targets"])')].encode();onative=oldsrc[oldsrc.index('        def stage('):oldsrc.index('        need(len(record["targets"])')].encode()
 ck('unchanged3921 native body',native==onative and len(native)==3921 and sha(native)=='cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4')
 delta('CONTROLLER_DELTA.json',data('original37/run_gate.py'),data('run_gate.py'),85)
 delta('WORKFLOW_DELTA.json',data('original37/WORKFLOW.yml'),data('WORKFLOW.yml'),30)
 delta('CONFIG_DELTA.json',jb({k:v for k,v in oldpins.items() if k!='files'}),jb({k:v for k,v in pins.items() if k!='files'}),15)
 pre=fs['preflight'];main=fs['main'];restore=fs['restore_and_bind38'];validate=fs['validate_accepted38']
 for term in ['GITHUB_REPOSITORY','GITHUB_EVENT_NAME','GITHUB_RUN_ATTEMPT','GITHUB_REF','approved_immutable_input_sha256','approved_code_sha256','approved_workflow_sha256','approved_input_handoff_sha256','claim.get("fence") == 1','pins.get("native_task_fence") == 1','original_public_binders','original_telescope_premises','literal_expanded_audit_type','full_audit_text','normalize(expanded_type) == normalize(audit_literal)']:ck('operative guard '+term,term in pre)
 for n in ['restored_objects','original35_objects','original36_objects','original37_objects']:ck('root failure propagates '+n,'result["'+n+'"]["status"] != "passed"' in main)
 ck('root overall failure precedes acceptance',main.index('result["status"] = "failed"')<main.index('need(result["status"] == "passed"'))
 ck('mode/runtime failures propagate','if result["mode_failures"]:\n            result["status"] = "failed"' in main and 'if result["runtime"]["status"] != "passed":\n                result["status"] = "failed"' in main)
 ck('check returns before native work creation',main.index('if len(sys.argv) == 4:')<main.index('work.mkdir(') and main.index('return 0')<main.index('work.mkdir('))
 ck('disjoint all physical roots','roots = (work, import_root, original37_root, original36_root, old_import_root, cache_root, packet, runtime_root)' in main and 'for i, a in enumerate(roots)' in main)
 ck('exact1/1/3 native scope','len(record["targets"]) == 1 and len(record["stages"]) == 3' in main and 'record["native_processes_started"] == 3' in main)
 ck('no old source/replay schedule',all(x in main for x in ['old_seventh_source_compilations=0, old_seventh_replays=0','old_middle_source_compilations=0, old_middle_replays=0','old_five_nine_source_compilations=0, old_five_nine_replays=0']))
 ck('wrapper binds all historical roots',all(x in restore for x in ['original37_snapshot','original36_snapshot','original35_snapshot','verify_unchanged','restore_and_bind37']))
 ck('old validator original path context','validate_accepted37' in validate and 'original37' in validate)
 review=obj('source_reviews/EIGHTH_INDEPENDENT_SOURCE_REVIEW.json');design=obj('source_packet/SOURCE_DESIGN.json')
 ck('genuine333 source authority',sha(data('source_reviews/EIGHTH_INDEPENDENT_SOURCE_REVIEW.json'))=='9a2201f6e49e19ef858d2952821fb9f48684fe7a5cfbeba1a4569215e6ff0519' and review['candidate']['commit']=='52a1b9dfbd6ae34e9c0e981717864a618c7b9667' and review['status']=='PASS_UNCOMPILED' and review['original_public_binders']==19 and review['original_telescope_premises']==16 and not review['blocking_findings'])
 ck('genuine companion source design',sbind['source_design']==design and len(sbind['checks'])==333)
 target=pins['targets'][0];source=data(target['source_file']).decode();audit=data(target['audit_file']).decode();endpoint=target['endpoints'][0]
 start=source.index('theorem '+endpoint.split('.')[-1]+'\n')+len('theorem '+endpoint.split('.')[-1]+'\n');literal=source[start:source.index(':= by',start)].rstrip();aliteral=audit[audit.index('example\n')+len('example\n'):audit.index(' :=\n')].rstrip()
 ck('full original and expanded audit types',literal==design['public_type']==review['literal_full_type'] and aliteral==design['literal_audit_type']==review['literal_expanded_audit_type'] and audit==review['full_audit_text'])
 ck('full original19/16 telescope',literal[:literal.index(' :\n')]==design['binder_text_exact'] and design['original_binders']==19 and design['original_premises']==16)
 predicate=source.split('def FirstEighthPairs (u q : Nat) : Prop :=\n',1)[1].split('\n\n',1)[0].strip();expanded=re.sub(r'\b(u|q)\b',lambda m:{'u':'(columnSum d L 7)','q':'(Q (columnSum d L) L 7)'}[m.group(0)],predicate)
 norm=lambda s:re.sub(r'\s+','',s).replace('(columnSumdL7)','columnSumdL7').replace('(Q(columnSumdL)L7)','Q(columnSumdL)L7')
 ck('exact ten-pair predicate expansion',norm(literal.replace('FirstEighthPairs (columnSum d L 7) (Q (columnSum d L) L 7)','('+expanded+')'))==norm(aliteral))
 ck('no proof placeholders or native reflection',re.search(r'\b(sorry|admit|native_decide|axiom|unsafe)\b|#eval|run_cmd|run_tac',source) is None)
 ck('one public endpoint full audit',len(re.findall(r'(?m)^theorem ',source))==1 and re.findall(r'(?m)^#print axioms\s+(\S+)\s*$',audit)==[endpoint])
 ck('genuine exact source/audit',len(source.encode())==20270 and len(audit.encode())==2197 and sha(source.encode())==target['source_sha256'] and sha(audit.encode())==target['audit_sha256'])
 closure=obj('EXACT_SOURCE_CLOSURE.json');manifest=obj('accepted_imports.json');oldmanifest=obj('original37/accepted_imports.json');union=obj('source_packet/ACCEPTED_INPUTS38.json');handoff=obj('INPUTS38_HANDOFF.json')
 newrows={r['module']:r for r in manifest['imports']};oldrows={r['module']:r for r in oldmanifest['imports']}
 ck('old37 rows/providers unchanged',all(newrows.get(k)==v for k,v in oldrows.items()) and oldmanifest['imports']==union['original37_records'] and manifest['providers']==oldmanifest['providers']==union['original37_providers'])
 ck('accepted38 no pending/extra records',len(manifest['imports'])==38 and not manifest['records'] and not manifest['pending_roots'] and not manifest['pending_producers'] and not manifest['context_conflicts'])
 ck('source union not physical admission',union['enabled'] is False and union['pending_current_restoration'] is True and union['no_native_input_admission_fabricated'] is True and handoff['physical_intake_status']=='PENDING_CURRENT_READONLY_RESTORATION' and handoff['current_seventh_mode'] is None)
 ck('graph exact record union',closure['accepted_graph']=={r['module']:r['imports'] for r in manifest['imports']} and closure['target_graph']=={target['module']:target['source_imports']} and closure['graph']=={**closure['accepted_graph'],**closure['target_graph']})
 graph=closure['graph'];seen=set();visiting=set()
 def visit(k):
  if k=='Std':return
  ck('closed dependency '+k,k in graph)
  if k in seen:return
  ck('acyclic dependency '+k,k not in visiting);visiting.add(k)
  for dep in graph[k]:visit(dep)
  visiting.remove(k);seen.add(k)
 visit(target['module']);ck('complete39 nodes68 project5Std edges',set(graph)==seen and len(graph)==39 and sum(d!='Std' for v in graph.values() for d in v)==68 and sum(d=='Std' for v in graph.values() for d in v)==5)
 sb=obj('SEVENTH_ACCEPTANCE_BINDINGS.json')
 for n,v in sb['actual_local_files'].items():
  b=data('original37/actual_51865480080_1/'+n);ck('original Seventh evidence '+n,len(b)==v['bytes'] and sha(b)==v['sha256'])
 ck('all21 original Seventh evidence',len(sb['actual_local_files'])==21)
 accepted=pins['accepted_seventh'];prior='original37/actual_51865480080_1/original/r64-five-nine-seventh-native/';original=obj(prior+'evidence/run.json')
 ck('original Seventh three accepted stages',original['status']=='passed' and original['native_processes_started']==3 and len(original['targets'])==1 and len(original['stages'])==3 and original['source_commit']=='ee7eed670dbf3a207bb4f0a8bac183c84365f040')
 for row,expected in zip(original['stages'],accepted['original_acceptance']['stages']):
  ck('original exact stage '+row['stage'],all(row[k]==v for k,v in expected.items()) and row['returncode']==0 and row['status']=='passed' and sha(data(prior+'evidence/'+row['log']))==row['log_sha256'])
  pc=row['postcheck'];ck('original full guards '+row['stage'],pc['status']=='passed' and all(pc[k]['status']=='passed' for k in ['restored_objects','original35_objects','original36_objects','runtime']) and not pc['mode_failures'])
 ck('original modes/nulls retained',accepted['source']['original_mode']==420 and accepted['object']['original_mode']==420 and accepted['trace'] is None and accepted['canonical_replay_key'] is None and accepted['current_context']=={'restoration_performed':False,'mode':None,'receipt':None} and accepted['original_unknown_fields']=={'compiler_binary_sha256':None,'full_std_inventory':None})
 wf=data('WORKFLOW.yml').decode();ck('exact workflow binding',sha(wf.encode())==req['approved_workflow_sha256']=='a0f891c74a177be42862cde5cd9db0081ac0e65778ae29b5e23400a13c8050b7')
 for term in ['timeout-minutes: 150','cancel-in-progress: false','contents: read','actions: read','persist-credentials: false','github.run_attempt == 1','--check','sys.exit(0 if row[\'status\']==\'passed\' else 1)','exit "$P196_GLOBAL39_CONTROLLER_STATUS"','if-no-files-found: error']:ck('workflow guard '+term,term in wf)
 ck('sealed archive before projection',wf.index("with zipfile.ZipFile(out,'w'")<wf.index("with zipfile.ZipFile(out,'r')"))
 ck('bounded16MiB and preserved old objects',"total>16*1024*1024" in wf and "0<=meta['bytes']<=16*1024*1024" in wf and all(x in wf for x in obj('BYTE_PROJECTION.json')['preserved_original_input_objects']))
 projection=wf.split('          text_targets={\n',1)[1].split('          }',1)[0];ck('exact nine projections',len(re.findall(r'^\s+"r64-',projection,re.M))==9)
 out={'schema':1,'status':req['required_status'],'reviewer':'root64 independent current-controls reviewer; also reviewed separate Lean source. Current controls authored by cap_continuation.','candidate':{'commit':C,'tree':'2bb16c1cfa9b6385b935e0f8c25ec9a8fb6a08ac','packet_root':R,'packet_tree':tree['sha'],'sole_parent':'ac4c9ce218529dee6738726a858c38202fc98a4c'},'approved_scope':S,'approved_limits':L,'approved_code_sha256':req['approved_code_sha256'],'approved_immutable_input_sha256':immutable,'approved_workflow_sha256':sha(data('WORKFLOW.yml')),'approved_input_handoff_sha256':sha(data('INPUTS38_HANDOFF.json')),'approved_operative_closure':pins['closure'],'full_source_contract':{'module':target['module'],'endpoint':endpoint,'public_binders':19,'public_premises':16,'source_sha256':target['source_sha256'],'audit_sha256':target['audit_sha256'],'literal_source_type':literal,'literal_expanded_audit_type':aliteral,'full_audit':audit},'complete_bindings':{'files':855,'bytes':68048330,'operative_file_pins':854,'immutable_approval_entries':853,'accepted37_original_bodies':753,'accepted37_bootstrap_bodies':732,'accepted_seventh_original_bodies':21,'genuine_source_packet_bodies':65},'delta_verification':{'controller_groups':85,'workflow_groups':30,'configuration_groups':15,'all_forward_inverse_exact':True,'native_body_bytes':3921,'native_body_sha256':sha(native),'native_stage_and_loop_unchanged':True},'control_findings':['All855 whole bodies match actual immutable Git; all854 operative pins and853 immutable approvals agree.','All753 accepted37 and65 genuinely reviewed source bodies are retained byte-for-byte.','Unchanged original37/original36/original35 validators preserve original provider-path context; new38 restoration verifies all four roots.','Every root, mode, frozen file, object/link and5151-entry runtime failure rejects acceptance. Native stage and loop are unchanged.','Genuine333 source review actual schema, original19/16 telescope and exact ten-pair expanded audit are retained.','Source union remains distinct from physical admission; original0644/current0444, trace/key nulls and unknown original runtime fields remain separate.','One new module/endpoint, three native stages; no old proof rerun, ledger/key or main mutation.','First push only;150-minute workflow and unchanged1200-second native bounds; nine sealed bounded projections preserve both old input objects.','Outage checkpoint and absent model-output qualifications are retained.'],'source_only_qualification':'Control/source approval only, not new Lean acceptance. Fresh metadata-only check, live claim, unused route, main/default workflow checks and original native evidence remain required.','allowed_root_finalization':req['allowed_root_finalization'],'review_actions':{'candidate_code_imports':0,'controller_invocations':0,'helper_invocations':0,'Lean_processes':0,'checker_processes':0,'model_executions':0,'original_provider_acquisitions':0,'refs_changed':0},'static_verification':{'all_pass':True,'check_count':len(checks),'blocking_findings':[]},'P196':'UNDECIDED'}
 O.mkdir(exist_ok=True)
 (O/'INDEPENDENT_CONTROL_REVIEW.json').write_bytes(jb(out))
 (O/'INDEPENDENT_CONTROL_BINDINGS.json').write_bytes(jb({'schema':1,'candidate':out['candidate'],'checks':checks,'actual_files':bindings,'metadata':meta,'recovery':json.loads(Path('/home/agent/root_five_nine38_recovery/RECOVERY.json').read_text()),'genuine_source_review_sha256':sha(data('source_reviews/EIGHTH_INDEPENDENT_SOURCE_REVIEW.json')),'no_controlled_execution':True}))
 (O/'REVIEW_HISTORY.json').write_bytes(jb({'schema':1,'candidate_changed':False,'corrections':[{'item':'immutable approval count','prior_handoff_V121_count':854,'actual_operative_pins':854,'actual_immutable_entries_excluding_review':853,'operative_candidate_unchanged':True},{'item':'actual outer workflow duration','minutes':150,'per_stage_seconds':1200,'resource_change':False}],'reviewer_execution':'Data-only hashes, AST parsing, literal inverses, complete record equality and manual source/control inspection. Candidate Python was not imported or invoked.'}))
 print(json.dumps({'status':'PASS','checks':len(checks),'out':str(O),'files':[{'path':p.name,'bytes':p.stat().st_size,'sha256':sha(p.read_bytes()),'git_blob_sha1':git(p.read_bytes())} for p in sorted(O.iterdir()) if p.is_file()]},indent=2))
if __name__=='__main__':
 try:run()
 except Exception as e:
  O.mkdir(exist_ok=True);(O/'REVIEW_ATTEMPT_FAILURE.json').write_bytes(jb({'status':'REVIEWER_CHECK_INTERRUPTED','error_type':type(e).__name__,'error':str(e),'checks':checks,'candidate_changed':False,'native_processes':0}));raise
