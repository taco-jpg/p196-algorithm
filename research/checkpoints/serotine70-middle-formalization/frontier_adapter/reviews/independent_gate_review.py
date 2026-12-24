"""Evidence-only review: no Lean, checker, network, or publication calls."""
from pathlib import Path
import ast, hashlib, json, re, zipfile

OUT=Path(__file__).resolve().parent
BASE=Path('/dev/shm/p196-r70-frontier-build/verification/frontier_adapter')
sha=lambda b:hashlib.sha256(b).hexdigest()
git_sha=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
load=lambda p:json.loads(p.read_text())
P=load(BASE/'pins-frontier.json');M=load(BASE/'MANIFEST.json');OLD=load(OUT/'accepted_padded_pins.json')
C=[]
def ck(name,ok,**extra):
 C.append({'check':name,'passed':bool(ok),**extra})
 if not ok:raise AssertionError(name)

ck('frozen_manifest',sha((BASE/'MANIFEST.json').read_bytes())=='3b9aa58ac685f5357402bd38c6fc2775637100c57f524f92a1f64f9856b9b679')
ck('frozen_pins',sha((BASE/'pins-frontier.json').read_bytes())=='0a9f24de2d26d7e41832d3df9e0aabb06ab89598f2b7ce5b2896a1575d3fa335')
ck('thirteen_publication_files',len(M['files'])==len({r['path'] for r in M['files']})==12)
for r in M['files']:
 b=(BASE/r['path']).read_bytes();ck('manifest_file',len(b)==r['bytes'] and sha(b)==r['sha256'] and git_sha(b)==r['git_blob'],path=r['path'])
for n,h in P['shared_helpers'].items():
 b=(BASE.parent/'consumer_gate'/n).read_bytes();ck('unchanged_shared_helper',sha(b)==h==OLD['shared_helpers'][n],path=n);ast.parse(b.decode())
ck('unchanged_component_reader',sha((BASE/'component_imports.py').read_bytes())==OLD['prepared_files']['component_imports.py']=='22cff423f5fca51d308313757be4b9eb216ee5618fc38b4708a065bd4d999239')
for n in ['runner.py','padded_import.py','component_imports.py']:ast.parse((BASE/n).read_text())
ck('python_syntax',True)
for k in ['dependencies','accepted_A6','accepted_Gate12','accepted_Gate5','accepted_R13','accepted_generic','runtime','resource_limits','allowed_axioms','toolchain']:
 ck('unchanged_original_input_group',P[k]==OLD[k],field=k)
r=P['modules'][0];new=r['module']
ck('one_new_module_one_endpoint_three_stages',P['module_count']==len(P['modules'])==1 and P['scope']['consumer_public_theorems']==1 and P['scope']['native_stages_max']==3)
ck('exact_new_source',sha((BASE/r['source_file']).read_bytes())==r['source_sha256']=='7799dec37b5dc69b36d694118f78132fd717b57ecbc8aebb4cc31bbf811eba5e')
audit=(BASE/r['audit_file']).read_text()
ck('exact_full_type_harness',sha(audit.encode())==r['audit_sha256']=='2ebde19f0dee753c149a0703aaa290ef7f4bfd954d4a9c292571d69702660ab9' and audit.count('\nexample :\n')==audit.count('\n#print axioms ')==1)
ck('obsolete_print_only_harness_excluded',not (BASE/'audits/BFrontierMiddleAdapter.lean.txt').exists() and r['audit_file']=='audits/P196Research70_BFrontierMiddleAdapter.lean.txt')
review_root=Path('/workspace/scratch/37786516200e/p196_formalizer70/verification/frontier_adapter')
reviews=[review_root/'reviews/independent_source_and_type_review.json',review_root/'recovery/candidate_review08a.json']
exact=[p for p in reviews if p.is_file() and sha(p.read_bytes())=='08a875c32154e6b77fe2b0d5b8c219e5b526d49b0d8ef31143fcb0a51313101b']
ck('original_source_type_review_recovered',bool(exact))
sr=load(exact[0]);norm=lambda s:re.sub(r'\s+',' ',s).strip()
ck('entire_intended_type_selected',norm(audit.split('example :\n',1)[1].rsplit(':=',1)[0])==norm(sr['harness_assertion']))
rows=P['dependencies']+P['upstream_modules']+[P['generic_module'],P['padded_module']]+P['modules']
graph={x['module']:x['imports'] for x in rows};closure=load(BASE/'accepted-padded-closure.json')['nodes']
ck('complete_84_module_graph',len(rows)==len(graph)==84 and {n:x['imports'] for n,x in closure.items()}=={n:e for n,e in graph.items() if n!=new})
pending=[new];seen=set()
while pending:
 n=pending.pop()
 if n in seen:continue
 if n not in graph:
  ck('only_official_runtime_external_import',n in ['Std','Lean','Init'] or n.startswith(('Std.','Lean.','Init.')),module=n);continue
 seen.add(n);pending.extend(graph[n])
ck('exact_83_dependencies_without_EntryFrontier',seen==set(graph) and len(seen)-1==83 and not any('EntryFrontier' in n for n in seen))

spec=P['accepted_padded'];archive=Path('/dev/shm/p196-r70-frontier-inputs/artifact17802281231.zip');b=archive.read_bytes()
ck('original_full_zip',len(b)==2691356 and sha(b)==spec['zip_sha256']=='ba174729466ae202e0bd22df5b27bbd190bad02691df62a877655f17f97d7bc2')
with zipfile.ZipFile(archive) as z:
 ck('original_73_members',len(z.infolist())==len(set(z.namelist()))==73)
 raw=z.read(spec['receipt_file']);rawpins=z.read(spec['pins_file']);old= json.loads(raw)
 ck('original_receipt_exact',raw==(OUT/'accepted_padded_receipt.json').read_bytes() and sha(raw)==spec['receipt_sha256']=='fa1f922023ba362dc5e2b160cc9f744a7507711afec31f2bcb15005378b3d770')
 ck('original_pins_exact',rawpins==(OUT/'accepted_padded_pins.json').read_bytes() and sha(rawpins)==spec['pins_sha256'])
 ck('actual_padded_run_identity',old['status']=='R70_PADDED_GATE_PASSED' and str(old['workflow_run'])=='51669115539' and old['workflow_commit']=='452c93ba8d55d3c7f9a48349b5cf155e06e552ec')
 source=z.read(spec['source_file']);obj=z.read(spec['object_file'])
 ck('accepted_source_object_bytes',source==(OUT/'accepted_padded_source.lean.txt').read_bytes() and len(obj)==spec['object_bytes']==90920 and sha(obj)==spec['object_sha256']=='2320239de62650759d225ec81fa111647a4460b0d9e9a9a1a29d46fad4ddf43b')
 st=old['modules'][0]
 ck('same_original_object_all_three_stages',st['same_object'] is True and st['status']=='COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' and all(st[k]==sha(obj) for k in ['object_sha256_before_replay','object_sha256_after_replay','object_sha256_after_audit']))
 ck('three_actual_original_stages',old['native_processes_started']==len(old['steps'])==3)
 for s in old['steps']:
  ck('successful_raw_stage_log',s['exit']==0 and s['status']=='PASSED' and s['wall_timeout'] is False and sha(z.read('gate/logs/'+s['label']+'.log'))==s['log_sha256'],label=s['label'])
 expected={}
 for x in P['dependencies']:
  for f in x['files']:expected[x['module'].replace('.','/')+Path(f['path']).suffix]=f['sha256']
 for x in P['accepted_R13']['components']+P['accepted_generic']['components']:
  for ext,kind in [('.lean','source'),('.olean','object')]:
   data=z.read('gate/accepted_component_objects/'+x['module'].replace('.','/')+ext)
   ck('actual_prior_research_bytes',len(data)==x[kind+'_bytes'] and sha(data)==x[kind+'_sha256'],module=x['module'],kind=kind)
   expected[x['module'].replace('.','/')+ext]=x[kind+'_sha256']
 ck('original242_snapshot_complete_and_unchanged',len(expected)==242 and old['dependency_snapshot_before_native']==expected==old['dependency_snapshot_after_native'])
 expected['P196Research70/BMiddlePaddedValue.lean']=sha(source);expected['P196Research70/BMiddlePaddedValue.olean']=sha(obj)
 ck('next244_import_bindings',len(expected)==244)

branch='refs/heads/research/serotine70-middle-consumers-20261224';workflow=(BASE/'workflow/serotine70-frontier-middle-adapter.yml').read_text();runner=(BASE/'runner.py').read_text()
ck('correct_existing_branch_everywhere',P['workflow_ref']==M['workflow_ref']==branch and branch in runner and "if: github.ref == '"+branch+"'" in workflow and '\n      - '+branch.removeprefix('refs/heads/')+'\n' in workflow)
ck('unique_workflow_namespace',P['workflow_file']=='serotine70-frontier-middle-adapter.yml' and P['gate_namespace']==M['gate_namespace']=='p196-r70-frontier-middle-adapter-20261224')
ck('strict_fresh_workflow_dedup',"runs['total_count'] == len(runs['workflow_runs']) == 1" in runner and "os.environ.get('GITHUB_RUN_ATTEMPT') == '1'" in runner and "runs['workflow_runs'][0]['head_sha'] == os.environ['GITHUB_SHA']" in runner)
ck('same_owner_serialization', 'group: p196-r70-middle-consumers-native\n' in workflow and 'cancel-in-progress: false' in workflow)
ck('failure_evidence_preserved','if: always()' in workflow and 'if-no-files-found: error' in workflow and 'persist-credentials: false' in workflow)
holdpath=OUT/'held-receipt/receipt.json';held=load(holdpath)
ck('actual_hold_prevents_native_and_network',P['preparation_hold'] is True and M['preparation_hold'] is True and held['status']=='HELD_NO_NATIVE' and held['native_processes_started']==0 and held['steps']==[] and held['artifacts']=={})
ck('hold_test_uses_frozen_inputs',held['runner_sha256']==sha((BASE/'runner.py').read_bytes()) and held['pins_sha256']==sha((BASE/'pins-frontier.json').read_bytes()))
report={
 'schema':'p196-frontier-held-gate-independent-review-v1','reviewer':'/root/canonical_integration',
 'status':'HELD_GATE_PREPARATION_REVIEW_PASSED_NO_NATIVE_ACCEPTANCE','checks_passed':len(C),'checks':C,
 'published_held_checkpoint':'254bf9763c35c7ba219c367d251ca89602537e33',
 'manifest_sha256':sha((BASE/'MANIFEST.json').read_bytes()),'pins_sha256':sha((BASE/'pins-frontier.json').read_bytes()),
 'runner_sha256':sha((BASE/'runner.py').read_bytes()),'new_padded_reader_sha256':sha((BASE/'padded_import.py').read_bytes()),
 'source_sha256':r['source_sha256'],'full_type_harness_sha256':r['audit_sha256'],'source_checkpoint':P['prior_source_checkpoint'],
 'release_identity':{'workflow_file':P['workflow_file'],'workflow_ref':branch,'gate_namespace':P['gate_namespace'],'one_current_run_only':True},
 'scope':P['scope'],'baseline_evidence':load(OUT/'baseline_review.json'),
 'hold_test':{'exit_code':2,'status':held['status'],'native_processes_started':0,'receipt_sha256':sha(holdpath.read_bytes()),
 'command':['python',str(BASE/'runner.py'),'--pins',str(BASE/'pins-frontier.json'),'--work',str(OUT/'held-work'),'--output',str(OUT/'held-receipt'),'--release-check']},
 'expected_dependency_snapshot_file_count':244,
 'reader_test_boundary':'The da355f24 byte test seeds the prior four components from actual pinned carrier bytes; it does not rerun their unchanged receipt reader. Production requires both original groups before restore_padded.',
 'control_review':[
  'Only source7799 and complete type harness2ebde receive the one new module/endpoint gate; the obsolete print-only harness is excluded.',
  'The new padded reader verifies exact ZIP/receipt/pins/source/object bytes, the original three successful native stages and same-object bindings, all four separately accepted research imports, and unchanged complete242-file snapshots.',
  'The original78 accepted imports, earlier four-component reader, shared helpers and runtime identities are unchanged; new snapshot has244 dependency files.',
  'Production restores83 accepted imports without proof compilation/replay, then allows exactly3 sequential target stages at8GiB address space,600-second CPU/wall,64MiB stack and one process.',
  'The imported audit source is copied verbatim. Source and emitted object remain identical through compile/replay/audit; dependency files and compiler/checker are checked again afterward.',
  'The unique workflow permits only its current first attempt at the existing finite branch and exact source head; every prior workflow run blocks repetition.',
  'The original R13 aggregate failures remain preserved while their actually accepted components are reused. No synthetic ledger or new dependency acceptance is introduced.',
  'The actual held release-check exited2 before native/artifact activity. No theorem acceptance follows from this preparation review.'
 ],
 'release_boundary':'Root owns release metadata and hosted activation. Refresh released pins/manifest identities when clearing preparation_hold; preserve all reviewed source/harness/controller/helper/reader/scope/branch/workflow bytes.',
 'native_processes_started_by_reviewer':0,'new_frontier_theorem_accepted':False,'canonical_whole_project_pass':False,'ref_mutations':0,'peer_source_edits':0,
 'remaining_native_obligations':['Strict target compilation','Official replay of the same emitted target object','Full intended-type imported audit and exact endpoint axiom output']}
(OUT/'expected_dependency_snapshot.json').write_text(json.dumps(expected,indent=2,sort_keys=True)+'\n')
(OUT/'independent_frontier_gate_review.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':report['status'],'checks_passed':len(C),'review':str(OUT/'independent_frontier_gate_review.json'),'review_sha256':sha((OUT/'independent_frontier_gate_review.json').read_bytes()),'native_processes_started':0},indent=2))
