#!/usr/bin/env python3
"""Pure125/126 preparation after exact parent acceptance; no proof action."""
from pathlib import Path
import ast,difflib,hashlib,json,re,sys
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent;R=W/'stage'
O=W.parent/'root105-six-two-one-native-v1'
PARENT='P196.Direct196Overflow.BSixTwoOneObstruction'
TARGET='P196.Direct196Overflow.BThreeThreeFiveObstruction'
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def pin(p):p=Path(p);return dict(path=str(p),**dig(p.read_bytes()))
def rec(p):return dict(relative_path=str(p.relative_to(W)),**dig(p.read_bytes()))
def normal(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
def need(ok,msg):
 if not ok:raise RuntimeError(msg)
def exact(b,p):need(dig(b)==normal(p),'complete byte identity differs')
def sha(p):return dig(Path(p).read_bytes())['sha256']
def put(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():need(not p.is_symlink() and p.read_bytes()==b,'existing owned file differs '+str(p))
 else:p.write_bytes(b)
def write(p,j):put(p,(json.dumps(j,indent=2,ensure_ascii=False)+'\n').encode())
def imports(b):return re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$',b.decode(),re.M)
def relative(n,k):return ('sources/' if k=='source' else 'lib/')+n.replace('.','/')+('.lean' if k=='source' else '.olean')
need(not R.exists() and not (W/'controls/config.json').exists(),'fresh preparation refuses existing stage/config')
seed=json.loads((W/'seed_inputs.json').read_bytes())
for f in seed['files']:exact((W/f['relative_path']).read_bytes(),f)
need(seed['native_actions']==seed['provider_rebuilds']==seed['provider_replays']==0,'source-only seed boundary')
required=['stage/accepted.json','stage/completion.json','stage/attempts/BSixTwoOneObstruction/attempt01/outcome.json']
missing=[x for x in required if not (O/x).is_file()]
if missing:
 failed=O/required[2]
 if failed.exists():need(json.loads(failed.read_bytes()).get('status')!='FAILED_PRESERVED','parent failed: exact source-compatible acceptance required before preparation')
 print(json.dumps(dict(status='WAITING_EXACT621_ACTUAL_ACCEPTANCE',missing=missing,stage_created=False,config_created=False,native_actions=0)))
 raise SystemExit(0)
A=json.loads((W/'input/source_plan.selected.json').read_bytes())
C0=json.loads((O/'controls/config.json').read_bytes());P0=json.loads((O/'input/providers.json').read_bytes());M0=json.loads((O/'controls/manifest.json').read_bytes())
for name,rel in [('parent_config.original.json','controls/config.json'),('parent_manifest.original.json','controls/manifest.json'),('parent_providers.original.json','input/providers.json'),('provider_authority.original.py','controls/provider_authority.py')]:
 need((W/'reference'/name).read_bytes()==(O/rel).read_bytes(),'original621 reference changed '+rel)
need(sha(O/'controls/manifest.json')=='9baf3c8cfc1dc70a9b8de822ecf351da6c3d0064bd5e8ff84055eefeb3c9fbf4','original621 manifest pin')
need(A['accepted_providers']==P0['providers'] and len(P0['providers'])==124 and set(A['pending_providers'])=={PARENT},'literal124 plus only pending621')
need(A['target']['module']==TARGET and A['node_count']==126 and A['topological_order'][-2:]==[PARENT,TARGET],'fixed source-plan topology')
outcome=json.loads((O/required[2]).read_bytes());registry=json.loads((O/required[0]).read_bytes());completion=json.loads((O/required[1]).read_bytes())
need(outcome['status']=='SCOPED_RESEARCH_ACCEPTANCE' and outcome['all_actions']==4 and set(registry)=={PARENT} and completion['targets']==[PARENT] and completion['successful_proof_actions']==4,'complete original singleton parent acceptance required')
need([x['name'] for x in outcome['actions']]==['strict-build','official-same-object-replay','imported-axiom-audit','full-type-audit'] and all(x['status']=='passed' and x['exit_code']==0 and not x['wall_timeout'] for x in outcome['actions']),'all four actual parent gates required')
for kind in ('source','audit'):need(normal(outcome[kind])==normal(A['pending_providers'][PARENT][kind]),'exact selected621 '+kind+' required')
E=W/'input/accepted621';evidence=[]
def evidence_copy(p,rel,wanted=None):
 b=p.read_bytes()
 if wanted is not None:exact(b,wanted)
 q=E/rel;put(q,b);evidence.append(rec(q))
for src,dst in [('controls/config.json','config.json'),('controls/manifest.json','manifest.json'),('input/providers.json','providers.json'),(required[2],'outcome.json'),(required[0],'accepted.json'),(required[1],'completion.json')]:evidence_copy(O/src,dst)
for kind in ('source','audit'):evidence_copy(Path(outcome[kind]['path']),kind+'.lean',outcome[kind])
attempt=O/'stage/attempts/BSixTwoOneObstruction/attempt01'
evidence_copy(attempt/'ImportedAudit.lean','ImportedAudit.lean')
for action in outcome['actions']:
 n=action['name'];need(json.loads((attempt/(n+'.json')).read_bytes())==action,'original action dictionary differs')
 need(sha(attempt/(n+'.log'))==action['log_sha256'],'original action log differs')
 evidence_copy(attempt/(n+'.json'),'actions/'+n+'.json');evidence_copy(attempt/(n+'.log'),'actions/'+n+'.log')
selected=dict(A['pending_providers'][PARENT],status='EXACT_SCOPED_RESEARCH_ACCEPTANCE_ADDED_AFTER_SOURCE_FREEZE',object=outcome['object'],original_accepted_record=registry[PARENT],
 evidence=dict(outcome=pin(E/'outcome.json'),registry=pin(E/'accepted.json'),completion=pin(E/'completion.json'),original_actions=outcome['actions']))
join=dict(schema='p196.335.pending621-actual-additive-join.v1',source_plan_unchanged=True,records={PARENT:dict(original_row=A['pending_providers'][PARENT],selected_row=selected)},native_actions=0,accepted_provider_rebuilds=0,accepted_provider_replays=0)
write(W/'input/pending_parent_acceptance_join.json',join)
descriptor=dict(qualification='ORIGINAL_SCOPED_FOUR_GATE_ACCEPTANCE_AFTER_SOURCE_FREEZE',original_root=str(O),relative_root='input/accepted621',files=evidence,original_row=A['pending_providers'][PARENT],selected_row=selected)
refs=[]
for f in M0['files']:
 p=O/f['relative_path'];need(p.is_file() and not p.is_symlink(),'missing immutable original621 reference')
 exact(p.read_bytes(),f);refs.append(f)
refs.append(dict(relative_path='controls/manifest.json',**dig((O/'controls/manifest.json').read_bytes())))
write(W/'input/original621_reference.json',dict(original_root=str(O),files=refs,native_actions=0,qualification='Immutable original621 controls; original124 metadata authority retains its separate original root.'))
providers=dict(A['accepted_providers']);providers[PARENT]=selected;order=A['topological_order'][:-1]
P=dict(schema='p196.335.exact125-provider-inventory.v1',status='EXACT_ORIGINAL124_PLUS_ONE_ACTUAL621',providers=providers,topological_order=order,runtime=C0['runtime'],runtime_manifest=C0['runtime_manifest'],limits=C0['limits'],allowed_axioms=C0['allowed_axioms'],source_plan=rec(W/'input/source_plan.selected.json'),pending_join=rec(W/'input/pending_parent_acceptance_join.json'),accepted_dependency_rebuilds=0,accepted_dependency_replays=0,native_actions=0)
write(W/'input/providers.json',P)
a=A['target'];short=TARGET.rsplit('.',1)[1];ns='Direct196Overflow.'+short
src=(W/'input/source_packet'/Path(a['source']['path']).name).read_bytes();aud=(W/'input/source_packet'/Path(a['audit']['path']).name).read_bytes()
exact(src,a['source']);exact(aud,a['audit'])
theorems=[ns+'.'+x for x in re.findall(r'^theorem (\w+)',src.decode(),re.M)]
defs=[ns+'.'+x for x in re.findall(r'^def (\w+)',src.decode(),re.M)]
inline=re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',src.decode(),re.M)
eps=re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',aud.decode(),re.M)
need(theorems==inline==eps and len(theorems)==5 and defs==[],'complete full5/no-predicate endpoint scope')
sp='sources/'+TARGET.replace('.','/')+'.lean';ap='audits/'+short+'.full5.audit.lean'
put(W/sp,src);put(W/ap,aud)
targets=[dict(module=TARGET,source=pin(W/sp),audit=pin(W/ap),source_path=sp,audit_path=ap,imports=imports(src),endpoints=eps,source_endpoints=inline,theorem_endpoints=theorems,definition_endpoints=[],full_theorem_assertions=5,definition_signatures=0,definition_body_assertions=0,credit_classification='NEW_SOURCE_REVIEWED_NATIVE_PENDING_EXISTING_PROVIDER_REUSE',source_author='/root')]
G={n:providers[n]['imports'] for n in order};G[TARGET]=a['imports']
need(G==A['graph'] and len(G)==126 and len(order)==125,'literal complete125/126 graph')
write(W/'input/dependency_graph.json',G)
write(W/'input/source_graph_plan.json',dict(graph=G,provider_order=order,target_order=[TARGET],standard_runtime_roots=['Lean','Std'],provider_count=125,node_count=126,actual_source_imports_verified=True))
runtime=(O/'input/runtime_readiness.json').read_bytes();put(W/'input/runtime_readiness.json',runtime)
rr=json.loads(runtime)
need(rr['status']=='EXACT_MANIFEST_PASS_NO_TOOL_EXECUTION' and rr['native_calls']==rr['provider_rebuilds']==rr['provider_replays']==0,'unchanged runtime inspection')
for key,field in [('compiler','compiler_sha256'),('checker','checker_sha256')]:
 p=Path(C0['runtime_paths'][key]);need(p.is_file() and not p.is_symlink() and sha(p)==C0['runtime'][field],'runtime executable pin')
Q=json.loads((W/'peers/independent/path_map.json').read_bytes())
write(W/'input/selected_targets.json',targets)
write(W/'input/peer_selection.json',dict(map=rec(W/'peers/independent/path_map.json'),report=rec(W/'peers/independent/review.json'),passed=463,failed=0,mathematical_assessments=24,remaining_findings=0,source_author='/root',reviewer='/root/issue_frontier',earlier_donor_authorship=['P196.Direct196Overflow.BTenEighteenZeroNineReturn'],native_actions=0))
C={k:C0[k] for k in ['runtime','original_runtime_manifest','runtime_paths','allowed_axioms','limits','runtime_manifest','runtime_report','historical_boundaries']}
C.update(schema='p196.335.exact125-portable-native-contract.v1',status='PREPARED_UNEXECUTED',execution_owner='/root',control_author='/root/issue_frontier',source_author='/root',mathematical_contributor='/root',source_peer_authors=['/root/issue_frontier'],targets=targets,retained_acceptances={PARENT:descriptor},
 inherited_retained_acceptances=C0['retained_acceptances'],inherited_retained_reference_root=C0['provider_authority']['original_root'],additional_scoped_parent_count=1,
 accepted_proof_replays=0,fixed_order=[TARGET],fixed_graph_count=126,full_theorem_assertions=5,definition_signatures=0,definition_body_assertions=0,axiom_endpoint_count=5,
 closure=dict(combined_inventory=pin(W/'input/providers.json'),providers=125,source_bytes=sum(x['source']['bytes'] for x in providers.values()),object_bytes=sum(x['object']['bytes'] for x in providers.values())),
 utility=pin(W/'controls/reference_gate_utility.py'),source_graph_plan=pin(W/'input/source_graph_plan.json'),
 source_packet_maps=[rec(W/'input/source_packet/remote_publication.json')],source_packet_payloads=[rec(p) for p in sorted((W/'input/source_packet').rglob('*')) if p.is_file()],
 source_peers=[rec(W/'peers/independent/path_map.json')],source_peer_payloads=[rec(W/'peers/independent'/x['relative_path']) for x in Q['files']],
 provider_authority=dict(original_root=str(O),original_config=pin(O/'controls/config.json'),original_manifest=pin(O/'controls/manifest.json'),original_providers=pin(O/'input/providers.json'),original_helper=pin(O/'controls/provider_authority.py'),
 original_reference_inventory=rec(W/'input/original621_reference.json'),pending_parent_join=rec(W/'input/pending_parent_acceptance_join.json'),original124_rows_literal=True,accepted_dependency_rebuilds=0,accepted_dependency_replays=0))
C['authority_inputs']=[rec(p) for p in sorted((W/'input').rglob('*')) if p.is_file()]
sys.path.insert(0,str(W/'controls'))
from provider_authority import verify_provider_authority
from source_peer import verify_source_peers
result=verify_provider_authority(C,P,W,R,Path(C['runtime_paths']['compiler']),Path(C['runtime_paths']['checker']),exact,need,sha,pin)
verify_source_peers(C,W,exact,need)
write(W/'input/provider_authority_result.json',result)
R.mkdir();restored=[]
for n in order:
 row=dict(module=n,record=providers[n],origin='Exact existing parent-stage accepted pair; copied without rebuilding or replay.')
 for kind in ('source','object'):
  p=O/'stage'/relative(n,kind);need(p.is_file() and not p.is_symlink(),'exact existing provider absent '+n+' '+kind)
  b=p.read_bytes();exact(b,providers[n][kind])
  if kind=='source':need(imports(b)==providers[n]['imports'],'actual provider source imports differ '+n)
  dst=R/relative(n,kind);put(dst,b);row[kind]=dict(original=pin(p),staged=pin(dst))
 restored.append(row)
put(R/relative(TARGET,'source'),src);put(R/ap,aud)
write(R/'restoration.json',dict(schema='p196.335.exact125-stage-copy.v1',status='STAGED_EXACT_EXISTING_125_PROVIDERS',provider_count=125,records=restored,
 original124_rows_literal=True,additional_actual621_parent=True,new_provider_restorations=0,new_compilations=0,new_replays=0,native_actions=0,historical_fourth_gate_imputed=False,canonical_adoption_imputed=False))
C['authority_inputs']=[rec(p) for p in sorted((W/'input').rglob('*')) if p.is_file()]
write(W/'controls/config.json',C)
template=(W/'controls/common.template.py').read_text();need(template.count('__CONFIG_SHA__')==1,'unique config placeholder')
common=template.replace('__CONFIG_SHA__',sha(W/'controls/config.json'));put(W/'controls/common.py',common.encode())
old=(W/'reference/runner.original.py').read_text();runner=(W/'controls/run_three_three_five.py').read_text()
rchanges=json.loads((W/'reference/runner_edits.json').read_bytes());inverse=runner
for e in reversed(rchanges['edits']):
 need(inverse.count(e['after'])==1,'unique runner scope inverse');inverse=inverse.replace(e['after'],e['before'],1)
need(inverse==old,'complete runner scope inverse')
block=lambda s:s[s.index('    try:\n     text=action'):s.index('    except BaseException')].encode()
need(block(runner)==block(old),'literal complete four-gate body')
oldcommon=(W/'reference/common.original.py').read_text()
need(common[common.index('\ndef check_inputs'):]==oldcommon[oldcommon.index('\ndef check_inputs'):],'literal complete stage input checks')
write(W/'controls/control_delta.json',dict(schema='p196.335.exact-controller-adaptation.v1',original_runner=pin(W/'reference/runner.original.py'),selected_runner=pin(W/'controls/run_three_three_five.py'),runner_changes=rchanges['edits'],
 complete_four_gate_block=dig(block(old)),complete_four_gate_block_unchanged=True,original_common=pin(W/'reference/common.original.py'),selected_common=pin(W/'controls/common.py'),common_template=pin(W/'controls/common.template.py'),
 common_template_edits=pin(W/'reference/common_template_edits.json'),config_sha256=sha(W/'controls/config.json'),shared_check_inputs_literal=True,
 common_diff=''.join(difflib.unified_diff(oldcommon.splitlines(True),common.splitlines(True),fromfile='original621/common.py',tofile='selected335/common.py')),
 provider_authority=pin(W/'controls/provider_authority.py'),immutable_authority_reference=C['provider_authority'],source_peer_binding=pin(W/'controls/source_peer.py'),
 provider_record_changes=0,additional_actual_parent_count=1,accepted_dependency_rebuilds=0,accepted_dependency_replays=0,native_actions=0))
for p in (W/'controls').glob('*.py'):ast.parse(p.read_text())
print(json.dumps(dict(status='PREPARED_UNEXECUTED',config=pin(W/'controls/config.json'),providers=125,nodes=126,targets=1,full_theorems=5,predicates=0,axiom_endpoints=5,existing_pairs_copied=125,original_metadata_references=len(refs),native_actions=0),indent=2))
