#!/usr/bin/env python3
"""Read-only controller parsing and prerequisite checks; native launches forbidden."""
from pathlib import Path
import ast,hashlib,importlib.util,json,re,sys,tarfile,tempfile,yaml,fnmatch,datetime
sys.dont_write_bytecode=True
W=Path('/workspace/scratch/e7d374d77b0e/work59');P=W/'original_bindings37_ci';D=W/'original_bindings37_delivery';R=W/'accepted_local37_recovery'
checks=[];controls=[]
def prohibit(event,args):
 if event in {'subprocess.Popen','os.system','os.posix_spawn','os.posix_spawnp','os.exec','os.fork','os.forkpty'}:raise RuntimeError('Native process prohibited')
sys.addaudithook(prohibit)
def sha(p):
 with Path(p).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def check(v,s):
 if not v:raise ValueError(s)
 checks.append(s)
def j(p):return json.loads(Path(p).read_text())
def load(name,path):
 s=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(s);sys.modules[name]=m;s.loader.exec_module(m);return m
expected={'archive':'49795d160a38204df57e29475ef32804cfdb959fc05368875b4b9e73844768b9','workflow':'b9cc06025e8774be2dd7da8c8b5c6928baef940412c0ffc8c49e7a33d4552308','actual_prerequisite_binding':'c22fc1c0a917a1782e83538cfbfdc68735868f06005f8607d38b3bdbb9f5753e','runner':'3c7383d24859cdc78ea511bb18b5aebc45a92980cd2a846b17015cdd732b58e6','input_controller':'f64a52d13e805a81e19d00d32db1d56efb94c35df0e7ba4f2c924a5e60b7d46d','lean_target':'63c40d94a99e07c2130615b3ed7a21a3fe23d4cdbee38dfc88417d2c31488cc3'}
delivery=j(D/'delivery.json')
for k,pin in expected.items():
 x=delivery[k];check(x['sha256']==pin and sha(x['path'])==pin and Path(x['path']).stat().st_size==x['bytes'],'frozen '+k)
with tarfile.open(D/'original_bindings37_ci.tar.gz','r:gz') as t:
 members=t.getmembers();names=[x.name for x in members];check(len(names)==len(set(names))==12,'12 distinct members')
 rows={x['path']:x for x in j(P/'CONTENTS.json')['files']};check(set(names)==set(rows)|{'CONTENTS.json'},'archive inventory')
 for x in members:
  q=Path(x.name);check(x.isfile() and not q.is_absolute() and '..' not in q.parts and q.as_posix()==x.name,'regular safe member')
  raw=t.extractfile(x).read();check(raw==(P/x.name).read_bytes(),'member source identity')
  if x.name in rows:check(len(raw)==rows[x.name]['bytes'] and hashlib.sha256(raw).hexdigest()==rows[x.name]['sha256'],'member pin')
a=ast.parse((P/'programs/run_original_bindings37_ci.py').read_text());b=ast.parse((W/'portable_local37_ci/programs/run_local37_ci.py').read_text())
ast.parse((P/'programs/continuation_inputs.py').read_text())
same=[]
for n in ['atomic_json','source_endpoints','require_compiled_object','reuse_prefix','limits','tool_environment','stop_process']:
 x=next(x for x in a.body if isinstance(x,ast.FunctionDef) and x.name==n);y=next(y for y in b.body if isinstance(y,ast.FunctionDef) and y.name==n)
 check(ast.dump(x,include_attributes=False)==ast.dump(y,include_attributes=False),'unchanged '+n);same.append(n)
inputs=load('continuation_inputs',P/'programs/continuation_inputs.py');runner=load('review_originalbindings37_gate',P/'programs/run_original_bindings37_ci.py')
intake,recipe=inputs.load_intake();support=inputs.load_support(W/'portable_local37_ci')
source=(P/intake['source']['path']).read_text();eps=intake['endpoints']
check(runner.source_endpoints(source)==(eps,[]) and len(eps)==len(set(eps))==111,'111 exact declarations')
prior=j(W/'reviews/original_bindings_and_gate_review.json')
check(prior['inputs']['drafts/SavedRup20040_20103OriginalBindings37.lean.txt']['sha256']==expected['lean_target'] and prior['binding_review']['status']=='PASS_SOURCE_MAPPING_ONLY','reuse prior exact37 statement review')
check(len(recipe['modules'])==len({x['module'] for x in recipe['modules']})==39 and len(recipe['files'])==len({x['destination'] for x in recipe['files']})==102 and sum('accepted_replay_key' in x for x in recipe['modules'])==24 and not recipe['transport_gaps'],'39 modules102 files24 data keys')
actual=inputs.validate_local37(D/'Local37_ACCEPTED.json',R/'native22-local37-b90164d8-51655661840-1.zip',D/'Local37_ARTIFACT_METADATA.json',support,recipe)
check(actual['receipt']['object_sha256']=='3c2fd1b3ef1a595c820dbf8828cd0b75d6a74a53a5d444d27eac4f86d90e2cb5' and actual['receipt']['endpoint_count']==132,'actual recovered prerequisite passes')
actual['archive'].close();controls.append({'case':'actual prerequisite','result':'PASS'})
def reject(label,fn,part):
 try:fn()
 except Exception as e:
  check(part in str(e),'expected rejection '+label);controls.append({'case':label,'result':'REJECTED','diagnostic':str(e)})
 else:raise ValueError('Unexpected acceptance '+label)
reject('unresolved placeholder',lambda:inputs.validate_local37(P/'Local37_REQUIRED.json',None,None,support,recipe),'actual accepted Local37 receipt/artifact binding is still missing')
reject('old Local37 cannot supply new111 reuse',lambda:runner.reuse_prefix(R/'artifact/gate','unused','unused'),'Unsupported previous receipt schema')
reject('old132 audit cannot satisfy111 audit',lambda:runner.parse_axioms((R/'artifact/gate/audit.log').read_text(),eps),'not exactly 111')
with tempfile.TemporaryDirectory(prefix='p196-r59-review-') as tmp:
 p=Path(tmp)/'metadata.json';v=j(D/'Local37_ARTIFACT_METADATA.json');v['id']+=1;p.write_text(json.dumps(v))
 reject('wrong artifact metadata',lambda:inputs.validate_local37(D/'Local37_ACCEPTED.json',R/'native22-local37-b90164d8-51655661840-1.zip',p,support,recipe),'Actual GitHub artifact metadata differs')
workflow=yaml.safe_load((D/'original_bindings37_standalone.yml').read_text());job=workflow['jobs']['originalbindings37'];blocks=0
check(len(workflow['jobs'])==1 and workflow['permissions']=={'contents':'read','actions':'read'},'single job read permissions')
for step in job['steps']:
 if 'uses' in step:check(bool(re.fullmatch(r'[^@]+@[0-9a-f]{40}',step['uses'])),'full action commit pin')
 lines=step.get('run','').splitlines();start=0
 while start<len(lines):
  m=re.search(r"<<'([A-Za-z0-9_]+)'",lines[start])
  if not m:start+=1;continue
  end=start+1
  while end<len(lines) and lines[end]!=m[1]:end+=1
  check(end<len(lines),'terminated Python heredoc')
  ast.parse('\n'.join(lines[start+1:end]));blocks+=1;start=end+1
old=yaml.safe_load((W/'portable_local37_standalone.yml').read_text())
check(not any(fnmatch.fnmatch(p,pat) for p in workflow['on']['push']['paths'] for pat in old.get('on',old.get(True))['push']['paths']),'disjoint old workflow push paths')
upload=job['steps'][-1];paths=upload['with']['path']
check(upload['if']=='always()' and upload['with']['include-hidden-files'] is True and '/gate/.runner.lock' in paths and '/gate/checker_reuse/' in paths and '/gate/prerequisite/' in paths and '/restoration-evidence/' in paths and 'SavedRup20040_20103OriginalBindings37.olean' in paths,'always retained target checker receipts hidden lock')
check('/p196-originalbindings37-accepted-imports' not in paths,'no605MB accepted import upload')
text=(P/'programs/continuation_inputs.py').read_text()+(P/'programs/run_original_bindings37_ci.py').read_text()
check('independent_acceptance_report_sha256' not in text and 'independent_prerequisite_record_sha256' not in text,'lost historical report copies not required')
check('historical independent report hash is a reference' in (P/'README.md').read_text(),'historical hash explicitly documented')
report={'schema':'p196-r59-originalbindings37-independent-source-controller-review-v1','status':'PASS_SOURCE_CONTROLLER_REVIEW_NATIVE_GATE_PENDING','reviewer':'root/runtime_intake','reviewed_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'frozen_input_sha256':expected,'target_endpoints':111,'target_count':1,'accepted_global_modules':39,'restoration_files':102,'accepted_data_keys':24,'actual_local37_prerequisite':{'artifact_id':17796199487,'receipt_sha256':'cd4921af36a4a313d173dabaaaf52e1fa7e1a65e16630cb07e38f5fa58683f83','zip_sha256':'61e2a6cfe419e45604f7fedb0ea90478fb2cd49068bcf24cda0f1a76757bc5b8','validated_with_recovered_artifact':True},'bounded_controls':controls,'parsed_inline_python_blocks':blocks,'unchanged_reviewed_function_asts':same,'checks':checks,'manual_review_findings':['Exact unchanged63c40 source reuses prior mapping review:37 action equalities,37 complete ordered original-formula equalities,37 original local UNSAT consequences.','Four immutable archives restore only102 explicitly pinned regular members. Historical acceptance evidence and24 accepted data keys are checked; no compiler or replay is invoked during restoration.','The actual Local37 binding pins the exact accepted archive, receipt, first-root source/object paths, raw logs and132 imported audits. Historical lost report hashes are references only.','Checker relocation preserves the original official e11 commit/tree,21 exact source files, original build receipt/log and4265 binary; records separate relocation evidence without rebuild.','Single target strict compilation, official --verbose replay and111 imported audits use the actual isolated first-root LEAN_PATH. The compiled object remains frozen across every later boundary.','Same-target reuse requires exact protocol/input identity, ordered successful prefix, log and object hashes, resource contract and checker identity; old Local37 reuse is rejected.','Atomic failure receipts, stopped later stages, process-group termination, source/dependency/tool continuity and always-retained evidence remain enforced.','First Local37 package and original local controller remain unchanged; the new workflow paths do not retrigger the old gate.'],'required_repairs':[],'native_runs':0,'old_proof_rebuilds':0,'old_proof_replays':0,'archive_restoration_runs':0,'publication_actions':0,'scope':'Source/controller approval for exactly one next OriginalBindings37 gate. No Lean acceptance or P196 verdict claimed.','review_script_sha256':sha(Path(__file__))}
out=Path(__file__).with_name('originalbindings37_continuation_independent_review.json');out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'controls':len(controls),'inline_python_blocks':blocks,'report':str(out),'report_sha256':sha(out)},indent=2))
