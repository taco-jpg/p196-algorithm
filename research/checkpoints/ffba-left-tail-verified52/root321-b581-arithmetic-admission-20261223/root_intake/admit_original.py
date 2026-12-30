from pathlib import Path
import hashlib,json,re,os,datetime
base=Path('/tmp/p196-ffba-b581-arithmetic-native01')
out=base/'root_intake'
module='P196.UniformCapLeftTailDynamics.RootEightB581Row107ArithmeticCertificate'
expected=['P196Row107Arithmetic.'+s for s in ['row107_arithmetic_recurrences','row107_arithmetic_bounds','row107_arithmetic_complete_maps','row107_arithmetic_terminal_witnesses','row107_arithmetic_endpoints']]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):return json.loads(p.read_bytes())
assert not out.exists()
out.mkdir()
intent={'schema':'p196-root-b581-original-intake-intent/v1','module':module,'result_sha256':'48fed66a301be723e0cdfbf2b246a1aea8b4512588b051aade09b2adc7fc473d','new_Lean_calls':0,'created_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
with (out/'INTENT.json').open('x') as f:
 json.dump(intent,f,indent=2);f.write('\n');f.flush();os.fsync(f.fileno())
checks=[]
def ck(n,v):
 checks.append({'check':n,'pass':bool(v)})
 if not v:raise AssertionError(n)
rp=base/'evidence/result.json';r=read(rp)
ck('exact original result',sha(rp)==intent['result_sha256'])
ck('original success',r['exit_code']==0 and r['post_bindings_passed'] and r['runtime_unchanged'] and r['same_object_all_stages'])
ck('one new original',r['builder_calls']==1 and r['accepted_P196_compile_calls']==r['accepted_P196_replay_calls']==r['native737_calls']==0 and not r['automatic_retry'])
ck('exact module and source',r['module']==module and r['source_commit']=='05087453f4f6dda004360dda587ba2c69de6ebec' and r['source_git_blob']=='8c184e9cd1007c2f9deae7a90ebc036581ed92d5')
ck('one complete receipt',len(r['original_receipts'])==1)
bound=r['original_receipts'][0];rec=read(Path(bound['path']))
ck('receipt identity',sha(Path(bound['path']))==bound['sha256']==r['verified']['receipt_sha256']=='081e0a9e6a123fdf19e76962aa746cf515526aeb3ef1e989880b378fdb034cf2')
ck('receipt values',rec==bound['receipt']==r['verified']['receipt'] and rec['passed'] and rec['source_unchanged'] and rec['axiom_audit_passed'])
ck('pinned compiler and checker',rec['lean_sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023' and rec['checker_sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9')
ck('pinned controller and builder',sha(base/'evidence/controller.py')==r['controller_sha256']=='bdcac676a728c65cf38518aa0282c8eff99b0f35a5c72d2166236b8468e46da3' and sha(base/'evidence/trusted_build.py')==r['trusted_builder_sha256']=='28f90c67b419bb7fea24973899fc798303a65dd1119b46c562b7faac0beadc00')
ck('stricter resource scope',r['effective_address_space_bytes']==2147483648 and r['pre_build_available_bytes']==2415919104)
src=Path(rec['source']);obj=src.with_suffix('.olean')
ck('exact source bytes',src.stat().st_size==8195 and sha(src)==r['source_sha256']=='5a72c79fb2a52a89d8f62e6d98e4271d238cb4174fe6d7d0d80180885d477253' and sha(Path(rec['source_snapshot']))==sha(src))
ck('exact object bytes',obj.stat().st_size==908600 and sha(obj)==rec['olean_sha256']==r['verified']['object']['sha256']=='332945958965fb4f01c272197954702939f5227f30b70775e5fc132b21776767')
ck('source policy',not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',src.read_text()) and re.findall(r'^import (.+)$',src.read_text(),re.M)==['Std'])
steps=rec['steps'];ck('two successful stages',[s['name'] for s in steps]==['compile','official_kernel_replay'] and all(type(s['exit_code']) is int and s['exit_code']==0 for s in steps))
rt=Path('/workspace/shared/p196-d13-recovery644/runtime')
ck('exact commands',steps[0]['command']==[str(rt/'lean4/bin/lean'),'-j1','-o',str(obj),str(src)] and steps[1]['command']==[str(rt/'checker/.lake/build/bin/lean4checker'),module])
for s in steps:ck('full log '+s['name'],sha(Path(s['log']))==s['log_sha256'])
log=Path(steps[0]['log']).read_text()
names=re.findall(r"'([^']+)' does not depend on any axioms",log)
ck('five exact axiom-free audits',sorted(names)==sorted(expected) and len(names)==5 and rec['axioms']=={n:[] for n in expected} and 'sorryAx' not in log)
ck('three stage object records',len(r['receipt_journal'])==3 and [x['steps'] for x in r['receipt_journal']]==[1,2,2])
for x in r['receipt_journal']:
 j=read(Path(x['path']));ck('unchanged original stage object '+str(x['steps']),sha(Path(x['path']))==x['sha256'] and j['olean_sha256']==sha(obj))
ck('complete runtime unchanged',sha(base/'evidence/runtime_before.json')==sha(base/'evidence/runtime_after.json'))
ck('unchanged exclusive original intent',sha(base/'EXECUTION_INTENT.json')==r['intent_sha256'])
report={'schema':'p196-root-b581-original-admission/v1','status':'PASS_ADMIT_CLOSED_ARITHMETIC_ONLY','checks':checks,'module':module,'imports':['Std'],'source_commit':r['source_commit'],'source_git_blob':r['source_git_blob'],'source_bytes':8195,'source_sha256':sha(src),'object_bytes':908600,'object_sha256':sha(obj),'theorem_bodies':5,'expected_audits':expected,'axioms':rec['axioms'],'original_result_sha256':sha(rp),'original_receipt_sha256':bound['sha256'],'new_Lean_calls':0,'new_replay_calls':0,'scope':'Explicit closed carry/digit recurrences, maps, witnesses and endpoint arithmetic. Imported P196 trace bridge and whole orbit are not admitted.'}
(out/'ADMISSION.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'admission':str(out/'ADMISSION.json'),'sha256':sha(out/'ADMISSION.json')}))
