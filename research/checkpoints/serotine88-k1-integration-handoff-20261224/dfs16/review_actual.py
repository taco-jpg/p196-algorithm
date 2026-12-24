#!/usr/bin/env python3
from pathlib import Path
import json,hashlib,re,zipfile
root=Path(__file__).resolve().parent;p=root/'extracted';checks=[]
def sha(b):return hashlib.sha256(b).hexdigest()
def read(n):return (p/n).read_bytes()
def js(n):return json.loads(read(n))
def ck(n,v):
 checks.append({'check':n,'passed':bool(v)})
 if not v:raise AssertionError(n)
raw=(root/'original_artifact.zip').read_bytes()
ck('exact actual ZIP',len(raw)==5832980 and sha(raw)=='22321408eae45bcc9864b4c4d6f3627206787d58e6907e27989d0fa3ed4786fe')
with zipfile.ZipFile(root/'original_artifact.zip') as z:
 ck('64 unique original members',len(z.namelist())==64==len(set(z.namelist())))
 for n in z.namelist():ck('original member '+n,z.read(n)==read(n))
g=js('global-verification.json');r=js('target/strict-object-verification.json')
ck('exact source and success',g['status']==r['status']=='passed' and g['source_commit']==r['source_commit']=='333b8fefd1a37f79904b29818e2e9badc1c08b88')
ck('actual receipt binding',g['receipt_sha256']==sha(read('target/strict-object-verification.json')))
ck('16 full contracts',g['verified_endpoint_count']==r['endpoint_count']==len(r['endpoints'])==16)
ck('no actual196 resolution claimed',g['p196_resolution_claim'] is False and r['p196_resolution_claim'] is False)
ck('six original imports unchanged',g['accepted_imports']==r['accepted_imports']==len(r['import_pairs_before'])==6 and r['import_pairs_before']==r['import_pairs_after'])
for k in ['accepted_dependency_compilations','accepted_dependency_replays']:ck(k+' zero',g[k]==r[k]==0)
ck('three project proof actions',[a['label'] for a in r['actions']]==['strict-compile','official-same-object-replay','imported-types-and-axioms'])
for a in r['actions']:
 q=js('target/'+a['label']+'.json')
 ck('actual receipt '+a['label'],a==q)
 ck('passed stage '+a['label'],a['status']=='passed' and a['exit_code']==0 and a['passed'] is True and a['wall_timeout'] is False)
 ck('exact log '+a['label'],sha(read('target/'+a['log']))==a['log_sha256'])
 ck('resource scope '+a['label'],len(a['cpu_affinity'])==1 and a['LEAN_NUM_THREADS']=='1' and a['address_space_bytes']==4294967296 and a['wall_seconds_limit']==1200 and 0<a['seconds']<1200)
 ck('no error or warning '+a['label'],not re.search(r'(?im)\b(?:warning|error):',read('target/'+a['log']).decode()))
 if a['label']!='official-same-object-replay':
  ck('strict flags '+a['label'],a['command'][1:6]==['-j1','-s65536','-DautoImplicit=false','-DElab.async=false','-DwarningAsError=true'])
ck('official checker module',r['actions'][1]['command'][-1]=='P196.K1WindowRetention.DFS')
ck('exact compiler/checker identities',r['compiler_sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023' and r['checker_sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9')
obj=read('payload/lib/P196/K1WindowRetention/DFS.olean')
ck('same actual compiled/replayed object',len(obj)==509440 and sha(obj)==g['object_sha256']==r['object_sha256']==r['replayed_object_sha256']=='14d9d0e4257f7aefe02de79bc4324ef0da7b5fc879f4eb9b845d163a6f45915d')
src=read('payload/sources/P196/K1WindowRetention/DFS.lean')
ck('actual repaired producer source',len(src)==15511 and sha(src)==r['source_sha256']=='257dc991750bd04db067085e4c3039b94b02c8a8a3339d34e2255a884f1b9b21' and src==read('controls/source/DFS.lean.txt'))
audit=read('target/AuditTarget.lean')
ck('executed frozen full audit',audit==read('controls/source/ImportedAudit.explicit.lean.txt') and sha(audit)==r['audit_sha256']=='f3ee218ad7dfa0005797b83526a78c9e05ef2c984e1cf29f46a7a859db16051a')
ck('16 expected-type assertions executed',len(re.findall(rb'^example\b',audit,re.M))==16)
ck('original contract ledger unchanged',sha(read('controls/source/ImportedAudit.explicit.contracts.json'))==r['contracts_sha256']=='4178fc0ba0d6d10bb46ab4467c9eaab7e095f577e86e0bc86890295b7823e0a6')
word=root.parent/'word40_final_run_51675599017/extracted'
for module,b in r['import_pairs_before'].items():
 sp='payload/sources/'+module.replace('.','/')+'.lean';op='payload/lib/'+module.replace('.','/')+'.olean'
 ck('accepted source '+module,len(read(sp))==b['source_bytes'] and sha(read(sp))==b['source_sha256'] and read(sp)==(word/('sources/'+module.replace('.','/')+'.lean.txt')).read_bytes())
 ck('accepted object '+module,len(read(op))==b['object_bytes'] and sha(read(op))==b['object_sha256'] and read(op)==(word/('objects/'+module.replace('.','/')+'.olean')).read_bytes())
for label in ['strict-compile','imported-types-and-axioms']:
 text=read('target/'+label+'.log').decode()
 found={n:[x.strip() for x in a.split(',') if x.strip()] for n,a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text,re.S)}
 ck('all16 actual axiom reports '+label,len(found)==16 and set(found)==set(r['endpoints']))
 ck('reported axiom correspondence '+label,found==r['imported_axioms']==r['compile_axioms'])
 for n,a in found.items():ck('allowed axioms '+label+' '+n,set(a)<={'propext','Classical.choice','Quot.sound'})
ck('historical Norm qualification retained',r['norm_original_warning_as_error'] is False)
ck('original Nat12 archive retained',sha(read('original_inputs/nat12-original.zip'))=='046808fe775c8f004fc1d18920816cec30b0086c1676d2aa7fb1158b5c1ac54f')
out={'status':'PASS_ACTUAL_DFS16_INTAKE','run':51677622413,'job':159744959628,'artifact':17804753805,'source_commit':g['source_commit'],'source_sha256':r['source_sha256'],'object_sha256':r['object_sha256'],'object_bytes':509440,'audit_sha256':r['audit_sha256'],'raw_zip_sha256':sha(raw),'raw_zip_bytes':len(raw),'raw_zip_members':64,'receipt_sha256':sha(read('target/strict-object-verification.json')),'actions':r['actions'],'endpoints':r['endpoints'],'checks':checks,'checks_passed':len(checks),'new_root_native_calls':0,'verified_implications':['Every fitting retained concrete continuation contributes a leaf.','Nat leaf count is bounded by the full branch power.','UInt64 count equals the Nat count modulo UInt64.size.','Zero exclusion requires an explicit no-wrap bound.'],'source_only_boundary':'The existing DFS16 uses the Nat feasibility predicate inside its UInt64 counter. WordDFS7 separately transports every guard to feasible64.','printed_full_types_claimed':False,'expected_full_type_examples':16,'actual_axiom_queries':16,'canonical_integration':False,'original_decimal196':'UNDECIDED'}
f=root/'PARENT_REVIEW.json';f.write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k not in ['checks','actions','endpoints']},indent=2))
print('PARENT_REVIEW_SHA256',sha(f.read_bytes()))

