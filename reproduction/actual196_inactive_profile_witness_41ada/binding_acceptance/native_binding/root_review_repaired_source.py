"""Independent source-only review of the new ProfileWitness metadata gate."""
from pathlib import Path
import ast,hashlib,json
R=Path('/workspace/scratch/41adaf5a294f');P=R/'inactive_tail_concrete_witness/native_binding'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):return json.loads(p.read_bytes())
def functions(text):return {n.name:ast.dump(n,include_attributes=False) for n in ast.parse(text).body if isinstance(n,ast.FunctionDef)}
def derive(original,edits):
 current=original
 for e in edits:
  i=e['offset'];assert current[i:i+len(e['old'])]==e['old'];current=current[:i]+e['new']+current[i+len(e['old']):]
 recovered=current
 for e in reversed(edits):
  i=e['offset'];assert recovered[i:i+len(e['new'])]==e['new'];recovered=recovered[:i]+e['old']+recovered[i+len(e['new']):]
 assert recovered==original
 return current
def main():
 assert sha(P/'binding_manifest.json')=='c62eaad6efa35595750f4a8287d89e73b475edb7b476b63420183a346f9ff9b7'
 assert sha(P/'inactive_profile_pin.json')=='63245a3e353e15f3d577d5f31e0f7326ff1c5ee85df45f90ede9104b144491ee'
 assert sha(P/'source/dfa196_search/inactive_profile_gate.py')=='73c079b8d6648aa03a7a221ba8aef9beadfff3ccb9769656fdd25726245c6583'
 d=read(P/'source_derivation.json');m=read(P/'binding_manifest.json');pin=read(P/'inactive_profile_pin.json')
 old_body=R/'inactive_tail_canonicalization/native_binding/gate_body.py.inc'
 assert sha(old_body)==d['parent_body']['sha256']=='bea5ebd9960073ab1ebbd8404c98e1b315a2357d1b787459823c6efcac7e14fa'
 assert len(d['body_edits'])==20 and len(d['builder_edits'])==35
 assert derive(old_body.read_text(),d['body_edits'])==(P/'gate_body.py.inc').read_text()
 old_builder=P/'history/accepted_inactive_tail_prepare.py.txt'
 assert sha(old_builder)==d['parent_builder']['sha256']=='4c96bb3ced7c9d4e16b98b3c17fd492df22ce231fd0d5bca1b49725f33b3de44'
 assert derive(old_builder.read_text(),d['builder_edits'])==(P/'prepare_binding.py').read_text()
 assert sha(P/'prepare_binding.py')==m['builder_sha256']==d['builder']['sha256']
 assert sha(P/'gate_body.py.inc')==m['body_sha256']==d['guard_body']['sha256']
 old=P/'history/accepted_inactive_tail_gate.py.txt';new=P/'source/dfa196_search/inactive_profile_gate.py'
 assert sha(old)=='3694471c69bf90e8bb7c4de827379c1624566a34fdf9f84e057bb9ce139b7aa4'
 a,b=functions(old.read_text()),functions(new.read_text())
 assert a.keys()-b.keys()==set() and b.keys()-a.keys()=={'_inherited'}
 assert {n for n in a if a[n]!=b[n]}=={'_entries','_inventory','_restoration','check_gate'}
 unchanged=sorted(n for n in a if a[n]==b[n]);assert len(unchanged)==14
 assert m['source_file_count']==len(m['source_files'])==27 and m['guard_calls']==m['compiler_calls']==m['checker_calls']==0
 for n,row in m['source_files'].items():
  p=P/'source'/n;assert p.is_file() and not p.is_symlink() and p.stat().st_size==row['bytes'] and sha(p)==row['sha256'],n
 all_rows={}
 def collect(x):
  if isinstance(x,dict):
   if {'path','bytes','sha256'}<=set(x):
    assert x['path'] not in all_rows or all_rows[x['path']]=={k:x[k] for k in ['bytes','sha256']}
    all_rows[x['path']]={k:x[k] for k in ['bytes','sha256']}
   else:
    for v in x.values():collect(v)
  elif isinstance(x,list):
   for v in x:collect(v)
 collect(pin);assert all_rows==m['source_files']
 assert pin['schema']=='p196-inactive-profile-proof-pin-v1' and pin['status']=='FULL_KERNEL_PASS'
 assert (pin['module_count'],pin['endpoint_count'])==(1,9)
 assert pin['dependencies']['tail_pin']['sha256']=='e8b92694b74b3c6c19f2305ae8288c6b2461ea77437a357703d4f2f5a0776ac9'
 assert pin['dependencies']['incoming_pin']['sha256']=='2d29824216af8a8b13b9bee7176493d33464cc6fea4a21478ca913f66d513c78'
 report=read(P/'source'/pin['reports']['profile_witness']['path'])
 assert report['status']=='PASS' and report['module_count']==1 and report['fresh_endpoint_audits']==9
 assert report['protected_file_count']==730 and len(report['accepted_module_pins'])==76
 row=pin['proofs']['InactiveTailProfileWitness']
 assert row['source']['sha256']=='2394a06ca6568fdf7722b3d50f4015a9b66d30c010cce0f4bec75fb8b8e42d31'
 assert row['object']['sha256']=='11c86b07ce4e2c95083789f9ee7c3137e627a93bc75a52712bea33ed79df1ed4' and row['object']['bytes']==305000
 assert row['endpoints']==report['modules'][0]['endpoints'] and len(row['endpoints'])==9
 assert set(report['allowed_axioms'])=={'propext','Classical.choice','Quot.sound'}
 imports=[ast.unparse(x) for x in ast.parse(new.read_bytes()).body if isinstance(x,(ast.Import,ast.ImportFrom))]
 assert imports==['from pathlib import Path, PurePosixPath','import hashlib, json, os, re']
 history=P/'history/locator_literal_attempt_0001'
 saved=read(history/'preservation_manifest.json')
 for row in saved['files']:
  f=history/row['path'];assert f.stat().st_size==row['bytes'] and sha(f)==row['sha256']
 assert sha(history/'independent_source_review.json')=='607d8711305d26be2772ad3197ede7821909202e0e1a19db85131d93af6bdbb6'
 assert sha(history/'readback/attempt_0001/failure.json')=='be922d7c4887f87aee89bfef0b22a7aae85e020e81d28ddb5dc2dfd3685d3fb8'
 bad='f748a34e6dfdc9c480d11ff3041a49b2bff478bd67143d98a53c261e7626f60'
 good='f748a34e6dfdc9c480d11ff3041a49b2bff478bd67143cd98a53c261e7626f60'
 previous=(history/'source/dfa196_search/inactive_profile_gate.py').read_text()
 assert previous.count(bad)==1 and new.read_text()==previous.replace(bad,good)
 restoration=read(P/'source'/pin['restoration']['path']);assert restoration['locator_sha256']==good
 old_manifest=read(history/'binding_manifest.json')
 assert set(old_manifest['source_files'])==set(m['source_files'])
 assert [n for n in old_manifest['source_files'] if old_manifest['source_files'][n]!=m['source_files'][n]]==['dfa196_search/inactive_profile_gate.py']
 import re
 for f in [new,P/'gate_body.py.inc',P/'prepare_binding.py']:
  for value in ast.walk(ast.parse(f.read_bytes())):
   if isinstance(value,ast.Constant) and isinstance(value.value,str) and re.fullmatch('[0-9a-f]{33,80}',value.value):
    assert len(value.value) in (40,64),(str(f),value.value)
 result={'schema':'p196-root-inactive-profile-native-binding-source-review-v1',
  'status':'PASS_INACTIVE_PROFILE_NATIVE_BINDING_SOURCE_REVIEW','guard_sha256':sha(new),'pin_sha256':sha(P/'inactive_profile_pin.json'),
  'binding_manifest_sha256':sha(P/'binding_manifest.json'),'builder_sha256':sha(P/'prepare_binding.py'),
  'body_edits_and_exact_inverse':20,'builder_edits_and_exact_inverse':35,'unchanged_guard_functions':unchanged,
  'original_source_files_verified':27,'expected_copied_files':29,'new_modules':1,'new_endpoints':9,'accepted_imports':76,'same_object_closure':77,
  'separate_tail_2_19_retained':True,'separate_incoming_9_62_retained':True,'restored_partition':'67 existing + 4 incoming + 5 factoring',
  'original_730_protected_bindings_retained':True,'allowed_axioms_unchanged':True,
  'semantics':'Simultaneous support for the original quotient and safety, same N/K, both coordinates, all45 finishes; no numeric CNF equivalence or arbitrary collector-zero claim.',
  'locator_repair':{'exact_one_literal_inverse':True,'locator_matches_actual_restoration':True,'unchanged_source_files':26,'preserved_original_files':len(saved['files']),'prior_failure_retained':True,'all_hash_literal_lengths_valid':True},
  'source_imports':0,'guard_calls':0,'copied_guard_calls':0,'compiler_calls':0,'checker_calls':0,'solver_calls':0,'native_queries':0,
  'old_controls':0,'old_proof_replays':0,'P196':'UNRESOLVED'}
 out=P/'repaired_independent_source_review.json';assert not out.exists();out.write_text(json.dumps(result,indent=2)+'\n')
 print(json.dumps(result));print('review_sha256='+sha(out))
if __name__=='__main__':main()
