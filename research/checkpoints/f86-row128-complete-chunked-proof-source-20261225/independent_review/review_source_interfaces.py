#!/usr/bin/env python3
"""Read-only row128 source/data interface review; never executes retained code."""
from pathlib import Path
import re, json, hashlib, zipfile

OUT=Path('/home/agent/f86_row128_independent_source_review_0001')
PACK=Path('/workspace/scratch/f86b97150128/row128_proof_source_0001/packet')
ROOT=PACK/'sources/P196/PeriodicCapReturn/Full684QuadCertificate/Cut2'
OLD=Path('/home/agent/f86_row129_predicate_artifact_51726897000')
facts=json.loads((OUT/'LITERAL_FACTS.json').read_text())
children=facts['children']
def sha(b):return hashlib.sha256(b).hexdigest()
def pin(p):
 b=p.read_bytes()
 return {'bytes':len(b),'sha256':sha(b)}
def uncomment(s):
 s=re.sub(r'/-.*?-/', '', s, flags=re.S)
 return re.sub(r'--[^\n]*', '', s)
def leaves(n):
 if n.startswith('leaf_'):return [n]
 return sum((leaves(c) for c in children[n]), [])
def leaf_theorem(n):
 return f"""private theorem checked_{n} :
    {n}.toList.all entryCheck=true := by
  conv =>
    lhs
    arg 2
    ext e
    simp only [entryCheck,nodeAtB,source_label,nodeB,period_value,
      edgeCheckB,edgeTargetB,stepB,next_phase,target_label]
  all_goals decide"""
def proof_ref(n):
 return f"Chunk{n[6:]}.checked" if n.startswith('chunk_') else f"checked_{n}"
def join_theorem(n):
 a,b=children[n]
 return f"""private theorem checked_{n} :
    {n}.toList.all entryCheck=true := by
  change ({a}.toList ++ {b}.toList).all entryCheck=true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨{proof_ref(a)},{proof_ref(b)}⟩"""
seen_leaves=[]
seen_joins=[]
chunk_facts=[]
for i in range(9):
 name=f'Chunk{i:03d}'
 text=(ROOT/f'SparseChecks/Phase128/{name}.lean.txt').read_text()
 leaf_names=re.findall(r'^private theorem checked_(leaf_\d+) :',text,re.M)
 expected=leaves(f'chunk_{i:03d}')
 assert leaf_names==expected,(name,'leaf coverage')
 assert expected==[f'leaf_{j:03d}' for j in range(8*i,min(8*(i+1),67))]
 for n in leaf_names:
  assert leaf_theorem(n) in text,(name,n,'leaf body')
 seen_leaves+=leaf_names
 joins=re.findall(r'^private theorem checked_(node_\d+) :',text,re.M)
 available=set(leaf_names)
 for n in joins:
  assert set(children[n])<=available,(name,n,'prior proof')
  assert join_theorem(n) in text,(name,n,'join body')
  available.add(n)
 seen_joins+=joins
 alias=children[f'chunk_{i:03d}'][0]
 assert f"theorem checked : chunk_{i:03d}.toList.all entryCheck=true :=\n  checked_{alias}" in text
 assert alias in available
 assert text.count('all_goals decide')==len(expected)
 assert text.count('theorem ')==len(expected)+len(joins)+1
 audit=(PACK/f'audits/{name}.lean.txt').read_text()
 canonical='P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.'+name
 ns=canonical[5:]
 expected_audit=f"""import {canonical}
set_option autoImplicit false
open PeriodicCapReturn.Full684QuadCertificate
example : PeriodicCapReturn.Full684QuadCertificate.Cut2.Row128.ReadData.chunk_{i:03d}.toList.all
    (fun e => nodeAtB PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.localCertificate 2 128
      (SparseCoverage.unpackedCode e.code))=true := {ns}.checked
#print axioms {ns}.checked
"""
 assert audit==expected_audit,(name,'expanded audit')
 chunk_facts.append({'module':canonical,'endpoint':ns+'.checked','entries':facts['sizes'][f'chunk_{i:03d}'],'leaves':leaf_names,'joins':joins,'source':pin(ROOT/f'SparseChecks/Phase128/{name}.lean.txt'),'audit':pin(PACK/f'audits/{name}.lean.txt')})
assert seen_leaves==[f'leaf_{i:03d}' for i in range(67)]
final=(ROOT/'SparseChecks/Phase128.lean.txt').read_text()
final_nodes=re.findall(r'^private theorem checked_(node_\d+) :',final,re.M)
available={f'chunk_{i:03d}' for i in range(9)}
for n in final_nodes:
 assert set(children[n])<=available,(n,'global prior proof')
 assert join_theorem(n) in final,(n,'global join')
 available.add(n)
seen_joins+=final_nodes
assert seen_joins==[f'node_{i:03d}' for i in range(66)]
assert children['sourceTree']==['node_065']
assert "rw [← Array.all_toList]\n  rw [← source_binding]\n  exact checked_node_065" in final
assert "exact SparseCoverage.rowB_of_sparseRowB localRows\n    PeriodicCapReturn.Full684QuadCertificate.Cut2.periodEntries 2 128 sparse_row128_checked" in final
oldchecked=(OUT/'prior_checked.lean.txt').read_text()
assert sha(oldchecked.encode())=='0c1cf0fd55fb72442d84a0b7f33c362c54f35a674388aad75ee28c51cb4a493c'
ctx=(ROOT/'SparseChecks/Phase128/Context.lean.txt').read_text()
for name in ['localRows','localCertificate']:
 pat=r'^def '+name+r'\b.*?(?=\n\n|\Z)'
 old_decl=re.search(pat,oldchecked,re.S|re.M).group()
 new_decl=re.search(pat,ctx,re.S|re.M).group()
 assert old_decl==new_decl,(name,'literal body')
old_stmt=re.search(r'^theorem checked :.*?:= by',oldchecked,re.M).group()
new_stmt=re.search(r'^theorem checked :.*?:= by',final,re.M).group()
assert old_stmt==new_stmt
audit_final=(PACK/'audits/Phase128.lean.txt').read_text()
assert audit_final=="""import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128
set_option autoImplicit false
example : PeriodicCapReturn.Full684QuadCertificate.rowB
    PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.localCertificate 2 128=true := PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.checked
#print axioms PeriodicCapReturn.Full684QuadCertificate.Cut2.SparseChecks.Phase128.checked
"""
manifest_path=OLD/'exact_members/accepted_objects/FILE_MANIFEST.json'
manifest=json.loads(manifest_path.read_text())
assert sha(manifest_path.read_bytes())=='5c4ac84e91379d36413b505d7756f43a1aa3395b870b23e61361ee67a422bb7c'
old={r['module']:r for r in manifest['P196_import_closure']}
new={str(p.relative_to(PACK/'sources'))[:-9].replace('/','.'):p for p in (PACK/'sources').rglob('*.lean.txt')}
assert len(new)==13
graph={}
for k,p in new.items():
 s=uncomment(p.read_text())
 graph[k]=re.findall(r'^import\s+(\S+)',s,re.M)
 assert not re.search(r'\b(sorry|axiom|unsafe|native_decide|admit)\b',s),(k,'forbidden declaration')
 assert 'set_option autoImplicit false' in s
 assert 'set_option Elab.async false' in s
 assert 'set_option maxRecDepth 20000' in s
 assert 'set_option maxHeartbeats 20000000' in s
seen=set();external=set();visiting=set();order=[]
def visit(k):
 if k in seen:return
 assert k not in visiting,('cycle',k)
 visiting.add(k)
 if k in new:
  deps=graph[k]
 elif k in old:
  deps=old[k]['imports']
 else:
  assert not k.startswith('P196.'),('missing',k)
  external.add(k);visiting.remove(k);return
 for a in deps:visit(a)
 visiting.remove(k);seen.add(k);order.append(k)
for k in new:visit(k)
required=sorted(seen-set(new))
assert len(required)==116
assert not any(k.endswith('.Pilot129') for k in required)
old_rows=[old[k] for k in required]
with zipfile.ZipFile(OLD/'P196_Row129_Predicate_Conversion_51726897000_Original_Artifact.zip') as z:
 apis={}
 for suffix in ['Cut2/ReadNormalForm.lean','Cut2/ReadBindings.lean','SparseCoverage.lean','Finite.lean','Cut2/Lookup.lean','Cut2/Pilot129.lean']:
  path='lean/P196/PeriodicCapReturn/Full684QuadCertificate/'+suffix
  body=z.read('accepted_objects/'+path)
  mod=path[5:-5].replace('/','.')
  assert sha(body)==old[mod]['source_sha256'],(mod,'accepted source pin')
  apis[mod]={'source_sha256':sha(body),'bytes':len(body),'official_replay_key':old[mod]['official_replay_key'],'replay_scope':old[mod]['replay_scope']}
 pilot=z.read('accepted_objects/lean/P196/PeriodicCapReturn/Full684QuadCertificate/Cut2/Pilot129.lean').decode()
 assert 'rw [List.all_append]' in pilot and 'rw [← Array.all_toList]' in pilot
 assert 'conv =>\n    lhs\n    arg 2\n    ext e' in pilot and 'all_goals decide' in pilot
 finite=z.read('accepted_objects/lean/P196/PeriodicCapReturn/Full684QuadCertificate/Finite.lean').decode()
 assert 'List.range 19' in finite and 'List.range 2' in finite
fact={'schema':1,'status':'PASS_SOURCE_INTERFACE_AND_PARTITION_REVIEW_UNCOMPILED','source_commit':'aeb846efb6b55312626b29414e35e3b6e64f759c',
'old_checked_source_sha256':sha(oldchecked.encode()),'original_localRows_and_localCertificate_bodies_exact':True,'original_endpoint_statement':old_stmt,
'chunks':chunk_facts,'all_leaf_proofs':len(seen_leaves),'all_join_proofs':len(seen_joins),'global_join_proofs':len(final_nodes),
'leaf_decision_predicate_template_exact':True,'all_decisions_use_full_localCertificate':True,
'new_modules':13,'selected_endpoints':10,'required_accepted_imports':len(required),'accepted_manifest_sha256':sha(manifest_path.read_bytes()),
'new_import_graph':graph,'required_accepted_import_rows':old_rows,'external_toolchain_imports':sorted(external),
'new_module_topological_order':[k for k in order if k in new],'accepted_API_source_pins':apis,
'accepted_Pilot129_proof_pattern_reused_as_source_evidence_only':True,
'old_Pilot129_compile_or_replay':False,'Lean_or_checker_execution':False,'native_predicate_evaluation':False,
'new_resource_fit_claimed':False,'source_gate_acceptance':False}
data=(json.dumps(fact,indent=2,sort_keys=True)+'\n').encode()
(OUT/'INTERFACE_FACTS.json').write_bytes(data)
print(json.dumps({'path':str(OUT/'INTERFACE_FACTS.json'),'bytes':len(data),'sha256':sha(data),'new_modules':13,'endpoints':10,'old_imports':116,'leaf_proofs':67,'join_proofs':66,'status':fact['status']}))

