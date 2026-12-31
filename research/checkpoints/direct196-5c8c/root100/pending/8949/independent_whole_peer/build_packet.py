from pathlib import Path
import json,re,hashlib
W=Path(__file__).resolve().parent
L=Path('/workspace/library-files')
M='P196.Direct196Overflow.BEightNineFourNineReturn'
N='Direct196Overflow.BEightNineFourNineReturn'
S=W/'BEightNineFourNineReturn.lean'
A=W/'BEightNineFourNineReturn.full1.audit.lean'
def pin(p):
 b=p.read_bytes();return dict(path=str(p),bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def save(p,j):p.write_text(json.dumps(j,indent=2)+'\n')
def imports(s):return re.findall(r'^import ([A-Za-z0-9_.]+)$',s,re.M)
src=S.read_text()
start=src.index('def EightNineFourNineEarlierAt ')
body=src[src.index(':=',start)+2:src.index('\ntheorem previous_eight_nine_four_nine',start)].strip()
audit='import '+M+'\n\nnamespace '+N+'\n'
audit+='open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge\nopen CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization\nopen SevenColumn (NoOverflow OverflowTail)\nopen Agent107.FoldedTransducer\nset_option autoImplicit false\nset_option Elab.async false\n\n'
audit+='example :\n    ∀ (t n : Nat) (d : Nat → Nat) (_room : 5≤n)\n      (_can : Canonical (orbit 196 t) d n)\n      (_head : wordPrefix (columnSum d n) 4=[8,9,4,9]),\n      EightNineFourNineEarlierAt t n d :=\n  previous_eight_nine_four_nine\n\n'
audit+='example : Nat → Nat → (Nat → Nat) → Prop := EightNineFourNineEarlierAt\n\n'
audit+='example (t n : Nat) (d : Nat → Nat) :\n    EightNineFourNineEarlierAt t n d ↔\n    ('+body+') := Iff.rfl\n\n'
audit+='#print axioms previous_eight_nine_four_nine\n#print axioms EightNineFourNineEarlierAt\nend '+N+'\n'
A.write_text(audit)
parent_paths=[L/'p196-root97-thirteen-nine-eleven-source-5c8c105226cc/dependency_plan.json',L/'p196-root97-two-two-six-two-source-5c8c105226cc/dependency_plan.json',L/'p196-root97-two-two-six-two-source-5c8c105226cc/reference_89414_dependency_plan.json',L/'p196-research-scratch-5c8c105226cc/root97-thirteen-zero-two-native-retry-v2/input/base140.json',L/'p196-research-scratch-5c8c105226cc/root97-thirteen-zero-two-native-retry-v2/input/portable136.json']
parents=[json.loads(p.read_bytes()) for p in parent_paths]
records={};shared=[]
def identity(r,k):
 p=r[k];return (p['bytes'],p['sha256'],p.get('git_blob',p.get('blob')))
for parent in parents:
 for n,r in parent['providers'].items():
  if n in records:
   assert identity(r,'source')==identity(records[n],'source') and identity(r,'object')==identity(records[n],'object'),n
   assert r['imports']==records[n]['imports'],n
   shared.append(n)
  else:records[n]=r
P=L/'p196-root97-two-two-six-two-source-5c8c105226cc'
pending='P196.Direct196Overflow.BTwoTwoSixTwoObstruction'
records[pending]=dict(source=pin(P/'BTwoTwoSixTwoObstruction.lean'),audit=pin(P/'BTwoTwoSixTwoObstruction.full2.audit.lean'),imports=imports((P/'BTwoTwoSixTwoObstruction.lean').read_text()),verification_status='SOURCE_PEER_COMPLETE_NATIVE_PENDING',full_theorem_assertions=2,definition_signatures=0,definition_body_assertions=0,axiom_endpoint_count=2,source_plan=pin(P/'dependency_plan.json'),independent_peer_map='ad6cea6176e3c86683766cb3b329bab645b5d890',independent_peer_report='2b3d8e23694babeadcd1381aab341d11782159f5',object=None,acceptance=None)
roots=imports(src);order=[];visiting=set();seen=set();standard=set()
def visit(n):
 if n in ('Lean','Std'):standard.add(n);return
 if n in seen:return
 assert n in records,('missing',n)
 assert n not in visiting,('cycle',n)
 visiting.add(n)
 for d in records[n]['imports']:visit(d)
 visiting.remove(n);seen.add(n);order.append(n)
for n in roots:visit(n)
graph={n:records[n]['imports'] for n in order};graph[M]=roots
checks=[]
def check(name,ok):checks.append(dict(name=name,passed=bool(ok)));assert ok,name
check('exact one public theorem',re.findall(r'^theorem (\w+)',src,re.M)==['previous_eight_nine_four_nine'])
check('exact one public predicate',re.findall(r'^def (\w+)',src,re.M)==['EightNineFourNineEarlierAt'])
check('six direct accepted helper aliases',src.count('mkPrivateNameCore')==6)
check('no proof holes or custom axioms',not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',src))
check('own-width5 exact public header','(room : 5≤n)' in src and '(head : wordPrefix (columnSum d n) 4=[8,9,4,9])' in src)
check('expanded predicate literal audit',body in audit)
check('both mode conclusions retained','carry (columnSum r R) R=0' in body and 'carry (columnSum r R) R=1' in body)
check('whole physical traces retained','NoOverflow [8,9,4,9]' in body and 'OverflowTail [9,4,9]' in body)
check('all eight actual cut equations retained',body.count('actualState R')==8)
check('actual44124 exclusion on same r R','(t-1) R r (by omega) canR bad' in src)
check('pending2262 not credited',records[pending]['object'] is None and records[pending]['acceptance'] is None)
recovered=[L/'p196-root94-provider-recovery-5c8c105226cc/stage/sources',L/'p196-root94-extra-provider-recovery-5c8c105226cc/stage/sources',L/'p196-root96-cp162-provider-recovery-5c8c105226cc/stage/sources']
materialized={};edge_count=0
for n in order:
 row=records[n];poss=[Path(row['source'].get('path','/nonexistent'))]+[p/(n.replace('.','/')+'.lean') for p in recovered]
 found=[p for p in poss if p.is_file()]
 assert found,('no local source',n)
 p=found[0];actual=pin(p)
 check('whole source identity '+n,all(actual[k]==row['source'][k] for k in ['bytes','sha256','git_blob']))
 check('actual imports '+n,imports(p.read_text())==row['imports'])
 materialized[n]=actual;edge_count+=len(row['imports'])
earlier=set()
for n in order:
 check('topological dependencies '+n,all(d in earlier or d in ('Lean','Std') for d in graph[n]))
 earlier.add(n)
target=dict(module=M,source=pin(S),audit=pin(A),imports=roots,full_theorem_assertions=1,definition_signatures=1,definition_body_assertions=1,axiom_endpoint_count=2,theorem_endpoints=[N+'.previous_eight_nine_four_nine'],definition_endpoints=[N+'.EightNineFourNineEarlierAt'],endpoints=[N+'.previous_eight_nine_four_nine',N+'.EightNineFourNineEarlierAt'])
plan=dict(schema='p196.eight-nine-four-nine.source-dependency-plan.v1',status='SOURCE_ONLY_ONE_SUPPLIER_NATIVE_PENDING',target=target,roots=roots,standard_imports=sorted(standard),provider_count=len(order),graph_count=len(order)+1,topological_order=order+[M],provider_order=order,providers={n:records[n] for n in order},graph=graph,actual_source_import_edges=edge_count,runtime=parents[0]['runtime'],allowed_axioms=parents[0]['allowed_axioms'],limits=parents[0]['limits'],exact_parent_references=[pin(p) for p in parent_paths],shared_source_object_identities_checked=len(shared),pending_providers=[pending],qualification='One source target with one full theorem and one expanded predicate. The2262 supplier has independent source review but no accepted native object at this freeze. Fresh actual acceptance binding is mandatory before native execution. All other provider records retain original qualification.',new_native_actions=0,provider_replays=0,provider_object_reads=0,transition_queries=0)
save(W/'dependency_plan.json',plan)
save(W/'author_checks.json',dict(schema='p196.eight-nine-four-nine.author-source-checks.v1',status='SOURCE_API_OBSERVATIONS_NATIVE_PENDING',source=pin(S),audit=pin(A),plan=pin(W/'dependency_plan.json'),checks=checks,passed=len(checks),failed=0,actual_source_import_edges=edge_count,materialized_provider_sources=materialized,native_actions=0,provider_object_reads=0,p196_status='UNDECIDED'))
print(json.dumps(dict(source=pin(S),audit=pin(A),plan=pin(W/'dependency_plan.json'),checks=len(checks),providers=len(order),nodes=len(order)+1,actual_edges=edge_count),indent=2))
