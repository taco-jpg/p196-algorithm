from pathlib import Path
import json,re,hashlib
P=Path(__file__).resolve().parent
OLD=Path('/workspace/library-files/p196-root97-thirteen-nine-eleven-source-5c8c105226cc')
STAGE=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root100-thirteen-nine-eleven-native-v1/stage/sources')
def pin(path):
 b=path.read_bytes();return dict(path=str(path),bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def key(x):return tuple(x[k] for k in ['bytes','sha256','git_blob'])
def write(name,x):
 q=P/name;q.parent.mkdir(parents=True,exist_ok=True);q.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n');return q
def imports(s):return re.findall(r'^import\s+(\S+)\s*$',s,re.M)
base_path=OLD/'dependency_plan.json';base=json.loads(base_path.read_bytes())
assert pin(base_path)['git_blob']=='f81ed6e63bdc2d52e11554b006dd20f5b4b19995'
source=P/'BThreeFiveTwoFourthBound.lean';audit=P/'BThreeFiveTwoFourthBound.full1.audit.lean'
s=source.read_text();a=audit.read_text();module='P196.Direct196Overflow.BThreeFiveTwoFourthBound';ns=module.removeprefix('P196.');name='actual_three_five_two_fourth_le_ten'
graph={m:r['imports'] for m,r in base['providers'].items()};graph[module]=imports(s)
seen=set();active=set();order=[];standard=set()
def visit(n):
 if n in ['Lean','Std']:standard.add(n);return
 assert n in graph,n
 if n in seen:return
 assert n not in active,n
 active.add(n)
 for dep in graph[n]:visit(dep)
 active.remove(n);seen.add(n);order.append(n)
visit(module);providers={n:base['providers'][n] for n in order if n!=module}
assert providers==base['providers']
texts={};checks=[]
def check(name,ok,detail=None):checks.append(dict(name=name,passed=bool(ok),detail=detail))
for n,row in providers.items():
 path=Path(row['source']['path'])
 if not path.exists():path=STAGE/Path(*n.split('.')).with_suffix('.lean')
 text=path.read_text();actual=pin(path);texts[n]=text
 check('exact source '+n,key(actual)==key(row['source']),actual)
 check('actual imports '+n,imports(text)==row['imports'],imports(text))
refs=[]
for rel,src in [('inherited124_source_plan.json',base_path)]+[(tag+'/'+n,OLD/'reference'/tag/n) for tag in ['1399','61414'] for n in ['providers.json','source.lean','audit.lean','outcome.json','accepted.json','completion.json']]:
 dest=P/'reference'/rel;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(src.read_bytes());refs.append(pin(dest))
specs=[('P196.Direct196Overflow.BThirteenNineNineReturn','nongrowing_inverse_at','accepted352InverseAt'),('P196.Direct196Overflow.BSixFourteenFourteenReturn','growing_emission','accepted352GrowingEmission'),('P196.Actual196FourteenSourceNineReturnSlice03','growing_actual_interior_balance',None),('P196.Actual196FourteenSourceNineReturnSlice05','growing_actual_equal_balance',None),('P196.Actual196FourteenSourceNineReturnSlice01','actual_one_large_impossible',None),('P196.Actual196FourteenSourceNineReturnSlice02','actual_width_five_three',None)]
apis=[]
for m,n,alias in specs:
 match=re.search(r'^(?:private )?theorem '+n+r'\b.*?(?=\s*:=)',texts[m],re.M|re.S);assert match,(m,n)
 apis.append(dict(module=m,name=n,alias=alias,complete_header=match.group(0),source=providers[m]['source']))
write('api_provenance.json',dict(status='AUTHOR_SOURCE_API_BINDINGS',apis=apis,generic_proof_copies=0,qualification='Existing accepted APIs referenced directly or by exact private aliases; no CP162352 or1220 import.'))
target=dict(module=module,source=pin(source),audit=pin(audit),imports=imports(s),full_theorem_assertions=1,definition_signatures=0,definition_body_assertions=0,axiom_endpoint_count=1,theorem_endpoints=[ns+'.'+name],definition_endpoints=[])
plan=dict(schema='p196.root101.352bound.exact-source-plan.v1',status='SOURCE_ONLY_NEW_TARGET',target=target,provider_count=len(providers),graph_count=len(order),providers=providers,graph={n:graph[n] for n in order},topological_order=order,standard_imports=sorted(standard),roots=imports(s)[1:],runtime=base['runtime'],allowed_axioms=base['allowed_axioms'],limits=base['limits'],inherited_provider_plan=pin(P/'reference/inherited124_source_plan.json'),references=refs,qualification='Every124 provider record is literal from the13911 source plan.13911 target is not a dependency. Original two accepted parent four-gate records and historical three-gate qualifications stay literal. No accepted object read or replay.',native_actions=0,provider_rebuilds=0,provider_replays=0,provider_object_reads=0,provider_restorations=0)
pp=write('dependency_plan.json',plan)
header=s.split('theorem '+name,1)[1].split(' := by',1)[0].strip();write('public_types.json',{ns+'.'+name:header})
check('one public theorem',re.findall(r'^theorem (\w+)',s,re.M)==[name])
check('no predicates',not re.findall(r'^def ',s,re.M))
check('one complete imported type',len(re.findall(r'^example',a,re.M))==1 and '(t n B : Nat)' in a and '(_room : 5≤n)' in a and '(_head : wordPrefix (columnSum d n) 4=[3,5,2,B]), B≤10' in a)
check('source endpoint',re.findall(r'^#print axioms (\S+)',s,re.M)==[ns+'.'+name])
check('audit endpoint',re.findall(r'^#print axioms (\S+)',a,re.M)==[ns+'.'+name])
check('no forbidden source declaration',not re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe)\b',s))
check('arbitrary fourth entrance','(room : 5≤n)' in header and header.count('B≤')==1)
check('no conditional352 supplier','P196.Actual196TwoFourteenOuterOneZeroThirteenZeroNineIncomingRestrictions' not in providers)
check('no13911 target dependency','P196.Direct196Overflow.BThirteenNineElevenReturn' not in providers)
check('no13011 dependency','P196.Direct196Overflow.BThirteenZeroElevenReturn' not in providers)
check('literal124 provider inheritance',providers==base['providers'] and len(providers)==124 and len(order)==125)
check('physical reflected bit equation','change b=SevenColumn.carry (9*b) z at reverse' in s and 'have order : b≤z' in s)
assert all(c['passed'] for c in checks),[c for c in checks if not c['passed']]
report=dict(schema='p196.root101.352bound.author-checks.v1',status='AUTHOR_STATIC_PASS_NATIVE_PENDING',source=pin(source),audit=pin(audit),plan=pin(pp),checks=checks,passed=len(checks),failed=0,qualification='Author source/API checks only; no independent peer or Lean acceptance.',actions=dict(native=0,provider_replay=0,provider_object_read=0,provider_restoration=0))
write('author_checks.json',report)
print(json.dumps(dict(source=pin(source),audit=pin(audit),plan=pin(pp),provider_count=len(providers),graph_count=len(order),passed=len(checks),failed=0)))
