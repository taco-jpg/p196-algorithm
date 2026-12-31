from pathlib import Path
import re,json,hashlib
P=Path(__file__).resolve().parent
L=Path('/workspace/library-files')
parents={'13011':L/'p196-root100-thirteen-zero-eleven-source-5c8c105226cc','352':L/'p196-root101-three-five-two-bound-source-5c8c105226cc'}
def pin(p):
 b=p.read_bytes();return dict(path=str(p),bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def write(n,j):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(j,indent=2,ensure_ascii=False)+'\n');return p
def imports(s):return re.findall(r'^import\s+(\S+)\s*$',s,re.M)
def key(r):return tuple(r[k] for k in ['bytes','sha256','git_blob'])
def norm(s):return re.sub(r'\s+','',s)
checks=[]
def check(n,b,d=None):checks.append(dict(name=n,passed=bool(b),detail=d))
plans={k:json.loads((p/'dependency_plan.json').read_bytes()) for k,p in parents.items()}
check('literal13011 plan',pin(parents['13011']/'dependency_plan.json')['git_blob']=='d695ac1c85f1a1aa4a213227d663648227f8fcb6')
check('literal352 plan',pin(parents['352']/'dependency_plan.json')['git_blob']=='79111e0eab97e05c7a33612ce88494feb2fc2760')
accepted=plans['13011']['providers'];graph={n:r['imports'] for n,r in accepted.items()}
pending={};refs=[];texts={}
for tag,p in parents.items():
 j=plans[tag];target=j['target'];m=target['module']
 pending[m]=dict(status='SOURCE_ONLY_PARENT_NATIVE_PENDING_AT_FREEZE',**target)
 graph[m]=target['imports']
 for rel,src in [('source.lean',Path(target['source']['path'])),('audit.lean',Path(target['audit']['path'])),('dependency_plan.json',p/'dependency_plan.json'),('path_map.json',p/'path_map.json')]:
  dst=P/'reference'/tag/rel;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(src.read_bytes());refs.append(pin(dst))
 texts[m]=(p/Path(target['source']['path']).name).read_text()
 for part in ['source','audit']:check('parent '+part+' '+m,key(pin(Path(target[part]['path'])))==key(target[part]))
 check('actual parent imports '+m,imports(texts[m])==target['imports'])
 for mod,row in j['providers'].items():
  check('parent source/object identity '+tag+' '+mod,mod in accepted and all(key(accepted[mod][part])==key(row[part]) for part in ['source','object']))
source=P/'BSixTenFiveFourthReturn.lean';audit=P/'BSixTenFiveFourthReturn.full4.audit.lean'
s=source.read_text();a=audit.read_text();meta=json.loads((P/'public_types.json').read_bytes());module=meta['module'];graph[module]=imports(s)
order=[];seen=set();active=set();standard=set()
def visit(n):
 if n in ['Lean','Std']:standard.add(n);return
 assert n in graph,n
 if n in seen:return
 assert n not in active,n
 active.add(n)
 for d in graph[n]:visit(d)
 active.remove(n);seen.add(n);order.append(n)
visit(module)
check('minimal130 accepted2pending1new',len(accepted)==130 and len(pending)==2 and len(order)==133 and seen==set(graph))
stage=L/'p196-research-scratch-5c8c105226cc/root100-thirteen-nine-eleven-native-v1/stage/sources'
for n,row in accepted.items():
 p=Path(row['source']['path'])
 if not p.exists():
  candidates=[stage/Path(*n.split('.')).with_suffix('.lean')]+[L/root/'stage/sources'/Path(*n.split('.')).with_suffix('.lean') for root in ['p196-root94-provider-recovery-5c8c105226cc','p196-root94-extra-provider-recovery-5c8c105226cc']]
  p=next((q for q in candidates if q.exists()),candidates[0])
 text=p.read_text();texts[n]=text
 check('actual provider identity '+n,key(pin(p))==key(row['source']))
 check('actual provider imports '+n,imports(text)==row['imports'])
names=[x['name'] for x in meta['theorems']];defs=[x['name'] for x in meta['predicates']]
check('four public two predicates',len(names)==4 and len(defs)==2 and re.findall(r'^theorem (\w+)',s,re.M)==[n.rsplit('.',1)[1] for n in names] and re.findall(r'^def (\w+)',s,re.M)==[n.rsplit('.',1)[1] for n in defs])
check('full audit counts',len(re.findall(r'^example\b',a,re.M))==6 and len(re.findall(r'^#check\b',a,re.M))==2)
check('source endpoints',re.findall(r'^#print axioms (\S+)',s,re.M)==names+defs)
check('audit endpoints',re.findall(r'^#print axioms (\S+)',a,re.M)==names+defs)
for t in meta['theorems']:
 name=t['name'].rsplit('.',1)[1];actual=s.split('theorem '+name,1)[1].split(' :=',1)[0].strip()
 check('full theorem metadata '+name,actual==t['header'])
 args=re.sub(r'\((history|room|can|head) :',r'(_\1 :',t['arguments'])
 check('full imported type '+name,'example : ∀ '+args+',\n    '+t['result']+' :=\n  '+t['name'] in a)
for t in meta['predicates']:
 body=t['definition'].split(':=',1)[1].strip()
 check('full body audit '+t['name'],norm('= ('+body+') := rfl') in norm(a))
 check('signature '+t['name'],'#check ('+t['name']+' : '+t['signature']+')' in a)
old=texts['P196.Direct196Overflow.BThirteenZeroElevenReturn']
for new,original,stop in [('SixTenFiveFourthAt','SixTenFiveEarlierAt','\n    ) ∧ (carry'),('ThirteenZeroElevenFourthAt','ThirteenZeroElevenEarlierAt','\n    ) ∧ SixTenFiveFourthAt')]:
 oldbody=old.split('def '+original,1)[1].split('\n\ntheorem ',1)[0].split('\n    Canonical',1)[1]
 newbody=s.split('def '+new,1)[1].split('\n\ntheorem ',1)[0].split('    (\n    Canonical',1)[1].split(stop,1)[0]
 check('literal whole selected body '+new,newbody==oldbody)
check('source no fresh previous_columns','previous_columns' not in s)
check('only one entry call per old theorem',len(re.findall(r'(?<![\w.])previous_six_ten_five\s',s))==1 and len(re.findall(r'(?<![\w.])previous_thirteen_zero_eleven\s',s))==1)
check('bound applied on exact selected row','(t-1) R (columnSum r R 3) r (by omega) canR source4' in s)
check('outer refinement exact selected row','refine_six_ten_five_fourth (t-1) R r older' in s)
check('G branch retained literally','(R=5 → b=1 ∧ f=a ∧ columnSum r R 3=4+9*a)' in s)
check('no forbidden declarations',not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide)\b',s+a))
check('no new entry restrictions',all('(room : 4≤n)' in t['header'] and 'columnSum d n 3' not in t['header'] for t in meta['theorems'] if '.previous_' in t['name']))
target=dict(module=module,source=pin(source),audit=pin(audit),imports=imports(s),full_theorem_assertions=4,definition_signatures=2,definition_body_assertions=2,axiom_endpoint_count=6,theorem_endpoints=names,definition_endpoints=defs)
plan=dict(schema='p196.root102.6105fourth.exact-source-plan.v1',status='SOURCE_ONLY_WITH_TWO_PENDING_PARENTS',target=target,accepted_provider_count=len(accepted),pending_parent_count=len(pending),graph_count=len(order),accepted_providers=accepted,pending_parents=pending,graph={n:graph[n] for n in order},topological_order=order,standard_imports=sorted(standard),runtime=plans['13011']['runtime'],allowed_axioms=plans['13011']['allowed_axioms'],limits=plans['13011']['limits'],references=refs,qualification='130 full accepted provider records remain literal from13011. Both parent source/audit/plan packets remain literal. All254 overlapping parent source/object identities were checked; full metadata records are not claimed identical across parents. Frozen parent labels require additive actual-acceptance joins before native use.',native_actions=0,provider_replays=0,provider_restorations=0,provider_object_reads=0)
pp=write('dependency_plan.json',plan)
report=dict(schema='p196.root102.6105fourth.author-static.v1',status='AUTHOR_STATIC_PASS_NATIVE_PENDING' if all(c['passed'] for c in checks) else 'AUTHOR_CHECK_FAILURE',source=pin(source),audit=pin(audit),plan=pin(pp),checks=checks,passed=sum(c['passed'] for c in checks),failed=sum(not c['passed'] for c in checks),qualification='Author checks only, not Lean elaboration or independent review.',native_actions=0)
write('author_checks.json',report)
print(json.dumps(dict(source=pin(source),audit=pin(audit),plan=pin(pp),passed=report['passed'],failed=report['failed'],failures=[c for c in checks if not c['passed']])))
assert report['failed']==0
