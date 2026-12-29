from pathlib import Path
import json,re,hashlib
P=Path(__file__).resolve().parent
B=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc')
def pin(path):
 b=path.read_bytes();return {'path':str(path),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def write(name,x):
 q=P/name;q.parent.mkdir(parents=True,exist_ok=True);q.write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n');return q
source=P/'BThirteenZeroElevenReturn.lean';s=source.read_text()
module='P196.Direct196Overflow.BThirteenZeroElevenReturn'
ns='Direct196Overflow.BThirteenZeroElevenReturn'
theorems=['previous_six_ten_five','previous_thirteen_zero_eleven']
predicates=['SixTenFiveEarlierAt','ThirteenZeroElevenEarlierAt']
types={n:re.search(r'^theorem '+n+r'\n(.*?)\s*:= by',s,re.M|re.S).group(1) for n in theorems}
defs={n:re.search(r'^def '+n+r' (.*?) : Prop :=\n(.*?)(?=\ntheorem )',s,re.M|re.S).groups() for n in predicates}
audit='''import P196.Direct196Overflow.BThirteenZeroElevenReturn

namespace Direct196Overflow.BThirteenZeroElevenReturnAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
open Direct196Overflow.BThirteenZeroElevenReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

'''
for n in theorems:audit+='example\n'+types[n]+' :=\n  '+n+' t n d room can head\n\n'
for n in predicates:
 args,body=defs[n];audit+='#check ('+n+' : Nat → Nat → (Nat → Nat) → Prop)\n\n'
 audit+='example '+args+' :\n  '+n+' t n d =\n  ('+body.strip()+') := rfl\n\n'
audit+='\n'.join('#print axioms '+ns+'.'+n for n in theorems+predicates)+'\nend Direct196Overflow.BThirteenZeroElevenReturnAudit\n'
ap=P/'BThirteenZeroElevenReturn.full2.audit.lean';ap.write_text(audit)
write('public_types.json',types);write('expanded_predicates.json',{n:v[1].strip() for n,v in defs.items()})
parents=[('1399','root95-thirteen-nine-nine-native-recovery-v1','BThirteenNineNineReturn'),('1616','root95-sixteen-sixteen-unused-native-retry-v2','BSixteenSixteenReturn'),('61414','root95-six-fourteen-fourteen-native-recovery-v1','BSixFourteenFourteenReturn')]
providers={};refs={};overlaps=[];source_paths={}
def key(p):return (p['bytes'],p['sha256'],p.get('git_blob',p.get('blob')))
for label,folder,name in parents:
 root=B/folder;pd=root/'input/providers.json';parent_plan=json.loads(pd.read_text());reg=root/'stage/accepted.json';accepted=json.loads(reg.read_text());m='P196.Direct196Overflow.'+name;rec=accepted[m];out=Path(rec['outcome']);outcome=json.loads(out.read_text());completion=root/'stage/completion.json'
 assert outcome['status']=='SCOPED_RESEARCH_ACCEPTANCE' and len(outcome['actions'])==4 and all(a['status']=='passed' and a['exit_code']==0 for a in outcome['actions'])
 refs[label]={'providers':pin(pd),'registry':pin(reg),'outcome':pin(out),'completion':pin(completion),'original_module':m}
 for n,row in parent_plan['providers'].items():
  if n in providers:
   old=providers[n];assert old['imports']==row['imports'] and key(old['source'])==key(row['source']) and key(old['object'])==key(row['object']);overlaps.append({'module':n,'parent':label,'same_source_object_imports':True,'literal_record':old==row})
  else:providers[n]=row
  path=root/'stage/sources'/Path(*n.split('.')).with_suffix('.lean')
  if path.exists():source_paths[n]=path
 source_ref=rec['source'];audit_ref=rec['audit'];sp=Path(source_ref['path'])
 assert key(pin(sp))==key(source_ref)
 row={'source':source_ref,'audit':audit_ref,'object':rec['object'],'imports':re.findall(r'^import (.+)$',sp.read_text(),re.M),'origin':'EXISTING_ROOT95_SCOPED_ACCEPTANCE','original_accepted_record':rec,'evidence':{'registry':pin(reg),'outcome':pin(out),'completion':pin(completion),'original_actions':[{k:a[k] for k in ['name','exit_code','status','log_sha256']} for a in outcome['actions']],'qualification':'Original completed four gates retained as metadata; no native/provider replay or original-object read in source preparation.'}}
 if m in providers:assert key(providers[m]['source'])==key(row['source']) and key(providers[m]['object'])==key(row['object'])
 else:providers[m]=row
 source_paths[m]=sp
 for rn,path in [('providers.json',pd),('accepted.json',reg),('outcome.json',out),('completion.json',completion),('source.lean',sp),('audit.lean',Path(audit_ref['path']))]:
  dest=P/'reference'/label/rn;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(path.read_bytes())
target_imports=re.findall(r'^import (.+)$',s,re.M);graph={m:r['imports'] for m,r in providers.items()};graph[module]=target_imports
order=[];visited=set();active=set();standard=set()
def visit(n):
 if n in ['Lean','Std']:standard.add(n);return
 assert n in graph,n
 if n in visited:return
 assert n not in active,n
 active.add(n)
 for dep in graph[n]:visit(dep)
 active.remove(n);visited.add(n);order.append(n)
visit(module);selected={n:providers[n] for n in order if n!=module}
checks=[]
for n,row in selected.items():
 path=source_paths.get(n,Path(row['source']['path']));text=path.read_text();actual=pin(path)
 assert key(actual)==key(row['source']),n
 imports=re.findall(r'^import (.+)$',text,re.M);assert imports==row['imports'],n
 checks.append({'module':n,'actual_source':actual,'imports':imports,'source_and_imports_exact':True})
target={'module':module,'source':pin(source),'audit':pin(ap),'imports':target_imports,'full_theorem_assertions':2,'definition_signatures':2,'definition_body_assertions':2,'axiom_endpoint_count':4,'theorem_endpoints':[ns+'.'+n for n in theorems],'definition_endpoints':[ns+'.'+n for n in predicates]}
plan={'schema':'p196.root100.13011.exact-source-plan.v1','status':'SOURCE_ONLY_NEW_TARGET','target':target,'provider_count':len(selected),'graph_count':len(order),'providers':selected,'graph':{n:graph[n] for n in order},'topological_order':order,'standard_imports':sorted(standard),'roots':target_imports[1:],'runtime':json.loads((B/parents[0][1]/'input/providers.json').read_text())['runtime'],'allowed_axioms':['propext','Classical.choice','Quot.sound'],'limits':{'seconds_per_action':1200,'address_space_bytes':8589934592,'threads':1},'exact_parent_references':refs,'overlap_identities':overlaps,'qualification':'All chosen original provider records remain literal. Parent overlaps agree in full source/object/import identities. Added parent records preserve actual completed four gates. Older three-gate qualifications are not upgraded. No CP162352 supplier is imported because its fourth2..4 entrance is not met.','new_native_actions':0,'provider_replays':0,'provider_object_reads':0,'provider_restorations':0,'transition_queries':0}
pp=write('dependency_plan.json',plan)
fixed_checks=[
 {'name':'exact two public theorems','passed':len(re.findall(r'^theorem ',s,re.M))==2},
 {'name':'exact two predicates','passed':len(re.findall(r'^def ',s,re.M))==2},
 {'name':'no forbidden source construct','passed':not re.search(r'\b(sorry|admit|axiom|native_decide)\b',s)},
 {'name':'four full audit examples','passed':len(re.findall(r'^example ',audit,re.M))+len(re.findall(r'^example$',audit,re.M))==4},
 {'name':'two literal predicate equalities','passed':audit.count(') := rfl')==2},
 {'name':'four full audit axiom endpoints','passed':len(re.findall(r'^#print axioms ',audit,re.M))==4},
 {'name':'exact four target imports','passed':target_imports==['Lean','P196.Direct196Overflow.BThirteenNineNineReturn','P196.Direct196Overflow.BSixteenSixteenReturn','P196.Direct196Overflow.BSixFourteenFourteenReturn']},
 {'name':'three original accepted parent bindings','passed':len(refs)==3 and all(x['original_module'] in selected for x in refs.values())}
]
assert all(x['passed'] for x in fixed_checks)
report={'schema':'p196.root100.13011.author-source-checks.v1','status':'AUTHOR_STATIC_PASS_NATIVE_PENDING','source':pin(source),'audit':pin(ap),'plan':pin(pp),'providers':checks,'fixed_checks':fixed_checks,'passed':2*len(checks)+len(fixed_checks),'failed':0,'qualifications':['Author checks, not independent peer.','Every selected actual provider source body and import list was checked; no original object was read or replayed.','The current source is uncompiled; full native gates remain necessary.']}
write('author_checks.json',report)
print(json.dumps({'source':pin(source),'audit':pin(ap),'plan':pin(pp),'provider_count':len(selected),'graph_count':len(order),'provider_import_edges':sum(sum(d.startswith('P196.') for d in r['imports']) for r in selected.values()),'passed':report['passed'],'failed':0}))
