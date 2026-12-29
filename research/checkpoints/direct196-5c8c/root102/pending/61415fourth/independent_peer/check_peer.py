from pathlib import Path
import hashlib,json,re
P=Path(__file__).resolve().parent
S=Path('/workspace/library-files/p196-root99-six-fourteen-fifteen-fourth-source-5c8c105226cc')
L=Path('/workspace/library-files');B=L/'p196-research-scratch-5c8c105226cc'
checks=[]
def check(n,v,d=None):checks.append(dict(name=n,passed=bool(v),detail=d))
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def identity(p,wanted,name):
 b=p.read_bytes();actual=pin(b);check(name,all(actual[k]==wanted[k] for k in actual),dict(path=str(p),actual=actual));return b.decode()
def read(n):return (S/n).read_text()
def imports(s):return re.findall(r'^import\s+(\S+)\s*$',s,re.M)
def norm(s):return re.sub(r'\s+','',s)
def definition(s,n):return s.split('def '+n,1)[1].split('\n\n',1)[0].split(':=',1)[1].strip()
def clean(s):return re.sub(r'/\-.*?\-/','',s,flags=re.S)
packet=json.loads(read('path_map.json'));plan=json.loads(read('dependency_plan.json'));types=json.loads(read('public_types.json'));api=json.loads(read('api_provenance.json'))
check('exact source packet',pin((S/'path_map.json').read_bytes())['git_blob']=='44b3e56bf22c23434b5d403eeebc91953dc1bcfc')
for row in packet['files']:identity(S/row['path'],row,'whole packet '+row['path'])
check('complete37 payloads',len(packet['files'])==37)
t=plan['target'];source=identity(Path(t['source']['path']),t['source'],'selected source');audit=identity(Path(t['audit']['path']),t['audit'],'full audit');module=t['module'];ns=module.removeprefix('P196.')
names=[n['name'] for n in types['theorems']];defs=[n['name'] for n in types['definitions']]
check('six public two predicates',names==[ns+'.'+n for n in re.findall(r'^theorem (\w+)',source,re.M)] and defs==[ns+'.'+n for n in re.findall(r'^def (\w+)',source,re.M)] and len(names)==6 and len(defs)==2)
check('source axioms',re.findall(r'^#print axioms (\S+)',source,re.M)==names+defs)
check('audit axioms',re.findall(r'^#print axioms (\S+)',audit,re.M)==names+defs)
check('full audit examples',len(re.findall(r'^example\b',audit,re.M))==8 and len(re.findall(r'^#check\b',audit,re.M))==2)
check('source imports',imports(source)==t['imports']==plan['graph'][module])
check('audit imports only target',imports(audit)==[module])
check('no forbidden declarations',not re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe)\b',clean(source+audit)))
for item in types['theorems']:
 n=item['name'].rsplit('.',1)[1];header=source.split('theorem '+n,1)[1].split(' :=',1)[0].strip()
 check('full actual type '+n,header==item['full_header'])
 check('full imported call '+n,norm('example '+header+' := '+item['name']+' '+' '.join(item['arguments'])) in norm(audit))
for item in types['definitions']:
 n=item['name'].rsplit('.',1)[1];body=definition(source,n)
 check('complete predicate metadata '+n,body==item['full_body'])
 check('complete imported body '+n,norm('= ('+body+') := rfl') in norm(audit))
 check('complete signature '+n,'#check ('+item['name']+' : '+item['arrow']+')' in audit)
old7147=read('reference/old7147refinement/source.lean');old61415=read('reference/61415/source.lean')
oldSelected=definition(old7147,'SevenFourteenSevenSixteenAt').split('∃ (r : Nat → Nat) (R u v w l c : Nat),',1)[1].strip()
check('entire selected7147 tuple literal',oldSelected in definition(source,'SevenFourteenSevenFourthAt'))
oldFamily=definition(old61415,'FifteenEightSevenFamilyEarlierAt').split('∃ (r : Nat → Nat) (R l c : Nat),',1)[1].strip()
check('entire selected15816 tuple literal',oldFamily in definition(source,'FifteenEightSevenFourthAt'))
check('whole old histories retained',definition(source,'SevenFourteenSevenFourthAt').startswith('SevenFourteenSevenSixteenAt t n d ∧') and definition(source,'FifteenEightSevenFourthAt').startswith('FifteenEightSevenFamilyEarlierAt t n a j d ∧'))
check('no fresh predecessor selection','previous_columns' not in clean(source))
check('single old entry selection',clean(source).count('BSixFourteenFifteenReturn.previous_six_fourteen_fifteen\n')==1)
check('original main entry','(room : 4≤n)' in types['theorems'][-1]['full_header'] and types['theorems'][-1]['full_header'].endswith('SixFourteenFifteenEarlierAt t n d ∧ columnSum d n 3≤9'))
check('16918 original ownwidth4','(room : 4≤n)' in types['theorems'][1]['full_header'] and '[16,16,9,18]' in types['theorems'][1]['full_header'])
check('conditional7147 actual ports','(lowZero : carry (columnSum d n) 3=0)' in types['theorems'][2]['full_header'] and '(farOne : carry (columnSum d n) (n-3)=1)' in types['theorems'][2]['full_header'])
check('free fourth18 bit retained','columnSum d n 3=9 ∧ columnSum r R 3=18 ∧ w=1 ∧ l=1)' in definition(source,'SevenFourteenSevenFourthAt'))
check('physical far bit supplies lower bound','folded_carry_transition (columnSum d n) n 3' in source and 'farOne] at reverseNow' in source)
check('inverse used without proof copying','private theorem nongrowing_eighteen_source' not in source)
for item in api['aliases']:
 text=identity(S/item['reference'],item['source_pin'],'alias source '+item['alias'])
 check('full alias type '+item['alias'],item['full_private_header'] in text)
 check('exact private names '+item['alias'],'`'+item['module_name'] in source and '`'+item['private_declaration_name'] in source)
providers=plan['providers'];pending=plan['pending_parents'];texts={}
fallbacks=[B/'root96-fifteen-eight-sixteen-sixteen-native-v1/stage/sources',B/'root101-eight-nine-four-nine-native-readiness-v2/stage/sources',B/'root100-thirteen-nine-eleven-native-v1/stage/sources',L/'p196-root94-provider-recovery-5c8c105226cc/stage/sources',L/'p196-root94-extra-provider-recovery-5c8c105226cc/stage/sources']
for m,row in providers.items():
 p=Path(row['source']['path'])
 if not p.exists():p=next(q/Path(*m.split('.')).with_suffix('.lean') for q in fallbacks if (q/Path(*m.split('.')).with_suffix('.lean')).exists())
 text=identity(p,row['source'],'actual provider source '+m);texts[m]=text
 check('actual provider imports '+m,imports(text)==row['imports']==plan['graph'][m])
for m,row in pending.items():
 text=identity(Path(row['source']['path']),row['source'],'pending source '+m)
 identity(Path(row['audit']['path']),row['audit'],'pending full audit '+m)
 check('pending actual imports '+m,imports(text)==row['imports']==plan['graph'][m])
 check('pending label literal '+m,row['status']=='SOURCE_ONLY_NATIVE_PENDING_AT_AUTHOR_FREEZE')
base=json.loads(read('reference/old7147refinement/providers129.json'));parent=json.loads(read('reference/61415/dependency_plan.json'))
for m,row in base['providers'].items():check('literal base129 '+m,providers[m]==row)
for m,row in parent['providers'].items():check('parent61415 source/object '+m,all({k:providers[m][part][k] for k in ['bytes','sha256','git_blob']}=={k:row[part][k] for k in ['bytes','sha256','git_blob']} for part in ['source','object']))
check('exact131 accepted1pending1new',len(providers)==131 and len(pending)==1 and len(plan['graph'])==133)
seen=set();standard=set();order=plan['topological_order'];pos={n:i for i,n in enumerate(order)}
def visit(n):
 if n in ['Lean','Std']:standard.add(n);return
 if n in seen:return
 seen.add(n)
 for d in plan['graph'][n]:visit(d)
visit(module)
check('exact minimal133 graph',seen==set(plan['graph'])==set(order) and len(order)==len(pos)==133 and standard=={'Lean','Std'})
check('actual topological order',all(d in standard or d in pos and pos[d]<pos[n] for n in order for d in plan['graph'][n]))
assessments=json.loads((P/'assessments.json').read_bytes())
report=dict(schema='p196.root102.61415fourth.independent-peer.v1',status='SOURCE_API_PEER_PASS_NATIVE_PENDING' if all(c['passed'] for c in checks) else 'SOURCE_PEER_CHECK_FAILURE',author='/root/issue_frontier',reviewer='/root',independence_qualification='Root assigned the resolving direction and discussed earlier61415 mathematics. Frontier authored these new scalar reductions, full selected predicates and formal proofs. Root independently reviewed the complete frozen source/API; collaboration is disclosed.',source=pin(Path(t['source']['path']).read_bytes()),audit=pin(Path(t['audit']['path']).read_bytes()),plan=pin((S/'dependency_plan.json').read_bytes()),checks=checks,passed=sum(c['passed'] for c in checks),failed=sum(not c['passed'] for c in checks),assessments=assessments,source_findings=[],provider_count=131,pending_parent_count=1,graph_count=133,full_theorems=6,predicates=2,provider_import_edges=sum(sum(x.startswith('P196.') for x in r['imports']) for r in providers.values()),native_actions=0,provider_object_reads=0,provider_replays=0,qualification='Complete source/API/type assessment only; actual Lean elaboration and all required gates remain pending. No global61415 exclusion, recurrence or P196 resolution follows.')
(P/'report.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
(P/'public_types.json').write_text(json.dumps(types,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({k:report[k] for k in ['status','passed','failed','provider_import_edges']}));print(json.dumps([c for c in checks if not c['passed']],ensure_ascii=False))
