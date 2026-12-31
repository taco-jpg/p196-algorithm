from pathlib import Path
import hashlib,json,re
P=Path(__file__).resolve().parent;L=Path('/workspace/library-files');B=L/'p196-research-scratch-5c8c105226cc';S=L/'p196-root102-six-fourteen-fifteen-nine-source-5c8c105226cc'
checks=[]
def check(name,ok,detail=None):checks.append(dict(name=name,passed=bool(ok),detail=detail))
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def normal(r):return {k:r.get(k,r.get('blob')) for k in ['bytes','sha256','git_blob']}
def identity(p,r,name):
 b=p.read_bytes();q=pin(b);check(name,q==normal(r),dict(path=str(p),actual=q));return b.decode()
def imports(s):return re.findall(r'^import\s+(\S+)\s*$',s,re.M)
def clean(s):return re.sub(r'/\-.*?\-/','',s,flags=re.S)
def definition(s,n):return s.split('def '+n,1)[1].split('\n\n',1)[0].split(':=',1)[1].strip()
packet=json.loads((S/'path_map.json').read_bytes());plan=json.loads((S/'dependency_plan.json').read_bytes());types=json.loads((S/'public_types.json').read_bytes());inverse=json.loads((S/'definition_inverse.json').read_bytes());api=json.loads((S/'api_provenance.json').read_bytes())
check('exact author packet',pin((S/'path_map.json').read_bytes())['git_blob']=='2a1b4dce6bf08b566f40c72c40cf36ef12f76047' and len(packet['files'])==50)
for x in packet['files']:identity(S/x['path'],x,'whole payload '+x['path'])
sources={}
for module,t in plan['targets'].items():
 short=module.rsplit('.',1)[1];ns=module.removeprefix('P196.');m=types[short]
 src=identity(Path(t['source']['path']),t['source'],'selected source '+module);aud=identity(Path(t['audit']['path']),t['audit'],'selected audit '+module);sources[module]=src
 theorem=[ns+'.'+x for x in re.findall(r'^theorem (\w+)',src,re.M)];defs=[ns+'.'+x for x in re.findall(r'^def (\w+)',src,re.M)]
 check('complete full2/predicate inventory '+module,len(theorem)==2 and len(defs)==1 and theorem==t['theorem_endpoints'] and defs==t['definition_endpoints'])
 for text,label in [(src,'source'),(aud,'audit')]:check('complete axiom endpoints '+label+module,re.findall(r'^#print axioms (\S+)',text,re.M)==theorem+defs)
 check('full audit count '+module,len(re.findall(r'^example\b',aud,re.M))==3 and len(re.findall(r'^#check\b',aud,re.M))==1 and aud.count(':= rfl')==1)
 check('literal imports '+module,imports(src)==t['imports']==plan['graph'][module] and imports(aud)==[module])
 check('no forbidden constructs '+module,not re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe)\b',clean(src+aud)))
 check('no fresh generic selector '+module,'previous_columns' not in clean(src))
 for n,item in m['full_types'].items():
  header='theorem '+n+src.split('theorem '+n,1)[1].split(' :=',1)[0]
  check('actual full header '+n,header==item['header']);check('imported full assertion '+n,item['audit_assertion'] in aud)
  check('unchanged caller scope '+n,'(history :' in header if n.startswith('refine_') else '(room : 4≤n)' in header and '(can : Canonical (orbit 196 t) d n)' in header and '(head : wordPrefix (columnSum d n) 3=' in header)
 for n,item in m['predicates'].items():
  check('complete predicate source '+n,definition(src,n)==item['rhs']);check('complete signature '+n,item['signature'] in aud);check('complete predicate equality '+n,item['audit_body'] in aud)
for i,f in enumerate(['reference/61415.lean','reference/13911boundary.lean']):
 inv=inverse[i];old=(S/f).read_text();new=sources[list(plan['targets'])[i]];rhs=definition(new,inv['new_definition'])
 check('whole original selected body '+inv['old_definition'],inv['old_full_definition'] in old and definition(old,inv['old_definition'])==inv['original_rhs'].strip() and inv['original_selected_body']==inv['new_selected_body'] and inv['original_selected_body'] in rhs)
 check('complete original prefix and inverse '+inv['old_definition'],rhs.startswith(inv['original_prefix'].strip()) and inv['reconstructed_rhs']==inv['original_rhs'] and inv['new_rhs'].strip()==rhs)
core=sources['P196.Direct196Overflow.BSixFourteenFifteenFourthSelected'];thin=sources['P196.Direct196Overflow.BThirteenNineElevenFourthSelected'];a=api['private_alias'];parent=identity(Path(a['source']['path']),a['source'],'actual377 bound source')
check('exact full private bound API',a['complete_header'] in parent and '`'+a['module'] in core and '`'+a['declaration'] in core and 'private theorem three_seven_seven_fourth_le_thirteen' not in core)
for name,parts in [('growing reverse and full cases',['(reverse : (E+c)/10=f)','Y=6 ∨ Y=7 ∨ Y=8','(emission : Y=(E+1)%10+(16+f)%10)']),('nongrowing physical cases',['(forward : l=E/10)','(reverse : (E+c)/10=1)','(emission : 9=E%10+(E+c)%10)','E=9 ∧ l=0 ∧ c=1']),('width7 and width8 physical boundaries',['adR.2.2.2.2 3 (by omega) (by omega)','rw [E9] at center','have low := low4.trans l0','have far := far4.trans c1','R-4=4']),('core same witness and conditional bound',['have kept := body','r,R,kept','(columnSum d n 3=9 →','R=n ∧ 9≤R ∧ 9≤n'])]:check(name,all(x in core for x in parts))
check('thin whole boundary and projection',all(x in thin for x in ['have oldBoundary := older','⟨body,oldBoundary⟩,selected','s,S,details,_wideS,_growingWidth','⟨canR,headR,roomR,clockR,s,S,details⟩']))
check('thin conditional old l1 corner','(l=1 → columnSum r R 3=9 ∧ c=0 ∧ columnSum d n 3=9 ∧ 9≤n)' in thin)
check('single existing wrapper selector',core.count('BSixFourteenFifteenReturn.previous_six_fourteen_fifteen t n d room can head')==1 and thin.count('BThirteenNineElevenBoundary.previous_thirteen_nine_eleven_boundary\n')==1)
providers=plan['accepted_providers'];pending=plan['pending_parents'];observations=[]
fallbacks=[B/'root96-fifteen-eight-sixteen-sixteen-native-v1/stage/sources',B/'root100-thirteen-nine-eleven-native-v1/stage/sources',B/'root101-six-fourteen-fifteen-native-v1/stage/sources',B/'root101-thirteen-zero-eleven-native-v1/stage/sources',L/'p196-root94-provider-recovery-5c8c105226cc/stage/sources',L/'p196-root94-extra-provider-recovery-5c8c105226cc/stage/sources']
for m,row in providers.items():
 p=Path(row['source']['path']);rel=Path(*m.split('.')).with_suffix('.lean')
 if not p.exists():p=next(q/rel for q in fallbacks if (q/rel).is_file())
 text=identity(p,row['source'],'actual complete provider source '+m);ds=imports(text)
 check('actual provider imports '+m,ds==row['imports']==plan['graph'][m]);observations.append(dict(module=m,path=str(p),source=pin(text.encode()),imports=ds))
for m,row in pending.items():
 text=identity(Path(row['source']['path']),row['source'],'pending complete source '+m);identity(Path(row['audit']['path']),row['audit'],'pending complete audit '+m)
 check('pending actual imports and original label '+m,imports(text)==row['imports']==plan['graph'][m] and row['status']=='SOURCE_ONLY_PARENT_NATIVE_PENDING_AT_FREEZE')
fourth=json.loads((S/'reference/fourth/dependency_plan.json').read_bytes());boundary=json.loads((S/'reference/boundary/dependency_plan.json').read_bytes())
for m,row in fourth['providers'].items():check('literal131 full provider '+m,providers[m]==row)
for m,row in boundary['accepted_providers'].items():check('boundary exact source object imports '+m,all(normal(providers[m][k])==normal(row[k]) for k in ['source','object']) and providers[m]['imports']==row['imports'])
for m,x in plan['additive_parent_acceptances'].items():
 vals={k:json.loads(identity(Path(v['path']),v,'actual additive '+k+' '+m)) for k,v in x.items()};reg=vals['registry'][m];out=vals['outcome'];completion=vals['completion'];row=providers[m]
 check('original actual source object join '+m,all(normal(row[k])==normal(reg[k])==normal(out[k]) for k in ['source','object']))
 check('original actual four gates '+m,out['status']==completion['status']=='SCOPED_RESEARCH_ACCEPTANCE' and out['all_actions']==4 and len(out['actions'])==4 and all(a['status']=='passed' and a['exit_code']==0 for a in out['actions']) and completion['successful_proof_actions']==4)
 check('original imports and axioms '+m,row['imports']==out['imports'] and out['axioms']==reg['axioms'] and all(set(v)<=set(plan['allowed_axioms']) for v in out['axioms'].values()))
check('exact135 plus3 plus2',(len(providers),len(pending),len(plan['targets']),len(plan['graph']))==(135,3,2,140) and set(plan['graph'])==set(providers)|set(pending)|set(plan['targets']) and not(set(providers)&set(pending)))
order=plan['topological_order'];pos={n:i for i,n in enumerate(order)}
check('complete140 topological graph',len(pos)==len(order)==140 and set(order)==set(plan['graph']) and all(d in ['Std','Lean'] or d in pos and pos[d]<pos[n] for n in order for d in plan['graph'][n]))
for module,ctx in plan['contexts'].items():
 reached=set();standard=set()
 def visit(n):
  if n in ['Std','Lean']:standard.add(n);return
  if n in reached:return
  reached.add(n)
  for d in plan['graph'][n]:visit(d)
 visit(module)
 check('minimal actual context '+module,(len(reached&set(providers)),len(reached&set(pending)),len(reached&set(plan['targets'])),len(reached))==(ctx['accepted_provider_count'],ctx['pending_parent_count'],ctx['new_target_count'],ctx['p196_node_count']) and reached==set(ctx['topological_order']) and standard=={'Lean','Std'})
assessments=json.loads((P/'assessments.json').read_bytes())
report=dict(schema='p196.root103.fourth-selected.independent-peer.v1',status='SOURCE_API_PEER_PASS_NATIVE_PENDING' if all(x['passed'] for x in checks) else 'SOURCE_PEER_CHECK_FAILURE',source_author='/root/issue_frontier',reviewer='/root',independence_qualification='Root proposed the fourth9 investigation and contributed the preliminary forward-only E1/f1 observation. Frontier supplied the reverse-carry objection and authored all new Lean proofs; Root independently reviewed their complete statements and source.',source_packet=pin((S/'path_map.json').read_bytes()),plan=pin((S/'dependency_plan.json').read_bytes()),targets=plan['targets'],checks=checks,passed=sum(x['passed'] for x in checks),failed=sum(not x['passed'] for x in checks),assessments=assessments,source_findings=[],interface_notes=['The thin type binds both older predicates to identical outer r/R. Each nested predicate existentially packages its own older witness. The proof projects supplied s/S without a fresh selector, but the public interface does not separately assert equality of unpacked inner witnesses.'],accepted_provider_count=135,pending_parent_count=3,new_target_count=2,graph_count=140,full_theorems=4,predicate_signatures=2,predicate_bodies=2,source_import_edges=sum(sum(d.startswith('P196.') for d in row['imports']) for row in providers.values()),native_actions=0,provider_object_reads=0,provider_replays=0,provider_restorations=0,qualification='Whole source/API review only. Actual Lean elaboration and required gates remain pending. Selected width9 is conditional; no whole3779 exclusion or P196 resolution.')
(P/'report.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n');(P/'provider_source_observations.json').write_text(json.dumps(observations,indent=2,ensure_ascii=False)+'\n');(P/'public_types.json').write_bytes((S/'public_types.json').read_bytes())
print(json.dumps({k:report[k] for k in ['status','passed','failed','source_import_edges']}));print(json.dumps([x for x in checks if not x['passed']],ensure_ascii=False))
