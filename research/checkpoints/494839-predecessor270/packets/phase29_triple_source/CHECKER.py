from pathlib import Path
import copy,json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/phase29_triple';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
PRE='P196.W20ScalarT240.';checks=[]
def ck(n,v):
 checks.append({'name':n,'pass':bool(v)});assert v,n
def txt(p,s):
 q=P/p;q.parent.mkdir(parents=True,exist_ok=True);q.write_text(s);return pin(s)
def save(p,x):return txt(p,json.dumps(x,ensure_ascii=False,indent=2)+'\n')
prior=R/'semantic_pending/phase25_forward/pair_repair';old=json.loads((prior/'COMPLETE_API.json').read_text());native=json.loads((prior/'NATIVE_PROJECTION.json').read_text())
p33=json.loads((R/'semantic_pending/phase33_pair/packet/COMPLETE_API.json').read_text())
sources={}
for s0 in old['whole_sources']+p33['whole_sources']:
 s=copy.deepcopy(s0);m=s['module']
 if m in sources:
  ck(m+' matching retained source',sources[m]['pin']==s['pin']);continue
 s['role']='reference';s['path']='reference/'+m.replace('.','/')+'.lean.txt';s['imports']=re.findall(r'^import (\S+)$',s['source_text'],re.M);sources[m]=s
primary={'Terminal29TripleFutureAlgebra':'23e9ccbed68454472b23cc0a0a93d990f63ee4ec','Terminal29TripleFutureActual':'8d6ff0d4de3c705ebe85b0cf157f2293e4a520dd'}
for n,sha in primary.items():
 q=D/'source/P196/W20ScalarT240'/(n+'.lean');s=q.read_text();ck(n+' frozen source',pin(s)['git_blob']==sha)
 sources[PRE+n]={'module':PRE+n,'namespace':'W20ScalarT240.Terminal29TripleFuture','role':'primary','path':'source/'+(PRE+n).replace('.','/')+'.lean.txt','local_source':str(q),'pin':pin(s),'source_text':s,'imports':re.findall(r'^import (\S+)$',s,re.M)}
whole=list(sources.values());own=[];called=[];prints=[]
for n in primary:
 s=sources[PRE+n];own+=parse(s['source_text'],s['module'],s['path'])[1]
 prints += [{'module':s['module'],'command':m.group(),'qualified_name':s['namespace']+'.'+m.group(1)} for m in re.finditer(r'^#print axioms (\S+)$',s['source_text'],re.M)]
calls={'Spec':['capsB','edgeB','scalarCarry','norm'],'ThirdGraph':['caps_width_three'],'ColumnNormalization':['highCarryAt','highCarryAt_eq','edge_ports'],'ActualPrefixForward':['caps_forward_prefix'],'Terminal76BoundaryAlgebra':['step'],'ExceptionalPrefix':['partialRaw'],'Terminal29PairFutureActual':['caps_phase29_forward_profile'],'Terminal33PairFutureActual':['caps_phase33_pair_profile'],'Terminal33PairFutureAlgebra':['PairProfile']}
for n,ns in calls.items():
 s=sources[PRE+n];ordinary=[x for x in ns if not(n=='Spec' and x=='norm')];called+=parse(s['source_text'],s['module'],s['path'],ordinary)[1]
 if n=='Spec':
  q=copy.deepcopy(next(r for r in old['called_declarations'] if r['module']==PRE+n and r['name']=='norm'));q['source_file']=s['path'];q.setdefault('source_scoped_id',q['module']+':'+q['name']);called.append(q)
for s in whole:
 txt(s['path'],s['source_text']);ck(s['module']+' whole identity',pin(s['source_text'])==s['pin'])
 if s['role']=='primary':
  ck(s['module']+' direct import source texts',all(m in sources for m in s['imports']))
  ck(s['module']+' no holes',not re.search(r'\b(?:sorry|admit)\b|^\s*axiom\s',s['source_text'],re.M))
  ck(s['module']+' no runtime evaluator',not re.search(r'\bnative_decide\b|^#(?:eval|reduce)',s['source_text'],re.M))
for r in own+called:
 s=sources[r['module']]['source_text'];sp=r['span'];k=r['source_scoped_id'];ck(k+' char span',s[sp['char_start']:sp['char_end']]==r['full']);ck(k+' byte span',s.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full']);ck(k+' complete split',r['type']+r['separator']+r['body']==r['full'])
 for f in ['full','type','body']:ck(k+' '+f+' identity',pin(r[f])==r[f+'_pin'])
def rec(n):return next(r for r in own if r['name']==n)
A=sources[PRE+'Terminal29TripleFutureAlgebra']['source_text'];B=sources[PRE+'Terminal29TripleFutureActual']['source_text']
public=['caps_phase29_triple_profile','caps_phase31_cut3_one','caps_phase29_third_relative_cover','caps_phase31_third_cover','caps_phase32_third_cover','caps_phase32_cut2_zero']
for n in public:
 t=rec(n)['type'];ck(n+' original caps/base caller only',all(x in t for x in ['(hc : capsB width rows=true)','(hb : base=0 ∨ base=80 ∨ base=160)']) and all(x not in t for x in ['(hw','(hentry','(hpair','Selection']))
ck('width three internally derived','have hw : 3≤width := caps_width_three width rows hc' in B)
ck('four genuine actual edges',B.count('caps_forward_prefix width rows hc base hb')==4)
for t,k in [(29,3),(30,3),(31,3),(32,2)]:ck('exact source/target depth '+str(t),f'{t} (by decide) 3 (by decide) hw {k} (by decide)' in B)
ck('608 bounded inputs','∀ h : Fin 2, ∀ r : Fin 19, ∀ a b c d : Fin 2' in rec('certificate')['type'])
ck('three exact gate premises',all(x in rec('Gate')['body'] for x in ['(r.val+a.val)/10=h.val','((row31 h r a b).getD 2 0+c.val)/10=1','PairChoice (row33 h r a b c d)']))
ck('cut31 conclusion not extra premise','c=1 ∧' in rec('RowsProfile')['body'] and 'c.val=1' not in rec('Gate')['body'])
ck('four computable predicate instances',sum(r['kind']=='instance' for r in own)==4)
ck('same actual output pair constraint','Terminal33PairFuture.caps_phase33_pair_profile width rows hc base hb' in B)
ck('selected33 branch order retained','⟨_one,u0,v0⟩ | ⟨_five,u1,v0⟩ |' in B and '⟨_three,u0,v1⟩ | ⟨_seven,u1,v1⟩' in B)
for a,t in [('a',29),('b',30),('c',31),('d',32)]:
 ck('distinct actual cut '+a,f'{a}.val=highCarryAt (rows.getD (base+{t}) []) (scalarCarry (base+{t})) 3' in rec('caps_phase29_triple_profile')['type'])
ck('output pair actual cuts retained',all(x in rec('caps_phase29_triple_profile')['type'] for x in ['u.val=highCarryAt (rows.getD (base+33) [])','v.val=highCarryAt (rows.getD (base+35) [])','[10,1+4*u.val+2*v.val]']))
ck('folded normalization aliases','have acut : a.val=highCarryAt' in B and 'have ccut : c.val=highCarryAt' in B)
ck('same actual quotient recurrences','rec29.symm.trans ha.symm' in B and 'rec31.symm.trans cut31' in B)
ck('same actual row33 discharges gate','rw [←q33]\n    exact choice33' in B)
ck('no cross-base or extra selection',all(x not in B for x in ['base+80','base + 80','rows =','Construction','Selection']))
profile_rows=[{'relative_r':2,'a':0,'q31third':9,'q32third':0,'q33second':1},{'relative_r':6,'a':1,'q31third':9,'q32third':0,'q33second':1},{'relative_r':2,'a':1,'q31third':10,'q32third':2,'q33second':3},{'relative_r':7,'a':0,'q31third':10,'q32third':2,'q33second':3},{'relative_r':3,'a':0,'q31third':11,'q32third':4,'q33second':5},{'relative_r':7,'a':1,'q31third':11,'q32third':4,'q33second':5},{'relative_r':3,'a':1,'q31third':12,'q32third':6,'q33second':7},{'relative_r':8,'a':0,'q31third':12,'q32third':6,'q33second':7}]
for r in profile_rows:
 ck('profile input '+str((r['relative_r'],r['a'])),f'(r=10*h+{r["relative_r"]} ∧ a={r["a"]})' in rec('TailProfile')['body'])
 ck('profile output '+str(r['q31third']),f'q31=[8,10,{r["q31third"]}] ∧ q32=[18,1,{r["q32third"]}] ∧ q33=[10,{r["q33second"]}]' in rec('TailProfile')['body'])
ck('eight audit selectors',len(prints)==8)
im=copy.deepcopy(native['complete_import_map']);accepted={r['module']:copy.deepcopy(r) for r in native['accepted_rows']}
for s in whole:im[s['module']]=s['imports']
originals=[('checkpoint268/native/phase29_pair_actual_repair_first',6),('checkpoint269/native/phase33_pair_algebra_first',2),('checkpoint269/native/phase33_pair_actual_first',4)]
for rel,audits in originals:
 p=R/'root_pending'/rel/'RECEIPT.json';j=json.loads(p.read_text());m=j['module'];s=sources[m];ck(m+' accepted process',j['status']=='PASS' and j['exit_code']==0 and j['original_invocations']==1);ck(m+' exact accepted source',j['source_git_blob']==s['pin']['git_blob'] and j['source_sha256']==s['pin']['sha256'] and j['source_bytes']==s['pin']['bytes'])
 o=pin(Path(j['object']).read_bytes());ck(m+' exact original object',o['bytes']==j['object_bytes'] and o['sha256']==j['object_sha256'])
 stdout=(p.parent/'STDOUT.txt').read_text();stderr=(p.parent/'STDERR.txt').read_text();ck(m+' retained stdout',pin(stdout)['sha256']==j['stdout_sha256']);ck(m+' retained stderr',pin(stderr)['sha256']==j['stderr_sha256'])
 lines=[x for x in stdout.splitlines() if ('depends on axioms:' in x or 'does not depend on any axioms' in x)];ck(m+' full clean audits',len(lines)==audits and 'sorryAx' not in stdout and 'error:' not in stdout)
 rp=txt('accepted/'+m.rsplit('.',1)[1]+'/RECEIPT.json',p.read_text());txt('accepted/'+m.rsplit('.',1)[1]+'/STDOUT.txt',stdout);txt('accepted/'+m.rsplit('.',1)[1]+'/STDERR.txt',stderr)
 accepted[m]={'module':m,'source':s['pin'],'object':o,'path':j['object'],'original_result':rp,'qualification':'ROOT_ACCEPTED_FIRST_ORIGINAL','restoration_only':True,'audit_selectors':audits,'receipt_audit_count':j['axiom_prints'],'retained_empty_axiom_line_count':sum('does not depend on any axioms' in x for x in lines)}
order=[];active=set()
def visit(m):
 if m=='Std' or m in order:return
 ck(m+' dependency graph acyclic',m not in active);active.add(m)
 for x in im[m]:visit(x)
 active.remove(m);order.append(m)
for n in primary:visit(PRE+n)
objects=Path(native['objects_root']);selected={}
for m in order:
 if m in {PRE+n for n in primary}:continue
 r=copy.deepcopy(accepted[m]);p=objects/(m.replace('.','/')+'.olean');ck(m+' accepted raw exists',p.is_file());rp=pin(p.read_bytes());ck(m+' exact accepted raw',rp['bytes']==r['object']['bytes'] and rp['sha256']==r['object']['sha256']);r['object']=rp;r['path']=str(p);r['restoration_only']=True;selected[m]=r
subjects=[{'module':PRE+n,'source':sources[PRE+n]['pin'],'path':sources[PRE+n]['local_source'],'status':'NOT_INVOKED'} for n in primary]
full={'schema':'P196_PHASE29_TRIPLE_NATIVE_PROJECTION_V1','status':'SOURCE_ONLY_NOT_INVOKED','scope':{'subjects':2,'pending_imports':0,'accepted_originals':len(selected),'modules':len(order),'audits':len(prints)},'subjects':subjects,'accepted_rows':[selected[m] for m in order if m in selected],'dependency_order':order,'complete_import_map':{m:im[m] for m in order},'prints':prints,'limits':native['limits'],'objects_root':str(objects),'native_owner':'Root','author_native_calls':0,'accepted_source_replays':0,'query_calls':0}
np=save('NATIVE_PROJECTION.json',full)
order=[];visit(PRE+'Terminal29TripleFutureAlgebra');pure=copy.deepcopy(full);pure['subjects']=subjects[:1];pure['accepted_rows']=[selected[m] for m in order if m in selected];pure['dependency_order']=order;pure['complete_import_map']={m:im[m] for m in order};pure['prints']=[p for p in prints if p['module']==PRE+'Terminal29TripleFutureAlgebra'];pure['scope']={'subjects':1,'pending_imports':0,'accepted_originals':len(pure['accepted_rows']),'modules':len(order),'audits':len(pure['prints'])};pn=save('PURE_NATIVE_PROJECTION.json',pure)
counts={'own':len(own),'called':len(called),'whole_sources':len(whole),'prints':len(prints)}
api=save('COMPLETE_API.json',{'schema':'P196_PHASE29_TRIPLE_COMPLETE_API_V1','status':'SOURCE_ONLY_NATIVE_PENDING','own_declarations':own,'called_declarations':called,'whole_sources':whole,'prints':prints,'counts':counts,'qualification':'Complete own and direct called declarations, exact retained whole sources, and accepted import originals are distinct. No finite predicate or source was invoked by the author.'})
si=save('SOURCE_INDEX.json',{'schema':'P196_PHASE29_TRIPLE_SOURCE_INDEX_V1','sources':[{k:v for k,v in s.items() if k!='source_text'} for s in whole]})
contract=save('CONTRACT.json',{'schema':'P196_PHASE29_TRIPLE_CONTRACT_V1','status':'SOURCE_ONLY_NATIVE_PENDING','same_caps_rows_base':True,'bases':[0,80,160],'extra_caller_width_prefix_selection_or_carry':False,'width3':'derived from accepted ThirdGraph.caps_width_three','correlated_profile':profile_rows,'relative_input':'Q29third=10*H29cut2+relative_r','forced_actual_cuts':{'H31cut3':1,'H32cut2':0},'full_q30':'[15,13-9*h,(r+1)%10+(r+a)%10]','physical_edges':[29,30,31,32],'source_depths':[3,3,3,3],'target_depths':[3,3,3,2],'omitted_suffixes':'a,b,c,d are independently supplied from actual H29,H30,H31,H32 at depth3. u/v remain actual H33/H35 at depth2. No two omitted carries are identified.','gate_premises':['actual H29cut2=(r+a)/10','actual H31cut2=1 via the same row31 third and c','actual Q33 pair is one of four accepted phase33 pairs'],'finite_certificate_inputs':608,'old_saved_query_replayed':False,'native_owner':'Root','author_native_calls':0,'query_calls':0})
review=save('REVIEW.json',{'schema':'P196_PHASE29_TRIPLE_AUTHOR_REVIEW_V1','status':'SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','subjects':subjects,'counts':counts,'checks':{'passed':len(checks),'failed':0},'hand_algebra':['Write h=actual H29cut2, r=Q29third and a=actual H29cut3. The same row29 recurrence gives (r+a)/10=h.','The actual Q30third is s=(r+1)%10+(r+a)%10. Its separate inlet b gives Q31third t; under h=0/1 and the same recurrence t is at most14.','Accepted actual H31cut2=1 gives (t+c)/10=1. The actual Q33 accepted pair applied after phase32 leaves exactly t=9/10/11/12 with c=1.','The associated Q32 thirds are0/2/4/6 and Q33 seconds1/3/5/7. The eight relative r/a rows in the contract preserve all actual carry correlations.','The actual Q32 third bound and its separate binary depth3 inlet imply H32cut2=0.','All six public callers retain only original caps/base; width3 and all prefixes/carries are discharged internally from accepted actual suppliers.'],'native_scope':full['scope'],'native_owner':'Root','native_calls':0,'query_calls':0})
comp=save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0,'native_calls':0,'query_calls':0})
generator='from pathlib import Path\nR=Path(__file__).resolve().parent\n'
for n in primary:generator+='p=R/'+repr('source/'+(PRE+n).replace('.','/')+'.lean')+'\np.parent.mkdir(parents=True,exist_ok=True)\np.write_text('+repr(sources[PRE+n]['source_text'])+')\n'
txt('REPRODUCE_SOURCES.py',generator);txt('CHECKER.py',Path(__file__).read_text());txt('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']};idx=save('INDEX.json',{'schema':'P196_PHASE29_TRIPLE_INDEX_V1','files':files})
h=save('HANDOFF.json',{'schema':'P196_PHASE29_TRIPLE_HANDOFF_V1','status':'SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','subjects':subjects,'api':api,'source_index':si,'contract':contract,'review':review,'comparison':comp,'native_projection':np,'pure_native_projection':pn,'index':idx,'counts':dict(counts,files=len(files)),'checks':{'passed':len(checks),'failed':0},'native_scope':full['scope'],'native_owner':'Root','author_native_calls':0,'query_calls':0})
print(json.dumps({'handoff':h,'index':idx,'api':api,'counts':dict(counts,files=len(files)),'checks':len(checks),'scope':full['scope'],'pure_scope':pure['scope']}))
