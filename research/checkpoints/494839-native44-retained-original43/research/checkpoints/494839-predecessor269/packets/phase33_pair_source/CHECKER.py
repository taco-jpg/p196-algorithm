from pathlib import Path
import copy,json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/phase33_pair';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
PRE='P196.W20ScalarT240.';checks=[]
def ck(n,v):
 checks.append({'name':n,'pass':bool(v)});assert v,n
def txt(p,s):
 q=P/p;q.parent.mkdir(parents=True,exist_ok=True);q.write_text(s);return pin(s)
def save(p,x):return txt(p,json.dumps(x,ensure_ascii=False,indent=2)+'\n')
prior=R/'semantic_pending/phase25_forward/pair_repair';old=json.loads((prior/'COMPLETE_API.json').read_text());native=json.loads((prior/'NATIVE_PROJECTION.json').read_text());oldby={s['module']:s for s in old['whole_sources']}
refs=['Spec','ExceptionalPrefix','HeadDomains','OuterHead','ActualPrefixForward','ColumnNormalization','Terminal76BoundaryAlgebra','ExceptionalHead','Tail'];sources={}
for n in refs:
 s=copy.deepcopy(oldby[PRE+n]);s['role']='reference';s['path']='reference/'+s['module'].replace('.','/')+'.lean.txt';sources[s['module']]=s
primary={'Terminal33PairFutureAlgebra':'a315632efdb0f9ac79119202ff7eea7f8f771b65','Terminal33PairFutureActual':'936457475a0c1455c4308b821d84a752472e71aa'}
for n,sha in primary.items():
 p=D/'source/P196/W20ScalarT240'/(n+'.lean');s=p.read_text();ck(n+' frozen source',pin(s)['git_blob']==sha)
 sources[PRE+n]={'module':PRE+n,'namespace':'W20ScalarT240.Terminal33PairFuture','role':'primary','path':'source/'+(PRE+n).replace('.','/')+'.lean.txt','local_source':str(p),'pin':pin(s),'source_text':s,'imports':re.findall(r'^import (\S+)$',s,re.M)}
whole=list(sources.values());own=[];called=[];prints=[]
for n in primary:
 s=sources[PRE+n];own+=parse(s['source_text'],s['module'],s['path'])[1];prints += [{'module':s['module'],'command':m.group(),'qualified_name':s['namespace']+'.'+m.group(1)} for m in re.finditer(r'^#print axioms (\S+)$',s['source_text'],re.M)]
calls={'Spec':['capsB','edgeB','scalarCarry','norm','leftRow','cut'],'OuterHead':['headDigit'],'ExceptionalHead':['caps_head_bulk_except45','caps_width_two'],'ColumnNormalization':['highCarryAt','edge_ports'],'ActualPrefixForward':['caps_forward_prefix'],'Terminal76BoundaryAlgebra':['step'],'ExceptionalPrefix':['partialRaw']}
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
A=sources[PRE+'Terminal33PairFutureAlgebra']['source_text'];B=sources[PRE+'Terminal33PairFutureActual']['source_text']
for n in ['caps_phase33_pair_profile','caps_phase33_second_formula','caps_phase35_second_formula','caps_phase33_second_cover']:
 t=rec(n)['type'];ck(n+' original caps/base caller only',all(x in t for x in ['(hc : capsB width rows=true)','(hb : base=0 ∨ base=80 ∨ base=160)']) and all(x not in t for x in ['(hw','(hentry','(hpair','Selection']))
cases=[[1,0,0],[5,1,0],[3,0,1],[7,1,1]]
ck('four exact correlated cases',all(f'(v={v} ∧ a={a} ∧ c={c})' in rec('PairProfile')['body'] for v,a,c in cases) and rec('PairProfile')['body'].count(' ∨')==3)
ck('304 bounded finite inputs','∀ v : Fin 19, ∀ a b c d : Fin 2' in rec('certificate')['type'])
ck('all three actual future heads required',all(x in rec('Gate')['body'] for x in ['headDigit (row34 v a)=1','headDigit (row36 v a b c)=13','headDigit (row37 v a b c d)=12']))
ck('independent computable instances',sum(r['kind']=='instance' for r in own)==3)
ck('width internally derived','have hw : 2≤width := caps_width_two width rows hc' in B)
ck('four actual edges',B.count('caps_forward_prefix width rows hc base hb')==4)
for t,k in [(33,2),(34,2),(35,2),(36,1)]:ck('exact physical depth'+str(t),f'{t} (by decide) 2 (by decide) hw {k} (by decide)' in B)
ck('same actual33 and35 carry cuts','a.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 2' in rec('caps_phase33_pair_profile')['type'] and 'c.val=highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 2' in rec('caps_phase33_pair_profile')['type'])
ck('four independently supplied omitted suffixes',all(f'⟨{a},{a}a,e{t}⟩' in B for a,t in [('a',33),('b',34),('c',35),('d',36)]))
ck('real head37 cropped only after step36','(step 36 (row36 v a b c) d.val).take 1' in A)
ck('no cross-base identification',all(x not in B for x in ['base+80','base + 80','rows =','Construction']))
ck('six exact audit selectors',len(prints)==6)
im=copy.deepcopy(native['complete_import_map']);accepted={r['module']:copy.deepcopy(r) for r in native['accepted_rows']}
for s in whole:im[s['module']]=s['imports']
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
full={'schema':'P196_PHASE33_PAIR_NATIVE_PROJECTION_V1','status':'SOURCE_ONLY_NOT_INVOKED','scope':{'subjects':2,'pending_imports':0,'accepted_originals':len(selected),'modules':len(order),'audits':len(prints)},'subjects':subjects,'accepted_rows':[selected[m] for m in order if m in selected],'dependency_order':order,'complete_import_map':{m:im[m] for m in order},'prints':prints,'limits':native['limits'],'objects_root':str(objects),'native_owner':'Root','author_native_calls':0,'accepted_source_replays':0,'query_calls':0}
np=save('NATIVE_PROJECTION.json',full)
order=[];visit(PRE+'Terminal33PairFutureAlgebra');pure=copy.deepcopy(full);pure['subjects']=subjects[:1];pure['accepted_rows']=[selected[m] for m in order if m in selected];pure['dependency_order']=order;pure['complete_import_map']={m:im[m] for m in order};pure['prints']=[p for p in prints if p['module']==PRE+'Terminal33PairFutureAlgebra'];pure['scope']={'subjects':1,'pending_imports':0,'accepted_originals':len(pure['accepted_rows']),'modules':len(order),'audits':len(pure['prints'])};pn=save('PURE_NATIVE_PROJECTION.json',pure)
counts={'own':len(own),'called':len(called),'whole_sources':len(whole),'prints':len(prints)}
api=save('COMPLETE_API.json',{'schema':'P196_PHASE33_PAIR_COMPLETE_API_V1','status':'SOURCE_ONLY_NATIVE_PENDING','own_declarations':own,'called_declarations':called,'whole_sources':whole,'prints':prints,'counts':counts,'qualification':'Every own and direct called declaration is complete, including computable instances. Whole direct supplier texts are retained; the full native graph is separately bound to accepted originals.'})
si=save('SOURCE_INDEX.json',{'schema':'P196_PHASE33_PAIR_SOURCE_INDEX_V1','sources':[{k:v for k,v in s.items() if k!='source_text'} for s in whole]})
contract=save('CONTRACT.json',{'schema':'P196_PHASE33_PAIR_CONTRACT_V1','status':'SOURCE_ONLY_NATIVE_PENDING','same_caps_rows_base':True,'bases':[0,80,160],'extra_caller_width_prefix_selection_or_carry':False,'width2':'derived from accepted caps_width_two','case_columns':['Q33second','H33cut2','H35cut2'],'cases':cases,'actual_future':{'Q33take2':'[10,1+4*a+2*c]','Q34take2':'[1,3+9*a+4*c]','Q35take2':'[6,4+4*c]','Q36take2':'[13,8+9*c]'},'physical_edges':[33,34,35,36],'source_depths':[2,2,2,2],'target_depths':[2,2,2,1],'omitted_suffixes':'All four a/b/c/d come separately from the identical actual rows. The public pair retains a=H33cut2 and c=H35cut2; b/d remain genuine intermediate bits.','finite_certificate_inputs':304,'no_prior_query_replay':True,'native_owner':'Root','author_native_calls':0,'query_calls':0})
review=save('REVIEW.json',{'schema':'P196_PHASE33_PAIR_AUTHOR_REVIEW_V1','status':'SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','subjects':subjects,'counts':counts,'checks':{'passed':len(checks),'failed':0},'hand_algebra':['Head34=1 forces v+a<=9; its second is x=(v+1)%10+v+a.','Phase34 second is y=x%10+1+floor((x+b)/10). Head36=13 forces y+c<=9, so Q36second=2*y+c.','The moving phase36 required head12 forces that second to8 or17; hence (y,c)=(4,0) or(8,1).','The first pair yields x3/12 and v/a1/0 or5/1; the second yields x7/16 and v/a3/0 or7/1.','Every actual head is independently discharged by ExceptionalHead; no phase25 research result is a premise.'],'native_scope':full['scope'],'native_owner':'Root','native_calls':0,'query_calls':0})
comp=save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0,'native_calls':0,'query_calls':0})
generator='from pathlib import Path\nR=Path(__file__).resolve().parent\n'
for n in primary:generator+='p=R/'+repr('source/'+(PRE+n).replace('.','/')+'.lean')+'\np.parent.mkdir(parents=True,exist_ok=True)\np.write_text('+repr(sources[PRE+n]['source_text'])+')\n'
txt('REPRODUCE_SOURCES.py',generator);txt('CHECKER.py',Path(__file__).read_text());txt('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']};idx=save('INDEX.json',{'schema':'P196_PHASE33_PAIR_INDEX_V1','files':files})
h=save('HANDOFF.json',{'schema':'P196_PHASE33_PAIR_HANDOFF_V1','status':'SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','subjects':subjects,'api':api,'source_index':si,'contract':contract,'review':review,'comparison':comp,'native_projection':np,'pure_native_projection':pn,'index':idx,'counts':dict(counts,files=len(files)),'checks':{'passed':len(checks),'failed':0},'native_scope':full['scope'],'native_owner':'Root','author_native_calls':0,'query_calls':0})
print(json.dumps({'handoff':h,'index':idx,'api':api,'counts':dict(counts,files=len(files)),'checks':len(checks),'scope':full['scope'],'pure_scope':pure['scope']}))
