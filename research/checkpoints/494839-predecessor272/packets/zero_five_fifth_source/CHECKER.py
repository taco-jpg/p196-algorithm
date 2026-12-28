from pathlib import Path
from collections import Counter
import copy,json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/phase11_zero_five_fifth';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
checks=[]
def ck(n,v):checks.append({'name':n,'pass':bool(v)});assert v,n
def txt(n,s):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
def save(n,j):return txt(n,json.dumps(j,ensure_ascii=False,indent=2)+'\n')
pre='P196.W20ScalarT240.';module=pre+'Terminal11ZeroFiveFifthAlgebra';source_path=D/'source/P196/W20ScalarT240/Terminal11ZeroFiveFifthAlgebra.lean';source=source_path.read_text()
ck('frozen source',pin(source)['git_blob']=='7a483ec5bbf839d9ebc5078ad4404ac330d9d119')
oldapi=json.loads((R/'semantic_pending/phase13_low_fourth/packet/COMPLETE_API.json').read_text());boundary=copy.deepcopy(next(s for s in oldapi['whole_sources'] if s['module']==pre+'Terminal76BoundaryAlgebra'));boundary['path']='reference/'+boundary['module'].replace('.','/')+'.lean.txt'
ck('accepted Boundary source',boundary['pin']['git_blob']=='3ad6a9a970c2d1efa4d80bacff92ecf5b22bf661')
whole=[{'module':module,'path':'source/'+module.replace('.','/')+'.lean.txt','pin':pin(source),'source_text':source},boundary]
for s in whole:txt(s['path'],s['source_text']);ck(s['module']+' source',pin(s['source_text'])==s['pin'])
own=parse(source,module,whole[0]['path'])[1];called=parse(boundary['source_text'],boundary['module'],boundary['path'],['step'])[1];by={s['module']:s for s in whole}
for r in own+called:
 s=by[r['module']]['source_text'];sp=r['span'];k=r['module']+':'+r['name'];ck(k+' source',pin(s)==r['source']);ck(k+' chars',s[sp['char_start']:sp['char_end']]==r['full']);ck(k+' bytes',s.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full']);ck(k+' inverse',r['type']+r['separator']+r['body']==r['full'])
 for f in ['full','type','body']:ck(k+' '+f,pin(r[f])==r[f+'_pin'])
def rec(n):return next(r for r in own if r['name']==n)
ck('only accepted Boundary import',re.findall(r'^import (\S+)$',source,re.M)==[boundary['module']]);ck('offset order',rec('offset')['body'].strip()=='[0,2,7].getD j.val 0')
ck('initial row11','(step 11 [1,7,5*k.val,10*(1-k.val)+offset j,y.val] a.val).take 5' in rec('row12')['body'])
for dst,phase,inlet,args in [(13,12,'b','k j y a'),(14,13,'c','k j y a b'),(15,14,'d','k j y a b c')]:ck('same row/crop '+str(dst),f'(step {phase} (row{dst-1} {args}) {inlet}.val).take 4' in rec('row'+str(dst))['body'])
ct=rec('certificate')['type'];ck('four public premise names',re.findall(r'^    \(([A-Za-z][A-Za-z0-9_]*) :',ct,re.M)==['cut11','third13','cut13','target15'])
for n,t in [('cut11','(cut11 : (y.val+a.val)/10=(if j.val=1 then 1 else 0))'),('third13','(third13 : (row13 k j y a b).getD 2 0=(if j.val=0 then 1 else 6))'),('cut13','(cut13 : ((row13 k j y a b).getD 3 0+c.val)/10=(if j.val=0 then 1 else 0))')]:ck(n+' exact',t in ct)
ck('full target rows',all('row15 k j y a b c d=[8,11,6,'+str(v)+']' in ct for v in [10,11]))
for k in [0,1]:
 for j in [0,1,2]:
  n=f'gate{k}{j}';r=rec(n);ck(n+' closed304 statement',f'∀ y : Fin 19, ∀ a b c d : Fin 2, Gate {k} {j} y a b c d' in r['type']);ck(n+' kernel proof',r['body'].strip()=='by\n  decide +kernel');ck(n+' application',f'exact {n} y a b c d cut11 third13 cut13 target15' in rec('certificate')['body'])
ck('two computable instances',sum(r['kind']=='instance' for r in own)==2);ck('dispatcher has no broad arithmetic','omega' not in rec('certificate')['body'])
profile=rec('Profile')['body'];ck('four GOOD full row13',profile.count('q13=[8,6,6,8]')==4);ck('one BAD full row13',profile.count('q13=[8,6,6,4]')==1)
ck('GOOD row14/15',profile.count('q14=[17,12,12,16+c]')==4 and profile.count('q15=[8,11,6,10+c]')==4);ck('GOOD H14cut3',profile.count('(q14.getD 3 0+d)/10=1')==4);ck('BAD H14cut3',profile.count('(q14.getD 3 0+d)/10=0')==1)
ck('BAD full scalar correlation','j=2 ∧ ((k=0 ∧ (y=4 ∨ y=9) ∧ a=0) ∨ (k=1 ∧ y=4 ∧ a=1))' in profile);ck('BAD b/c zero','b=0 ∧ c=0 ∧ q12=[3,14,1+9*k,14,9]' in profile);ck('BAD rows13..15','q13=[8,6,6,4] ∧ q14=[17,12,12,8] ∧ q15=[8,11,6,11]' in profile)
ck('d free',not re.search(r'\bd\s*=',profile));ck('b free in GOOD',profile.count('b=')==1)
good=[{'j':1,'offset':2,'y':'11','a':'k','q12':'[3,14,1+9*k,5,3]'}, {'j':1,'offset':2,'y':'15+k','a':'1-k','q12':'[3,14,1+9*k,5,12]'}, {'j':2,'offset':7,'y':'1','a':'k','q12':'[3,14,1+9*k,14,3]'}, {'j':2,'offset':7,'y':'5+k','a':'1-k','q12':'[3,14,1+9*k,14,12]'}]
for r in good:ck('GOOD '+str((r['j'],r['y'])),f"j={r['j']} ∧ y={r['y']} ∧ a={r['a']} ∧ q12={r['q12']}" in profile)
ck('no holes or external evaluator',not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s|^#(?:eval|reduce)',source,re.M));ck('pure scope','capsB' not in source)
prints=[{'module':module,'command':m.group(),'qualified_name':'W20ScalarT240.Terminal11ZeroFiveFifth.'+m.group(1)} for m in re.finditer(r'^#print axioms (\S+)$',source,re.M)];ck('three exact audits',[x['qualified_name'].split('.')[-1] for x in prints]==['certificate','profile_offset_nonzero','profile_thirteen_fourth'])
saved_dir=R/'root_pending/checkpoint272/research';saved_text=(saved_dir/'phase11_zero_five_fifth_result.json').read_text();saved_script=(saved_dir/'phase11_zero_five_fifth_once.py').read_text();saved=json.loads(saved_text)
ck('exact saved result',pin(saved_text)['git_blob']=='bacb852c4a2784f970ef929787f60742e30bfaf2');ck('exact saved script',pin(saved_script)['sha256']==saved['script_sha256']);ck('saved counts',saved['evaluated']==1824 and saved['survivor_count']==70 and len(saved['survivors'])==70);ck('saved Spec',saved['source_spec_sha256']=='5acaf55a5f369a594c7594851a02f483745dbf44b42d623e5e60b36f582c2424')
groups=Counter((s['u'],s['rows']['13'][3],s['H14cut3']) for s in saved['survivors']);ck('saved record grouping only',groups=={(2,8,1):32,(7,8,1):32,(7,4,0):6})
saved_pin=txt('evidence/SAVED_RESULT.json',saved_text);script_pin=txt('evidence/SAVED_SCRIPT.py',saved_script);projection=save('evidence/SAVED_RECORD_PROJECTION.json',{'method':'Read stored fields only; no step function or candidate loop is run.','saved_result':saved_pin,'saved_script':script_pin,'groups':[{'offset':k[0],'Q13fourth':k[1],'H14cut3':k[2],'records':v} for k,v in sorted(groups.items())],'good_records':64,'bad_records':6,'new_candidate_evaluations':0,'query_replays':0})
old=json.loads((R/'semantic_pending/phase13_low_fourth/packet/NATIVE_PROJECTION.json').read_text());im=copy.deepcopy(old['complete_import_map']);im[module]=[boundary['module']];rows={r['module']:copy.deepcopy(r) for r in old['accepted_rows']};order=[]
def visit(m):
 if m=='Std' or m in order:return
 for x in im[m]:visit(x)
 order.append(m)
visit(module);objects=Path(old['objects_root']);accepted=[]
for m in order:
 if m==module:continue
 r=rows[m];p=objects/(m.replace('.','/')+'.olean');obj=pin(p.read_bytes());ck(m+' accepted raw',obj['bytes']==r['object']['bytes'] and obj['sha256']==r['object']['sha256']);r['object']=obj;r['path']=str(p);r['restoration_only']=True;accepted.append(r)
scope={'subjects':1,'pending_imports':0,'accepted_originals':len(accepted),'modules':len(order),'audits':len(prints)};ck('minimal scope',scope=={'subjects':1,'pending_imports':0,'accepted_originals':6,'modules':7,'audits':3});subject={'module':module,'source':pin(source),'path':str(source_path),'status':'NOT_INVOKED'}
np=save('NATIVE_PROJECTION.json',{'schema':'P196_ZERO_FIVE_FIFTH_PURE_NATIVE_V1','status':'SOURCE_ONLY_NOT_INVOKED','scope':scope,'subjects':[subject],'accepted_rows':accepted,'dependency_order':order,'complete_import_map':{m:im[m] for m in order},'prints':prints,'limits':old['limits'],'objects_root':str(objects),'native_owner':'Root','author_native_calls':0,'query_calls':0})
counts={'own':len(own),'called':len(called),'whole_sources':len(whole),'prints':len(prints)};api=save('COMPLETE_API.json',{'schema':'P196_ZERO_FIVE_FIFTH_COMPLETE_API_V1','own':own,'called':called,'whole_sources':whole,'prints':prints,'counts':counts})
review=save('REVIEW.json',{'status':'PURE_SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','subject':subject,'counts':counts,'checks':{'passed':len(checks),'failed':0},'good_rows':good,'good_common':{'q13':'[8,6,6,8]','q14':'[17,12,12,16+c]','q15':'[8,11,6,10+c]','H14cut3':1,'b':'free binary','d':'free binary'},'bad':{'j':2,'choices':'(k0,y4-or9,a0) or(k1,y4,a1)','b':0,'c':0,'d':'free binary','q12':'[3,14,1+9*k,14,9]','q13':'[8,6,6,4]','q14':'[17,12,12,8]','q15':'[8,11,6,11]','H14cut3':0},'hand_review':['The initial prefix is exactly[1,7,5*k,10*(1-k)+offset(j),y], with offsets0,2,7. The first gate is the genuine H11cut4; no later suffix is reused as a.','The four inlets remain a,b,c,d at11/12 depth5 and13/14 depth4. Crops5,4,4,4 preserve the moving phase12 alignment.','For j1/2, Q12first4=[3,14,1+9*k,5-or14]. GOOD last coefficients3/12 both give Q13fourth8 for either b. The first/second y/a alternatives retain the exact last coefficient.','Q13[8,6,6,8] gives Q14fourth16+c and Q15fourth10+c; either d is allowed and H14cut3=1. BAD lastQ12=9,b0,c0 gives Q13fourth4,Q14fourth8,Q15fourth11,H14cut3=0.','The public certificate keeps only the requested four gates. It does not add an independent Q13pair premise. Both j0 families are excluded by the same implication.','Six closed304-input kernel lemmas separate the arithmetic workload. The saved diagnostic is evidence only, never a Lean premise. Its70 records were grouped read-only without evaluating any new candidate.','Root owns the actual wrapper and later BAD elimination. BAD is retained explicitly; no pending Frontier obstruction is assumed.'],'saved_result':saved_pin,'saved_record_projection':projection,'native_owner':'Root','actual_wrapper_owner':'Root','native_calls':0,'query_calls':0,'finite_predicate_evaluations_by_author':0,'saved_record_rows_read':70,'accepted_source_replays':0})
comp=save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0});txt('CHECKER.py',Path(__file__).read_text());txt('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and str(p.relative_to(P)) not in ['INDEX.json','HANDOFF.json']};idx=save('INDEX.json',{'schema':'P196_ZERO_FIVE_FIFTH_PURE_INDEX_V1','files':files});h=save('HANDOFF.json',{'status':'PURE_SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','subject':subject,'api':api,'review':review,'comparison':comp,'native_projection':np,'index':idx,'scope':scope,'counts':dict(counts,files=len(files)),'checks':{'passed':len(checks),'failed':0},'native_owner':'Root','author_native_calls':0,'query_calls':0})
print(json.dumps({'source':pin(source),'handoff':h,'index':idx,'api':api,'native':np,'scope':scope,'checks':len(checks)}))
