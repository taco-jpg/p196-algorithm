from pathlib import Path
import json,re,sys
R=Path('/workspace/scratch/494839441414')
D=R/'semantic_pending/phase13_high_thirteen_transport'
P=D/'actual_packet'
P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
pre='P196.W20ScalarT240.'
module=pre+'Terminal13HighThirteenEarlyActual'
checks=[]
def ck(n,v):
 checks.append({'name':n,'pass':bool(v)})
 assert v,n
def txt(n,s):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
def save(n,d):return txt(n,json.dumps(d,ensure_ascii=False,indent=2)+'\n')
base='source/P196/W20ScalarT240/'
items=[
 ('Terminal13HighThirteenEarlyActual',str(D/base/'Terminal13HighThirteenEarlyActual.lean'),None),
 ('Terminal13HighThirteenTransportAlgebra',str(D/base/'Terminal13HighThirteenTransportAlgebra.lean'),['row14','row15','row16','row17','EarlyProfile','early_certificate']),
 ('Terminal13LowFifthActual','root_pending/checkpoint273/'+base+'Terminal13LowFifthActual.lean',['caps_phase13_low_fifth_profile']),
 ('Terminal13LowFifthAlgebra','frontier_pending/phase13_low_fifth/'+base+'Terminal13LowFifthAlgebra.lean',['Profile']),
 ('Terminal11LowWidthBoundary','runtime_pending/low11_width_boundary/type_successor/'+base+'Terminal11LowWidthBoundary.lean',['caps_low11_width_six']),
 ('ActualPrefixForward','semantic_pending/root_cp274_actual_peer/packet/reference/P196/W20ScalarT240/ActualPrefixForward.lean.txt',['caps_forward_prefix']),
 ('ColumnNormalization','semantic_pending/root_cp274_actual_peer/packet/reference/P196/W20ScalarT240/ColumnNormalization.lean.txt',['highCarryAt','highCarryAt_eq','edge_ports']),
 ('Terminal76BoundaryAlgebra','semantic_pending/phase17_low_fourth_codegen_repair/packet/reference/P196/W20ScalarT240/Terminal76BoundaryAlgebra.lean.txt',['step']),
 ('Spec','semantic_pending/root_cp274_actual_peer/packet/reference/P196/W20ScalarT240/Spec.lean.txt',['scalarCarry','capsB'])]
own=[];called=[];whole=[];texts={}
for name,path,wanted in items:
 mod=pre+name;s=(R/path).read_text();rel=('source/' if wanted is None else 'reference/')+mod.replace('.','/')+'.lean.txt'
 txt(rel,s);texts[mod]=s;whole.append({'module':mod,'path':rel,'pin':pin(s),'source_text':s,'role':'primary' if wanted is None else 'reference'})
 records=parse(s,mod,rel,wanted)[1]
 (own if wanted is None else called).extend(records)
 for r in records:
  sp=r['span'];n=r['source_scoped_id'];ck(n+' char span',s[sp['char_start']:sp['char_end']]==r['full']);ck(n+' byte span',s.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full']);ck(n+' partition',r['type']+r['separator']+r['body']==r['full'])
  for f in ['full','type','body']:ck(n+' '+f,pin(r[f])==r[f+'_pin'])
s=texts[module];rs={r['name']:r for r in own}
ck('frozen Actual source',pin(s)['git_blob']=='42e5d5670a440c4bb2bec1ab09d2fdc348e78233')
ck('exact accepted PURE source',pin(texts[pre+'Terminal13HighThirteenTransportAlgebra'])['git_blob']=='8d6fe8cd2060521e44dad25f7b5e2d19fc31b3c2')
ck('exact accepted prior Actual',pin(texts[pre+'Terminal13LowFifthActual'])['git_blob']=='bda84d64cd03d9e469a49e417d0c238fc33fa0f3')
ck('exact accepted width provider',pin(texts[pre+'Terminal11LowWidthBoundary'])['git_blob']=='338399767f1a04b115ff4c686cbb4239481da5eb')
imports=re.findall(r'^import (\S+)$',s,re.M)
ck('three direct imports',imports==[pre+'Terminal13HighThirteenTransportAlgebra',pre+'Terminal13LowFifthActual',pre+'Terminal11LowWidthBoundary'])
public=rs['caps_low11_thirteen_phase17_prefix']['type']
ck('same original caps assumption','(hc : capsB width rows=true)' in public)
ck('same three actual bases','(hb : base=0 ∨ base=80 ∨ base=160)' in public)
ck('only original low11 and fifth13 caller predicates','(hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])' in public and '(hthirteen : (rows.getD (base+13) []).getD 4 0=13)' in public)
ck('no public width or carry gate','(hw :' not in public and 'highCarryAt' not in public)
ck('accepted width derived internally','have hw := Terminal11LowWidthBoundary.caps_low11_width_six' in s)
ck('all prior actual-profile existential fields retained','⟨k,v,a5,b5,c5,d5,e4,_kc,vv,a5cut,_b5cut,c5cut,d5cut,_e4cut,q13five,profile⟩' in s)
ck('prior fifth value joined to same actual coefficient','have v13 : v.val=13 := vv.trans hthirteen' in s)
ck('cut5 zeros are projected from accepted Profile','(hv : v=13) : a=0 ∧ c=0 ∧ d=0' in rs['thirteen_profile_cuts']['type'])
for phase,eq in [(13,'a5cut.symm.trans zeros.1'),(15,'c5cut.symm.trans zeros.2.1'),(16,'d5cut.symm.trans zeros.2.2')]:
 ck('phase'+str(phase)+' actual zero cut5','have h'+str(phase)+'zero : highCarryAt (rows.getD (base+'+str(phase)+') []) (scalarCarry (base+'+str(phase)+')) 5=0' in s and eq in s)
ck('new sixth is copied from the same actual Q13','let z := (rows.getD (base+13) []).getD 5 0' in s)
ck('source6 bounded by the original edge coefficient bound','have zb : z≤18 := ports13.2.2.1 z' in s)
for phase,out in [(13,6),(14,6),(15,6),(16,5)]:
 ck('actual forward'+str(phase)+' exact crop',str(phase)+' (by decide) 6 (by decide) hw '+str(out)+' (by decide)' in s)
for phase,name in [(13,'acut'),(15,'ccut'),(16,'dcut')]:
 ck('typed phase'+str(phase)+' cut6 normalization','(scalarCarry (base+'+str(phase)+')) 6 :=' in s and 'rw [←'+name+'] at rec'+str(phase) in s)
ck('moving phase16 output prefix5','(rows.getD (base+17) []).take 5=row17 Z a b c d' in s)
ck('three exact gates passed to accepted certificate','early_certificate Z a b c d cut13 cut15 cut16' in s)
ck('same output equality composed with certificate','exact q17.trans result.2.2.2.2.1' in s)
ck('no alternate semantic or proof oracle',not re.search(r'\b(?:native_decide|sorry|admit|unsafe|Classical|Selection)\b|^\s*axiom\s',s,re.M))
prints=re.findall(r'^#print axioms (\S+)$',s,re.M);ck('one exact actual audit',prints==['caps_low11_thirteen_phase17_prefix'])

direct=[]
for name,folder,n in [
 ('Terminal13HighThirteenTransportAlgebra','checkpoint275/native/high13_thirteen_transport_algebra_first',5),
 ('Terminal13LowFifthActual','checkpoint273/native/low13_fifth_actual_first',2),
 ('Terminal11LowWidthBoundary','checkpoint275/native/low11_width_boundary_first',4)]:
 mod=pre+name;nd=R/'root_pending'/folder;rt=(nd/'RECEIPT.json').read_text();rec=json.loads(rt);out=(nd/'STDOUT.txt').read_text();err=(nd/'STDERR.txt').read_text();source=(nd/'SOURCE.lean.txt').read_text()
 ck(name+' accepted original exact source',rec['status']=='PASS' and rec['exit_code']==0 and rec['original_invocations']==1 and rec['source_git_blob']==pin(texts[mod])['git_blob'] and source==texts[mod])
 ck(name+' exact stdout',pin(out)['sha256']==rec['stdout_sha256'])
 ck(name+' exact stderr',pin(err)['sha256']==rec['stderr_sha256'])
 observed=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",out,re.M)
 ck(name+' every audit clean',len(observed)==n and 'sorryAx' not in out)
 obj=Path(rec['object']);ob=pin(obj.read_bytes());ck(name+' exact accepted raw',ob['bytes']==rec['object_bytes'] and ob['sha256']==rec['object_sha256'])
 rp=txt('accepted/'+name+'/RECEIPT.json',rt);op=txt('accepted/'+name+'/STDOUT.txt',out)
 direct.append({'module':mod,'source':pin(texts[mod]),'object':ob,'path':str(obj),'status':'ACCEPTED_ORIGINAL_RESTORE_ONLY','observed_clean_audits':n,'historical_receipt_axiom_prints':rec['axiom_prints'],'receipt':rp,'stdout':op,'source_replay':False})
boundary=save('NATIVE_BOUNDARY.json',{'status':'ACTUAL_NOT_INVOKED_ALL_DIRECT_IMPORTS_ACCEPTED','subject':{'module':module,'source':pin(s),'path':str(D/base/'Terminal13HighThirteenEarlyActual.lean')},'direct_imports':direct,'prints':[{'command':'#print axioms '+p,'qualified_name':'W20ScalarT240.Terminal13HighThirteenTransport.'+p} for p in prints],'objects_root':str(R/'root_pending/checkpoint235/native/objects'),'native_owner':'Root','scope_qualification':'One new actual module; the three exact direct original imports are bound here. Their established transitive cones are reused from Root235. This compact packet does not claim a fresh full transitive inventory.','author_native_calls':0,'query_calls':0})
counts={'own':len(own),'called':len(called),'whole_sources':len(whole),'prints':len(prints)}
api=save('COMPLETE_API.json',{'own':own,'called':called,'whole_sources':whole,'prints':prints,'counts':counts,'coverage':'Every new declaration and every direct project proof/definition called in the Actual body is retained, with complete exact source bodies and type/body partitions.'})
review=save('REVIEW.json',{'status':'AUTHOR_ACTUAL_SOURCE_CALLER_INTERFACE_CLOSED_FIRST_NATIVE_PENDING','source':pin(s),'counts':counts,'checks':{'passed':len(checks),'failed':0},'findings':['The public caller retains precisely the original capsB, one base in0/80/160, the low11 triple, and the actual Q13 fifth coefficient13. It adds no width or carry gate.','Width>=6 is derived from the accepted low11 scalar boundary338399. The source coefficient z is copied from actual Q13.getD5 and bounded by the identical edge ports.','The seven existential variables and nine conjuncts of bda84 remain aligned: k,v,a5,b5,c5,d5,e4 are not identified with the new cut6 bits. The unique v13 arm supplies cut13/5=cut15/5=cut16/5=0.','The four actual forward calls preserve one width/rows/caps/base throughout. Phases13,14,15 retain six coefficients; moving16 crops6 to5.','Typed highCarryAt aliases normalize the true13/15/16 cut6 inlets before the adjacent cut5 recurrences. The phase14 cut6 inlet remains independent and unrestricted.','The accepted PURE early_certificate fixes the exact literal output; the final equality composes with the same physical Q17 prefix. No future phase17/21/24 premise is imported.'],'native_boundary':boundary,'author_native_calls':0,'query_calls':0,'native_owner':'Root'})
comparison=save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0})
txt('CHECKER.py',Path(__file__).read_text());txt('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']}
index=save('INDEX.json',{'files':files})
handoff=save('HANDOFF.json',{'status':'AUTHOR_ACTUAL_SOURCE_CALLER_INTERFACE_CLOSED_FIRST_NATIVE_PENDING','source':pin(s),'index':index,'api':api,'native_boundary':boundary,'review':review,'comparison':comparison,'counts':dict(counts,files=len(files)+2),'checks':{'passed':len(checks),'failed':0},'native_owner':'Root','author_native_calls':0,'query_calls':0})
print(json.dumps({'source':pin(s),'handoff':handoff,'index':index,'api':api,'native_boundary':boundary,'counts':counts,'checks':len(checks)}))
