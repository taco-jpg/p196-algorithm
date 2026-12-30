from pathlib import Path
import json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/phase13_high_twelve_future';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
pre='P196.W20ScalarT240.';base='source/P196/W20ScalarT240/';module=pre+'Terminal13HighTwelveFuture';checks=[]
def ck(n,v):checks.append({'name':n,'pass':bool(v)});assert v,n
def txt(n,s):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
def save(n,d):return txt(n,json.dumps(d,ensure_ascii=False,indent=2)+'\n')
items=[
 ('Terminal13HighTwelveFuture',str(D/base/'Terminal13HighTwelveFuture.lean'),None),
 ('Terminal13LowFifthEight','root_pending/checkpoint276/'+base+'Terminal13LowFifthEight.lean',['caps_low11_high13_twelve']),
 ('Terminal13LowFifthActual','root_pending/checkpoint273/'+base+'Terminal13LowFifthActual.lean',['caps_phase13_low_fifth_profile']),
 ('Terminal13LowFifthAlgebra','frontier_pending/phase13_low_fifth/'+base+'Terminal13LowFifthAlgebra.lean',['Profile']),
 ('Terminal11LowWidthBoundary','runtime_pending/low11_width_boundary/type_successor/'+base+'Terminal11LowWidthBoundary.lean',['caps_low11_width_six']),
 ('Terminal13LowFifthFuture','root_pending/checkpoint273/'+base+'Terminal13LowFifthFuture.lean',['caps_low11_high13_selected']),
 ('Terminal17LowFourthProjection','semantic_pending/phase17_low_fourth_projection/'+base+'Terminal17LowFourthProjection.lean',['SelectedHighProfile']),
 ('Terminal21SelectedFutureActual','root_pending/checkpoint274/'+base+'Terminal21SelectedFutureActual.lean',['ActualSelectedFuture','caps_low11_high13_future']),
 ('Terminal21SelectedFutureAlgebra','semantic_pending/phase21_selected_future/'+base+'Terminal21SelectedFutureAlgebra.lean',['FutureProfile']),
 ('ColumnNormalization','semantic_pending/root_cp274_actual_peer/packet/reference/P196/W20ScalarT240/ColumnNormalization.lean.txt',['highCarryAt']),
 ('Spec','semantic_pending/root_cp274_actual_peer/packet/reference/P196/W20ScalarT240/Spec.lean.txt',['scalarCarry','capsB'])]
own=[];called=[];whole=[];texts={}
for name,path,wanted in items:
 mod=pre+name;s=(R/path).read_text();rel=('source/' if wanted is None else 'reference/')+mod.replace('.','/')+'.lean.txt';txt(rel,s);texts[mod]=s;whole.append({'module':mod,'path':rel,'pin':pin(s),'source_text':s,'role':'primary' if wanted is None else 'reference'})
 records=parse(s,mod,rel,wanted)[1];(own if wanted is None else called).extend(records)
 for r in records:
  sp=r['span'];n=r['source_scoped_id'];ck(n+' char span',s[sp['char_start']:sp['char_end']]==r['full']);ck(n+' byte span',s.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full']);ck(n+' partition',r['type']+r['separator']+r['body']==r['full'])
  for f in ['full','type','body']:ck(n+' '+f,pin(r[f])==r[f+'_pin'])
s=texts[module];rs={r['name']:r for r in own}
ck('current frozen source',pin(s)['git_blob']=='f7627787e861bf89092ccfd30cf06af5aa3b291e')
for name,git in [('Terminal13LowFifthEight','e7f44aedd2799e3f0bc48d9ac9d7be4116710482'),('Terminal13LowFifthActual','bda84d64cd03d9e469a49e417d0c238fc33fa0f3'),('Terminal13LowFifthFuture','7f662a9f9d01b677754c828ad22c02bca7bef002'),('Terminal21SelectedFutureActual','0695b955eac33244528cc3f1a86fb8af63844b63')]:ck(name+' exact accepted supplier',pin(texts[pre+name])['git_blob']==git)
ck('only two accepted direct imports',re.findall(r'^import (\S+)$',s,re.M)==[pre+'Terminal13LowFifthEight',pre+'Terminal21SelectedFutureActual'])
ck('no new finite classification or primitive edge traversal','decide +kernel' not in s and 'caps_forward_prefix' not in s and 'highCarryAt_eq' not in s)
ck('no untrusted proof escape',not re.search(r'\b(?:native_decide|sorry|admit|unsafe)\b|^\s*axiom\s',s,re.M))
ck('full old13 Profile only projected at fifth12','(hv : v=12) : q17=[10,7,8,11]' in rs['profile_twelve_seventeen']['type'])
ck('phase13 physical fifth12 from accepted final composition','Terminal13LowFifthEight.caps_low11_high13_twelve' in rs['caps_low11_high13_phase17_eleven']['body'])
ck('same actual coefficient equated to old Fin19 value','profile (vv.trans value12)' in rs['caps_low11_high13_phase17_eleven']['body'])
ck('cut19 exact zero is common to the two retained selected arms','c=0 ∧' in rs['TwelveSelectedProfile']['body'])
ck('both17 carry cases remain','(a=0 ∧ e=0' in rs['TwelveSelectedProfile']['body'] and '(a=1 ∧ q18=' in rs['TwelveSelectedProfile']['body'])
ck('second selected arm keeps cut21 unforced','(a=1 ∧ q18=[1,15,17,3]' in rs['TwelveSelectedProfile']['body'])
ck('third selected arm rejected only by actual fourth11','(hw : w=11)' in rs['selected_eleven']['type'])
ck('first future retains q21third11 cut21zero cut23zero cut24zero','(r=11 ∧ e=0 ∧ c=0 ∧ d=0' in rs['TwelveFutureProfile']['body'])
ck('middle future retains q21third13 cut21zero cut23one','(r=13 ∧ e=0 ∧ c=1 ∧' in rs['TwelveFutureProfile']['body'])
ck('middle future leaves cut24 free','(r=13 ∧ e=0 ∧ c=1 ∧\n    q22=' in rs['TwelveFutureProfile']['body'])
ck('last future retains q21third13 cut21one cut23zero cut24zero','(r=13 ∧ e=1 ∧ c=0 ∧ d=0' in rs['TwelveFutureProfile']['body'])
ck('future restriction uses only accepted five-profile plus two-cover','(future : Terminal21SelectedFuture.FutureProfile' in rs['future_two']['type'] and '(cover : r=11 ∨ r=13)' in rs['future_two']['type'])
for name in ['caps_low11_high13_phase17_eleven','caps_low11_high13_selected_twelve','caps_low11_high13_cut19_zero','caps_low11_high13_third_two_cover','caps_low11_high13_three_futures']:
 ty=rs[name]['type'];ck(name+' same original caps/base','(hc : capsB width rows=true)' in ty and '(hb : base=0 ∨ base=80 ∨ base=160)' in ty);ck(name+' same low11 and high13 caller','(hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])' in ty and '(scalarCarry (base+13)) 4=1)' in ty);ck(name+' no public width premise','(hw :' not in ty)
ck('independent later carry depths preserved','(scalarCarry (base+19)) 4)' in rs['caps_low11_high13_selected_twelve']['type'] and '(scalarCarry (base+21)) 3)' in rs['caps_low11_high13_selected_twelve']['type'])
ck('final actual future binds every retained row','((rows.getD (base+22) []).take 3) ((rows.getD (base+23) []).take 3)' in rs['caps_low11_high13_three_futures']['type'] and '((rows.getD (base+24) []).take 3) ((rows.getD (base+25) []).take 2)' in rs['caps_low11_high13_three_futures']['type'])
prints=re.findall(r'^#print axioms (\S+)$',s,re.M);ck('five exact actual audit selectors',len(prints)==5)
direct=[]
for name,folder,n in [('Terminal13LowFifthEight','checkpoint276/native/phase13_eight_cover_first',3),('Terminal21SelectedFutureActual','checkpoint274/native/selected21_future_actual_first',1)]:
 nd=R/'root_pending'/folder;rt=(nd/'RECEIPT.json').read_text();rec=json.loads(rt);out=(nd/'STDOUT.txt').read_text();err=(nd/'STDERR.txt').read_text();mod=pre+name
 ck(name+' exact accepted original',rec['status']=='PASS' and rec['exit_code']==0 and rec['original_invocations']==1 and rec['source_git_blob']==pin(texts[mod])['git_blob'] and (nd/'SOURCE.lean.txt').read_text()==texts[mod])
 ck(name+' original log identities',pin(out)['sha256']==rec['stdout_sha256'] and pin(err)['sha256']==rec['stderr_sha256'])
 ck(name+' all exact audits clean',len(re.findall(r"^'.*?' (?:depends on axioms:|does not depend on any axioms)",out,re.M))==n and 'sorryAx' not in out)
 raw=pin(Path(rec['object']).read_bytes());ck(name+' exact raw',raw['bytes']==rec['object_bytes'] and raw['sha256']==rec['object_sha256'])
 rp=txt('accepted/'+name+'/RECEIPT.json',rt);op=txt('accepted/'+name+'/STDOUT.txt',out)
 direct.append({'module':mod,'source':pin(texts[mod]),'object':raw,'path':rec['object'],'receipt':rp,'stdout':op,'status':'ACCEPTED_ORIGINAL_RESTORE_ONLY','observed_clean_audits':n})
boundary=save('NATIVE_BOUNDARY.json',{'status':'ACTUAL_NOT_INVOKED_ALL_DIRECT_IMPORTS_ACCEPTED','subject':{'module':module,'source':pin(s),'path':str(D/base/'Terminal13HighTwelveFuture.lean')},'direct_imports':direct,'prints':[{'command':'#print axioms '+p,'qualified_name':'W20ScalarT240.Terminal13HighTwelveFuture.'+p} for p in prints],'native_owner':'Root','objects_root':str(R/'root_pending/checkpoint235/native/objects'),'scope_qualification':'One new source, two exact accepted direct imports. Established transitive cones are reused from Root235; this compact boundary does not claim a new full transitive inventory.','author_native_calls':0,'query_calls':0})
counts={'own':len(own),'called':len(called),'whole_sources':len(whole),'prints':len(prints)}
api=save('COMPLETE_API.json',{'own':own,'called':called,'whole_sources':whole,'prints':prints,'counts':counts,'coverage':'Complete current source and all direct project proof/definition calls. Exact older profiles are projected only; no new finite classifier is introduced.'})
review=save('REVIEW.json',{'status':'AUTHOR_ACTUAL_SOURCE_INTERFACE_CLOSED_FIRST_NATIVE_PENDING','source':pin(s),'counts':counts,'checks':{'passed':len(checks),'failed':0},'findings':['The original low11/high13 caller now gets exact Q13 fifth12 from accepted final Eight. Accepted bda84 Profile therefore fixes actual Q17take4=[10,7,8,11]. Width is derived internally from the same caps.','Actual Q17 fourth11 discards only the third SelectedHighProfile arm. The first two retain separate H17cut4 and H21cut3, and both force H19cut4zero. All Q18..Q21 prefixes remain literal and from the identical row list.','The resulting Q21third11or13 discards only the final two accepted FutureProfile arms. The retained21..25 cases are(11,0,0,0),(13,0,1,free),(13,1,0,0), ordered as Q21third/H21cut3/H23cut3/H24cut3. The middle H24cut3 remains unrestricted.','Every public endpoint preserves original caps/base/k11/low11/H13cut4one without adding a width or deeper-carry premise. No primitive edge traversal, finite enumeration, or new head hypothesis is performed.'],'native_boundary':boundary,'author_native_calls':0,'query_calls':0,'native_owner':'Root'})
comparison=save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0});txt('CHECKER.py',Path(__file__).read_text());txt('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text());files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']};index=save('INDEX.json',{'files':files});handoff=save('HANDOFF.json',{'status':'AUTHOR_ACTUAL_SOURCE_INTERFACE_CLOSED_FIRST_NATIVE_PENDING','source':pin(s),'index':index,'api':api,'native_boundary':boundary,'review':review,'comparison':comparison,'counts':dict(counts,files=len(files)+2),'checks':{'passed':len(checks),'failed':0},'native_owner':'Root','author_native_calls':0,'query_calls':0});print(json.dumps({'source':pin(s),'handoff':handoff,'index':index,'api':api,'native_boundary':boundary,'checks':len(checks),'counts':counts}))
