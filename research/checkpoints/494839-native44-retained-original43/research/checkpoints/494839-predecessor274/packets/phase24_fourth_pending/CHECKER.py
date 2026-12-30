from pathlib import Path
import copy,json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/phase21_selected_future';P=D/'phase24_packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
pre='P196.W20ScalarT240.';module=pre+'Terminal24SelectedFourthAlgebra';checks=[]
def ck(n,v):checks.append({'name':n,'pass':bool(v)});assert v,n
def txt(n,s):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
def save(n,d):return txt(n,json.dumps(d,ensure_ascii=False,indent=2)+'\n')
src=D/'source/P196/W20ScalarT240/Terminal24SelectedFourthAlgebra.lean';s=src.read_text()
subjects=[(module,src,None,'primary'),
 (pre+'Terminal21SelectedFutureAlgebra',D/'source/P196/W20ScalarT240/Terminal21SelectedFutureAlgebra.lean',['FutureProfile','profile_cut23','profile_cut24'],'reference'),
 (pre+'Terminal25TripleFutureAlgebra',R/'semantic_pending/phase25_forward/source/P196/W20ScalarT240/Terminal25TripleFutureAlgebra.lean',['Entry','entry_third_cover'],'reference'),
 (pre+'Terminal76BoundaryAlgebra',R/'semantic_pending/phase17_low_fourth_codegen_repair/packet/reference/P196/W20ScalarT240/Terminal76BoundaryAlgebra.lean.txt',['step'],'reference')]
own=[];called=[];whole=[];texts={}
for mod,path,wanted,role in subjects:
 text=path.read_text();rel=('source/' if role=='primary' else 'reference/')+mod.replace('.','/')+'.lean.txt';texts[mod]=text;records=parse(text,mod,rel,wanted)[1]
 if role=='primary':own+=records
 else:called+=records
 whole.append({'module':mod,'path':rel,'pin':pin(text),'source_text':text,'role':role});txt(rel,text)
ck('accepted selected21 source unchanged',pin(texts[pre+'Terminal21SelectedFutureAlgebra'])['git_blob']=='468c4849dd1f22198d7c87e247f997b0f3a97540')
ck('accepted phase25 source unchanged',pin(texts[pre+'Terminal25TripleFutureAlgebra'])['git_blob']=='a4fbf8957717cf7137dec20516bf7100c63d0fe4')
for r in own+called:
 text=texts[r['module']];sp=r['span'];n=r['module']+':'+r['name'];ck(n+' char span',text[sp['char_start']:sp['char_end']]==r['full']);ck(n+' byte span',text.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full']);ck(n+' full partition',r['type']+r['separator']+r['body']==r['full'])
 for f in ['full','type','body']:ck(n+' '+f,pin(r[f])==r[f+'_pin'])
records={r['name']:r for r in own}
ck('only accepted selected21 and25 imports',re.findall(r'^import (\S+)$',s,re.M)==[pre+'Terminal21SelectedFutureAlgebra',pre+'Terminal25TripleFutureAlgebra'])
ck('no untrusted oracle or new finite decision',not re.search(r'\b(?:decide|native_decide|sorry|admit|unsafe)\b|^\s*axiom\s',s,re.M))
ck('step24 uses its moving crop', '((step 24 [14,3,9+9*c.val,v] a).take 3).getD 2 0' in records['step24_third']['type'])
ck('phase24 equation retains exact fourth inlet','(cut : (v.val+a24.val)/10=d24.val)' in records['selected_phase24_link']['type'])
ck('phase24 forward relation retains the three-prefix extension','(edge24 : r25=((step 24 (q24++[v.val]) a24.val).take 3).getD 2 0)' in records['selected_phase24_link']['type'])
ck('phase25 and29 Entry remains unchanged premise','(entry : Terminal25TripleFuture.Entry r25 a25 t29 u29)' in records['selected_phase24_link']['type'])
ck('exact cross-phase coefficient equality','v+9=r+9*d' in records['LinkProfile']['body'])
ck('high24 implies high23 only','(d=1 → c=1)' in records['LinkProfile']['body'])
ck('carry bounds explicit','(c23 d24 : Fin 2)' in records['selected_phase24_link']['type'] and '(v : Fin 19) (a24 : Fin 2)' in records['selected_phase24_link']['type'])
ck('phase29 carry iff preserves both sides','(u=1 ↔ v=1 ∨ v=5 ∨ v=10 ∨ v=14)' in records['link_phase29_carry']['type'] and '(u=0 ↔ v=2 ∨ v=6 ∨ v=7 ∨ v=11 ∨ v=15 ∨ v=16)' in records['link_phase29_carry']['type'])
ck('phase25 variable at r11 stays unforced','v=2' not in records['link_phase25_carry']['type'] and 'v=11' not in records['link_phase25_carry']['type'])
ck('high fourth selects only actual earlier two arms','(r21=13 ∧ e21=0) ∨ r21=17' in records['selected_high_fourth_entry']['type'])
old=json.loads((D/'packet/NATIVE_PROJECTION.json').read_text());accepted=copy.deepcopy(old['accepted_rows']);objects=R/'root_pending/checkpoint235/native/objects'
for label,mod,folder,count in [('selected21',pre+'Terminal21SelectedFutureAlgebra','checkpoint274/native/selected21_future_algebra_first',5),('phase25',pre+'Terminal25TripleFutureAlgebra','checkpoint269/native/phase25_triple_algebra_first',3)]:
 native=R/'root_pending'/folder;rt=(native/'RECEIPT.json').read_text();receipt=json.loads(rt);out=(native/'STDOUT.txt').read_text();rp=txt('accepted/'+label+'/RECEIPT.json',rt);op=txt('accepted/'+label+'/STDOUT.txt',out);txt('accepted/'+label+'/STDERR.txt',(native/'STDERR.txt').read_text())
 ck(label+' sole source pass',receipt['status']=='PASS' and receipt['exit_code']==0 and receipt['original_invocations']==1 and receipt['source_git_blob']==pin(texts[mod])['git_blob'])
 ck(label+' all clean printed audits',len(re.findall(r"^'.*?' (?:depends on axioms:|does not depend on any axioms)",out,re.M))==count and 'sorryAx' not in out)
 raw=Path(receipt['object']);rawpin=pin(raw.read_bytes());ck(label+' accepted raw',rawpin['bytes']==receipt['object_bytes'] and rawpin['sha256']==receipt['object_sha256'])
 accepted.append({'module':mod,'source':pin(texts[mod]),'object':rawpin,'path':str(raw),'read_only':True,'restoration_only':True,'qualification':'ROOT_EXACT_FIRST_ORIGINAL_PASS_RESTORE_ONLY','receipt':rp,'stdout':op,'source_invocations':1,'observed_clean_prints':count,'historical_receipt_axiom_prints':receipt['axiom_prints']})
for r in accepted:
 path=objects/(r['module'].replace('.','/')+'.olean');ck(r['module']+' raw present',path.is_file());pp=pin(path.read_bytes());ck(r['module']+' exact raw',pp['bytes']==r['object']['bytes'] and pp['sha256']==r['object']['sha256']);r['path']=str(path);r['restoration_only']=True
ck('eleven accepted originals',len(accepted)==11)
prints=[{'module':module,'command':'#print axioms '+n,'qualified_name':'W20ScalarT240.Terminal24SelectedFourth.'+n} for n in re.findall(r'^#print axioms (\S+)$',s,re.M)];ck('seven exact new audits',len(prints)==7)
scope={'subjects':1,'pending_imports':0,'accepted_originals':11,'modules':12,'audits':7};graph=copy.deepcopy(old['complete_import_map']);graph[pre+'Terminal25TripleFutureAlgebra']=[pre+'Terminal76BoundaryAlgebra'];graph[module]=[pre+'Terminal21SelectedFutureAlgebra',pre+'Terminal25TripleFutureAlgebra']
np=save('NATIVE_PROJECTION.json',{'schema':'P196_SELECTED24_FOURTH_NATIVE_V1','status':'SOURCE_ONLY_NOT_INVOKED_ALL_IMPORTS_ACCEPTED','scope':scope,'subjects':[{'module':module,'source':pin(s),'path':str(src)}],'accepted_rows':accepted,'dependency_order':old['dependency_order']+[pre+'Terminal25TripleFutureAlgebra',module],'complete_import_map':graph,'prints':prints,'limits':old['limits'],'objects_root':str(objects),'native_owner':'Root','author_native_calls':0,'query_calls':0,'accepted_source_replays':0})
counts={'own':len(own),'direct_called':len(called),'whole_sources':len(whole),'prints':len(prints)}
api=save('COMPLETE_API.json',{'schema':'P196_SELECTED24_FOURTH_DIRECT_API_V1','own':own,'called':called,'whole_sources':whole,'prints':prints,'counts':counts,'transitive_imports':'The eleven exact accepted originals and complete import graph are bound in NATIVE_PROJECTION; this records all direct source/called declarations.'})
review=save('REVIEW.json',{'status':'SOURCE_INTERFACE_CLOSED_FIRST_NATIVE_PENDING','source':pin(s),'scope':scope,'counts':counts,'checks':{'passed':len(checks),'failed':0},'mathematics':{'link':'v24+9=r25+9*H24cut3','low_fourth':[1,2,5,6,7],'high_fourth':[10,11,14,15,16],'high_requires':'H23cut3=1, hence (r21,e21)=(13,0) or (17,1)','H29cut2_one':[1,5,10,14],'H29cut2_zero':[2,6,7,11,15,16],'H25cut3_zero':[1,7,10,16],'H25cut3_one':[5,6,14,15],'H25cut3_unfixed':[2,11]},'contract_qualification':'The SAME phase24 primitive edge and adjacent high-carry recurrence remain explicit pure premises, and an actual adapter must discharge both on its own rows. c23,d24,a24 are distinct actual ports. The existing phase25 Entry includes the correlated Q29 second and carry; no new global value exclusion is asserted.','proof_method':'Two closed c23 branches for the exact step24 coefficient, small scalar quotient bounds, and projections of accepted Entry/FutureProfile. No diagnostic, query, original replay, or author compiler call.','native_owner':'Root','author_native_calls':0,'query_calls':0})
comparison=save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0});txt('CHECKER.py',Path(__file__).read_text());txt('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text());files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']};index=save('INDEX.json',{'files':files});handoff=save('HANDOFF.json',{'status':'SOURCE_INTERFACE_CLOSED_FIRST_NATIVE_PENDING','source':pin(s),'index':index,'api':api,'native_projection':np,'review':review,'comparison':comparison,'scope':scope,'counts':dict(counts,files=len(files)),'checks':{'passed':len(checks),'failed':0},'native_owner':'Root','author_native_calls':0,'query_calls':0});print(json.dumps({'source':pin(s),'handoff':handoff,'index':index,'api':api,'native_projection':np,'scope':scope,'checks':len(checks),'counts':counts}))
