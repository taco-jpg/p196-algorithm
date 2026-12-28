from pathlib import Path
import copy,json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/phase21_selected_future';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
pre='P196.W20ScalarT240.';module=pre+'Terminal21SelectedFutureAlgebra';checks=[]
def ck(n,v):
 checks.append({'name':n,'pass':bool(v)});assert v,n
def txt(n,s):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
def save(n,d):return txt(n,json.dumps(d,ensure_ascii=False,indent=2)+'\n')
src=D/'source/P196/W20ScalarT240/Terminal21SelectedFutureAlgebra.lean';s=src.read_text()
sources=[(module,src,None,'primary'),
 (pre+'Terminal17LowFourthProjection',R/'semantic_pending/phase17_low_fourth_projection/source/P196/W20ScalarT240/Terminal17LowFourthProjection.lean',['SelectedHighProfile'],'reference'),
 (pre+'Terminal21TripleFutureAlgebra',R/'root_pending/checkpoint267/source/P196/W20ScalarT240/Terminal21TripleFutureAlgebra.lean',['Entry','RowsProfile'],'reference'),
 (pre+'Terminal76BoundaryAlgebra',R/'semantic_pending/phase17_low_fourth_codegen_repair/packet/reference/P196/W20ScalarT240/Terminal76BoundaryAlgebra.lean.txt',['step'],'reference')]
own=[];called=[];whole=[];texts={}
for mod,path,wanted,role in sources:
 text=path.read_text();rel=('source/' if role=='primary' else 'reference/')+mod.replace('.','/')+'.lean.txt';texts[mod]=text
 records=parse(text,mod,rel,wanted)[1]
 if role=='primary':own+=records
 else:called+=records
 whole.append({'module':mod,'path':rel,'pin':pin(text),'source_text':text,'role':role});txt(rel,text)
ck('exact accepted SelectedHighProfile supplier',pin(texts[pre+'Terminal17LowFourthProjection'])['git_blob']=='7e1ea3cb0c1242bcaa88bff17b4b66fb0f018651')
ck('exact accepted RowsProfile supplier',pin(texts[pre+'Terminal21TripleFutureAlgebra'])['git_blob']=='c57f5767a76cd06e4c8b9b7337bf634e102bea85')
for r in own+called:
 text=texts[r['module']];sp=r['span'];n=r['module']+':'+r['name']
 ck(n+' character span',text[sp['char_start']:sp['char_end']]==r['full'])
 ck(n+' byte span',text.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full'])
 ck(n+' complete partition',r['type']+r['separator']+r['body']==r['full'])
 for f in ['full','type','body']:ck(n+' '+f,pin(r[f])==r[f+'_pin'])
records={r['name']:r for r in own}
ck('only accepted projection import',re.findall(r'^import (\S+)$',s,re.M)==[pre+'Terminal17LowFourthProjection'])
ck('no untrusted proof oracle',not re.search(r'\b(?:decide|native_decide|sorry|admit|unsafe)\b|^\s*axiom\s',s,re.M))
ck('five separate tiny step22 identities',sum(n.startswith('step22_') for n in records)==5)
ck('distinct actual inlet parameters', '(w a c19 e21 b22 C c23 d24 : Nat)' in records['selected_future']['type'])
ck('same primitive edge premise', '(edge22 : q23=(step 22 q22 b22).take 3)' in records['selected_future']['type'])
ck('binary incoming19 retained explicitly','(hc19 : c19≤1)' in records['selected_future']['type'])
ck('binary inward22 retained explicitly','(hb22 : b22≤1)' in records['selected_future']['type'])
ck('inward21 bounded from accepted Entry','rcases rows.2.1 with p | p | p | p | p | p' in records['selected_future']['body'])
ck('future cut23 equivalence exact','c=1 ↔ ((r=13 ∧ e=0) ∨ r=17)' in records['profile_cut23']['type'])
ck('future cut24 implication not overstrong','(hc : c=0) : d=0' in records['profile_cut24']['type'])
ck('free b22 preserved','b22=0' not in records['selected_future']['type'] and 'b22=1' not in records['selected_future']['type'])
expected=[(11,0,2,4,0,9,0),(13,0,6,8,1,18,None),(13,1,7,9,0,9,0),(17,1,15,8,1,18,None),(18,0,16,9,0,9,0)]
profile=records['FutureProfile']['body']
for i,(r,e,t22,t23,c,t24,d) in enumerate(expected):
 ck('literal row arm '+str(i),all(t in profile for t in [f'r={r} ∧ e={e} ∧ c={c}',f'q22=[18,11,{t22}]',f'q23=[16,11,{t23}]',f'q24=[14,3,{t24}]']))
ck('all five arms retain Q25 pair',profile.count('q25=[8,12]')==5)
old=json.loads((R/'semantic_pending/phase17_low_fourth_projection/packet/NATIVE_PROJECTION.json').read_text());accepted=copy.deepcopy(old['accepted_rows'])
objects=R/'root_pending/checkpoint235/native/objects';native=R/'root_pending/checkpoint273/native/low17_fourth_projection_first'
receipt_text=(native/'RECEIPT.json').read_text();receipt=json.loads(receipt_text);out=(native/'STDOUT.txt').read_text()
rp=txt('accepted/projection/RECEIPT.json',receipt_text);op=txt('accepted/projection/STDOUT.txt',out);txt('accepted/projection/STDERR.txt',(native/'STDERR.txt').read_text())
ck('accepted projection original',receipt['status']=='PASS' and receipt['exit_code']==0 and receipt['original_invocations']==1 and receipt['source_git_blob']=='7e1ea3cb0c1242bcaa88bff17b4b66fb0f018651')
ck('accepted projection clean audits',receipt['axiom_prints']==4 and 'sorryAx' not in out)
raw=Path(receipt['object']);rawpin=pin(raw.read_bytes());ck('accepted projection exact raw',rawpin['bytes']==receipt['object_bytes'] and rawpin['sha256']==receipt['object_sha256'])
accepted.append({'module':pre+'Terminal17LowFourthProjection','source':pin(texts[pre+'Terminal17LowFourthProjection']),'object':rawpin,'path':str(raw),'read_only':True,'restoration_only':True,'qualification':'ROOT_FIRST_ORIGINAL_PASS_RESTORE_ONLY','receipt':rp,'stdout':op,'source_invocations':1})
for r in accepted:
 path=objects/(r['module'].replace('.','/')+'.olean');ck(r['module']+' object available',path.is_file());pp=pin(path.read_bytes());ck(r['module']+' exact raw',pp['bytes']==r['object']['bytes'] and pp['sha256']==r['object']['sha256']);r['path']=str(path);r['restoration_only']=True
ck('nine accepted imports',len(accepted)==9)
prints=[{'module':module,'command':'#print axioms '+n,'qualified_name':'W20ScalarT240.Terminal21SelectedFuture.'+n} for n in re.findall(r'^#print axioms (\S+)$',s,re.M)]
ck('five exact new audits',len(prints)==5)
scope={'subjects':1,'pending_imports':0,'accepted_originals':9,'modules':10,'audits':5};graph=copy.deepcopy(old['complete_import_map']);graph[module]=[pre+'Terminal17LowFourthProjection']
np=save('NATIVE_PROJECTION.json',{'schema':'P196_SELECTED21_FUTURE_NATIVE_V1','status':'SOURCE_ONLY_NOT_INVOKED_ALL_IMPORTS_ACCEPTED','scope':scope,'subjects':[{'module':module,'source':pin(s),'path':str(src)}],'accepted_rows':accepted,'dependency_order':old['dependency_order']+[module],'complete_import_map':graph,'prints':prints,'limits':old['limits'],'objects_root':str(objects),'native_owner':'Root','author_native_calls':0,'query_calls':0,'accepted_source_replays':0})
counts={'own':len(own),'direct_called':len(called),'whole_sources':len(whole),'prints':len(prints)}
api=save('COMPLETE_API.json',{'schema':'P196_SELECTED21_FUTURE_COMPLETE_DIRECT_API_V1','own':own,'called':called,'whole_sources':whole,'prints':prints,'counts':counts,'transitive_imports':'The exact nine accepted originals are bound separately in NATIVE_PROJECTION; this is the complete direct source/called API.'})
review=save('REVIEW.json',{'status':'SOURCE_INTERFACE_CLOSED_FIRST_NATIVE_PENDING','source':pin(s),'counts':counts,'scope':scope,'checks':{'passed':len(checks),'failed':0},'rows':expected,'row_columns':['r21','H21cut3','Q22third','Q23third','H23cut3','Q24third','H24cut3_or_unrestricted'],'mathematics':'SelectedHighProfile excludes the accepted Entry r21=15 case. Five phase22 scalar identities distinguish the remaining accepted middle-row alternatives. H23cut3=1 exactly at (r21,e21)=(13,0) or (17,1); H23cut3=0 forces H24cut3=0. All five cases retain Q25.take2=[8,12].','scope_qualification':'No new Q25 third or Q29 second exclusion follows here. The phase22 edge remains an explicit primitive row relation for a same-caps actual adapter to discharge. No equality between distinct actual inlets is assumed.','proof_method':'Disjunction projection of accepted predicates, ten explicit bit-zero/bit-one rfl identities, and bounded arithmetic. No new diagnostic, finite query, or accepted-source recompilation.','native_owner':'Root','author_native_calls':0,'query_calls':0})
comparison=save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0});txt('CHECKER.py',Path(__file__).read_text());txt('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']}
index=save('INDEX.json',{'files':files});handoff=save('HANDOFF.json',{'status':'SOURCE_INTERFACE_CLOSED_FIRST_NATIVE_PENDING','source':pin(s),'index':index,'api':api,'native_projection':np,'review':review,'comparison':comparison,'scope':scope,'counts':dict(counts,files=len(files)),'checks':{'passed':len(checks),'failed':0},'native_owner':'Root','author_native_calls':0,'query_calls':0})
print(json.dumps({'source':pin(s),'handoff':handoff,'index':index,'api':api,'native_projection':np,'scope':scope,'checks':len(checks),'counts':counts}))
