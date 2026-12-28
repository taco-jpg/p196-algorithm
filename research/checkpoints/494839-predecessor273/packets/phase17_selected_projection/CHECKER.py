from pathlib import Path
import copy,json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/phase17_low_fourth_projection';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
pre='P196.W20ScalarT240.';module=pre+'Terminal17LowFourthProjection';checks=[]
def ck(n,v):checks.append({'name':n,'pass':bool(v)});assert v,n
def txt(n,s):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
def save(n,d):return txt(n,json.dumps(d,ensure_ascii=False,indent=2)+'\n')
src=D/'source/P196/W20ScalarT240/Terminal17LowFourthProjection.lean';s=src.read_text();supplier=R/'semantic_pending/phase17_low_fourth_codegen_repair/source/P196/W20ScalarT240/Terminal17LowFourthAlgebra.lean';ss=supplier.read_text()
ck('frozen projection source',pin(s)['git_blob']=='7e1ea3cb0c1242bcaa88bff17b4b66fb0f018651')
ck('accepted exact supplier',pin(ss)['git_blob']=='9e86fb03c3976a4150349fad67a384d2f5ed3dc7')
own=parse(s,module,'source/'+module.replace('.','/')+'.lean.txt')[1];called=parse(ss,pre+'Terminal17LowFourthAlgebra','reference/'+(pre+'Terminal17LowFourthAlgebra').replace('.','/')+'.lean.txt',['Profile'])[1]
whole=[{'module':module,'path':'source/'+module.replace('.','/')+'.lean.txt','pin':pin(s),'source_text':s,'role':'primary'},{'module':pre+'Terminal17LowFourthAlgebra','path':'reference/'+(pre+'Terminal17LowFourthAlgebra').replace('.','/')+'.lean.txt','pin':pin(ss),'source_text':ss,'role':'reference'}]
for q in whole:txt(q['path'],q['source_text'])
for r in own+called:
 text=s if r['module']==module else ss;sp=r['span'];n=r['module']+':'+r['name'];ck(n+' character span',text[sp['char_start']:sp['char_end']]==r['full']);ck(n+' byte span',text.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full']);ck(n+' complete partition',r['type']+r['separator']+r['body']==r['full'])
 for f in ['full','type','body']:ck(n+' '+f,pin(r[f])==r[f+'_pin'])
ck('only accepted algebra import',re.findall(r'^import (\S+)$',s,re.M)==[pre+'Terminal17LowFourthAlgebra'])
ck('no new finite decision',not re.search(r'\b(?:decide|native_decide|sorry|admit)\b|^\s*axiom\s',s,re.M))
ck('fourteen-field caller not strengthened',all('(profile : Profile k w a b c d e q18 q19 q20 q21)' in r['type'] for r in own if r['kind']=='theorem'))
ck('selected rows retain full matching outputs',all(t in s for t in ['q18=[1,15,17,2]','q19=[6,7,14,10]','q20=[12,15,9,1]','q21=[9,5,11]','q18=[1,15,17,3]','q21=[9,5,13]','q18=[1,15,17,5]','q20=[12,15,9,7+c]','q21=[9,5,17+c]']))
records={r['name']:r for r in own}
ck('finite four-value cover keeps c bound','(hc : c≤1)' in records['profile_high_third_cover']['type'])
ck('ne15 requires no c bound','(hc :' not in records['profile_high_third_ne_fifteen']['type'])
ck('ne15 no row or carry equality invented','profile_high_third_exact' in records['profile_high_third_ne_fifteen']['body'])
old=json.loads((R/'semantic_pending/phase17_low_fourth_codegen_repair/packet/NATIVE_PROJECTION.json').read_text())
accepted=copy.deepcopy(old['accepted_rows']);objects=R/'root_pending/checkpoint235/native/objects'
native=R/'root_pending/checkpoint273/native/low17_fourth_algebra_codegen_first';receipt=json.loads((native/'RECEIPT.json').read_text());out=(native/'STDOUT.txt').read_text();rp=txt('accepted/low17/RECEIPT.json',(native/'RECEIPT.json').read_text());op=txt('accepted/low17/STDOUT.txt',out);txt('accepted/low17/STDERR.txt',(native/'STDERR.txt').read_text())
ck('accepted supplier source/process',receipt['status']=='PASS' and receipt['exit_code']==0 and receipt['original_invocations']==1 and receipt['source_git_blob']==pin(ss)['git_blob'])
ck('accepted supplier audits',receipt['axiom_prints']==2 and 'sorryAx' not in out and "certificate' depends on axioms: [propext]" in out)
raw=Path(receipt['object']);rawpin=pin(raw.read_bytes());ck('accepted supplier raw',rawpin['bytes']==receipt['object_bytes'] and rawpin['sha256']==receipt['object_sha256'])
accepted.append({'module':pre+'Terminal17LowFourthAlgebra','source':pin(ss),'object':rawpin,'path':str(raw),'read_only':True,'restoration_only':True,'qualification':'ROOT_EXACT_FIRST_ORIGINAL_PASS_RESTORE_ONLY','receipt':rp,'stdout':op,'source_invocations':1})
for r in accepted:
 p=objects/(r['module'].replace('.','/')+'.olean');ck(r['module']+' raw present',p.is_file());pp=pin(p.read_bytes());ck(r['module']+' exact accepted raw',pp['bytes']==r['object']['bytes'] and pp['sha256']==r['object']['sha256']);r['path']=str(p);r['restoration_only']=True
ck('eight accepted imports',len(accepted)==8)
prints=[{'module':module,'command':'#print axioms '+n,'qualified_name':'W20ScalarT240.Terminal17LowFourth.'+n} for n in re.findall(r'^#print axioms (\S+)$',s,re.M)];ck('four exact prints',len(prints)==4)
scope={'subjects':1,'pending_imports':0,'accepted_originals':8,'modules':9,'audits':4};graph=copy.deepcopy(old['complete_import_map']);graph[module]=[pre+'Terminal17LowFourthAlgebra']
np=save('NATIVE_PROJECTION.json',{'schema':'P196_LOW17_PURE_PROJECTION_NATIVE_V1','status':'NEW_PROJECTION_NOT_INVOKED_ALL_IMPORTS_ACCEPTED','scope':scope,'subjects':[{'module':module,'source':pin(s),'path':str(src)}],'accepted_rows':accepted,'dependency_order':old['dependency_order']+[module],'complete_import_map':graph,'prints':prints,'limits':old['limits'],'objects_root':str(objects),'native_owner':'Root','author_native_calls':0,'query_calls':0,'accepted_source_replays':0})
counts={'own':len(own),'called':len(called),'whole_sources':len(whole),'prints':len(prints)}
api=save('COMPLETE_API.json',{'schema':'P196_LOW17_PURE_PROJECTION_API_V1','own':own,'called':called,'whole_sources':whole,'prints':prints,'counts':counts})
review=save('REVIEW.json',{'status':'SOURCE_INTERFACE_CLOSED_FIRST_NATIVE_PENDING','source':pin(s),'scope':scope,'counts':counts,'checks':{'passed':len(checks),'failed':0},'mathematics':'The accepted13-arm Profile with k=1 and w=11 or(w=12,a=1) selects exactly three correlated row/carry arms. Its third Q21 coefficient is11,13,or17+c. With the actual binary c bound this is{11,13,17,18}; the stronger inequality against15 does not require that bound.','contract_caution':'Profile takes Nat carries; its w12/a1 arm does not itself bound c. The four-value cover therefore states c<=1 explicitly. An actual c:Fin2 already supplies it. No unbounded Profile implication is asserted.','proof_scope':'Only disjunction projection and omega on accepted predicates; no new transition evaluation, finite gate, diagnostic, or accepted proof rerun.','native_owner':'Root','author_native_calls':0,'query_calls':0})
comp=save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0});txt('CHECKER.py',Path(__file__).read_text());txt('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text());files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']};idx=save('INDEX.json',{'files':files});handoff=save('HANDOFF.json',{'status':'SOURCE_INTERFACE_CLOSED_FIRST_NATIVE_PENDING','source':pin(s),'index':idx,'api':api,'native_projection':np,'review':review,'comparison':comp,'scope':scope,'counts':dict(counts,files=len(files)),'checks':{'passed':len(checks),'failed':0},'native_owner':'Root','author_native_calls':0,'query_calls':0});print(json.dumps({'source':pin(s),'handoff':handoff,'index':idx,'api':api,'native_projection':np,'checks':len(checks),'scope':scope}))
