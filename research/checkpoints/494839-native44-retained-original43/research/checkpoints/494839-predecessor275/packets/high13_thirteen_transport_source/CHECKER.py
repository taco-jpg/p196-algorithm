from pathlib import Path
import copy,json,re,sys

R=Path('/workspace/scratch/494839441414')
D=R/'semantic_pending/phase13_high_thirteen_transport'
P=D/'packet'
P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse

pre='P196.W20ScalarT240.'
module=pre+'Terminal13HighThirteenTransportAlgebra'
src=D/'source/P196/W20ScalarT240/Terminal13HighThirteenTransportAlgebra.lean'
s=src.read_text()
checks=[]
def ck(n,v):
    checks.append({'name':n,'pass':bool(v)})
    assert v,n
def txt(n,s):
    p=P/n
    p.parent.mkdir(parents=True,exist_ok=True)
    p.write_text(s)
    return pin(s)
def save(n,d):
    return txt(n,json.dumps(d,ensure_ascii=False,indent=2)+'\n')

boundary=R/'semantic_pending/phase17_low_fourth_codegen_repair/packet/reference/P196/W20ScalarT240/Terminal76BoundaryAlgebra.lean.txt'
specbase=R/'semantic_pending/phase25_forward/triple_packet/reference/P196/W20ScalarT240'
subjects=[
    (module,src,None,'primary'),
    (pre+'Terminal76BoundaryAlgebra',boundary,['step'],'direct_reference'),
    (pre+'ExceptionalPrefix',specbase/'ExceptionalPrefix.lean.txt',[],'accepted_semantics'),
    (pre+'Spec',specbase/'Spec.lean.txt',[],'accepted_semantics')]
own=[]
called=[]
whole=[]
texts={}
for mod,path,wanted,role in subjects:
    t=path.read_text()
    rel=('source/' if role=='primary' else 'reference/')+mod.replace('.','/')+'.lean.txt'
    texts[mod]=t
    records=parse(t,mod,rel,wanted)[1]
    (own if role=='primary' else called).extend(records)
    whole.append({'module':mod,'path':rel,'pin':pin(t),'source_text':t,'role':role})
    txt(rel,t)

ck('frozen source identity',pin(s)['git_blob']=='8d6fe8cd2060521e44dad25f7b5e2d19fc31b3c2')
ck('accepted Boundary supplier identity',pin(texts[pre+'Terminal76BoundaryAlgebra'])['git_blob']=='3ad6a9a970c2d1efa4d80bacff92ecf5b22bf661')
for r in own+called:
    t=texts[r['module']]
    sp=r['span']
    label=r['module']+':'+r['name']
    ck(label+' exact char span',t[sp['char_start']:sp['char_end']]==r['full'])
    ck(label+' exact byte span',t.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full'])
    ck(label+' exact partition',r['type']+r['separator']+r['body']==r['full'])
    for field in ['full','type','body']:
        ck(label+' '+field+' identity',pin(r[field])==r[field+'_pin'])
r={x['name']:x for x in own}
ck('only direct accepted Boundary import',re.findall(r'^import (\S+)$',s,re.M)==[pre+'Terminal76BoundaryAlgebra'])
ck('no new axiom or unsafe proof escape',not re.search(r'\b(?:native_decide|sorry|admit|unsafe|Classical)\b|^\s*axiom\s',s,re.M))
ck('unchanged standard limits','set_option maxHeartbeats 8000000' in s and 'set_option maxRecDepth 100000' in s)
ck('four independent early inlets','(a b c d : Fin 2)' in r['early_certificate']['type'])
ck('actual cut13 depth5 recurrence','(cut13 : (z.val+a.val)/10=0)' in r['early_certificate']['type'])
ck('actual cut15 depth5 recurrence','(cut15 : ((row15 z a b).getD 5 0+c.val)/10=0)' in r['early_certificate']['type'])
ck('actual cut16 depth5 recurrence','(cut16 : ((row16 z a b c).getD 5 0+d.val)/10=0)' in r['early_certificate']['type'])
ck('moving16 crop6 to5','(step 16 (row16 z a b c) d.val).take 5' in r['row17']['body'])
ck('early ports and full shared rows','c=0 ∧ d=0' in r['EarlyProfile']['body'] and 'q17=[10,7,8,12,18]' in r['EarlyProfile']['body'])
ck('both early source branches retained','z=1 ∧ a=0' in r['EarlyProfile']['body'] and 'z=5 ∧ a=1' in r['EarlyProfile']['body'])
ck('no artificial early b constraint',not re.search(r'\bb\s*=',r['EarlyProfile']['body']))
ck('late starts from full five-prefix','(step 17 [10,7,8,12,18] a.val).take 5' in r['row18']['body'])
ck('moving20 crop5 to4','(step 20 (row20 a b c) d.val).take 4' in r['row21']['body'])
ck('third18 before cut21 gate','∀ a b c d : Fin 2' in r['seventeen_eighteen_third']['type'] and '(row21 a b c d).take 3=[9,5,18]' in r['seventeen_eighteen_third']['type'])
ck('late cut21 depth3 recurrence uses fresh cut4 bit','(cut21 : ((row21 a b c d).getD 3 0+e.val)/10=0)' in r['late_certificate']['type'])
ck('late fixed ports exact','a=1 ∧ c=1 ∧ e=0' in r['LateProfile']['body'])
ck('late omitted b and d stay free',not re.search(r'\b(?:b|d)\s*=',r['LateProfile']['body']))
ck('fixed phase21 row and zero cut4 reach final22','(step 21 [9,5,18,9] 0).take 4' in r['final22']['body'])
ck('final22 and23 inlets separate','(step 22 final22 b.val).take 4' in r['final23']['body'] and '(step 23 (final23 b) c.val).take 4' in r['final24']['body'])
ck('exact phase24 fourth formula','final24 b c=[14,3,9,13+2*b.val+c.val]' in r['final_rows']['type'])
ck('final cut24 depth3 recurrence retains independent deeper bit','(cut24 : ((final24 b c).getD 3 0+e.val)/10=0)' in r['final_no_zero_cut24']['type'])
ck('only private Gate codegen suppressed',s.count('noncomputable')==2 and s.count('private noncomputable instance')==2)

prior=json.loads((R/'semantic_pending/phase17_low_fourth_codegen_repair/packet/NATIVE_PROJECTION.json').read_text())
accepted=copy.deepcopy(prior['accepted_rows'][:6])
objects=R/'root_pending/checkpoint235/native/objects'
for a in accepted:
    path=objects/(a['module'].replace('.','/')+'.olean')
    ck(a['module']+' raw exists',path.is_file())
    pp=pin(path.read_bytes())
    ck(a['module']+' exact accepted raw',pp['bytes']==a['object']['bytes'] and pp['sha256']==a['object']['sha256'])
    a['path']=str(path)
    a['restoration_only']=True
ck('six accepted custom imports',len(accepted)==6)
for mod in [pre+'Spec',pre+'ExceptionalPrefix']:
    a=next(a for a in accepted if a['module']==mod)
    ck(mod+' retained source identity',pin(texts[mod])['sha256']==a['source_sha256'])
graph={a['module']:prior['complete_import_map'][a['module']] for a in accepted}
graph[module]=[pre+'Terminal76BoundaryAlgebra']
order=[a['module'] for a in accepted]+[module]
prints=[{'module':module,'command':'#print axioms '+n,'qualified_name':'W20ScalarT240.Terminal13HighThirteenTransport.'+n} for n in re.findall(r'^#print axioms (\S+)$',s,re.M)]
ck('five public audit selectors',len(prints)==5)
scope={'subjects':1,'pending_imports':0,'accepted_originals':6,'modules':7,'audits':5}
np=save('NATIVE_PROJECTION.json',{'schema':'P196_HIGH13_THIRTEEN_TRANSPORT_NATIVE_V1','status':'SOURCE_ONLY_NOT_INVOKED_ALL_IMPORTS_ACCEPTED','scope':scope,'subjects':[{'module':module,'source':pin(s),'path':str(src)}],'accepted_rows':accepted,'complete_import_map':graph,'dependency_order':order,'prints':prints,'limits':prior['limits'],'objects_root':str(objects),'native_owner':'Root','author_native_calls':0,'query_calls':0,'accepted_source_replays':0})
counts={'own':len(own),'direct_called':len(called),'whole_sources':len(whole),'prints':len(prints)}
api=save('COMPLETE_API.json',{'schema':'P196_HIGH13_THIRTEEN_TRANSPORT_DIRECT_API_V1','own':own,'called':called,'whole_sources':whole,'prints':prints,'counts':counts,'coverage':'All new declarations and the direct accepted step definition are complete. Exact accepted Spec/ExceptionalPrefix whole texts are included for physical semantics; the six-original transitive graph is preserved in NATIVE_PROJECTION.'})
si=save('SOURCE_INDEX.json',{'source':{'module':module,'path':str(src),'pin':pin(s),'imports':[{'module':pre+'Terminal76BoundaryAlgebra','source':pin(texts[pre+'Terminal76BoundaryAlgebra'])}],'prints':prints,'native_status':'NOT_INVOKED'}})
review=save('REVIEW.json',{'status':'AUTHOR_SOURCE_INTERFACE_CLOSED_FIRST_NATIVE_PENDING','source':pin(s),'scope':scope,'counts':counts,'checks':{'passed':len(checks),'failed':0},'mathematics':{'early_input':[8,6,6,8,13,'z'],'early_cut6_bits':['H13cut6','H14cut6','H15cut6','H16cut6'],'early_zero_gates':['H13cut5','H15cut5','H16cut5'],'early_source_pairs':[[1,0],[5,1]],'early_fixed_Q15':[8,11,6,11,14,9],'early_fixed_Q16':[17,2,14,3,9,9],'early_fixed_Q17':[10,7,8,12,18],'late_cut5_bits':['H17cut5','H18cut5','H19cut5','H20cut5'],'late_third_unconditional':[9,5,18],'late_gate':'H21cut3=0 via true H21cut4','late_forced_cuts':{'H17cut5':1,'H19cut5':1,'H21cut4':0},'late_fixed_Q21':[9,5,18,9],'final_Q23':[16,11,9,'6+H22cut4'],'final_Q24':[14,3,9,'13+2*H22cut4+H23cut4'],'last_gate':'Actual H24cut3=0 via independent H24cut4 is impossible'},'kernel_goal_sizes':{'early_gate':304,'third18':16,'late_gate':32,'final_rows':4},'qualification':'These are bounded PURE implications about exact step rows. The actual caller must discharge each cut on the SAME rows and preserve the moving16 and moving20 crop depths. No caps verdict or actual branch exclusion is claimed before Root compiles and attaches them.','proof_method':'Small independent decide +kernel certificates plus a final linear quotient contradiction; constructive private Decidable providers, with executable code generation suppressed only for the two private Gate instances. No Classical oracle, new axiom, diagnostic script, query replay, or author native call.','native_owner':'Root','author_native_calls':0,'query_calls':0})
comparison=save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0})
txt('CHECKER.py',Path(__file__).read_text())
txt('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text())
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']}
index=save('INDEX.json',{'files':files})
handoff=save('HANDOFF.json',{'status':'AUTHOR_SOURCE_INTERFACE_CLOSED_FIRST_NATIVE_PENDING','source':pin(s),'index':index,'api':api,'source_index':si,'native_projection':np,'review':review,'comparison':comparison,'scope':scope,'counts':dict(counts,files=len(files)+2),'checks':{'passed':len(checks),'failed':0},'native_owner':'Root','author_native_calls':0,'query_calls':0})
print(json.dumps({'source':pin(s),'handoff':handoff,'index':index,'api':api,'native_projection':np,'scope':scope,'counts':counts,'checks':len(checks)}))
