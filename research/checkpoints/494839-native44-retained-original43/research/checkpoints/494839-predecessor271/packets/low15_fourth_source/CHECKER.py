from pathlib import Path
import copy,json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/phase15_low_fourth';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
pre='P196.W20ScalarT240.';checks=[]
def ck(n,v):checks.append({'name':n,'pass':bool(v)});assert v,n
def txt(n,s):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
def save(n,j):return txt(n,json.dumps(j,ensure_ascii=False,indent=2)+'\n')
old=json.loads((R/'semantic_pending/phase17_backward/packet/NATIVE_PROJECTION.json').read_text());oldapi=json.loads((R/'semantic_pending/phase29_triple/packet/COMPLETE_API.json').read_text());boundary=copy.deepcopy(next(s for s in oldapi['whole_sources'] if s['module']==pre+'Terminal76BoundaryAlgebra'))
primary=pre+'Terminal15LowFourthAlgebra';path=D/'source/P196/W20ScalarT240/Terminal15LowFourthAlgebra.lean';source=path.read_text();ck('frozen source',pin(source)['git_blob']=='5eae17a858e5d421faff0f2dd7d3c8fefdac93cb')
backpath=R/'semantic_pending/phase17_backward/source/P196/W20ScalarT240/Terminal17BackwardAlgebra.lean';back=backpath.read_text();ck('accepted SevenThirdProfile supplier',pin(back)['git_blob']=='503fd1bd58f2c2ba2c5857b3b36af37b489ad4db')
whole=[{'module':primary,'path':'source/'+primary.replace('.','/')+'.lean.txt','pin':pin(source),'source_text':source},{'module':pre+'Terminal17BackwardAlgebra','path':'reference/'+(pre+'Terminal17BackwardAlgebra').replace('.','/')+'.lean.txt','pin':pin(back),'source_text':back},boundary];boundary['path']='reference/'+boundary['module'].replace('.','/')+'.lean.txt'
for s in whole:txt(s['path'],s['source_text']);ck(s['module']+' identity',pin(s['source_text'])==s['pin'])
own=parse(source,primary,whole[0]['path'])[1];called=parse(back,whole[1]['module'],whole[1]['path'],['SevenThirdProfile'])[1]+parse(boundary['source_text'],boundary['module'],boundary['path'],['step'])[1];by={s['module']:s for s in whole}
for r in own+called:
 s=by[r['module']]['source_text'];sp=r['span'];k=r['module']+':'+r['name'];ck(k+' chars',s[sp['char_start']:sp['char_end']]==r['full']);ck(k+' bytes',s.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full']);ck(k+' split',r['type']+r['separator']+r['body']==r['full'])
 for f in ['full','type','body']:ck(k+' '+f,pin(r[f])==r[f+'_pin'])
def rec(n):return next(r for r in own if r['name']==n)
ck('exact15 step four cells','(step 15 [8,11,6,w.val] e.val).take 4' in rec('row16')['body']);ck('exact16 crop tothree','(step 16 (row16 w e) f.val).take 3' in rec('row17')['body'])
ck('same two requested premises','(cut : (w.val+e.val)/10=1)' in rec('certificate')['type'] and '(seven : Terminal17Backward.SevenThirdProfile ((row17 w e f).getD 2 0) g.val)' in rec('certificate')['type'])
ck('small152-case closed statement','∀ w : Fin 19, ∀ e f g : Fin 2, Gate w e f g' in rec('closed_certificate')['type']);ck('three separate computable instances',sum(r['kind']=='instance' for r in own)==3);ck('six alternatives',rec('Profile')['body'].count(' ∨')==5);ck('only first two arms constrain f',rec('Profile')['body'].count('f=0')==2 and 'f=1' not in rec('Profile')['body'])
cases=[[9,1,0,0,[17,2,14,9],[10,7,4]],[14,1,0,0,[17,2,14,9],[10,7,4]],[10,1,'any',0,[17,2,14,1],[10,7,6]],[15,0,'any',0,[17,2,14,10],[10,7,6]],[11,1,'any',1,[17,2,14,3],[10,7,8]],[16,0,'any',1,[17,2,14,12],[10,7,8]]]
for w,e,f,g,q16,q17 in cases:
 t=f'(w={w} ∧ e={e} ∧ '+(f'f={f} ∧ ' if f!='any' else '')+f'g={g} ∧ q16='+str(q16).replace(' ','')+' ∧ q17='+str(q17).replace(' ','')+')';ck('literal profile '+str(w),t in rec('Profile')['body'])
ck('no holes or runtime evaluator',not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s|^#(?:eval|reduce)',source,re.M))
prints=[{'module':primary,'command':m.group(),'qualified_name':'W20ScalarT240.Terminal15LowFourth.'+m.group(1)} for m in re.finditer(r'^#print axioms (\S+)$',source,re.M)];ck('two exact audits',len(prints)==2)
im=copy.deepcopy(old['complete_import_map']);im[primary]=[pre+'Terminal17BackwardAlgebra'];rows={r['module']:copy.deepcopy(r) for r in old['accepted_rows']};nd=R/'root_pending/checkpoint268/native/phase17_backward_algebra_first';j=json.loads((nd/'RECEIPT.json').read_text());out=(nd/'STDOUT.txt').read_text();ck('Backward accepted original',j['status']=='PASS' and j['exit_code']==0 and j['source_git_blob']==pin(back)['git_blob']);ck('Backward retained audit','sorryAx' not in out and len([x for x in out.splitlines() if 'depends on axioms:' in x or 'does not depend on any axioms' in x])==1)
rp=txt('accepted/Backward_RECEIPT.json',(nd/'RECEIPT.json').read_text());txt('accepted/Backward_STDOUT.txt',out);op=pin(Path(j['object']).read_bytes());ck('Backward exact original object',op['bytes']==j['object_bytes'] and op['sha256']==j['object_sha256']);rows[pre+'Terminal17BackwardAlgebra']={'module':pre+'Terminal17BackwardAlgebra','source':pin(back),'object':op,'path':j['object'],'original_result':rp,'qualification':'ROOT_ACCEPTED_FIRST_ORIGINAL','restoration_only':True}
order=[]
def visit(m):
 if m=='Std' or m in order:return
 for x in im[m]:visit(x)
 order.append(m)
visit(primary);accepted=[];objects=Path(old['objects_root'])
for m in order:
 if m==primary:continue
 r=copy.deepcopy(rows[m]);p=objects/(m.replace('.','/')+'.olean');o=pin(p.read_bytes());ck(m+' exact accepted raw',o['bytes']==r['object']['bytes'] and o['sha256']==r['object']['sha256']);r['object']=o;r['path']=str(p);r['restoration_only']=True;accepted.append(r)
subject={'module':primary,'source':pin(source),'path':str(path),'status':'NOT_INVOKED'};scope={'subjects':1,'pending_imports':0,'accepted_originals':len(accepted),'modules':len(order),'audits':2};np=save('NATIVE_PROJECTION.json',{'schema':'P196_PHASE15_LOW_FOURTH_PURE_NATIVE_V1','status':'SOURCE_ONLY_NOT_INVOKED','scope':scope,'subjects':[subject],'accepted_rows':accepted,'dependency_order':order,'complete_import_map':{m:im[m] for m in order},'prints':prints,'limits':old['limits'],'objects_root':str(objects),'native_owner':'Root','author_native_calls':0,'query_calls':0})
counts={'own':len(own),'called':len(called),'whole_sources':3,'prints':2};api=save('COMPLETE_API.json',{'schema':'P196_PHASE15_LOW_FOURTH_COMPLETE_API_V1','own':own,'called':called,'whole_sources':whole,'prints':prints,'counts':counts})
review=save('REVIEW.json',{'status':'PURE_SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','subject':subject,'counts':counts,'checks':{'passed':len(checks),'failed':0},'profile_columns':['w=Q15fourth','e=H15cut4','f=H16cut4','g=H17cut3','Q16take4','Q17take3'],'cases':cases,'hand_review':['The actual high cut at Q15 index3 will supply (w+e)/10=1; no other carry is identified with e.','Phase15 gives Q16=[17,2,14,x], x=w%10+(w+e)%10. Phase16 gives Q17third=(x+1)%10+4+(x+f)/10.','Accepted SevenThirdProfile retains third/inlet(4,0),(6,0),(1,1),(8,1). The preceding formula is at least4, so third1 cannot occur.','The fourth4 outcome requires x9 and f0, selecting w9/e1 or w14/e1. Third6 gives x1 or10, selecting w10/e1 or w15/e0. Third8 gives x3 or12, selecting w11/e1 or w16/e0.','The latter four cases retain either actual binary f. Every arm preserves the full Q16 and Q17 prefixes; no residue-only replacement occurs.'],'native_owner':'Root','actual_wrapper_owner':'Root','native_calls':0,'query_calls':0,'old_query_replay':False})
comp=save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0});txt('CHECKER.py',Path(__file__).read_text());txt('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text());files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']};idx=save('INDEX.json',{'files':files});h=save('HANDOFF.json',{'status':'PURE_SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','subject':subject,'api':api,'review':review,'comparison':comp,'native_projection':np,'index':idx,'scope':scope,'counts':dict(counts,files=len(files)),'checks':{'passed':len(checks),'failed':0},'native_owner':'Root','author_native_calls':0,'query_calls':0});print(json.dumps({'handoff':h,'index':idx,'api':api,'scope':scope,'checks':len(checks)}))
