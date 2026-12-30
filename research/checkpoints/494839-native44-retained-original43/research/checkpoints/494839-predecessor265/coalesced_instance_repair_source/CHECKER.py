from pathlib import Path
import copy, json, re, shutil, sys
R=Path('/workspace/scratch/494839441414')
D=R/'semantic_pending/phase17_six_zero_future/coalesced_instance_repair'
P=D/'packet'; P.mkdir(parents=True,exist_ok=True)
O=R/'semantic_pending/phase17_six_zero_future/coalesced/packet'
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin, parse
checks=[]
def ck(name,ok):
    checks.append({'name':name,'pass':bool(ok)}); assert ok,name
def save(name,value):
    p=P/name;p.parent.mkdir(parents=True,exist_ok=True)
    p.write_text(json.dumps(value,ensure_ascii=False,indent=2)+'\n');return pin(p.read_bytes())
def text(name,value):
    p=P/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(value);return pin(p.read_bytes())
mod='P196.W20ScalarT240.Terminal17SixZeroFutureAlgebra'
actualmod='P196.W20ScalarT240.Terminal17SixZeroFutureActual'
path=D/'source/P196/W20ScalarT240/Terminal17SixZeroFutureAlgebra.lean'
new=path.read_text(); current=pin(new)
api=json.loads((O/'COMPLETE_API.json').read_text())
oldrow=next(x for x in api['whole_sources'] if x['module']==mod)
old=oldrow['source_text']; oldpin=pin(old)
ck('exact failed predecessor',oldpin['git_blob']=='e9b043c54191158532df1d3828f0261e76cdc0bf')
ck('exact repair successor',current['git_blob']=='0eabfaf5545bfbba4b3e2adef80eede5fa7f5812')
addition='''private instance (k a c : Nat) : Decidable (PairProfile k a c) := by
  unfold PairProfile
  infer_instance

private instance (r : Fin 19) (a b c d e f g h : Fin 2) :
    Decidable (CoalescedProfile r a b c d e f g h) := by
  unfold CoalescedProfile
  infer_instance

'''
before='  unfold PairProfile CoalescedProfile\n  decide +kernel'
after='  decide +kernel'
ck('exact forward replacement',old.replace('private theorem coalesced_six',addition+'private theorem coalesced_six').replace(before,after)==new)
ck('exact whole inverse',new.replace(addition,'').replace(after,before)==old)
oldrecords=parse(old,mod,oldrow['path'])[1]
newrecords=parse(new,mod,oldrow['path'])[1]
oldnames={x['name']:x for x in oldrecords};newnames={x['name']:x for x in newrecords}
for name,row in oldnames.items():
    nxt=newnames[name]
    ck(name+' exact type',row['type']==nxt['type'])
    if name not in ['coalesced_six','coalesced_eight']:
        ck(name+' exact full body',row['full']==nxt['full'])
    else:
        ck(name+' only unfold removed',row['body'].replace('  unfold PairProfile CoalescedProfile\n','')==nxt['body'])
ck('only two explicit private instances added',len(newrecords)==len(oldrecords)+2)
for token in ['import ','set_option ','#print axioms ']:
    ck(token+' unchanged',[x for x in old.splitlines() if x.startswith(token)]==[x for x in new.splitlines() if x.startswith(token)])
ck('no classical computation or proof hole',not re.search(r'\b(?:sorry|admit|native_decide|classical)\b|^\s*axiom\s|^#(?:eval|reduce)',new,re.M))
api['own_declarations']=[x for x in api['own_declarations'] if x['module']!=mod]+newrecords
for row in api['whole_sources']:
    if row['module']==mod:
        row['source_text']=new;row['pin']=current;row['local_source']=str(path)
    text(row['path'],row['source_text'])
sources={x['module']:x for x in api['whole_sources']}
for row in api['own_declarations']+api['called_declarations']:
    s=sources[row['module']]['source_text'];sp=row['span']
    ck(row['source_scoped_id']+' complete character span',s[sp['char_start']:sp['char_end']]==row['full'])
    ck(row['source_scoped_id']+' complete byte span',s.encode()[sp['byte_start']:sp['byte_end']].decode()==row['full'])
    ck(row['source_scoped_id']+' full type-body split',row['type']+row['separator']+row['body']==row['full'])
    for key in ['type','body','full']:ck(row['source_scoped_id']+' '+key+' identity',pin(row[key])==row[key+'_pin'])
api['status']='SOURCE_INTERFACE_CHECKED_CHANGED_ALGEBRA_UNINVOKED_ACTUAL_UNINVOKED'
api['counts']['own']=len(api['own_declarations'])
api['qualification']='Two explicit computable private instances; both finite proofs retain folded predicates. Definitions, public statements, options, limits and audits are unchanged. No native or finite evaluation by this author.'
api_pin=save('COMPLETE_API.json',api)
inverse=save('WHOLE_INVERSE.json',{'schema':'P196_COALESCED_INSTANCE_REPAIR_INVERSE_V1','before':oldpin,'after':current,'old_source_text':old,'new_source_text':new,'added_before':'private theorem coalesced_six','addition':addition,'proof_replacements':[{'old':before,'new':after,'count':2}],'inverse_verified':True})
text('history/FAILED_e9b043.lean.txt',old)
failure=R/'root_pending/checkpoint265/native/phase17_coalesced_algebra_first'
evidence={}
for name in ['SOURCE.lean.txt','STDOUT.txt','STDERR.txt','RECEIPT.json']:
    b=(failure/name).read_bytes();q=P/'original'/name;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(b);evidence[name]=pin(b)
receipt=json.loads((failure/'RECEIPT.json').read_text())
ck('original source exact',pin((failure/'SOURCE.lean.txt').read_bytes())==oldpin)
ck('diagnostic synthesis only','failed to synthesize' in (failure/'STDOUT.txt').read_text())
ck('original exit one',receipt['exit_code']==1)
source_index=json.loads((O/'SOURCE_INDEX.json').read_text())
def rep(v):
    if isinstance(v,dict):
        if all(v.get(k)==oldpin[k] for k in oldpin):return {**v,**current}
        return {k:rep(x) for k,x in v.items()}
    if isinstance(v,list):return [rep(x) for x in v]
    if v==oldrow.get('local_source'):return str(path)
    return v
source_index=rep(source_index);source_index_pin=save('SOURCE_INDEX.json',source_index)
projections={}
for name in ['PURE_NATIVE_PROJECTION.json','NATIVE_PROJECTION.json']:
    projection=rep(json.loads((O/name).read_text()))
    projection['status']='CHANGED_SOURCE_NOT_INVOKED_PRIOR_FAILED_ORIGINAL_RETAINED'
    for row in projection['subjects']:
        if row['module']==mod:
            row['path']=str(path);row['source']=current;row['status']='NOT_INVOKED_CHANGED_SOURCE'
    projection['failed_predecessor']={'source':oldpin,'original':evidence,'status':'FAILED_INSTANCE_SYNTHESIS_NO_OBJECT'}
    projection['repair_inverse']=inverse
    projections[name]=save(name,projection)
comparison=save('COMPARISON.json',{'passed':len(checks),'failed':0,'checks':checks,'native_calls':0,'query_calls':0})
report=save('REVIEW.json',{'scope':'Measured Decidable synthesis repair only','diagnosis':'Both failed private finite proofs unfolded PairProfile and CoalescedProfile into one large universally quantified proposition. No certificate could be evaluated. The successor supplies computable instances at each predicate boundary and leaves both predicates folded in the finite proofs.','unchanged':['All predicate definitions','All existing declaration types','Public theorem coalesced_future body','Imports and all options','Two audit commands','Actual 534c source and five audits','Accepted import objects'],'current':current,'failed':oldpin,'inverse':inverse,'complete_api':api_pin,'checks':{'passed':len(checks),'failed':0},'qualification':'Source/interface closure only; Root owns first changed-source invocation and unchanged Actual first invocation.'})
shutil.copyfile(__file__,P/'CHECKER.py')
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']}
index=save('INDEX.json',{'schema':'P196_COALESCED_INSTANCE_REPAIR_INDEX_V1','files':files})
handoff=save('HANDOFF.json',{'schema':'P196_COALESCED_INSTANCE_REPAIR_HANDOFF_V1','status':'SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','source':current,'source_path':str(path),'unchanged_actual':sources[actualmod]['pin'],'api':api_pin,'source_index':source_index_pin,'inverse':inverse,'comparison':comparison,'review':report,'index':index,'projections':projections,'checks':{'passed':len(checks),'failed':0},'native_owner':'Root','author_native_calls':0,'query_calls':0})
print(json.dumps({'source':current,'handoff':handoff,'index':index,'api':api_pin,'inverse':inverse,'checks':len(checks),'files':len(files)+2},indent=2))
