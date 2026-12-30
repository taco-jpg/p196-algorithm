import ast, copy, hashlib, json
from pathlib import Path
from datetime import datetime, timezone

BASE=Path(__file__).resolve().parent
OLD=BASE.parent/'root_native4_repair_control_review/reference'
NEW=BASE/'reference'
checks=[]
def ck(label, condition):
    if not condition: raise AssertionError(label)
    checks.append(label)
def pin(data):
    return {'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest()}
def jd(path): return json.loads(path.read_text())
inverse=jd(NEW/'WHOLE_CONTROL_INVERSE.json')
current={}
baseline={}
for key,name in [('controller','controller.py'),('manifest','MANIFEST.json'),('configuration','INPUTS.inert.json')]:
    baseline[key]=(OLD/name).read_bytes(); current[key]=(NEW/name).read_bytes()
    ck(key+' exact old pin',pin(baseline[key])==inverse[key]['baseline'])
    ck(key+' exact new pin',pin(current[key])==inverse[key]['current'])
oldc=baseline['controller'].decode(); newc=current['controller'].decode()
transformed=oldc
for i,edit in enumerate(inverse['controller']['edits']):
    ck('unique forward region '+str(i),transformed.count(edit['old'])==1)
    transformed=transformed.replace(edit['old'],edit['new'],1)
ck('complete 21-region forward identity',transformed==newc and len(inverse['controller']['edits'])==21)
for i,edit in reversed(list(enumerate(inverse['controller']['edits']))):
    ck('unique inverse region '+str(i),transformed.count(edit['new'])==1)
    transformed=transformed.replace(edit['new'],edit['old'],1)
ck('complete inverse identity',transformed==oldc)
def functions(text):
    tree=ast.parse(text)
    return {node.name:ast.get_source_segment(text,node) for node in tree.body if isinstance(node,(ast.FunctionDef,ast.AsyncFunctionDef))}
oldf,newf=functions(oldc),functions(newc)
ck('same complete function inventory',oldf.keys()==newf.keys())
same=[name for name in oldf if oldf[name]==newf[name]]
changed=[name for name in oldf if oldf[name]!=newf[name]]
ck('nineteen complete helpers unchanged',len(same)==19)
ck('only manifest/main complete function changes',set(changed)=={'validate_manifest','main'})
for key,count in [('manifest',10),('configuration',5)]:
    old=json.loads(baseline[key]); new=json.loads(current[key]); value=copy.deepcopy(old)
    ck(key+' exact changed field inventory',set(x['field'] for x in inverse[key]['operations'])=={k for k in set(old)|set(new) if old.get(k)!=new.get(k) or (k in old)!=(k in new)})
    ck(key+' operation count',len(inverse[key]['operations'])==count)
    for operation in inverse[key]['operations']:
        field=operation['field']
        ck(key+' old '+field,(field in value)==operation['old_present'] and value.get(field)==operation['old_value'])
        if operation['new_present']:value[field]=operation['new_value']
        else:del value[field]
    ck(key+' complete forward identity',value==new)
    for operation in reversed(inverse[key]['operations']):
        field=operation['field']
        ck(key+' new '+field,(field in value)==operation['new_present'] and value.get(field)==operation['new_value'])
        if operation['old_present']:value[field]=operation['old_value']
        else:del value[field]
    ck(key+' complete inverse identity',value==old)
m=json.loads(current['manifest']); om=json.loads(baseline['manifest']); cfg=json.loads(current['configuration'])
actual='P196.W20ScalarT240.ClockZeroIncomingColumnActual'
image='P196.W20ScalarT240.ClockZeroIncomingColumnImage'
ck('sole corrected source',len(m['subjects'])==1 and m['subjects'][0]['module']==actual and m['subjects'][0]['source']['git_blob']=='4969864e05a6f7f9990dbad702c7493aeeb8f493')
old_actual=next(x for x in om['subjects'] if x['module']==actual)
ck('four exact existing axiom commands',m['subjects'][0]['axiom_commands']==old_actual['axiom_commands'] and len(old_actual['axiom_commands'])==4)
ck('actual imports unchanged',m['subjects'][0]['imports']==old_actual['imports'])
ck('source peer pinned',m['source_reviews'][-1]['git_blob']=='ac398b8fb85ebd8bc07a41dee6b902cd990b848a')
ck('inert configuration',cfg['ready'] is False and cfg['root_review'] is None)
ck('exact configuration pins',cfg['controller']==inverse['controller']['current'] and cfg['manifest']==inverse['manifest']['current'])
ck('exact scope',m['scope']==cfg['scope']==inverse['scope']=={'subjects':1,'original_dependencies':7,'accepted191_dependencies':6,'other_original_dependencies':1,'total_modules':8,'new_source_axiom_commands':4,'old_source_compiles':0,'old_proof_replays':0,'canonical_acceptance':False})
ck('limits all unchanged',m['limits']==om['limits'])
oldpool={x['module']:x for x in om['foundation_bundle']['selected']}
selected=m['foundation_bundle']['selected']
ck('six unchanged qualified foundations',len(selected)==6 and all(row==oldpool[row['module']] for row in selected))
fb=copy.deepcopy(om['foundation_bundle']);fb['selected']=selected
ck('complete original bundle unchanged except selection',fb==m['foundation_bundle'])
prior=m['immediate_previous_native4']
ck('exact previous result',prior['result']==cfg['previous_result'] and prior['result']['git_blob']=='88b02d48dc1b2cfcd4bca16faf201e6bc858d107')
ck('complete original Image row retained',m['reused_previous_successes']==[prior['subjects'][1]])
recent=m['reused_previous_successes'][0]
ck('exact original Image source object status',recent['module']==image and recent['source_git_blob']=='14403b13a4a9bc1a42b5888174670a933a2bc903' and recent['object']['git_blob']=='03f08ee8f1a404f9371b93ef605ddbc418c54f89' and recent['status']=='LOCAL_COMPILE_AND_PRINTED_AXIOMS_PASS')
ck('original prior result distribution status',prior['distribution_qualification']=='LOCAL_QUALIFIED_OBSERVED_LEAN4.19' and prior['canonical_acceptance'] is False)
graph=m['imports'];visited=set()
def visit(n):
    if n=='Std':return
    if n in visited:return
    ck('reachable known import '+n,n in graph);visited.add(n)
    for child in graph[n]:visit(child)
visit(actual)
ck('exact eight reachable nodes',visited==set(graph) and len(graph)==8)
for row in selected:ck('unchanged original import '+row['module'],graph[row['module']]==om['imports'][row['module']])
ck('Image original Std dependency',graph[image]==['Std'])
ck('no successful source replay',set(x['module'] for x in m['subjects']).isdisjoint({x['module'] for x in prior['subjects'] if x['status']=='LOCAL_COMPILE_AND_PRINTED_AXIOMS_PASS'}))
fresh=[Path('/dev/shm/p196_native4_originals_494839_20261226')/n for n in ['work03','evidence03']]
fresh.append(Path('/workspace/scratch/494839441414/runtime_native4_remaining_one_20261227/outer03'))
for path in fresh:ck('fresh '+str(path),not path.exists() and not path.is_symlink())
ck('no archive passes',inverse['new_archive_passes']==0)
comparison={'schema':'p196-remaining-one-root-control-comparison-v1','status':'PASS','checks':checks,'check_count':len(checks),'controller_regions':inverse['controller']['edits'],'manifest_operations':inverse['manifest']['operations'],'configuration_operations':inverse['configuration']['operations'],'unchanged_complete_functions':{name:oldf[name] for name in same},'changed_complete_functions':{name:{'old':oldf[name],'new':newf[name]} for name in changed},'scope':m['scope'],'observed_utc':datetime.now(timezone.utc).isoformat(),'compiler_invocations':0,'proof_replays':0}
def save(name,obj):
    data=(json.dumps(obj,sort_keys=True,indent=2)+'\n').encode();(BASE/name).write_bytes(data);return pin(data)
cp=save('COMPARISON.json',comparison)
review={'schema':'p196-remaining-one-root-control-peer-v1','status':'CLOSED','reviewed_controller':inverse['controller']['current'],'reviewed_manifest':inverse['manifest']['current'],'reviewed_inert_inputs':inverse['configuration']['current'],'whole_control_inverse':pin((NEW/'WHOLE_CONTROL_INVERSE.json').read_bytes()),'comparison':cp,'source_peer':m['source_reviews'][-1],'checks':len(checks),'scope':m['scope'],'activation_delta_only':['ready=false to true','root_review=null to this exact peer pin'],'qualification':'One first invocation of repaired Actual496986; exact successful Image object reused, source histories and local distribution qualification retained. No theorem result is asserted by this static review.','compiler_invocations':0,'new_archive_passes':0,'canonical_acceptance':False}
rp=save('REVIEW.json',review)
print(json.dumps({'checks':len(checks),'comparison':cp,'review':rp}))
