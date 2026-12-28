from pathlib import Path
from decimal import Decimal
import ast, copy, errno, hashlib, json, os, re, shutil

root=Path(__file__).resolve().parent
checks=[]
def ck(name,ok,detail=None):
    checks.append({'id':name,'pass':bool(ok),'detail':detail})
    assert ok,name
def pin(p):
    p=Path(p);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
    return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def dump(x):return (json.dumps(x,indent=2,ensure_ascii=False)+'\n').encode()
def write(p,b):
    p=Path(p);p.parent.mkdir(parents=True,exist_ok=True)
    if p.exists():ck('existing:'+str(p.relative_to(root)),p.read_bytes()==b)
    else:p.write_bytes(b)
def save(name,x):write(root/name,dump(x))
for name in ['CURRENT_SOURCE_MATERIALIZATION.json','CURRENT_ADDITIONAL_MATERIALIZATION.json']:
    for p,s in json.loads((root/name).read_text())['files'].items():write(root/p,s.encode())
spec=json.loads((root/'INPUT_BUILD_SPEC.json').read_text());base=Path(spec['baseline']);packet=Path(spec['checked_parent_packet'])
oldraw=(base/'INPUT_BINDINGS.json').read_bytes();old=json.loads(oldraw)
oldhraw=(base/'PRIOR_ATTEMPT_HISTORY.json').read_bytes();oldh=json.loads(oldhraw)
raw=(root/'reference/CheckedMatchedExit/LEAN_VERIFICATION.json').read_bytes();run=json.loads(raw)
for p,k in [('INPUT_BINDINGS.json','baseline_input'),('PRIOR_ATTEMPT_HISTORY.json','baseline_history'),('verify_six_stages.py','baseline_runner')]:ck('baseline:'+p,pin(base/p)==spec[k])
ck('runner-pin',pin(root/'verify_six_stages.py')==spec['runner'])
ck('parent-report-whole',pin(root/'reference/CheckedMatchedExit/LEAN_VERIFICATION.json')==spec['parent_report'] and raw==(base/'LEAN_VERIFICATION.json').read_bytes()==(packet/'LEAN_VERIFICATION.json').read_bytes())
ck('raw-integer-roundtrips',dump(old)==oldraw and dump(oldh)==oldhraw and dump(run)==raw)
ck('parent-six-success',run['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and run['native_processes_started']==6 and len(run['stages'])==6 and run['accepted_parent_stages_rerun']==0)
ck('parent-two-outputs',run['generated_objects']==spec['new_outputs'])
ck('parent-cost-sum',sum((Decimal(x['seconds']) for x in run['stages']),Decimal(0))==Decimal(run['current_charge_seconds']) and Decimal(run['prior_consumed_seconds'])+Decimal(run['current_charge_seconds'])==Decimal(spec['current_column_seconds']))
rb=json.loads((root/'reference/CheckedMatchedExit/SOURCE_READBACK.json').read_text());leaf={x['file']:x for x in rb['whole_reads']};actual={x['path']:x for x in rb['actual_packet_tree']['tree'] if x['type']=='blob'}
ck('parent-readback-candidate',rb['candidate']['commit']==spec['parent_candidate']['commit'])
names=['LEAN_VERIFICATION.json','INDEPENDENT_ACTUAL_REVIEW.json','CHECKED_SCOPE.json','EXEC_TERMINAL_RECEIPT.json','OBJECT_ENCODING.json']+[p for st in run['stages'] for p in [st['log'],st['resource_file']]]
for name in names:
    p=root/'reference/CheckedMatchedExit'/name
    if not p.exists():write(p,(packet/name).read_bytes())
    h=pin(p);a=actual[name]
    ck('parent-whole:'+name,h=={k:leaf[name][k] for k in h} and a['sha']==h['git_blob_sha1'] and a['size']==h['bytes'] and a['mode']==h['mode'] and p.read_bytes()==(packet/name).read_bytes())
for s in run['stages']:ck('parent-stage:'+s['label'],s['returncode']==0 and s['timed_out'] is False and s['object']==spec['new_outputs'][s['module']] and pin(root/'reference/CheckedMatchedExit'/s['log'])==s['log_binding'] and pin(root/'reference/CheckedMatchedExit'/s['resource_file'])==s['resource_binding'])
ck('old-123-unique',len(old['objects'])==len({x['module'] for x in old['objects']})==123)
restores=[]
def link(src,dst,binding,mode):
    src,dst=Path(src),Path(dst);ck('input-source:'+dst.name,pin(src)==binding and src.stat().st_mode&0o777==mode);dst.parent.mkdir(parents=True,exist_ok=True);method='existing_exact'
    if not dst.exists():
        try:os.link(src,dst);method='hardlink'
        except OSError as e:
            if e.errno!=errno.EXDEV:raise
            restores.append({'path':str(dst),'attempt':'hardlink','errno':e.errno,'error':str(e)})
            shutil.copy2(src,dst);method='exact_copy_after_EXDEV'
    ck('input-destination:'+dst.name,pin(dst)==binding and dst.stat().st_mode&0o777==mode)
    restores.append({'source':str(src),'path':str(dst),'method':method,'binding':binding,'permissions':mode,'same_device_inode':(src.stat().st_dev,src.stat().st_ino)==(dst.stat().st_dev,dst.stat().st_ino)})
cur=copy.deepcopy(old)
for row,b in zip(cur['objects'],old['objects']):
    row['path']=str(root/'objects'/(row['module'].replace('.','/')+'.olean'));link(b['path'],row['path'],row['binding'],row['permissions'])
for module,binding in run['generated_objects'].items():
    src=base/'objects'/(module+'.olean');dst=root/'objects'/(module+'.olean');mode=src.stat().st_mode&0o777;link(src,dst,binding,mode)
    keys=('generic_source','generic_audit') if module=='EightSeventeenMatchedExitConnection' else ('source','audit');s,a=(run['sources'][k] for k in keys)
    cur['objects'].append({'module':module,'path':str(dst),'binding':binding,'permissions':mode,'original_path':str(src),'baseline_path':str(src),'restoration':'hardlink_to_exact_checked_parent_result','receipt_origins':[{**spec['parent_candidate'],'report_file':'LEAN_VERIFICATION.json','report_binding':spec['parent_report'],'source_file':'source/'+s['relative_path'],'source_binding':s['binding'],'audit_file':'source/'+a['relative_path'],'audit_binding':a['binding'],'saved_stages':[x['label'] for x in run['stages'] if x['module']==module],'status':'PASS_SIX_STAGE_PARENT_WITHOUT_REEXECUTION'}]})
cur.update({'source_commit':spec['source_commit'],'source_readback':spec['source_readback'],'source_root':spec['source_root'],'module':spec['new_component_names'][1],'component_order':spec['new_component_names']});cur['sources']={};imports={};queries={}
for role,name in spec['source_files'].items():
    p=root/'source'/name;p.chmod(0o444);s=p.read_text();cur['sources'][role]={'relative_path':name,'path':str(p),'binding':pin(p),'permissions':292};imports[name]=re.findall(r'^import\s+([A-Za-z0-9_.]+)\s*$',s,re.M);queries[role]=re.findall(r'^#print axioms\s+([A-Za-z0-9_.]+)\s*$',s,re.M)
cur['component_imports']=imports;cur['explicit_imports']=imports[spec['source_files']['source']];cur['explicit_project_imports']=list(cur['explicit_imports']);cur['search_path']['LEAN_PATH']=str(root/'objects')+':'+str(Path(cur['runtime_root'])/'lean4/lib/lean')
ck('generic-import',imports[spec['source_files']['generic_source']]==['EightSeventeenMatchedExitConnection'])
ck('actual-imports',cur['explicit_imports']==['SeventeenOneU26OneMatchedExitConnection','EightSeventeenFourteenMatchedReturn'])
ck('audit-imports',imports[spec['source_files']['generic_audit']]==['EightSeventeenFourteenMatchedReturn'] and imports[spec['source_files']['audit']]==['SeventeenOneU26OneFourteenMatchedReturn'])
ck('125-unique',len(cur['objects'])==len({x['module'] for x in cur['objects']})==125)
ck('1476-runtime-inherited',len(cur['runtime_and_standard'])==1476 and cur['runtime_and_standard']==old['runtime_and_standard'])
for x in cur['runtime_and_standard']:ck('runtime:'+x['path'],pin(x['path'])=={k:x[k] for k in ['bytes','sha256','git_blob_sha1','mode']} and Path(x['path']).stat().st_mode&0o777==x['permissions'])
for name in spec['new_component_names']:ck('new-output-absent:'+name,name not in {x['module'] for x in cur['objects']} and not (root/'objects'/(name+'.olean')).exists())
reuse={'schema':1,'status':'PASS_SIX_STAGE_PARENT_WITHOUT_REEXECUTION','candidate':spec['parent_candidate'],'source_commit':run['source_commit'],'source_readback':run['source_readback'],'report_file':'reference/CheckedMatchedExit/LEAN_VERIFICATION.json','report_binding':spec['parent_report'],'objects':run['generated_objects'],'repeat_stages_allowed':0,'saved_stage_count':6,'native_calls_during_preparation':0,'canonical_pool_admission':False}
hist={'schema':1,'status':'COMPLETE_HISTORY_THROUGH_CHECKED_MATCHED_EXIT_ATTACHMENT','prior_consumed_seconds':spec['current_column_seconds'],'cost_reset':False,'previous_history':oldh,'closed_parent':{'candidate':spec['parent_candidate'],'report_file':'reference/CheckedMatchedExit/LEAN_VERIFICATION.json','report_binding':spec['parent_report'],'prior_consumed_seconds':run['prior_consumed_seconds'],'current_charge_seconds':run['current_charge_seconds'],'all_column50_seconds':run['all_column50_seconds'],'saved_stage_count':6},'separate_phase_b_history':oldh['separate_phase_b_history'],'separate_phase_b_seconds':spec['separate_phase_b_seconds'],'ledgers_not_silently_combined':True,'new_component_prior_seconds':'0','new_native_processes':0,'accepted_parent_replays':0,'accounting_scope':'Inherited column ledger sums recorded stage charges including per-stage checks, launch, wait and cleanup. This is not relabeled a complete full-wrapper wall total.','lower_history_included':False,'original153_history_included':False}
save('INPUT_BINDINGS.json',cur);save('PRIOR_ATTEMPT_HISTORY.json',hist);save('CHECKED_MATCHED_EXIT_REUSE.json',reuse);save('INPUT_MATERIALIZATION.json',{'schema':1,'native_runs':0,'rows':restores,'input_objects':125,'runtime_entries':1476})
meta=[{'key':k,'before':old[k],'after':cur[k]} for k in old if k!='objects' and old[k]!=cur[k]];paths=[{'index':i,'module':b['module'],'before':b['path'],'after':cur['objects'][i]['path']} for i,b in enumerate(old['objects'])]
inv=copy.deepcopy(cur);inv['objects']=inv['objects'][:123]
for x in paths:inv['objects'][x['index']]['path']=x['before']
for x in meta:inv[x['key']]=x['before']
ck('whole-input-inverse',inv==old and dump(inv)==oldraw);ck('whole-history-inverse',dump(hist['previous_history'])==oldhraw)
save('INPUT_EXACT_DELTA.json',{'schema':1,'baseline_binding':spec['baseline_input'],'current_binding':pin(root/'INPUT_BINDINGS.json'),'path_only_operations':paths,'two_exact_additions':cur['objects'][123:],'metadata_operations':meta,'whole_inverse':True,'runtime_unchanged':True})
save('HISTORY_EXACT_DELTA.json',{'schema':1,'baseline_binding':spec['baseline_history'],'current_binding':pin(root/'PRIOR_ATTEMPT_HISTORY.json'),'previous_history_inverse':True,'new_charge_seconds':run['current_charge_seconds'],'current_column_seconds':spec['current_column_seconds'],'separate_phase_b_seconds':spec['separate_phase_b_seconds'],'cost_reset':False})
def big(x,p=''):
    if type(x) is int and abs(x)>2**53:return [{'pointer':p,'decimal':str(x)}]
    if isinstance(x,dict):return [r for k,v in x.items() for r in big(v,p+'/'+k)]
    if isinstance(x,list):return [r for k,v in enumerate(x) for r in big(v,p+'/'+str(k))]
    return []
oi,ni,ri=big(old),big(cur),big(run);ck('72-input-integers-exact',len(oi)==72 and oi==ni);ck('48-parent-report-integers-exact',len(ri)==48 and (root/'reference/CheckedMatchedExit/LEAN_VERIFICATION.json').read_bytes()==raw)
save('EXACT_INTEGER_PRESERVATION.json',{'schema':1,'parser':'Python arbitrary-precision integers','input_large_integers':oi,'report_large_integers':ri,'all_input_values_equal':True,'report_bytes_unchanged':True})
runner=(root/'verify_six_stages.py').read_text();br=(base/'verify_six_stages.py').read_text();delta=json.loads((root/'RUNNER_EXACT_DELTA.json').read_text());s=br
for i,x in enumerate(delta['groups']):
    ck('runner-forward-unique:'+str(i),s.count(x['before'])==1);j=s.index(x['before']);s=s[:j]+x['after']+s[j+len(x['before']):]
ck('whole-runner-forward',s==runner);s=runner
for i,x in reversed(list(enumerate(delta['groups']))):
    ck('runner-inverse-unique:'+str(i),s.count(x['after'])==1);j=s.index(x['after']);s=s[:j]+x['before']+s[j+len(x['after']):]
ck('whole-runner-inverse',s==br);boundary='current_charge=Decimal(0)';ck('whole-stage-engine-exact',runner[runner.index(boundary):]==br[br.index(boundary):])
tree=ast.parse(runner);specs=next(ast.literal_eval(n.value) for n in tree.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='component_specs' for t in n.targets))
for name,s,a,q,lq in specs:ck('source-queries:'+name,queries[s]==q and ('namespace P196.Research.'+name+'\n') in (root/'source'/spec['source_files'][s]).read_text());ck('literal-queries:'+name,queries[a]==lq)
ck('two-current-modules',[x[0] for x in specs]==spec['new_component_names'])
auth=json.loads((root/'PRELAUNCH_AUTHORITY.json').read_text());ck('disabled',auth['native_enabled'] is False and auth['new_processes_allowed']==0 and auth['root_review_complete'] is False)
ck('fence5-snapshot',auth['agent']==468 and auth['fence']==auth['task']['fence']==5);ck('no-native-files',not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists())
save('CURRENT_DATA_REPORT.json',{'schema':1,'status':'PASS_DISABLED_CURRENT_PREPARATION_DATA','checks':checks,'count':len(checks),'failed':0,'native_runs':0,'historical_suites_rerun':0,'accepted_stage_repeats':0,'runner_imported_or_executed':False,'input_objects':125,'runtime_entries':1476,'sources':4,'column_seconds':spec['current_column_seconds'],'separate_phase_b_seconds':spec['separate_phase_b_seconds'],'P196':'UNDECIDED'})
print(json.dumps({'status':'PASS_DISABLED_CURRENT_PREPARATION_DATA','checks':len(checks),'inputs':pin(root/'INPUT_BINDINGS.json'),'runner':pin(root/'verify_six_stages.py'),'native_runs':0}),flush=True)
