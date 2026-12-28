from pathlib import Path
from decimal import Decimal
import ast, copy, hashlib, json, os, re

root=Path(__file__).resolve().parent
checks=[]
def check(name,value,detail=None):
    checks.append({'id':name,'pass':bool(value),'detail':detail})
    assert value,name
def pin(path):
    p=Path(path);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
    return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def dump(x):return (json.dumps(x,indent=2,ensure_ascii=False)+'\n').encode()
def write(path,body):
    path=Path(path);path.parent.mkdir(parents=True,exist_ok=True)
    if path.exists():check('existing:'+str(path.relative_to(root)),path.read_bytes()==body)
    else:path.write_bytes(body)
def save(name,x):write(root/name,dump(x))
for name,body in json.loads((root/'CURRENT_FILES_MATERIALIZATION.json').read_text())['files'].items():write(root/name,body.encode())
spec=json.loads((root/'DIAGNOSTIC_BUILD_SPEC.json').read_text());base=Path(spec['canonical_directory']);prior_marker=Path(spec['prior_marker_directory'])
for name,original in spec['clones'].items():
    check('clone-source:'+name,pin(base/original)==spec['clone_bindings'][name]);write(root/name,(base/original).read_bytes())
write(root/'reference/BASELINE_MARKER_RUNNER.py',(prior_marker/'verify_three_stages.py').read_bytes())
write(root/'reference/BASELINE_MARKER_PLAN.json',(prior_marker/'MARKER_PLAN.json').read_bytes())
check('old-marker-runner',pin(root/'reference/BASELINE_MARKER_RUNNER.py')==spec['marker_runner'])
check('new-marker-runner',pin(root/'verify_three_stages.py')==spec['current_runner'])
oldraw=(root/'reference/BASELINE_CANONICAL_INPUT_BINDINGS.json').read_bytes();old=json.loads(oldraw)
oldhraw=(root/'reference/BASELINE_CANONICAL_HISTORY.json').read_bytes();oldh=json.loads(oldhraw)
report_raw=(root/'reference/CLOSED_TIMEOUT_REPORT.json').read_bytes();closed=json.loads(report_raw)
plan=json.loads((root/'MARKER_PLAN.json').read_text());canonical=root/'source/LowerLongExitAncestorFilterCanonical.lean.txt';effective=root/'source/LowerLongExitAncestorFilter.lean';audit=root/'source/LowerLongExitAncestorFilterAudit.lean'
check('canonical-source-exact',pin(canonical)==spec['current_canonical']==plan['canonical'])
check('audit-exact',pin(audit)==spec['audit'])
check('instrumented-source-exact',pin(effective)==plan['instrumented'])
body=effective.read_text()
for m in reversed(plan['markers']):
    check('unique-strip:'+str(m['index']),body.count(m['text'])==1)
    j=body.index(m['text']);body=body[:j]+body[j+len(m['text']):]
check('whole-53899-byte-stripping-inverse',body.encode()==canonical.read_bytes())
check('30-boundary-markers',len(plan['markers'])==plan['marker_count']==30 and len(plan['declarations'])==plan['declaration_count']==14)
decls=list(re.finditer(r'^(?:private )?theorem ([A-Za-z0-9_]+)\b',body,re.M));check('current-declaration-inventory',[d[1] for d in decls]==plan['declarations'])
for i,m in enumerate(plan['markers']):
    check('marker-text:'+str(i),m['text']=='#eval IO.FS.writeFile '+json.dumps(plan['marker_file'])+' '+json.dumps(str(i).zfill(3)+' '+m['label'])+'\n')
    check('marker-line:'+str(i),m['original_line']==len(body[:m['offset']].split('\n')))
check('changed-private-command-bracketed',plan['markers'][17]['label']=='before four_predecessor_pairs_scalar' and plan['markers'][18]['label']=='after four_predecessor_pairs_scalar' and plan['markers'][18]['original_line']==218)
check('current-four-queries-exact',re.findall(r'^#print axioms (.+)$',body,re.M)==plan['original_queries'] and len(plan['original_queries'])==4)
check('raw-integer-roundtrip',dump(old)==oldraw and dump(oldh)==oldhraw and dump(closed)==report_raw)
check('current-timeout-report-exact',pin(root/'reference/CLOSED_TIMEOUT_REPORT.json')==spec['current_failure']['report_binding'] and report_raw==(base/'LEAN_VERIFICATION.json').read_bytes())
rb=json.loads((root/'reference/CurrentTimeout/SOURCE_READBACK.json').read_text())
for name,binding in rb['files'].items():check('closed-whole:'+name,pin(root/'reference/CurrentTimeout'/name)==binding)
check('closed-one-failure',closed['status']=='FAILED' and closed['native_processes_started']==1 and len(closed['stages'])==1 and closed['generated_objects']=={})
st=closed['stages'][0];check('closed-timeout-no-object',st['returncode']==-9 and st['timed_out'] is True and st['object'] is None and st['log_binding']['bytes']==0)
check('closed-same-canonical-pair',closed['sources']['consumer_source']['binding']==plan['canonical'] and closed['sources']['consumer_audit']['binding']==spec['audit'])
check('current-cost-arithmetic',Decimal(oldh['prior_full_history_lower_bound_seconds'])+Decimal(closed['current_full_wrapper_seconds'])==Decimal(spec['prior_full_lower_bound']) and Decimal(oldh['prior_comparable_native_seconds'])+Decimal(closed['current_comparable_native_seconds'])==Decimal(spec['prior_comparable_native']))
check('current-cost-actual-values',closed['current_full_wrapper_seconds']=='80.088269357' and closed['current_comparable_native_seconds']=='60.066092144' and closed['full_history_cost_lower_bound_seconds']==spec['prior_full_lower_bound'] and closed['comparable_native_history_seconds']==spec['prior_comparable_native'])
cur=copy.deepcopy(old);cur['status']='DISABLED_SOURCE_PRESERVING_CHANGED_ANCESTOR_MARKER_DIAGNOSTIC'
cur['sources']['consumer_source'].update({'path':str(effective),'relative_path':effective.name,'binding':plan['instrumented'],'permissions':420,'immutable_candidate_path':None,'canonical_immutable_candidate_path':'LowerLongExitAncestorFilter.lean','instrumentation_file':'MARKER_PLAN.json'})
cur['sources']['consumer_audit']['path']=str(audit)
cur['sources']['canonical_source']={**old['sources']['consumer_source'],'path':str(canonical),'relative_path':canonical.name}
cur['search_path']['LEAN_PATH']=str(root/'objects')+':'+str(base/'objects')+':/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/lib/lean'
cur['diagnostic_only']=True;cur['diagnostic_object_admission']=False;cur['marker_plan_file']='MARKER_PLAN.json'
(root/'objects').mkdir(exist_ok=True)
check('fresh-diagnostic-output-directory',not list((root/'objects').rglob('*.olean')))
check('all65-original-records-exact',cur['objects']==old['objects'] and len(cur['objects'])==cur['object_count']==65)
check('all1476-runtime-records-exact',cur['runtime_and_standard']==old['runtime_and_standard'] and len(cur['runtime_and_standard'])==1476)
input_count=0
for x in cur['objects']:
    assert pin(x['path'])==x['binding'] and Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
    assert Path(x['path'])==base/'objects'/x['relative_path'],x['path']
    input_count+=1
check('all-inputs-physical',input_count==65)
runtime_count=0
for x in cur['runtime_and_standard']:
    assert pin(x['path'])=={k:x[k] for k in ['bytes','sha256','git_blob_sha1','mode']} and Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
    runtime_count+=1
check('all-runtime-physical',runtime_count==1476)
for role,x in cur['sources'].items():check('source-physical:'+role,pin(x['path'])==x['binding'] and Path(x['path']).stat().st_mode&0o777==x['permissions'])
check('no-diagnostic-input',cur['diagnostic_object_used'] is False and 'LowerLongExitAncestorFilter' not in {x['module'] for x in cur['objects']})
hist=copy.deepcopy(oldh)
hist['prior_native_attempts']=oldh['prior_native_attempts']+closed['native_processes_started']
hist['prior_full_history_lower_bound_seconds']=spec['prior_full_lower_bound'];hist['prior_comparable_native_seconds']=spec['prior_comparable_native']
hist['pre_changed_source_marker_scope']=hist['scope'];hist['scope']='Disabled source-preserving marker diagnostic of corrected canonical53899 after its own exact closed timeout. No accepted stages repeat.'
hist['last_changed_canonical_timeout']={'commit':spec['current_failure']['candidate']['commit'],'readback':spec['current_failure']['readback']['commit'],'root':spec['current_failure']['candidate']['root'],'session':96911,'source_commit':spec['source_commit'],'source_readback':spec['source_readback'],'report_binding':spec['current_failure']['report_binding'],'native_processes':1,'returncode':-9,'timed_out':True,'object':None,'replay':0,'audit':0,'accepted_parent_reruns':0,'full_wrapper_seconds':closed['current_full_wrapper_seconds'],'comparable_native_seconds':closed['current_comparable_native_seconds'],'stage_seconds':closed['current_charge_seconds'],'full_history_lower_bound_seconds':closed['full_history_cost_lower_bound_seconds'],'comparable_native_history_seconds':closed['comparable_native_history_seconds'],'earliest_overhead':'UNKNOWN','final_json_write_and_print_excluded':True,'source_error_observed':False,'cause':'UNESTABLISHED','changed_source_unfinished_declaration':'UNESTABLISHED'}
check('prior-source-and-history-unchanged',hist['last_ancestor_marker_diagnostic']==oldh['last_ancestor_marker_diagnostic'] and hist['original153_separate_ledger']==oldh['original153_separate_ledger'] and hist['cost_reset'] is False)
save('INPUT_BINDINGS.json',cur);save('PRIOR_ATTEMPT_HISTORY.json',hist)
def changes(a,b):return [{'key':k,'before_present':k in a,'before':a.get(k),'after_present':k in b,'after':b.get(k)} for k in dict.fromkeys(list(a)+list(b)) if (k in a)!=(k in b) or a.get(k)!=b.get(k)]
def invert(value,ops):
    value=copy.deepcopy(value)
    for x in reversed(ops):
        assert (x['key'] in value)==x['after_present'] and value.get(x['key'])==x['after']
        if x['before_present']:value[x['key']]=x['before']
        else:value.pop(x['key'])
    return value
mi,hi=changes(old,cur),changes(oldh,hist)
check('whole-input-inverse',dump(invert(cur,mi))==oldraw);check('whole-history-inverse',dump(invert(hist,hi))==oldhraw)
save('INPUT_MAP_EXACT_DELTA.json',{'schema':1,'baseline':spec['baseline_input'],'current':pin(root/'INPUT_BINDINGS.json'),'operations':mi,'whole_inverse':True,'all65_records_exact':True,'all1476_runtime_exact':True})
save('HISTORY_EXACT_DELTA.json',{'schema':1,'baseline':spec['baseline_history'],'current':pin(root/'PRIOR_ATTEMPT_HISTORY.json'),'operations':hi,'whole_inverse':True,'cost_reset':False})
def big(x,p=''):
    if type(x) is int and abs(x)>2**53:return [{'pointer':p,'decimal':str(x)}]
    if isinstance(x,dict):return [v for k,a in x.items() for v in big(a,p+'/'+k)]
    if isinstance(x,list):return [v for k,a in enumerate(x) for v in big(a,p+'/'+str(k))]
    return []
check('all-input-large-integers-retained',big(old)==big(cur))
save('RAW_INTEGER_PRESERVATION.json',{'schema':1,'input_large_integers':big(cur),'closed_report_large_integers':big(closed),'input_values_unchanged':True,'closed_report_body_unchanged':True,'parser':'Python arbitrary-precision json integers'})
runner=(root/'verify_three_stages.py').read_text();before=(root/'reference/BASELINE_MARKER_RUNNER.py').read_text();delta=json.loads((root/'RUNNER_EXACT_DELTA.json').read_text());s=before
for i,x in enumerate(delta['groups']):
    check('runner-forward:'+str(i),s.count(x['before'])==1);j=s.index(x['before']);s=s[:j]+x['after']+s[j+len(x['before']):]
check('whole-runner-forward',s==runner);s=runner
for i,x in reversed(list(enumerate(delta['groups']))):
    check('runner-inverse:'+str(i),s.count(x['after'])==1);j=s.index(x['after']);s=s[:j]+x['before']+s[j+len(x['after']):]
check('whole-runner-inverse',s==before);boundary='current_charge=Decimal(0)';check('entire-diagnostic-engine-exact',runner[runner.index(boundary):]==before[before.index(boundary):])
ast.parse(runner)
check('one-compile-stage-only',"stages=[('01_compile',module,'compile'," in runner and 'assert len(stages)==1' in runner and "'replay_executions':0,'audit_executions':0" in runner)
check('no-object-admission',"'diagnostic_object_acceptance':False" in runner and "'DIAGNOSTIC_COMPILE_COMPLETE_NOT_ADMITTED'" in runner)
for target in cur['targets']:
    check('exact-source-import',re.findall(r'^import (.+)$',effective.read_text(),re.M)==target['imports'])
    check('exact-source-axiom-queries',[target['query_namespace']+x for x in re.findall(r'^#print axioms (.+)$',effective.read_text(),re.M)]==target['source_queries'])
    check('exact-literal-queries',re.findall(r'^#print axioms (.+)$',audit.read_text(),re.M)==target['audit_queries'])
peer=json.loads((root/'SOURCE_REVIEW.json').read_text());peerbind=json.loads((root/'SOURCE_REVIEW_BINDING.json').read_text())
check('genuine-source-peer',peer['status']=='PASS_INDEPENDENT_SOURCE_REVIEW_NATIVE_UNTESTED' and len(peer['checks'])==39 and all(x['pass'] for x in peer['checks']) and peerbind['review_binding']==pin(root/'SOURCE_REVIEW.json'))
check('source-root-commit-pair',cur['source_commit']==peer['candidate']['commit']==spec['source_commit'] and cur['source_readback']==peer['readback']['commit']==spec['source_readback'] and cur['source_root']==peer['candidate']['root']==spec['source_root'])
auth=json.loads((root/'PRELAUNCH_AUTHORITY.json').read_text());check('disabled-grant',auth['native_enabled'] is False and auth['new_processes_allowed']==0 and auth['fence']==2 and auth['root_review_complete'] is False)
check('no-fresh-marker-or-native',not (root/'source'/plan['marker_file']).exists() and not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists())
save('CURRENT_PHYSICAL_BINDINGS.json',{'schema':1,'status':'PASS_65_EXACT_INPUTS_1476_RUNTIME_3_SOURCES','objects':input_count,'runtime':runtime_count,'sources':3,'input_binding':pin(root/'INPUT_BINDINGS.json'),'original_objects_not_copied_or_mutated':True,'output_directory_empty':True,'native_runs':0})
save('CURRENT_PREPARATION_DATA.json',{'schema':1,'status':'PASS_DISABLED_CHANGED_SOURCE_MARKER_PREPARATION','checks':checks,'count':len(checks),'failed':0,'native_runs':0,'runner_imported_or_executed':False,'historical_suites_rerun':0,'marker_count':30,'declarations':14,'source_queries':4,'runner_inverse_groups':len(delta['groups']),'input_inverse_groups':len(mi),'history_inverse_groups':len(hi),'full_history_lower_bound':hist['prior_full_history_lower_bound_seconds'],'comparable_native_history':hist['prior_comparable_native_seconds'],'earliest_overhead':'UNKNOWN','P196':'UNDECIDED'})
print(json.dumps({'status':'PASS_DISABLED_CHANGED_SOURCE_MARKER_PREPARATION','checks':len(checks),'failed':0,'inputs':pin(root/'INPUT_BINDINGS.json'),'native_runs':0}),flush=True)
