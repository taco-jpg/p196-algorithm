from pathlib import Path
from decimal import Decimal
import hashlib, json, os, shutil, re

ROOT=Path(__file__).resolve().parent
SOURCE_PACKET=Path('/workspace/scratch/audit-seventeen-one-return40-six-high100-integration-0001/packet')
BASE=Path('/workspace/scratch/audit-six-high100-mod-normalization-retry-native-0001')
SOURCE_REVIEW=Path('/workspace/scratch/uniform-return40-six-high100-independent-review-0001')
MODULE='SeventeenOneU26OneReturn40SixHigh100Exclusion'
COMMIT='f7e7b89cd4d241b793fcb13c85e73062b88ac351'
READBACK='dc4c26eb359888bb9a91f1cb952bda7f5be36273'
SOURCE_ROOT='research/checkpoints/f86-seventeen-one-u26-one-return40-six-high100-exclusion-source-20261225'
PRIOR='584.7804392909926'
RECORDS=[]

def pin(path):
    p=Path(path);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
    return dict(bytes=n,sha256=s.hexdigest(),git_blob_sha1=g.hexdigest(),mode='100644')
def fp(b):
    if isinstance(b,str):b=b.encode()
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def check(name,passed,detail=None):
    RECORDS.append(dict(name=name,passed=bool(passed),detail=detail))
    if not passed:raise ValueError(name)
def write(path,data):
    p=ROOT/path;p.parent.mkdir(parents=True,exist_ok=True)
    p.write_text(json.dumps(data,ensure_ascii=False,indent=2)+'\n' if not isinstance(data,str) else data)
def load(path):return json.loads(Path(path).read_text())
def copy(src,dst):
    p=ROOT/dst;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,p)
    return dict(path=dst,binding=pin(p),original_path=str(src))
def module_of(path):
    s=str(path)
    return 'P196.'+s.split('/P196/',1)[1][:-6].replace('/','.') if '/P196/' in s else Path(s).stem

def main():
    plan=load(ROOT/'INPUT_RESTORATION_PLAN.json');b=load(BASE/'INPUT_BINDINGS.json');success=load(BASE/'CHECKED_PUBLICATION_COMPLETE.json');run=load(BASE/'LEAN_VERIFICATION.json')
    check('source42_checked_status',run['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and len(run['stages'])==3,success['candidate'])
    check('current_complete_cost',run['all_column50_seconds']==PRIOR,run['all_column50_seconds'])
    check('source42_three_stages_closed',all(x['returncode']==0 and x['timed_out'] is False for x in run['stages']),[x['stage'] for x in run['stages']])
    expected_source={'bytes':21699,'sha256':'7d5f2cd981c8bd028c3503ad02c6be763a6d51b0af8c56a43824b95556873a86','git_blob_sha1':'82cd409bd7b40af139637b515c74df180e47610e','mode':'100644'}
    expected_audit={'bytes':19222,'sha256':'cfef51ba15785659914376b814aa0dc27143636d2d30a88995ff80bc4cba7d1f','git_blob_sha1':'f8247aa01d8926c0c158c06b2055c6fd558464f7','mode':'100644'}
    sources={}
    for role,suffix,expected in [('source','.lean',expected_source),('audit','Audit.lean',expected_audit)]:
        src=SOURCE_PACKET/(MODULE+suffix);check('whole_current_'+role,pin(src)==expected,expected)
        dst=ROOT/'source'/(MODULE+suffix);dst.parent.mkdir(exist_ok=True)
        if dst.exists():check('retained_owned_source:'+role,pin(dst)==expected)
        else:shutil.copyfile(src,dst);dst.chmod(0o444)
        sources[role]=dict(path=str(dst),relative_path=dst.name,binding=pin(dst),permissions=0o444)
    parent=load(SOURCE_PACKET/'reference/PARENT_LEAN_VERIFICATION.json');raw=[]
    for path,binding in parent['dependency_objects_before'].items():raw.append(dict(module=module_of(path),path=path,binding=binding,origin='checked_parent_dependency'))
    raw.append(dict(module='SeventeenOneU26OneReturn40SevenRows49',path=None,binding=parent['object'],origin='checked_parent_result'))
    raw.extend(dict(module=x['module'],path=x['path'],binding=x['binding'],origin='checked_source42_dependency') for x in b['objects'])
    raw.append(dict(module='SixHigh100SamePredecessorExclusion',path=success['object_path'],binding=success['object'],origin='checked_source42_result'))
    by={}
    for x in raw:
        if x['module'] in by:check('same_duplicate_module:'+x['module'],by[x['module']][0]['binding']==x['binding'],x['binding'])
        by.setdefault(x['module'],[]).append(x)
    check('exact_union_cardinality',len(raw)==96 and len(by)==93 and plan['module_count']==93,dict(receipt_rows=len(raw),unique_modules=len(by)))
    objects=[]
    for module,x in sorted(plan['objects'].items()):
        src=Path(x['restore_from']);check('exact_restored_object:'+module,pin(src)==x['pin'],dict(path=str(src),binding=x['pin']))
        check('receipt_union_binding:'+module,by[module][0]['binding']==x['pin'])
        dst=ROOT/'objects'/(module.replace('.','/')+'.olean');dst.parent.mkdir(parents=True,exist_ok=True)
        if dst.exists():
            check('existing_preparation_object:'+module,pin(dst)==x['pin']);method='existing_exact_preparation'
        else:
            try:os.link(src,dst);method='hardlink_exact_preserved_permissions'
            except OSError:shutil.copyfile(src,dst);method='copy_exact_preserved_permissions'
        permissions=dst.stat().st_mode&0o777
        check('owned_restore_only_object:'+module,pin(dst)==x['pin'],dict(method=method,permissions=permissions))
        objects.append(dict(module=module,path=str(dst),binding=x['pin'],permissions=permissions,original_path=str(src),restoration=method,receipt_origins=by[module]))
    check('target_object_absent',not (ROOT/'objects'/(MODULE+'.olean')).exists())
    imports=re.findall(r'^import (.+)$',(ROOT/'source'/(MODULE+'.lean')).read_text(),re.M)
    check('two_exact_explicit_imports',imports==['SeventeenOneU26OneReturn40SevenRows49','SixHigh100SamePredecessorExclusion'],imports)
    search=dict(b['search_path']);search['LEAN_PATH']=str(ROOT/'objects')+':'+str(Path(b['runtime_root'])/'lean4/lib/lean')
    inputs=dict(schema=1,status='PREPARED_DISABLED_PENDING_ROOT_REVIEW',source_commit=COMMIT,source_readback=READBACK,source_root=SOURCE_ROOT,module=MODULE,runtime_root=b['runtime_root'],sources=sources,objects=objects,runtime_and_standard=b['runtime_and_standard'],runtime_map_reused_from=dict(candidate=success['candidate'],readback=success['readback'],input_bindings=pin(BASE/'INPUT_BINDINGS.json'),successful_three_stage_postchecks=True,standard_objects=1471,runtime_components=5),explicit_imports=imports,explicit_project_imports=imports,transitive_foundation='P196.Foundations.LychrelDigitSums',search_path=search,other_environment=b['other_environment'],new_native_processes=0,accepted_supplier_reruns=0,global_pool_change=False,P196='UNDECIDED')
    write('INPUT_BINDINGS.json',inputs)
    check('current_source_locator',inputs['source_root']==SOURCE_ROOT and inputs['source_commit']==COMMIT)
    check('runtime_map_exact_reuse',inputs['runtime_and_standard']==b['runtime_and_standard'] and len(inputs['runtime_and_standard'])==1476)
    old=(BASE/'verify_three_stages.py').read_text();current=old;groups=[]
    changes=[
        ('object_count','assert len(inputs[\'objects\'])==5 and','assert len(inputs[\'objects\'])==93 and'),
        ('postcheck_object_count',"return {'input_objects':5,","return {'input_objects':93,"),
        ('current_source_commit',"==inputs['source_commit']=='287c9d5fc07248a4585f7144186d8bf3992c8099'","==inputs['source_commit']=='"+COMMIT+"'"),
        ('current_module',"module=inputs['module'];assert module=='SixHigh100SamePredecessorExclusion'","module=inputs['module'];assert module=='"+MODULE+"'"),
        ('two_imports',"assert inputs['explicit_imports']==['SixFifteenFutureReturn','ThreeTwelveFutureFrame','Return40TwelveRows50','Return40SixPortScalars']","assert inputs['explicit_imports']==['SeventeenOneU26OneReturn40SevenRows49','SixHigh100SamePredecessorExclusion']"),
        ('accumulated_history',"assert prior==Decimal('565.6134037749926')","assert prior==Decimal('"+PRIOR+"')"),
        ('single_exact_endpoint',"names=['same_six_high100_excluded','same_actual_head_six_high100_excluded']","names=['same_u26_one_return40_six_high100_excluded']"),
        ('current_source_namespace',"source_names=['P196.Research.SixHigh100SamePredecessorExclusion.'+x for x in names]","source_names=['P196.Research."+MODULE+".'+x for x in names]")]
    for name,before,after in changes:
        check('unique_runner_edit:'+name,current.count(before)==1);current=current.replace(before,after);groups.append(dict(name=name,before=before,after=after,occurrences=1))
    inverse=current
    for x in reversed(groups):check('unique_runner_inverse:'+x['name'],inverse.count(x['after'])==1);inverse=inverse.replace(x['after'],x['before'])
    check('whole_runner_inverse',inverse==old,fp(old));write('verify_three_stages.py',current)
    write('RUNNER_DELTA.json',dict(schema=1,baseline_checked=success['candidate'],baseline_runner=pin(BASE/'verify_three_stages.py'),current_runner=fp(current),groups=groups,whole_inverse=True,limits_changed=False,native_executions=0))
    prior_copy=copy(BASE/'PRIOR_ATTEMPT_HISTORY.json','history/SOURCE42_PRIOR_ATTEMPT_HISTORY.json')
    completed_copy=copy(BASE/'LEAN_VERIFICATION.json','supplier/SOURCE42_LEAN_VERIFICATION.json')
    history=dict(schema=1,status='ALL_PRIOR_COLUMN50_COSTS_RETAINED',prior_consumed_seconds=PRIOR,cost_reset=False,previous_prior_consumed_seconds='565.6134037749926',previous_history=prior_copy,successful_source42_retry=completed_copy,source42_retry_charge_seconds=run['current_charge_seconds'],source42_processes=run['native_processes_started'],original_first_compile_failure_preserved=True,old_scalar_and_replay_timeouts_preserved=True,cause_of_historical_timeouts='UNESTABLISHED',new_actual50_native_processes=0)
    check('history_exact_decimal_join',Decimal(history['previous_prior_consumed_seconds'])+Decimal(history['source42_retry_charge_seconds'])==Decimal(PRIOR))
    write('PRIOR_ATTEMPT_HISTORY.json',history)
    copy(BASE/'verify_three_stages.py','reference/CHECKED_SOURCE42_RUNNER.py')
    copy(BASE/'CHECKED_PUBLICATION_COMPLETE.json','supplier/SOURCE42_CHECKED_PUBLICATION_COMPLETE.json')
    copy(BASE/'checked_readback/SOURCE_READBACK.json','supplier/SOURCE42_CHECKED_READBACK.json')
    copy(BASE/'source/SixHigh100SamePredecessorExclusion.lean','supplier/SixHigh100SamePredecessorExclusion.lean')
    copy(BASE/'source/SixHigh100SamePredecessorExclusionAudit.lean','supplier/SixHigh100SamePredecessorExclusionAudit.lean')
    copy(Path('/workspace/scratch/audit-six-high100-mod-normalization-source-0001/packet/SOURCE_DELTA.json'),'supplier/SOURCE42_SOURCE_DELTA.json')
    for stage in run['stages']:
        for key in ['log','resource_file']:copy(BASE/stage[key],'supplier/source42_stages/'+stage[key])
    copy(SOURCE_REVIEW/'packet/INDEPENDENT_SOURCE_REVIEW.json','source_review/INDEPENDENT_SOURCE_REVIEW.json')
    copy(SOURCE_REVIEW/'readback/SOURCE_READBACK.json','source_review/SOURCE_READBACK.json')
    copy(SOURCE_REVIEW/'PUBLICATION_COMPLETE.json','source_review/PUBLICATION_COMPLETE.json')
    copy(SOURCE_PACKET/'reference/PARENT_LEAN_VERIFICATION.json','supplier/PARENT_LEAN_VERIFICATION.json')
    for f in SOURCE_PACKET.rglob('*'):
        if f.is_file():copy(f,'source_candidate/'+str(f.relative_to(SOURCE_PACKET)))
    old42=(SOURCE_PACKET/'reference/SixHigh100SamePredecessorExclusion.lean').read_text();new42=(BASE/'source/SixHigh100SamePredecessorExclusion.lean').read_text();delta=load(ROOT/'supplier/SOURCE42_SOURCE_DELTA.json')['operations'][0]
    check('current_supplier_exact_one_site_inverse',new42.replace(delta['after'],delta['before'])==old42 and new42.count(delta['after'])==1)
    check('current_supplier_literal_audit_exact',(SOURCE_PACKET/'reference/SixHigh100SamePredecessorExclusionAudit.lean').read_bytes()==(BASE/'source/SixHigh100SamePredecessorExclusionAudit.lean').read_bytes())
    public_names=['same_six_high100_excluded','same_actual_head_six_high100_excluded'];headers={}
    for name in public_names:
        rx=r'^theorem '+name+r'\b[\s\S]*?(?= := by)';aa=re.search(rx,old42,re.M);bb=re.search(rx,new42,re.M);check('public_supplier_header_exact:'+name,aa is not None and bb is not None and aa.group()==bb.group());headers[name]=fp(bb.group())
    resolution=dict(schema=1,status='CURRENT_CHECKED_SUPPLIERS_RESOLVED_FOR_FIRST_NATIVE_PREPARATION',target_source=dict(commit=COMMIT,readback=READBACK,root=SOURCE_ROOT,source=expected_source,audit=expected_audit),genuine_source_review=dict(commit='13c8d88df7b46a605c82a8a133502bec1fe73f41',readback='d6fef55c5616348b45e4456930b3299060f0a9af',main=pin(ROOT/'source_review/INDEPENDENT_SOURCE_REVIEW.json')),current_source42=dict(candidate=success['candidate'],readback=success['readback'],object=success['object'],source=success['source'],audit=success['audit'],public_headers=headers,change='Exactly the saved rw-to-simp-only normalization; both interfaces and whole audit remain exact.'),parent_result=dict(source_commit='7d37fc2d07c579363bff37c7b1fba9e202e318fd',object=parent['object'],stages_reused=len(parent['stages'])),receipt_rows=96,unique_modules=93,duplicate_modules={n:v for n,v in by.items() if len(v)>1},frozen_metadata_qualification='The f7e7 source-only dependency statuses and earlier costs/claim are historical publication-phase fields. Current source42, SixPort, Twelve and SixFifteen checked statuses are supplied by the completed source42 closure. No frozen source or reference body was edited.',ThreeTwelve_qualification='Retain its existing three successful native stages plus DATA-only postprocess completion. No new decoder, replay, or report reconstruction is performed.',canonical_pool_admission=False,P196='UNDECIDED')
    write('CURRENT_DEPENDENCY_RESOLUTION.json',resolution)
    write('DISABLED_AUTHORITY.json',dict(schema=1,status='DISABLED_PENDING_CURRENT_ROOT_AUTHORITY_AND_PRELAUNCH_READBACK',native_enabled=False,proposed_agent=468,proposed_fence=2,proposed_task='p196-f86-u26-one-sevenrows49-column50-continuation',actual_approval=None,native_processes=0))
    limits=run['limits'];check('unchanged_native_limits',limits==dict(memory_bytes=8589934592,cpu_seconds=60,wall_seconds=60,stack_bytes=67108864,log_bytes=67108864,cpus=1,cpu=3),limits)
    write('NATIVE_PROPOSAL.json',dict(schema=1,status='DISABLED',module=MODULE,inputs=93,standard=1471,runtime=5,limits=limits,stages=['compile','official_replay','literal_audit'],processes_max=3,stop_first_failure=True,source_query='P196.Research.'+MODULE+'.same_u26_one_return40_six_high100_excluded',literal_query='literal_same_u26_one_return40_six_high100_excluded',prior_consumed_seconds=PRIOR,authority_pending=True,accepted_supplier_reruns=0,original196_endpoint=False,complete_parent_retained=True,new_caller_premises=0))
    write('PREPARATION_SCOPE.json',dict(schema=1,status='PASS_PREPARED_DISABLED',source_commit=COMMIT,source_readback=READBACK,source_root=SOURCE_ROOT,runner=pin(ROOT/'verify_three_stages.py'),inputs=pin(ROOT/'INPUT_BINDINGS.json'),history=pin(ROOT/'PRIOR_ATTEMPT_HISTORY.json'),source=expected_source,audit=expected_audit,runner_inverse_groups=8,receipt_rows=96,unique_input_modules=93,native_processes=0,accepted_supplier_reruns=0,source_changes=0,authority_pending=True))
    write('PREPARATION_DATA_REPORT.json',dict(schema=1,status='PASS',checks=len(RECORDS),failed=0,records=RECORDS,author62_executions=0,historical_suite_executions=0,native_executions=0))
    write('README.md','# Disabled first-native actual50 preparation\n\nThe unchanged 50-parameter actual-history source and full literal audit consume the checked SevenRows49 parent and the completed source42 module. All 96 saved receipt rows resolve to 93 exact logical modules; duplicate identities are explicit. The source42 one-line normalization is joined through exact public headers and its unchanged full audit. Historical pending-status text is preserved in the frozen source packet.\n\nNo native process has started. Root current authority and complete prelaunch readback are required before one CPU3 compile/replay/audit sequence. Prior column50 cost 584.7804392909926 seconds is retained.\n')
    print(json.dumps({'status':'PASS_PREPARED_DISABLED','checks':len(RECORDS),'failed':0,'unique_modules':93,'receipt_rows':96,'runner':pin(ROOT/'verify_three_stages.py'),'inputs':pin(ROOT/'INPUT_BINDINGS.json'),'source':expected_source,'audit':expected_audit,'prior':PRIOR,'native_processes':0},indent=2))

if __name__=='__main__':main()
