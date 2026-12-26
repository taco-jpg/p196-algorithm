"""Native632 static preparation. Never imports or executes a subject tool."""
from pathlib import Path
import copy
import hashlib
import json
import re
BASE=Path(__file__).resolve().parents[2]
ROOT=BASE/'native632'
OLD=BASE/'native631'
INTAKE=BASE/'native631_original_intake'
ROOT_INPUTS=BASE/'native632_root_scope'
PREFIX='research/checkpoints/ffba-left-tail-verified52/'
OLD_PROVIDER_PREFIX='original630-selected300-byte-provider-20261223'
OLD_CONTROL_PREFIX='native631-two-zero-following-runtime-controls-20261223'
PROVIDER_PREFIX='original631-selected301-byte-provider-20261223'
CONTROL_PREFIX='native632-two-late-zero-runtime-controls-20261223'
PREP_PREFIX='native632-author-preparation-20261223'
BRANCH='ci/ffba-two-late-zero-repair632-20261223'
WORKFLOW_PATH='.github/workflows/ffba-two-late-zero-native632.yml'
ARTIFACT_ID=17940148702
ARTIFACT_BYTES=974848941
ARTIFACT_SHA='55338a7be7f216ebb4f6eb6c89b55fdbe604d63aca5bf24b6314067e743d0543'
ORIGINAL_RUN=52021080606
ORIGINAL_JOB=160845363268
ORIGINAL_HEAD='8f4d442a03134fdcefe95e917935306ea6d3dea7'
MAIN_ROOT='p196_native631_two_zero_following_remaining/lean'
RUNTIME_SUFFIX='p196_native631_original630_copy300/runtime/P196_Completion36_Runtime_51818078399.zip'
NEW_PROVIDER_WORK='p196_native632_original631_copy301'
NEW_TARGET_WORK='p196_native632_two_late_zero_remaining'
DOWNLOAD_NAME='P196_Original631_52021080606.zip'
PAIR_BYTES=203501013
RUNTIME_BYTES=560416578
TOTAL_BYTES=763917591
MINIMUM_FREE=1805875396
CORE_SHA='94daf1f156615d420a8dff04eb6902244cefab06da18e0840d989ef991a16956'
AUTHORITY_COMMIT='0a5fcaf3cc16fe04a7c3813cccda0d068c2caf09'
AUTHORITY_TREE='f9f56298af4ff5f00120c81f63f0281595c611be'
REPAIR_DIR=BASE/'two_late_zero_repaira0aa'

def require(value,message):
    if not value: raise AssertionError(message)

def identity(value):
    raw=value.encode() if isinstance(value,str) else value
    return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}

def text(path): return path.read_text(encoding='utf-8')
def js(value): return json.dumps(value,indent=2,ensure_ascii=False)+'\n'
def read_json(path): return json.loads(text(path))
def put(relative,value):
    path=ROOT/relative
    require(ROOT in path.parents,'Preparation destination')
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(value if isinstance(value,str) else js(value),encoding='utf-8')
    return path
def literal_map(value,mapping):
    pattern='|'.join(re.escape(k) for k in sorted(mapping,key=len,reverse=True))
    return re.sub(pattern,lambda m:mapping[m.group()],value)
def integer_map(value,mapping):
    return re.sub(r'\b[0-9]+\b',lambda m:str(mapping[int(m.group())]) if int(m.group()) in mapping else m.group(),value)
def line_inverse(before,after):
    a,b=before.splitlines(keepends=True),after.splitlines(keepends=True)
    require(len(a)==len(b),'Line counts')
    edits=[{'line':i+1,'before':x,'after':y} for i,(x,y) in enumerate(zip(a,b)) if x!=y]
    forward,reverse=a[:],b[:]
    for e in edits:
        i=e['line']-1
        require(forward[i]==e['before'] and reverse[i]==e['after'],'Line identity')
        forward[i],reverse[i]=e['after'],e['before']
    require(''.join(forward)==after and ''.join(reverse)==before,'Whole inverse')
    return {'before':identity(before),'after':identity(after),'edits':edits,'forward_exact':True,'inverse_exact':True}

CORE_TEXT=text(INTAKE/'core636.json');CORE=json.loads(CORE_TEXT)
require(identity(CORE_TEXT)=={'bytes':272565,'sha256':CORE_SHA,'git_blob':'dfda1f4a3f02dddda84b8cb9216e15802b75dd79'} and CORE['accepted_count']==636,'Exact current636 core')
ACCEPTANCE_TEXT=text(INTAKE/'acceptance636.json');ACCEPTANCE=json.loads(ACCEPTANCE_TEXT)
require(identity(ACCEPTANCE_TEXT)['sha256']=='82be88245f9fa4a042905ff9f02b367040e7bd24d9aba4c08f127fd0c4762606','Exact acceptance636')
OLD_PLAN_TEXT=text(OLD/'controls/target_plan.json');OLD_PLAN=json.loads(OLD_PLAN_TEXT)
OLD_SELECTED_TEXT=text(OLD/'provider/selected300_pairs.json');OLD_SELECTED=json.loads(OLD_SELECTED_TEXT)
SCOPE_TEXT=text(ROOT_INPUTS/'ROOT_SCOPE.json');SCOPE=json.loads(SCOPE_TEXT)
require(identity(SCOPE_TEXT)['sha256']=='53d8ea5c1c5e245f91f5e78bda406892876eb66b7155bfe9bd39b2e041fe2267','Exact Root17/84/301 scope')
require(SCOPE['accepted_count']==636 and len(SCOPE['targets'])==17 and SCOPE['audits']==84 and len(SCOPE['accepted_closure'])==301,'Root scope counts')
require(SCOPE['targets']==OLD_PLAN['targets'][1:],'Root original17 target records')
require(SCOPE['candidate_parent']==AUTHORITY_COMMIT and SCOPE['candidate_parent_tree']==AUTHORITY_TREE and SCOPE['inherited_workflows']==64,'Fixed base')
require(SCOPE['proof_archive_suffix_root']==MAIN_ROOT and SCOPE['runtime_archive_suffix']==RUNTIME_SUFFIX,'Exact executed layout')
PAIRS=SCOPE['accepted_closure']
CLOSURE={'schema':'p196-native632-accepted301-closure/v1','accepted_count':636,'core_sha256':CORE_SHA,'targets':[t['module'] for t in SCOPE['targets']],'pairs':PAIRS,'root_scope_sha256':identity(SCOPE_TEXT)['sha256'],'serialization':'Pairs copied literally from exact Root scope.accepted_closure; standalone formatting is author-generated.'}
CLOSURE_TEXT=js(CLOSURE)
CANDIDATE_TEXT=text(ROOT_INPUTS/'executed631_candidate_binding.json');CANDIDATE=json.loads(CANDIDATE_TEXT)
require(identity(CANDIDATE_TEXT)['sha256']=='0ae03cab27c91da239099c7e96bfba5f3ce15b86fafdf43027dbb223ad0b2e4a','Exact executed631 binding')
ACTUAL=CANDIDATE['candidate']
require(CANDIDATE['status']=='PASS_COMPLETE_FIXED_CANDIDATE_AND_ONCE_EXECUTION_BINDING' and ACTUAL['candidate']==ORIGINAL_HEAD and ACTUAL['tree']=='755cd6775683c82ad51a157d7f00bfb05376fae2','Exact executed candidate/tree')
OLD_BINDING_TEXT=text(OLD/'LOCAL_BINDING.json');OLD_BINDING=json.loads(OLD_BINDING_TEXT)
for row in OLD_BINDING['files']:
    p=OLD/row['section']/row['path']
    require(identity(p.read_bytes())=={'bytes':row['bytes'],'sha256':row['sha256'],'git_blob':row['computed_git_blob']},'Baseline author bytes:'+row['path'])
prior_peer=CANDIDATE['complete_cap_report']
require(prior_peer==read_json(BASE/'native631_cap_peer/review.json'),'Complete Cap2847 report literal in Root binding')
for key,path in [('author_map',OLD/'COMPLETE_RECOVERY_MAP.json'),('author_binding',OLD/'LOCAL_BINDING.json')]:
    p=prior_peer[key]
    require(identity(path.read_bytes())['sha256']==p['sha256'] and path.stat().st_size==p['bytes'],'Root adopted baseline '+key)
actual_files={r['path']:(r['sha'],r['bytes']) for r in ACTUAL['actual_files']}
for row in OLD_BINDING['files']:
    if row['section'] not in ['provider','controls']: continue
    prefix=OLD_PROVIDER_PREFIX if row['section']=='provider' else OLD_CONTROL_PREFIX
    expected=(row['computed_git_blob'],row['bytes'])
    require(actual_files.get(PREFIX+prefix+'/'+row['path'])==expected,'Actual executed sibling:'+row['path'])
require(actual_files['.github/workflows/ffba-two-zero-following-native631.yml']==(identity(text(OLD/'controls/workflow.template.yml.txt'))['git_blob'],4756),'Actual active631 workflow')
intake_inputs=read_json(INTAKE/'intake_inputs.json')
require(intake_inputs['plan_text']==OLD_PLAN_TEXT and intake_inputs['batch']['plan_sha256']==identity(OLD_PLAN_TEXT)['sha256'],'Actual original631 plan')
REPAIR=text(REPAIR_DIR/'RootEightPhaseFortyThreeTwoLateZero.lean')
require(identity(REPAIR)=={'bytes':14284,'sha256':'7c7989f3f34d36661cb0230f2072193dff4874584214a5dc757aa7cedcccec87','git_blob':'08e543dc3ac99f523408f4eef3bf38974b84c92f'},'Exact7c798 repair')
TARGETS=copy.deepcopy(OLD_PLAN['targets'][1:])
TARGETS[0].update(source_sha256=identity(REPAIR)['sha256'],source_git_blob=identity(REPAIR)['git_blob'],source_bytes=identity(REPAIR)['bytes'])
peer_config=ROOT/'preparation/repair_peer_binding.json'
REPAIR_PEER=read_json(peer_config) if peer_config.exists() else None
TARGETS[0]['source_review']={'status':'COMPLETE_INDEPENDENT_REPAIR_REVIEW_ATTACHED' if REPAIR_PEER else 'PENDING_INDEPENDENT_CAP_REPAIR_REVIEW_BEFORE_SEAL','path':'adopted_peers/target_01_repair_cap_peer.json','new_gate_native_status':'PENDING_FIRST_EXECUTION_OF_REPAIRED_7C798','source_only_author_packet':identity((REPAIR_DIR/'COMPLETE_AUTHOR_MAP.json').read_bytes()),'prior_full_source_review':copy.deepcopy(OLD_PLAN['targets'][1]['source_review']),'prior_failed_source':{'source_sha256':OLD_PLAN['targets'][1]['source_sha256'],'source_git_blob':OLD_PLAN['targets'][1]['source_git_blob'],'original_run':ORIGINAL_RUN,'position':2,'compile_status':'EXIT_1_DETERMINISTIC_4M_HEARTBEAT_TIMEOUTS_AND_CASCADE','checker_status':'UNSTARTED','accepted':False,'original_log':'PERMANENTLY_CLOSED_NO_REACQUISITION'}}
if REPAIR_PEER:
    report=text(BASE/REPAIR_PEER['report_relative'])
    require(identity(report)==REPAIR_PEER['report'],'Exact independent repair peer')
    TARGETS[0]['source_review'].update(REPAIR_PEER['report'],checks=REPAIR_PEER['checks'],complete_report_read=True)
AUTHORITY={r['module']:{'ordinal':i+1,**r} for i,r in enumerate(CORE['pairs'])}
needed,prior=set(),set()
def visit(module):
    if not module.startswith('P196.') or module in needed: return
    require(module in AUTHORITY,'Missing accepted dependency:'+module)
    needed.add(module)
    for child in AUTHORITY[module]['imports']: visit(child)
for target in TARGETS:
    require(target['module'] not in AUTHORITY and target['module'] not in prior,'Accepted/duplicate target')
    for dep in target['direct_imports']:
        if dep not in prior: visit(dep)
    prior.add(target['module'])
require([r for r in AUTHORITY.values() if r['module'] in needed]==PAIRS,'Independent exact301 closure')
require(len(TARGETS)==17 and len(PAIRS)==301 and sum(len(t['expected_audits']) for t in TARGETS)==84,'Fixed17/84/301')
require(TARGETS[1:]==OLD_PLAN['targets'][2:] and sum(t['source_bytes'] for t in TARGETS)==235178,'Literal old631 targets3-18 and exact bytes')
require(PAIRS[:-1]==read_json(OLD/'controls/accepted300_closure.json')['pairs'] and PAIRS[-1]['ordinal']==636,'Only accepted636 appended')
SELECTED=copy.deepcopy(OLD_SELECTED)
for row in SELECTED:
    row['original_location'],row['provenance']=MAIN_ROOT,'ORIGINAL631_SELECTED300_INPUT'
    for kind in ['source','object']:
        row[kind]['archive_suffix']=MAIN_ROOT+'/'+row[kind]['relative']
        row[kind]['original_absolute_path']='/home/runner/work/_temp/'+row[kind]['archive_suffix']
        row[kind]['full_archive_member']=None
successes=ACCEPTANCE['successful_targets']
require(len(successes)==1 and ACCEPTANCE['accepted_ordinals']==[636] and ACCEPTANCE['whole_batch_acceptance'] is False,'Exact one original631 success')
for pair,success,old_target in zip(PAIRS[-1:],successes,OLD_PLAN['targets'][:1]):
    new_pair={**pair,'original_location':MAIN_ROOT,'provenance':'ORIGINAL631_ACCEPTED_PREFIX_TARGET'}
    require(new_pair['module']==success['module']==old_target['module'],'Exact accepted prefix module')
    for kind,extension,size in [('source','.lean',old_target['source_bytes']),('object','.olean',success['object_bytes'])]:
        relative=new_pair['module'].replace('.','/')+extension;suffix=MAIN_ROOT+'/'+relative
        new_pair[kind]={'relative':relative,'original_absolute_path':'/home/runner/work/_temp/'+suffix,'archive_suffix':suffix,'full_archive_member':None,'bytes':size,'sha256':new_pair[kind+'_sha256'],'mode':'0444'}
    require(new_pair['source']['original_absolute_path']==success['original_builder_result']['source'] and new_pair['object']['original_absolute_path']==success['object_path'],'Exact original631 byte paths')
    SELECTED.append(new_pair)
require(sum(r['source']['bytes']+r['object']['bytes'] for r in SELECTED)==PAIR_BYTES,'Exact selected proof bytes')
require(PAIR_BYTES+RUNTIME_BYTES==TOTAL_BYTES and ARTIFACT_BYTES+TOTAL_BYTES+64*1024*1024==MINIMUM_FREE,'Exact transport bounds')
