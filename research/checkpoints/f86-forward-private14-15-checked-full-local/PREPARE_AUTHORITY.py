import hashlib,json,pathlib,re,shutil
B=pathlib.Path(__file__).resolve().parent
F=pathlib.Path('/workspace/scratch/root64-forward-private14-normalization112/packet')
P=pathlib.Path('/workspace/scratch/cap-forward-private14-review-0001')
O=pathlib.Path('/workspace/scratch/root64-forward-private15-full110')
M=pathlib.Path('/workspace/scratch/root64-middle-predecessor-full106/full_local')
def fp(path):
    x=pathlib.Path(path).read_bytes()
    return {'bytes':len(x),'sha256':hashlib.sha256(x).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(x)).encode()+b'\0'+x).hexdigest(),'mode':'100644'}
def read(path):return json.loads(pathlib.Path(path).read_text())
def put(name,value):(B/name).write_text(json.dumps(value,indent=2,ensure_ascii=False)+'\n')
checks=[]
def check(label,condition):
    assert condition,label
    checks.append({'check':label,'pass':True})
peer=read(P/'packet/INDEPENDENT_SOURCE_REVIEW.json');side=read(P/'readback/LOCAL_REVIEW_READBACK.json')
check('peer exact75,728-byte whole source review',fp(P/'packet/INDEPENDENT_SOURCE_REVIEW.json')['sha256']=='b81cf06ad2762860c25c840ed1e93c9008429a33257d69b1b65c09148a5f051f')
check('peer exact whole local readback',fp(P/'readback/LOCAL_REVIEW_READBACK.json')['sha256']=='6d2907606dbc3de564fe6be38e8a8514f871f050334b6c676ce29c575ff8006f')
check('peer source-only classification',peer['status']=='PASS_UNCOMPILED' and not peer['compiled'] and not peer['native_acceptance'])
check('150 current independent checks, zero failures',peer['static_verification']['check_count']==150 and peer['static_verification']['failed']==0)
check('candidate matches published exact source',peer['candidate']['commit']=='3a5a5929db64ee3f3cbac504014bbeacda2aa9c7' and peer['candidate']['whole_tree']=='b367af448ae1bdbf2f563329d06a7d63bd546c3b')
check('whole original17/14/five unchanged',peer['original_binders']==17 and peer['original_premises']==14 and peer['conclusion_implications']==5 and peer['additional_public_premises']==0)
check('all16 headers and other15 bodies unchanged',peer['all_existing_headers_unchanged']==16 and peer['other_whole_declarations_unchanged']==15)
check('checked private15 and full public suffix unchanged',peer['private15_same_checked_body'] and peer['entire_public_suffix_unchanged'] and not peer['public_proof_changed'])
check('no requested source correction',not peer['source_correction_requested'])
for row in side['all_local_rows']:
    path=P/'packet'/row['path'];check('peer whole '+row['path'],all(fp(path)[k]==row[k] for k in ['bytes','sha256','git_blob_sha1','mode']))
for path in sorted((P/'readback').iterdir()):
    if path.is_file():
        data=path.read_bytes();check('whole sidecar '+path.name,len(data)>0)
coverage=peer['current_candidate_coverage']['complete_rows']
check('exact eight candidate files',len(coverage)==8 and set(coverage)=={p.name for p in F.iterdir() if p.is_file()})
for name,expected in coverage.items():check('candidate whole '+name,fp(F/name)==expected)
root=read(F.parent/'CACHED_ROOT_READBACK.json')
check('prior candidate Git whole readback was complete',root['status']=='PASS_ROOT_WHOLE_PUBLICATION_READBACK' and len(root['readbacks'])==8)
before=(F/'FULL_SOURCE_BEFORE.lean.txt').read_text();after=(F/'FULL_SOURCE_REPAIRED.lean.txt').read_text();replacements=read(F/'EXACT_REPLACEMENTS.json')
changed=before
for n,row in enumerate(replacements):
    check('unique old replacement '+str(n),changed.count(row['old'])==1)
    changed=changed.replace(row['old'],row['new'],1)
check('exact two replacements reconstruct entire candidate',len(replacements)==2 and changed==after)
inverse=after
for row in reversed(replacements):
    check('unique inverse replacement',inverse.count(row['new'])==1)
    inverse=inverse.replace(row['new'],row['old'],1)
check('whole inverse restores predecessor',inverse==before)
old=read(O/'FORWARD_REPAIR_ADMISSION.json')
check('prior checked-private15 source admission preserved',old['status']=='PASS_ROOT_FULL_SOURCE_ADMISSION' and fp(F/'FULL_SOURCE_BEFORE.lean.txt')==old['new_source'])
check('literal audit unchanged from prior reviewed full input',fp(F/'FULL_AUDIT_UNCHANGED.lean.txt')==old['unchanged_audit'])
failed=read(O/'target_00/RUN.json')
check('actual prior full failed once, no replay/audit/object',failed['status']=='FAILED_COMPILE' and len(failed['stages'])==1 and 'object' not in failed and failed['stages'][0]['returncode']==1)
check('actual failed duration is the reviewed value',failed['stages'][0]['seconds']==peer['actual_failure']['seconds']==71.74503362700125)
check('actual failure log binding unchanged',fp(O/'target_00/compile.log')==failed['stages'][0]['log'])
log=(O/'target_00/compile.log').read_text()
check('actual two private14 errors',':481:' in log and ':494:' in log and log.count('error:')==2)
check('failed sorryAx explicitly rejected','sorryAx' in log and not (O/'objects/P196/Actual196NongrowthAdjacency/OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveForward.olean').exists())
for dirname in ['peer_packet','peer_readback']:(B/dirname).mkdir(exist_ok=False)
for p in sorted((P/'packet').rglob('*')):
    if p.is_file():dst=B/'peer_packet'/p.relative_to(P/'packet');dst.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,dst)
for p in sorted((P/'readback').iterdir()):
    if p.is_file():shutil.copy2(p,B/'peer_readback'/p.name)
put('ROOT_CURRENT_SOURCE_REVIEW.json',{'schema':1,'status':'PASS_ROOT_CURRENT_WHOLE_SOURCE_RECONCILIATION','checks':checks,'count':len(checks),'peer_current_checks':150,'historical355_suite_rerun':0,'prior_private15_admission':fp(O/'FORWARD_REPAIR_ADMISSION.json'),'peer_review':fp(P/'packet/INDEPENDENT_SOURCE_REVIEW.json'),'peer_local_readback':fp(P/'readback/LOCAL_REVIEW_READBACK.json'),'publication_qualification':'Candidate3a5a already whole-published; genuine peer and new authority are saved locally with whole-body readback. Their Git publication is pending the shared provider quota. No missing Git readback is claimed complete.','native_processes':0,'P196':'UNDECIDED'})
admission={'schema':1,'status':'PASS_ROOT_FULL_SOURCE_ADMISSION','candidate':'3a5a5929db64ee3f3cbac504014bbeacda2aa9c7','source_root':'research/checkpoints/f86-forward-private14-carry-normalization-repair','new_source':fp(F/'FULL_SOURCE_REPAIRED.lean.txt'),'unchanged_audit':fp(F/'FULL_AUDIT_UNCHANGED.lean.txt'),'original_candidate':old['original_candidate'],'original_source':old['original_source'],'genuine_peer':{'publication_status':'LOCAL_COMPLETE_GIT_PUBLICATION_PENDING_SHARED_QUOTA','review':fp(P/'packet/INDEPENDENT_SOURCE_REVIEW.json'),'local_readback':fp(P/'readback/LOCAL_REVIEW_READBACK.json'),'current_independent_checks':150,'prior_private15_genuine_peer':old['genuine_peer']},'root_review':fp(B/'ROOT_CURRENT_SOURCE_REVIEW.json'),'prior_private15_full_failure':'e2c6040ac0d3c082e208e3f45637de2ce5cb7174','checked_private15_body_retained':True,'full_consumer_already_compiled':False,'accepted_dependency_rebuilds':0,'old_provider_requests':0,'P196':'UNDECIDED'}
put('FORWARD_REPAIR_ADMISSION.json',admission)
claim=read(B/'CURRENT_CLAIM.json');check('current distinct own full task',claim['taskId']=='p196-r64-forward-private14-15-local-full-verification' and claim['agentNumber']==64 and claim['status']=='active')
authority={'schema':1,'task_id':claim['taskId'],'agent':64,'fence':claim['fence'],'wrapper':fp(B/'RUN_TARGET_LOCAL.py'),'targets':fp(B/'EXACT_FIVE_TARGETS.json'),'source_admission':fp(B/'FIVE_SOURCE_ADMISSION.json'),'middle_run':fp(M/'RUN.json'),'pins':fp('/workspace/scratch/root64-middle-local-diagnostic102/ROOT_PREPARATION_REVIEW.json'),'forward_repair_admission':fp(B/'FORWARD_REPAIR_ADMISSION.json'),'limits':{'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864},'allowed_stages':['compile','official_replay','full_literal_audit'],'authorized_indices':[0],'maximum_targets':1,'accepted_dependency_rebuilds':0,'original_requests':0,'provider_calls':0,'historical_route_acceptance':False,'full5145_equivalence':False,'selected_repair':admission['candidate'],'prior_full_failure_closed':admission['prior_private15_full_failure'],'input_staging':'Same-device hardlinks from checked Middle full_local objects; all exact original and staged input hashes checked before and after stages.','scope':'Distinct local full Forward check of reviewed private14+15 repair, original17/14/five and original20618-byte literal audit unchanged. Reuse accepted63 and checked Middle. Later indices are not authorized by this record.','authorization_basis':'Existing user research and local compile authorization; current Root64 distinct task claim and genuine bounded source review. No new external service invocation or original provider rerun.','publication_status':'LOCAL_PRELAUNCH_COMPLETE_GIT_PUBLICATION_PENDING_SHARED_QUOTA','native_processes_so_far':0}
put('FIVE_LOCAL_AUTHORITY.json',authority)
put('PRELAUNCH_MANIFEST.json',{str(p.relative_to(B)):fp(p) for p in sorted(B.rglob('*')) if p.is_file() and p.name!='PRELAUNCH_MANIFEST.json'})
print(json.dumps({'status':'PASS_LOCAL_PRELAUNCH','root_checks':len(checks),'independent_checks':150,'candidate':admission['candidate'],'authority':fp(B/'FIVE_LOCAL_AUTHORITY.json'),'admission':fp(B/'FORWARD_REPAIR_ADMISSION.json'),'wrapper':authority['wrapper'],'manifest':fp(B/'PRELAUNCH_MANIFEST.json'),'git_publication_pending':True,'native_processes':0}))
