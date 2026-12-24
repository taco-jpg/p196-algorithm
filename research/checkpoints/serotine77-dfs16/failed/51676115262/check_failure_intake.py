from pathlib import Path
import hashlib, io, json, re, zipfile
ROOT=Path('/tmp/p196_r77_dfs16/attempts/51676115262')
ZIP=ROOT/'P196_DFS16_Attempt_51676115262.zip'
CANDIDATE='6ac5d0350bf4e2244fdf336a513d78158cc2880d'
MODULE='P196.K1WindowRetention.DFS'
checks=[]
def check(n,c):
    if not c:raise AssertionError(n)
    checks.append(n)
def sha(b):return hashlib.sha256(b).hexdigest()
def binding(b):return {'bytes':len(b),'sha256':sha(b)}
api=json.loads((ROOT/'api_metadata.json').read_text())
check('actual failed source candidate',api['run']['id']==51676115262 and api['run']['head_sha']==CANDIDATE and api['run']['conclusion']=='failure')
job=next(j for j in api['jobs'] if j['id']==159739969012)
check('actual failed job',job['run_id']==51676115262 and job['conclusion']=='failure')
art=next(a for a in api['artifacts']['artifacts'] if a['id']==17805306461)
check('original artifact metadata',art['size_in_bytes']==5653324 and art['digest']=='sha256:fadabb0758c177796d268b28930f25b605824386db118fd0c2d75492242881fd')
check('original artifact exact bytes',binding(ZIP.read_bytes())=={'bytes':5653324,'sha256':'fadabb0758c177796d268b28930f25b605824386db118fd0c2d75492242881fd'})
z=zipfile.ZipFile(ZIP)
names=z.namelist()
check('57 unique original evidence files',len(names)==len(set(names))==57)
evidence={}
for n in names:
    rel=Path(n)
    check(n+' safe member path',not rel.is_absolute() and '..' not in rel.parts)
    data=z.read(n);evidence[n]=binding(data)
    dst=ROOT/'raw'/n;dst.parent.mkdir(parents=True,exist_ok=True)
    if dst.exists():check(n+' retained exact bytes',dst.read_bytes()==data)
    else:dst.write_bytes(data)
def j(n):return json.loads(z.read(n))
manifest=j('manifest.json');plan=j('input_plan.json')
check('ready manifest actual pin',sha(z.read('manifest.json'))=='560ba93ca0da2bb3fe763756224c4fce7be07c8c8cd173c5eec251e8dfa64515')
check('frozen controller actual pin',sha(z.read('controller.py'))=='a8f8368dbe070b4170cfa5810d06d40b572c4c2ecd3dd7186246cac787fc48ab')
check('frozen helper actual pin',sha(z.read('bounded.py'))=='aa23bc3c4157176593f53dfdc12fc1acf385dfac4d15f19aa982dcfac3ee587a')
check('frozen input plan actual pin',sha(z.read('input_plan.json'))=='83deea80906f3cbe0a608cb3a7a20cb75615198ce87ffaaee9d7f4e673d315e5')
check('actual executed workflow pin',sha(z.read('executed-workflow.yml'))=='e05514682a694dfb5d9af4e3033e4392703ccab56b0097b5d50a0a4c7556a6af')
for n in ['controller.py','bounded.py','manifest.json','input_plan.json']:
    check(n+' duplicated control bytes agree',z.read(n)==z.read('controls/'+n))
inv=j('invocation.json')
check('actual invocation',inv['GITHUB_SHA']==CANDIDATE and inv['GITHUB_RUN_ID']=='51676115262' and inv['GITHUB_RUN_ATTEMPT']=='1')
check('sole target 16 endpoints',plan['target_order']==[MODULE] and manifest['new_endpoint_count']==16)
target=plan['targets'][MODULE]
src=z.read('payload/'+target['source']);audit=z.read('target/AuditTarget.lean')
check('original source exact',binding(src)=={'bytes':15467,'sha256':'282ec74ed9a1e1bd4efe424c9cfe66f3de107a788f4cf6265b87f5f1591c4e5e'})
check('original imported audit exact',binding(audit)=={'bytes':6951,'sha256':'f3ee218ad7dfa0005797b83526a78c9e05ef2c984e1cf29f46a7a859db16051a'})
check('retained target source matches controls',src==z.read('controls/source/DFS.lean.txt'))
check('retained target audit matches controls',audit==z.read('controls/source/ImportedAudit.explicit.lean.txt'))
check('source has no sorry/admit/custom axiom/native_decide',not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',src.decode()+audit.decode()))
check('exact intended audit queries',re.findall(r'^#print axioms (\S+)\s*$',audit.decode(),re.M)==target['endpoints'])
prepared=j('prepared.json');runtime=j('runtime.json');primary=j('target/strict-object-verification.json');global_rec=j('global-verification.json');compile_rec=j('target/strict-compile.json');bootstrap=j('official-checker-bootstrap.json')
check('preparation genuinely completed',prepared['status']=='prepared' and prepared['source_commit']==CANDIDATE)
check('preparation exact counts',prepared['exact_source_count']==7 and prepared['exact_object_count']==6)
check('original archive transport checked',prepared['archive_sha256']=='046808fe775c8f004fc1d18920816cec30b0086c1676d2aa7fb1158b5c1ac54f' and prepared['archive_bytes']==4773561)
check('all original part records exact',prepared['transport_parts']==plan['transport']['parts'])
original=z.read('original_inputs/nat12-original.zip')
check('original accepted archive unchanged',binding(original)=={'bytes':4773561,'sha256':'046808fe775c8f004fc1d18920816cec30b0086c1676d2aa7fb1158b5c1ac54f'})
old=zipfile.ZipFile(io.BytesIO(original));observed={}
for module,pin in plan['accepted_modules'].items():
    s=z.read('payload/'+pin['source']);b=z.read('payload/'+pin['object'])
    check(module+' source old/archive/final identity',s==old.read(pin['source_archive_member']) and sha(s)==pin['source_sha256'] and len(s)==pin['source_bytes'])
    check(module+' object old/archive/final identity',b==old.read(pin['object_archive_member']) and sha(b)==pin['object_sha256'] and len(b)==pin['object_bytes'])
    observed[module]={'source_sha256':sha(s),'object_sha256':sha(b),'source_bytes':len(s),'object_bytes':len(b)}
check('all six imports before/final unchanged',len(observed)==6 and observed==primary['import_pairs_before']==prepared['observed_input_pairs'])
check('exact six object inventory',{n for n in names if n.startswith('payload/lib/') and n.endswith('.olean')}=={'payload/'+v['object'] for v in plan['accepted_modules'].values()})
check('no DFS object generated','payload/'+target['object'] not in names and 'object_sha256' not in primary and 'failure_observed_object_sha256' not in primary)
check('Norm original non-strict qualification',plan['norm_qualification']['warning_as_error'] is False and primary['norm_original_warning_as_error'] is False)
check('zero accepted dependency executions',primary['accepted_dependency_compilations']==primary['accepted_dependency_replays']==global_rec['accepted_dependency_compilations']==global_rec['accepted_dependency_replays']==0)
check('runtime actually passed',runtime['status']=='passed' and runtime['source_commit']==CANDIDATE)
check('official compiler pin',runtime['compiler_sha256']==primary['compiler_sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023')
check('official checker pin',runtime['checker_sha256']==primary['checker_sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9')
check('official checker source',runtime['checker_source_commit']=='e11f65c651edd58d68ba260015d2bfde5102cd7f')
check('official release archive',runtime['official_release_archive_sha256']=='6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe')
check('runtime receipt hash bound',sha(z.read('runtime.json'))==primary['runtime_receipt_sha256'])
check('bootstrap actual pass',runtime['actions']==[bootstrap] and bootstrap['passed'] is True and bootstrap['exit_code']==0)
check('bootstrap log hash',sha(z.read('official-checker-bootstrap.log'))==bootstrap['log_sha256'])
check('primary actual failed strict compile',primary['status']=='failed' and primary['actions']==[compile_rec] and compile_rec['passed'] is False and compile_rec['exit_code']==1 and compile_rec['wall_timeout'] is False)
check('global actual failed strict compile',global_rec['status']=='failed' and global_rec['failed_stage']=='strict-compile' and global_rec['receipt_sha256']==sha(z.read('target/strict-object-verification.json')))
check('no replay or imported audit stage files',not any('official-same-object-replay' in n or 'imported-types-and-axioms' in n for n in names))
check('failed compiler real strict flags',compile_rec['command'][1:6]==manifest['strict_flags'])
check('failed compiler source/object paths',compile_rec['command'][-1].endswith('/payload/'+target['source']) and compile_rec['command'][-2].endswith('/payload/'+target['object']))
check('compile limits preserved',compile_rec['address_space_bytes']==4294967296 and compile_rec['cpu_seconds_limit']==compile_rec['wall_seconds_limit']==1200 and len(compile_rec['cpu_affinity'])==1 and compile_rec['stack_bytes']==67108864 and compile_rec['LEAN_NUM_THREADS']=='1')
log=z.read('target/strict-compile.log')
check('actual compile log bound',binding(log)=={'bytes':3167,'sha256':'215bcbf369616c3837ec2c14d4e8341e5476ca4c7499ed4a2832d067112e8a9d'} and sha(log)==compile_rec['log_sha256'])
jobtext=(ROOT/'raw_job_159739969012.log').read_text();matches=[]
for line in jobtext.splitlines():
    marker=line.find('{"status": "failed", "label": "strict-compile"')
    if marker>=0:matches.append(json.loads(line[marker:]))
check('raw GitHub stdout exact stage record',matches==[compile_rec])
errors=[{'line':int(a),'column':int(b),'message':c} for a,b,c in re.findall(r'DFS\.lean:(\d+):(\d+): error: ([^\n]+)',log.decode())]
check('four genuine unsolved goals',errors==[{'line':n,'column':c,'message':'unsolved goals'} for n,c in [(107,2),(284,8),(285,6),(292,2)]])
axioms={n:[a.strip() for a in body.split(',') if a.strip()] for n,body in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log.decode())}
check('sixteen diagnostic axiom rows',set(axioms)==set(target['endpoints']) and len(axioms)==16)
sorry=[n for n,ls in axioms.items() if 'sorryAx' in ls]
check('failed elaboration sorryAx diagnostics retained',len(sorry)>0)
steps={s['number']:s for s in job['steps']}
check('preflight/restore/runtime succeeded',all(steps[n]['conclusion']=='success' for n in [4,5,6,7]))
check('native target failure retained',steps[8]['conclusion']=='failure')
check('receipt exposure and original upload succeeded',steps[9]['conclusion']==steps[10]['conclusion']=='success')
report={'schema':'p196-dfs16-independent-actual-failure-intake-v1','intake_status':'PASS_EXACT_FAILURE_EVIDENCE_VERIFIED','proof_verification_status':'FAILED_STRICT_COMPILE','new_accepted_endpoints':0,
 'provenance':{'repository':'taco-jpg/p196-algorithm','candidate':CANDIDATE,'run_id':51676115262,'job_id':159739969012,'attempt':1,'artifact_id':17805306461,'artifact_file_id':api['library_file_id'],'original_zip':{'path':str(ZIP),**binding(ZIP.read_bytes())}},
 'expected_scope':{'module':MODULE,'endpoint_count':16,'accepted_imports':6},
 'source':binding(src),'audit':binding(audit),'source_unchanged':True,'audit_unchanged':True,
 'actual_stage':compile_rec,'raw_compile_receipt':{'path':str(ROOT/'raw/target/strict-compile.json'),**binding(z.read('target/strict-compile.json'))},
 'raw_compile_log':{'path':str(ROOT/'raw/target/strict-compile.log'),**binding(log)},
 'raw_primary_receipt':{'path':str(ROOT/'raw/target/strict-object-verification.json'),**binding(z.read('target/strict-object-verification.json'))},
 'actual_errors':errors,
 'diagnostic_interpretation':{'classification':'Proof-body simplification/definitional-normalization failures','prefixFits_put_goal':'X (10 + assigned) = if True then X (10 + assigned) else digits assigned','UInt64_goals':'0 = UInt64.ofNat 0 in two dfsLeaves64_eq branches and one searchLeaves64_eq branch','mathematical_counterexample_found':False,'source_statement_change_indicated':False,'interpretation_is_static_not_a_repaired_native_proof':True},
 'failed_elaboration_axiom_diagnostics':{'rows':axioms,'sorryAx_endpoints':sorry,'these_are_not_accepted_axiom_audits':True,'imported_audit_executed':False},
 'object_generated':False,'official_same_object_replay_executed':False,'imported_full_type_axiom_audit_executed':False,
 'runtime':runtime,'accepted_pairs_final':observed,'all_six_accepted_pairs_byte_identical':True,'norm_original_warning_as_error':False,
 'accepted_dependency_compilations':0,'accepted_dependency_replays':0,
 'checks_count':len(checks),'checks':checks,'artifact_member_index':evidence,
 'reviewer_operations':{'native_calls':0,'compiler_calls':0,'checker_calls':0,'source_edits':0,'remote_mutations':0,'new_object_encodings':0,'high_frequency_polling':False},
 'p196_resolution_claim':False}
out=ROOT/'independent_failure_intake.json';out.write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
data=out.read_bytes();print(json.dumps({'path':str(out),**binding(data),'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),'checks':len(checks),'sorryAx_diagnostic_count':len(sorry),'proof_status':report['proof_verification_status']}))
