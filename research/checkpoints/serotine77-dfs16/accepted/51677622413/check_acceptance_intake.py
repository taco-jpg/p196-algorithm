from pathlib import Path
import hashlib, io, json, re, zipfile

ROOT=Path('/tmp/p196_r77_dfs16/accepted/51677622413')
ZIP=ROOT/'P196_DFS16_Run_51677622413.zip'
CANDIDATE='333b8fefd1a37f79904b29818e2e9badc1c08b88'
MODULE='P196.K1WindowRetention.DFS'
SOURCE_SHA='257dc991750bd04db067085e4c3039b94b02c8a8a3339d34e2255a884f1b9b21'
ORIGINAL_SHA='282ec74ed9a1e1bd4efe424c9cfe66f3de107a788f4cf6265b87f5f1591c4e5e'
AUDIT_SHA='f3ee218ad7dfa0005797b83526a78c9e05ef2c984e1cf29f46a7a859db16051a'
OBJECT_SHA='14d9d0e4257f7aefe02de79bc4324ef0da7b5fc879f4eb9b845d163a6f45915d'
MANIFEST_SHA='6b3634c66ad6ff05dd6e82769dd779046fee369be434e46746160a0b70ab49e4'
CONTROLLER_SHA='e0f2f415ec2fc84799b6ed4c7fe09bfba6a6bfb0c44ef431bf618b0dd5b8ecfb'
ALLOWED={'propext','Classical.choice','Quot.sound'}
ENDPOINTS=[MODULE+'.'+n for n in [
'feasible_eq_of_prefixEq','prefixFits_put','fitting_choice_allowed',
'dfsLeaves_eq_of_prefixEq','dfsLeaves_lower_of_retained','searchLeaves_lower_of_retained',
'searchLeaves_lower_of_concrete','dfsLeaves_le_power','searchLeaves_le_power',
'dfsLeaves64_eq','searchLeaves64_eq','searchLeaves64_toNat',
'searchLeaves64_zero_iff_of_bound','searchLeaves_no_wrap_of_power_bound',
'searchLeaves64_ne_zero_of_concrete','zero_report_excludes_concrete']]
checks=[]
def check(name,condition):
    if not condition: raise AssertionError(name)
    checks.append(name)
def sha(data): return hashlib.sha256(data).hexdigest()
def blob(data): return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
def binding(data): return {'bytes':len(data),'sha256':sha(data)}
def whitespace(s): return re.sub(r'\s+','',s)
def import_names(data): return re.findall(r'^import\s+([^\n]+)',data.decode(),re.M)

api=json.loads((ROOT/'api_metadata.json').read_text())
run=api['run']
check('actual completed successful run and exact candidate',run['id']==51677622413 and run['head_sha']==CANDIDATE and run['status']=='completed' and run['conclusion']=='success')
check('sole original workflow branch push attempt',run['head_branch']=='research/serotine77-tailbridge-verify-20261224' and run['workflow_id']==467284536 and run['event']=='push' and run['run_attempt']==1)
job=next(j for j in api['jobs'] if j['id']==159744959628)
check('actual completed successful assigned job',job['run_id']==51677622413 and job['status']=='completed' and job['conclusion']=='success' and job['name']=='assigned-dfs16-only')
check('all actual workflow steps succeeded',all(s['conclusion']=='success' for s in job['steps']))
check('exact one original artifact',api['artifacts']['total_count']==1)
artifact=api['artifacts']['artifacts'][0]
check('artifact metadata exact digest and size',artifact['id']==17804753805 and artifact['size_in_bytes']==5832980 and artifact['digest']=='sha256:22321408eae45bcc9864b4c4d6f3627206787d58e6907e27989d0fa3ed4786fe')
zip_data=ZIP.read_bytes()
check('original downloaded archive byte identity',binding(zip_data)=={'bytes':5832980,'sha256':'22321408eae45bcc9864b4c4d6f3627206787d58e6907e27989d0fa3ed4786fe'})
z=zipfile.ZipFile(io.BytesIO(zip_data))
names=z.namelist()
check('unique original artifact members',len(names)==len(set(names))==64)
check('all original artifact CRCs valid',z.testzip() is None)
evidence={}
for n in names:
    rel=Path(n)
    check(n+' safe member path',not rel.is_absolute() and '..' not in rel.parts)
    data=z.read(n); evidence[n]=binding(data)
    dst=ROOT/'raw'/n
    check(n+' extracted exact original bytes',dst.is_file() and dst.read_bytes()==data)
def j(n): return json.loads(z.read(n))
manifest=j('manifest.json');plan=j('input_plan.json')
check('immutable remote manifest exactly matches artifact',z.read('manifest.json')==(ROOT/'candidate-readback/manifest.json').read_bytes() and sha(z.read('manifest.json'))==MANIFEST_SHA)
check('immutable remote input plan exactly matches artifact',z.read('input_plan.json')==(ROOT/'candidate-readback/input_plan.json').read_bytes() and sha(z.read('input_plan.json'))=='f431696298d5745af2bece9960cd0e5c3ce7f2117dd7d60157b12a523af7fce8')
check('actual controller pin',sha(z.read('controller.py'))==manifest['controller_sha256']==CONTROLLER_SHA)
check('unchanged bounded helper pin',sha(z.read('bounded.py'))==manifest['bounded_sha256']=='aa23bc3c4157176593f53dfdc12fc1acf385dfac4d15f19aa982dcfac3ee587a')
for n in ['controller.py','bounded.py','manifest.json','input_plan.json']:
    check(n+' duplicate control identity',z.read(n)==z.read('controls/'+n))
for n,key in [('existing_blob_bindings.json','existing_blob_bindings_sha256'),('existing_blob_tree_entries.json','existing_blob_tree_entries_sha256'),('required_blobs.txt','required_blobs_sha256')]:
    check(n+' immutable control binding',sha(z.read('controls/'+n))==manifest[key])
for n,b in plan['source_audit_metadata_files'].items():
    data=z.read('controls/'+n)
    check(n+' exact staged metadata source/audit bytes',binding(data)=={'bytes':b['bytes'],'sha256':b['sha256']} and blob(data)==b['git_blob'])
inv=j('invocation.json')
check('actual invocation exact run candidate attempt',inv['GITHUB_SHA']==CANDIDATE and inv['GITHUB_RUN_ID']=='51677622413' and inv['GITHUB_RUN_ATTEMPT']=='1')
check('sole exact target and endpoint budget',plan['target_order']==manifest['target_order']==[MODULE] and list(plan['targets'])==[MODULE] and plan['new_endpoint_count']==manifest['new_endpoint_count']==16)
check('six accepted imports and seven-node project budget',plan['accepted_module_count']==manifest['accepted_module_count']==6 and plan['closure_node_count']==manifest['project_closure_count']==7 and not plan['pending_dependencies'])
target=plan['targets'][MODULE]
check('all sixteen intended endpoint names unchanged',target['endpoints']==ENDPOINTS and len(set(ENDPOINTS))==16)
source=z.read('payload/'+target['source']);audit=z.read('target/AuditTarget.lean')
original=z.read('controls/source/DFS.original.lean.txt')
check('repaired producer exact immutable pin',binding(source)=={'bytes':15511,'sha256':SOURCE_SHA} and blob(source)=='0b948f232723a8e1064ed8bb9746a43d7fb0a93f')
check('retained original producer exact immutable pin',binding(original)=={'bytes':15467,'sha256':ORIGINAL_SHA} and blob(original)=='07452f0ac3230fbd6da66620296a22c42c4ac2eb')
check('original full imported audit exact immutable pin',binding(audit)=={'bytes':6951,'sha256':AUDIT_SHA} and blob(audit)=='3b2effc231ec4f4e5e1d0dc980b8fff1c842bd68')
check('compiled and staged source identical',source==z.read('controls/source/DFS.lean.txt'))
check('executed and staged audit identical',audit==z.read('controls/source/ImportedAudit.explicit.lean.txt'))
check('producer and audit have no proof holes/custom axioms/native_decide',not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',source.decode()+audit.decode()))
check('source actual imports exact',import_names(source)==target['imports']==['P196.K1WindowRetention.Horizon','Init.Data.UInt.Lemmas'])
check('imported audit imports only new target',import_names(audit)==[MODULE])
check('producer exact axiom query order',[MODULE+'.'+n for n in re.findall(r'^#print axioms (\S+)\s*$',source.decode(),re.M)]==ENDPOINTS)
check('imported exact axiom query order',re.findall(r'^#print axioms (\S+)\s*$',audit.decode(),re.M)==ENDPOINTS)
contracts=j('controls/source/ImportedAudit.explicit.contracts.json')
repair=j('controls/source/REPAIR.json')
check('original contract ledger byte unchanged',sha(z.read('controls/source/ImportedAudit.explicit.contracts.json'))==manifest['contracts_sha256']=='4178fc0ba0d6d10bb46ab4467c9eaab7e095f577e86e0bc86890295b7823e0a6')
check('ledger producer remains original rather than relabeled',contracts['producer']['sha256']==ORIGINAL_SHA and contracts['new_audit']['sha256']==AUDIT_SHA)
check('exact proof repair record',sha(z.read('controls/source/REPAIR.json'))==manifest['source_repair_sha256']=='867b7b9a3aad5d01b448f153e2971a4ca9424e25023c52a801c086d21de84292' and repair['original_source_sha256']==ORIGINAL_SHA and repair['repaired_source_sha256']==SOURCE_SHA)
check('original strict failure remains failure in repair provenance',repair['failed_run']==51676115262 and repair['strict_compile_exit']==1 and repair['replay_started'] is False and repair['imported_audit_started'] is False)
check('exact contract entry order',[e['endpoint'] for e in contracts['entries']]==ENDPOINTS)
blocks=re.findall(r'^example\b(.*?)\s*:=\s*(.*?)\n#print axioms ([A-Za-z0-9_.]+)',audit.decode(),re.S|re.M)
check('sixteen complete explicit-type audit examples',len(blocks)==16 and [e for _,_,e in blocks]==ENDPOINTS)
def parse_binders(header):
    pos=0; groups=[]; names=[]
    closing={'(':')','{':'}','[':']'}
    while True:
        while pos<len(header) and header[pos].isspace():pos+=1
        if header[pos]==':':return groups,names,header[pos+1:].strip()
        start=pos;stack=[]
        assert header[pos] in closing
        while pos<len(header):
            char=header[pos]
            if char in closing:stack.append(closing[char])
            elif char in closing.values():
                assert stack and stack.pop()==char
                if not stack:
                    pos+=1;break
            pos+=1
        group=header[start:pos];groups.append(group)
        binder_names=group[1:-1].split(':',1)[0].split()
        assert binder_names and all(re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*',n) for n in binder_names)
        names.extend(binder_names)
signature_rows=[]
for (header,rhs,ep),entry in zip(blocks,contracts['entries']):
    leaf=ep.rsplit('.',1)[1]
    pattern=r'^theorem\s+'+re.escape(leaf)+r'\b(.*?)\s*:='
    match=re.search(pattern,source.decode(),re.M|re.S)
    before=re.search(pattern,original.decode(),re.M|re.S)
    check(ep+' repaired and original declarations exist',match is not None and before is not None)
    check(ep+' complete producer header byte unchanged',match.group(1)==before.group(1))
    check(ep+' full imported type whitespace-equivalent to producer',whitespace(header)==whitespace(match.group(1)))
    groups,args,result=parse_binders(header)
    check(ep+' every term and proof argument explicitly applied',rhs.split()==['@'+ep]+args)
    check(ep+' original argument order retained',args==entry['expected_argument_order']==entry['producer_argument_order']==entry['actual_argument_order'])
    reconstructed='∀ '+' '.join(groups)+', '+result
    check(ep+' exact original full forall contract',whitespace(reconstructed)==whitespace(entry['old_contract'])==whitespace(entry['reconstructed_new_contract']))
    signature_rows.append({'endpoint':ep,'complete_header_byte_unchanged':True,'full_imported_type_whitespace_equal':True,'explicit_arguments':args,'full_contract':reconstructed,'normalized_contract_sha256':sha(whitespace(reconstructed).encode())})
prepared=j('prepared.json');runtime=j('runtime.json')
primary=j('target/strict-object-verification.json');global_rec=j('global-verification.json')
bootstrap=j('official-checker-bootstrap.json')
check('preparation actually completed',prepared['status']=='prepared' and prepared['source_commit']==CANDIDATE and prepared['manifest_sha256']==MANIFEST_SHA)
check('preparation fresh object/source counts',prepared['exact_source_count']==7 and prepared['exact_object_count']==6)
check('all original 33 source archive transport bindings retained',len(plan['transport']['parts'])==33 and prepared['transport_parts']==plan['transport']['parts'])
old_data=z.read('original_inputs/nat12-original.zip')
check('accepted original Nat12 archive byte unchanged',binding(old_data)=={'bytes':4773561,'sha256':'046808fe775c8f004fc1d18920816cec30b0086c1676d2aa7fb1158b5c1ac54f'})
check('prepared original archive binding',prepared['archive_sha256']==sha(old_data) and prepared['archive_bytes']==len(old_data))
old=zipfile.ZipFile(io.BytesIO(old_data))
observed={};graph={MODULE:target['imports']}
oldbindings=j('controls/provenance/original-dependency-bindings.json')
oldmods={v['module']:v for v in oldbindings['modules']}
for module,pin in plan['accepted_modules'].items():
    s=z.read('payload/'+pin['source']);o=z.read('payload/'+pin['object'])
    check(module+' source original/archive/final byte identity',s==old.read(pin['source_archive_member']) and sha(s)==pin['source_sha256'] and len(s)==pin['source_bytes'] and blob(s)==pin['source_git_blob'])
    check(module+' object original/archive/final byte identity',o==old.read(pin['object_archive_member']) and sha(o)==pin['object_sha256'] and len(o)==pin['object_bytes'])
    check(module+' original acceptance record preserved',pin['original_acceptance']==oldmods[module])
    check(module+' no dependency compile/replay authorization',pin['dependency_compilation'] is False and pin['dependency_replay'] is False)
    check(module+' exact actual import edges',import_names(s)==pin['imports'])
    graph[module]=pin['imports']
    observed[module]={'source_sha256':sha(s),'object_sha256':sha(o),'source_bytes':len(s),'object_bytes':len(o)}
seen=set();active=set()
def visit(name):
    if not name.startswith('P196.') or name in seen:return
    check(name+' exact dependency available and acyclic',name in graph and name not in active)
    active.add(name)
    for dep in graph[name]:visit(dep)
    active.remove(name);seen.add(name)
visit(MODULE)
check('exact reachable seven-node closure',seen==set(graph)==set(plan['project_closure']) and len(seen)==7)
check('all six accepted pairs before/after/final identical',len(observed)==6 and observed==prepared['observed_input_pairs']==primary['import_pairs_before']==primary['import_pairs_after'])
expected_sources={'payload/'+pin['source'] for pin in plan['accepted_modules'].values()}|{'payload/'+target['source']}
expected_objects={'payload/'+pin['object'] for pin in plan['accepted_modules'].values()}|{'payload/'+target['object']}
check('exact seven-source inventory',set(n for n in names if n.startswith('payload/sources/') and n.endswith('.lean'))==expected_sources)
check('exact seven-object final inventory',set(n for n in names if n.startswith('payload/lib/') and n.endswith('.olean'))==expected_objects)
for member,b in (plan['transport']['original_receipts']|{'manifest.json':plan['transport']['original_gate_manifest']}).items():
    data=z.read('original_provenance/'+member)
    check(member+' original acceptance provenance bytes retained',data==old.read(member) and binding(data)=={'bytes':b['bytes'],'sha256':b['sha256']})
check('Norm original non-strict qualification preserved',plan['norm_qualification']['warning_as_error'] is False and plan['norm_qualification']['original_compile_receipt']['warning_as_error'] is False and prepared['norm_original_warning_as_error'] is False and primary['norm_original_warning_as_error'] is False)
historical=j('controls/source/SOURCE_BINDING.json')
check('historical Step metadata qualification explicit',historical['frozen_nat_sources']['Step']!=observed['P196.K1WindowRetention.Step']['source_sha256'] and observed['P196.K1WindowRetention.Step']['source_sha256'] in manifest['historical_metadata_qualification'])
check('zero accepted dependency executions throughout',all(r['accepted_dependency_compilations']==r['accepted_dependency_replays']==0 for r in [plan,manifest,prepared,primary,global_rec]))
check('runtime genuine completed pass',runtime['status']=='passed' and runtime['source_commit']==CANDIDATE)
check('official compiler hash bound',runtime['compiler_sha256']==primary['compiler_sha256']==manifest['compiler_sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023')
check('official checker hash bound',runtime['checker_sha256']==primary['checker_sha256']==manifest['checker_sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9')
check('official checker source commit bound',runtime['checker_source_commit']==manifest['checker_source_commit']=='e11f65c651edd58d68ba260015d2bfde5102cd7f')
check('official Lean release archive bound',runtime['official_release_archive_sha256']==manifest['official_release_archive_sha256']=='6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe')
check('actual official Lean version',runtime['version']=='Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)')
check('primary runtime receipt exact binding',sha(z.read('runtime.json'))==primary['runtime_receipt_sha256'])
check('official checker bootstrap separate actual pass',runtime['actions']==[bootstrap] and bootstrap['passed'] is True and bootstrap['exit_code']==0 and bootstrap['wall_timeout'] is False and bootstrap['command'][-2:]==['build','lean4checker'])
check('bootstrap raw log exact binding',sha(z.read('official-checker-bootstrap.log'))==bootstrap['log_sha256'])
labels=['strict-compile','official-same-object-replay','imported-types-and-axioms']
stages=[j('target/'+n+'.json') for n in labels]
check('only three target native actions in exact order',primary['actions']==stages and [s['label'] for s in stages]==labels)
check('all three genuine target stages passed',all(s['status']=='passed' and s['exit_code']==0 and s['passed'] is True and s['wall_timeout'] is False for s in stages))
check('actual processes distinct',len({s['pid'] for s in stages})==3 and all(s['pid']>0 and s['seconds']>0 for s in stages))
for s in stages:
    name=s['label']
    check(name+' unchanged 4GiB/oneCPU/oneThread/1200s/64MiB limits',s['address_space_bytes']==4294967296 and s['cpu_seconds_limit']==s['wall_seconds_limit']==1200 and len(s['cpu_affinity'])==1 and s['stack_bytes']==67108864 and s['LEAN_NUM_THREADS']=='1')
    check(name+' raw log hash exact',sha(z.read('target/'+s['log']))==s['log_sha256'])
check('one shared source cwd and object path',len({s['cwd'] for s in stages})==len({s['LEAN_PATH'] for s in stages})==1 and stages[0]['cwd'].endswith('/payload/sources') and stages[0]['LEAN_PATH'].endswith('/payload/lib'))
check('strict compiler command exact target and flags',stages[0]['command']==[runtime['compiler']]+manifest['strict_flags']+['-o',stages[0]['LEAN_PATH']+'/P196/K1WindowRetention/DFS.olean',stages[0]['cwd']+'/P196/K1WindowRetention/DFS.lean'])
check('official checker command only this same target module',stages[1]['command']==[runtime['checker'],MODULE])
check('strict audit command exact audit and flags',stages[2]['command']==[runtime['compiler']]+manifest['strict_flags']+[str(Path(stages[0]['cwd']).parents[1])+'/target/AuditTarget.lean'])
check('warning-as-error remains enabled',manifest['strict_flags']==['-j1','-s65536','-DautoImplicit=false','-DElab.async=false','-DwarningAsError=true'])
job_text=(ROOT/'raw_job_159744959628.log').read_text()
for stage in stages+[bootstrap]:
    marker='{"status": "passed", "label": "'+stage['label']+'"'
    found=[]
    for line in job_text.splitlines():
        at=line.find(marker)
        if at>=0:found.append(json.loads(line[at:]))
    check(stage['label']+' original GitHub job stdout identical to raw receipt',found==[stage])
obj=z.read('payload/'+target['object'])
check('actual new object direct bytes and size',binding(obj)=={'bytes':509440,'sha256':OBJECT_SHA})
check('compiled/replayed/post-audit object binding identical',sha(obj)==primary['object_sha256']==primary['replayed_object_sha256']==global_rec['object_sha256'] and len(obj)==primary['object_bytes']==global_rec['object_bytes'])
check('primary exact module source audit provenance',primary['module']==MODULE and primary['source_commit']==CANDIDATE and primary['mathematical_source_commit']=='d20e7bdf845adfc18b5d8ad1e6064ad66352a44d' and primary['source_sha256']==sha(source) and primary['audit_sha256']==sha(audit) and primary['source_git_blob']==blob(source) and primary['audit_git_blob']==blob(audit))
check('primary exact controller manifest binding',primary['controller_sha256']==CONTROLLER_SHA and primary['manifest_sha256']==MANIFEST_SHA)
check('primary true successful acceptance fields',primary['status']=='passed' and primary['same_object_replayed'] is True and primary['source_unchanged'] is True and primary['audit_unchanged'] is True and primary['accepted_imports_unchanged'] is True and primary['endpoints']==ENDPOINTS and primary['endpoint_count']==16)
def parse_axioms(data,label):
    pairs=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",data.decode())
    check(label+' sixteen unique complete axiom rows',len(pairs)==16 and [n for n,_ in pairs]==ENDPOINTS and len({n for n,_ in pairs})==16)
    result={n:[a.strip() for a in body.split(',') if a.strip()] for n,body in pairs}
    check(label+' only allowed standard axioms',all(set(xs)<=ALLOWED for xs in result.values()))
    check(label+' no failed elaboration or warning diagnostics',not re.search(r'\b(?:sorryAx|error|warning)\b',data.decode()))
    return result
compile_axioms=parse_axioms(z.read('target/strict-compile.log'),'compile')
imported_axioms=parse_axioms(z.read('target/imported-types-and-axioms.log'),'imported audit')
check('actual source/imported axiom audits and receipt identical',compile_axioms==imported_axioms==primary['compile_axioms']==primary['imported_axioms'])
check('empty replay stdout retained faithfully',z.read('target/official-same-object-replay.log')==b'' and stages[1]['log_sha256']==sha(b''))
check('global final successful acceptance exact primary receipt',global_rec['status']=='passed' and global_rec['verified_endpoint_count']==16 and global_rec['new_endpoint_count']==16 and global_rec['receipt']=='target/strict-object-verification.json' and global_rec['receipt_sha256']==sha(z.read('target/strict-object-verification.json')))
check('global candidate source manifest identity',global_rec['source_commit']==CANDIDATE and global_rec['source_sha256']==SOURCE_SHA and global_rec['manifest_sha256']==MANIFEST_SHA)
check('no global P196-resolution claim',all(r['p196_resolution_claim'] is False for r in [manifest,primary,global_rec]))
receipt_names=['target/strict-object-verification.json','target/strict-compile.json','target/strict-compile.log','target/official-same-object-replay.json','target/official-same-object-replay.log','target/imported-types-and-axioms.json','target/imported-types-and-axioms.log','global-verification.json','runtime.json','prepared.json','official-checker-bootstrap.json','official-checker-bootstrap.log']
report={
 'schema':'p196-dfs16-independent-actual-acceptance-intake-v2',
 'intake_status':'PASS_EXACT_ACTUAL_ACCEPTANCE',
 'proof_verification_status':'PASSED_STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_FULL_TYPES_AXIOMS',
 'new_accepted_endpoints':16,
 'provenance':{'repository':'taco-jpg/p196-algorithm','candidate':CANDIDATE,'mathematical_source_commit':'d20e7bdf845adfc18b5d8ad1e6064ad66352a44d','run_id':51677622413,'job_id':159744959628,'attempt':1,'artifact_id':17804753805,'artifact_file_id':api['library_file_id'],'original_zip':{'path':str(ZIP),**binding(zip_data)},'raw_github_job_log':{'path':str(ROOT/'raw_job_159744959628.log'),**binding((ROOT/'raw_job_159744959628.log').read_bytes())}},
 'scope':{'module':MODULE,'endpoint_count':16,'accepted_imports':6,'project_closure':sorted(seen)},
 'source':{**binding(source),'git_blob':blob(source),'path':'payload/'+target['source']},
 'original_source':{**binding(original),'git_blob':blob(original),'path':'controls/source/DFS.original.lean.txt'},
 'audit':{**binding(audit),'git_blob':blob(audit),'path':'target/AuditTarget.lean'},
 'object':{**binding(obj),'path':'payload/'+target['object'],'compiled_replayed_and_post_audit_hashes_identical':True},
 'control_pins':{n:evidence[n] for n in ['controller.py','bounded.py','manifest.json','input_plan.json','executed-workflow.yml']},
 'raw_receipts_and_logs':{n:{'path':str(ROOT/'raw'/n),**evidence[n],'git_blob':blob(z.read(n))} for n in receipt_names},
 'actual_stages':stages,
 'source_original_complete_headers_unchanged':True,
 'full_type_contracts':signature_rows,
 'compile_axioms':compile_axioms,'imported_axioms':imported_axioms,'allowed_axioms':sorted(ALLOWED),
 'same_object_evidence':{'compile_receipt_object_sha256':primary['object_sha256'],'replay_receipt_object_sha256':primary['replayed_object_sha256'],'artifact_final_object_sha256':sha(obj),'post_audit_check':'Pinned actual controller verifies the object and all six import pairs again immediately after imported audit, before status passed; this review also hashes the final artifact bytes.','replay_stdout_bytes':0,'replay_stdout_empty_is_not_a_missing_receipt':True},
 'runtime':runtime,
 'accepted_pairs_before_after_final':observed,'all_six_accepted_pairs_byte_identical':True,
 'norm_original_warning_as_error':False,
 'historical_step_metadata_qualification':manifest['historical_metadata_qualification'],
 'accepted_dependency_compilations':0,'accepted_dependency_replays':0,
 'original_failed_attempt_retained':{'run_id':51676115262,'strict_compile_exit':1,'replay_executed':False,'imported_audit_executed':False,'permanent_checkpoint':CANDIDATE,'prefix':'research/checkpoints/serotine77-dfs16/failed/51676115262'},
 'mathematical_significance':'Sixteen DFS correctness, completeness/lower-bound, search-size upper-bound, UInt64 correspondence and conditional no-wrap/zero-report exclusion endpoints are accepted. Their original complete statements, including all legal-frame/concrete-continuation and strict no-wrap premises, remain unchanged. No actual numerical zero certificate or global P196 exclusion is asserted.',
 'checks_count':len(checks),'checks':checks,'artifact_member_index':evidence,
 'reviewer_operations':{'native_calls':0,'compiler_calls':0,'checker_calls':0,'source_edits':0,'control_edits':0,'remote_mutations_during_intake':0,'high_frequency_polling':False},
 'unresolved_findings':[],'p196_resolution_claim':False}
out=ROOT/'independent_acceptance_intake.json'
out.write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'path':str(out),**binding(out.read_bytes()),'git_blob':blob(out.read_bytes()),'checks':len(checks),'status':report['intake_status'],'source':report['source'],'object':report['object'],'primary_receipt':report['raw_receipts_and_logs']['target/strict-object-verification.json']}))
