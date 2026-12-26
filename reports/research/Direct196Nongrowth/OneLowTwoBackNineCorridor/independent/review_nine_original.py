#!/usr/bin/env python3
"""Replay original-evidence validation on frozen text and actual hash observations.
No subprocess, native execution, binary fabrication, network or acceptance mutation.
"""
import argparse, ast, hashlib, json, pathlib, re
MODULE='P196.Direct196Nongrowth.OneLowTwoBackNineCorridor'
BASE='/workspace/scratch/ab208c869d0b/research_cache/one_low_two_back_nine_native/attempt2'
WORK=BASE+'/work';TARGET=WORK+'/P196/Direct196Nongrowth/OneLowTwoBackNineCorridor'
LEAN='/workspace/scratch/ab208c869d0b/runtime_recovery/runtime36/lean4/bin/lean'
CHECKER='/workspace/scratch/ab208c869d0b/runtime_recovery/runtime36/checker/.lake/build/bin/lean4checker'
def pin(b):
 if isinstance(b,str):b=b.encode()
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def main(input_file,output):
 raw=pathlib.Path(input_file).read_bytes();data=json.loads(raw);checks=[]
 def check(n,b,e=None):
  if not b:raise ValueError(n)
  c=dict(id=n,pass_=True)
  c['pass']=c.pop('pass_')
  if e is not None:c['evidence']=e
  checks.append(c)
 def same(n,a,b):check(n,a==b,a)
 same('input/bytes',len(raw),2665122);same('input/sha256',pin(raw)['sha256'],'e704a6517b4b6c1c64edbf6201d334049584fb6143687ebd11255f1197a8b162')
 same('input/schema',data['schema'],'p196-independent-nine-corridor-original-inputs-v1')
 files=data['files'];same('input/text_files',len(files),22)
 for n,d in files.items():
  for k,v in pin(d['content']).items():same('file/'+n+'/'+k,v,d[k])
 def text(n):return files[n]['content']
 def obj(n):return json.loads(text(n))
 source_inputs=obj('source/SOURCE_INPUTS.json')
 same('source/input_bundle',pin(text('source/SOURCE_INPUTS.json')),dict(bytes=176893,sha256='f668c1d8542034bc627bf6da8e7028ab2be70c4b3f4f78704658beb54351824d',git_blob='1678e83566ecf0ecc467205c917d05e892a72024'))
 sr=obj('source/SOURCE_REVIEW.json')
 same('source/review_pin',pin(text('source/SOURCE_REVIEW.json')),dict(bytes=146817,sha256='ef12c26e7faa3a92780ca666cfab0862d960b85f371e1106a9ce8d015afb1a2f',git_blob='4de850275fec3ff4df319dcde82396da31fc7839'))
 same('source/review_status',sr['status'],'PASS_SOURCE_API_MATHEMATICS_AND_OBSERVED_ERROR_DELTA')
 same('source/review_checks',sr['checks_passed'],235);same('source/review_findings',sr['findings_count'],19)
 same('source/review_module',sr['module'],MODULE);check('source/review_all_checks',all(c['pass'] for c in sr['checks']))
 for n,d in source_inputs['files'].items():
  for k,v in pin(d['content']).items():same('source/input/'+n+'/'+k,v,d[k])
 packet=json.loads(source_inputs['files']['SOURCE_PACKET_V2.json']['content'])
 admission=json.loads(source_inputs['files']['BOUNDARY_ADMISSION.json']['content'])
 same('source/packet',pin(source_inputs['files']['SOURCE_PACKET_V2.json']['content']),sr['packet'])
 same('source/current',text('original/work/P196/Direct196Nongrowth/OneLowTwoBackNineCorridor.lean'),packet['files']['OneLowTwoBackNineCorridor.lean']['content'])
 same('source/audit',text('original/ImportedAudit.lean'),packet['files']['ImportedAudit.lean']['content'])
 same('source/endpoints',text('original/ENDPOINTS.json'),packet['files']['ENDPOINTS.json']['content'])
 endpoints=obj('original/ENDPOINTS.json');names=[MODULE+'.'+m['name'] for m in endpoints]
 same('source/full3',[m['name'] for m in endpoints],['nine_step','two_nine_return','first_non_nine_same_selected'])
 same('source/argument_counts',[m['arguments'] for m in endpoints],[20,20,20])
 for m,r in zip(endpoints,sr['public_endpoints']):
  same('source/'+m['name']+'/full_type',m['full_type'],r['full_type'])
  same('source/'+m['name']+'/public_type',m['source_type'],r['source_type'])
  same('source/'+m['name']+'/full_audit_call',r['literal_audit_application'],m['name']+' '+' '.join(m['argument_names']))
 same('source/local_autoImplicit','set_option autoImplicit false' in text('original/work/P196/Direct196Nongrowth/OneLowTwoBackNineCorridor.lean'),True)
 same('source/heartbeats','set_option maxHeartbeats 4000000' in text('original/work/P196/Direct196Nongrowth/OneLowTwoBackNineCorridor.lean'),True)
 act=obj('original/ACTIVATION.json');res=obj('original/RESULT.json');reuse=obj('original/evidence/dependency-reuse.json')
 same('activation/identity',pin(text('original/ACTIVATION.json'))['git_blob'],'a86f6d2cd4726aaab51066b8fbda36c300fa7aa4')
 same('activation/status',act['status'],'AUTHORIZED_SINGLE_LOCAL_ORIGINAL');same('activation/module',act['module'],MODULE)
 same('activation/source_owner',act['source_commit'],'eb858255619becdea31314ffc2a64b1bebcdc62b')
 same('activation/source',act['source'],sr['source']);same('activation/audit',act['audit'],sr['audit']);same('activation/endpoints',act['endpoints'],sr['endpoints_metadata'])
 same('activation/output',act['output'],BASE);same('activation/scope',act['scope'],dict(new_modules=1,full_endpoints=3,max_native=3,old_modules=2,old_native=0,project_closure=3))
 same('activation/local_not_GitHub',act['github_run'],None)
 same('activation/old_failure',act['previous_failed_original'],dict(activation='56a88bd435e64b4ca661c023e9bc7090221f075f',native=1,replay=0,audit=0,acceptance=0,source_repair_spans=4))
 same('result/status',res['status'],'PASS_NATIVE_PENDING_INDEPENDENT_ADMISSION');same('result/source_owner',res['source_commit'],act['source_commit'])
 same('result/activation',res['activation_blob'],pin(text('original/ACTIVATION.json'))['git_blob'])
 same('result/new_native',res['native_processes'],3);same('result/old_native',res['old_native'],0);same('result/full3',res['full_endpoints'],3)
 same('result/error',res['error'],None);same('result/local',res['github_run'],None);same('result/preadmission_credit',res['acceptance_credit'],0)
 same('result/source_pin',res['source_sha256'],act['source']['sha256']);same('result/audit_pin',res['audit_sha256'],act['audit']['sha256'])
 same('result/record_count',len(res['stages']),3);same('result/record_names',sorted(r['stage'] for r in res['stages']),['audit','compile','replay'])
 observations=data['actual_whole_file_reads'];same('actual/whole_read_count',len(observations),13)
 for n,d in observations.items():same('actual/'+n+'/whole',d['whole_file_read'],True);same('actual/'+n+'/byte_count',d['bytes_read'],d['bytes'])
 current={k:observations['current_object'][k] for k in ['bytes','sha256','git_blob']}
 same('object/current_pin',current,dict(bytes=1268104,sha256='8e24b36faf1bfbd4e64cb9b0accffe3f9f31d651da8902444cd69be63a01c16b',git_blob='26f2f76cf1ec4663a95b77714b274a7271f5a4f7'))
 expected_commands={'compile':[LEAN,'-DwarningAsError=true','-j1','-o',TARGET+'.olean',TARGET+'.lean'],
 'replay':[CHECKER,MODULE],'audit':[LEAN,'-DwarningAsError=true','-j1',BASE+'/ImportedAudit.lean']}
 expected_seconds={'compile':3.3349413099999765,'replay':1.5227540119999503,'audit':0.5695812979997754}
 stage_table=[]
 for stage in ['compile','replay','audit']:
  r=obj('original/evidence/'+stage+'.json');log=text('original/evidence/'+stage+'.log')
  same('stage/'+stage+'/result_record',[v for v in res['stages'] if v['stage']==stage],[r])
  same('stage/'+stage+'/name',r['stage'],stage);same('stage/'+stage+'/command',r['command'],expected_commands[stage])
  same('stage/'+stage+'/cwd',r['cwd'],WORK);same('stage/'+stage+'/lean_path',r['LEAN_PATH'],WORK);same('stage/'+stage+'/thread',r['LEAN_NUM_THREADS'],'1')
  same('stage/'+stage+'/limits',r['limits'],dict(memory_bytes=8589934592,cpu_seconds=1200,wall_seconds=1200))
  same('stage/'+stage+'/status',r['status'],'PASS');same('stage/'+stage+'/exit',r['exit_code'],0);same('stage/'+stage+'/seconds',r['seconds'],expected_seconds[stage])
  same('stage/'+stage+'/source',r['source_sha256'],act['source']['sha256']);same('stage/'+stage+'/audit',r['audit_source_sha256'],act['audit']['sha256'])
  same('stage/'+stage+'/dependency_receipt',r['dependency_reuse_sha256'],pin(text('original/evidence/dependency-reuse.json'))['sha256'])
  same('stage/'+stage+'/log',r['log_sha256'],pin(log)['sha256']);same('stage/'+stage+'/object_sha',r['object_sha256'],current['sha256']);same('stage/'+stage+'/object_bytes',r['object_bytes'],current['bytes'])
  same('stage/'+stage+'/no_synthetic_autoImplicit_arg','-DautoImplicit=false' in r['command'],False)
  if stage!='compile':same('stage/'+stage+'/same_input_object',r['input_object_sha256'],current['sha256'])
  else:check('stage/compile/no_preexisting_input_object','input_object_sha256' not in r)
  if stage!='audit':same('stage/'+stage+'/empty_log',log,'')
  check('stage/'+stage+'/no_binding_failure',not any(k in r for k in ['binding_error','launch_error']))
  stage_table.append(dict(stage=stage,receipt=pin(text('original/evidence/'+stage+'.json')),log=pin(log),record=r))
 audit_log=text('original/evidence/audit.log');pattern=re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",re.S)
 hits=pattern.findall(audit_log);same('axioms/order',[n for n,_ in hits],names);same('axioms/only_expected_output',pattern.sub('',audit_log).strip(),'')
 parsed={n:[a.strip() for a in raw.split(',') if a.strip()] for n,raw in hits}
 same('axioms/no_duplicates',len(hits),len(parsed));same('axioms/result_exact',parsed,res['axioms'])
 for n in names:same('axioms/'+n,parsed[n],['propext','Classical.choice','Quot.sound'])
 same('old/native',reuse['old_native'],0)
 old_names=['P196/Foundations/LychrelDigitSums.lean','P196/Foundations/LychrelDigitSums.olean','P196/Foundations/LychrelDigitSums.trace','P196/Direct196Nongrowth/OneLowTwoBackBoundary.lean','P196/Direct196Nongrowth/OneLowTwoBackBoundary.olean']
 same('old/exact_five_members',list(reuse['files']),old_names)
 old_table=[]
 for n,item in reuse['files'].items():
  source_read=observations['old_source/'+n];copy_read=observations['old_copy/'+n]
  same('old/'+n+'/destination',item['destination'],WORK+'/'+n)
  for k in ['bytes','sha256']:same('old/'+n+'/source_'+k,source_read[k],item[k]);same('old/'+n+'/copy_'+k,copy_read[k],item[k])
  same('old/'+n+'/same_whole_git',source_read['git_blob'],copy_read['git_blob'])
  if n.endswith('.lean'):same('old/'+n+'/raw_text_hash',pin(text('original/work/'+n))['sha256'],copy_read['sha256'])
  old_table.append(dict(path=n,receipt=item,source_whole_read=source_read,copy_whole_read=copy_read))
 for n,key in [('LychrelDigitSums.lean','source_sha256'),('LychrelDigitSums.olean','object_sha256'),('LychrelDigitSums.trace','trace_sha256')]:
  same('old/Foundation/'+key,observations['old_copy/P196/Foundations/'+n]['sha256'],act['foundation'][key])
 same('old/Foundation/object_bytes',observations['old_copy/P196/Foundations/LychrelDigitSums.olean']['bytes'],act['foundation']['object_bytes'])
 same('old/Boundary/admission_source',act['boundary']['source'],admission['source']);same('old/Boundary/admission_object',act['boundary']['object'],admission['object'])
 same('old/Boundary/admission_pin',act['boundary']['admission'],pin(source_inputs['files']['BOUNDARY_ADMISSION.json']['content']))
 same('old/Boundary/current_source',text('original/work/P196/Direct196Nongrowth/OneLowTwoBackBoundary.lean'),source_inputs['files']['ACCEPTED_BOUNDARY.lean.txt']['content'])
 for n,key in [('OneLowTwoBackBoundary.lean','source'),('OneLowTwoBackBoundary.olean','object')]:
  actual={k:observations['old_copy/P196/Direct196Nongrowth/'+n][k] for k in ['bytes','sha256','git_blob']}
  same('old/Boundary/'+key+'/whole_pin',actual,admission[key])
 same('closure/current_import',re.findall(r'(?m)^import (\S+)$',text('original/work/P196/Direct196Nongrowth/OneLowTwoBackNineCorridor.lean')),['P196.Direct196Nongrowth.OneLowTwoBackBoundary'])
 same('closure/Boundary_import',re.findall(r'(?m)^import (\S+)$',text('original/work/P196/Direct196Nongrowth/OneLowTwoBackBoundary.lean')),['P196.Foundations.LychrelDigitSums'])
 control=obj('execution/control.json');runtime_receipt=obj('runtime/export_receipt.json');runtime_manifest=obj('runtime/runtime_manifest.json');restore=obj('runtime/RESTORATION.json');runtime=control['runtime']
 same('runtime/receipt_raw',pin(text('runtime/export_receipt.json'))['sha256'],runtime['export_receipt_sha256'])
 same('runtime/manifest_raw',pin(text('runtime/runtime_manifest.json'))['sha256'],runtime['manifest_sha256'])
 same('runtime/receipt_status',runtime_receipt['status'],'PASS_TOOL_EXPORT');same('runtime/toolchain',runtime_receipt['toolchain'],control['toolchain'])
 same('runtime/manifest_toolchain',runtime_manifest['toolchain'],control['toolchain']);same('runtime/toolchain_literal',control['toolchain'],'leanprover/lean4:v4.19.0')
 same('runtime/checker_commit',runtime_receipt['checker_commit'],control['checker_commit']);same('runtime/manifest_checker_commit',runtime_manifest['checker_commit'],control['checker_commit'])
 same('runtime/manifest_link',runtime_receipt['manifest_sha256'],runtime['manifest_sha256'])
 same('runtime/record_count',len(runtime_manifest['files']),runtime_receipt['file_records'])
 same('runtime/restoration_status',restore['status'],'PASS_ALL_RUNTIME_BYTES')
 same('runtime/restoration_no_native',restore['proof_processes'],0);same('runtime/restoration_no_rebuild',restore['runtime_rebuilds'],0)
 for k in ['p196_compilations','p196_replays','proof_acceptance_credit']:same('runtime/receipt/'+k,runtime_receipt[k],0)
 runtime_table=[]
 for label,key,path,old_path in [('runtime_lean','lean_sha256',LEAN,'runtime/toolchain/bin/lean'),('runtime_checker','checker_sha256',CHECKER,'runtime/checker/.lake/build/bin/lean4checker')]:
  d=observations[label]
  for label2,p in [('control',runtime),('receipt',runtime_receipt),('manifest',runtime_manifest),('restoration',restore)]:same('runtime/'+label+'/'+label2,d['sha256'],p[key])
  entries=[r for r in runtime_manifest['files'] if r['path']==old_path]
  same('runtime/'+label+'/one_file_entry',len(entries),1);same('runtime/'+label+'/manifest_kind',entries[0]['type'],'file')
  same('runtime/'+label+'/manifest_bytes',entries[0]['bytes'],d['bytes']);same('runtime/'+label+'/manifest_sha',entries[0]['sha256'],d['sha256'])
  runtime_table.append(dict(command_path=path,original_manifest_path=old_path,actual_whole_read=d))
 helper=text('execution/successor_gate.py');driver=text('execution/driver.py')
 same('engine/whole_pin',pin(helper)['sha256'],act['stage_helper_sha256']);same('engine/known_accepted_pin',pin(helper)['sha256'],'a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6')
 same('engine/whole_bytes',len(helper.encode()),29007)
 tree=ast.parse(helper);functions={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)};lines=helper.splitlines(True)
 def segment(n):return ''.join(lines[functions[n].lineno-1:functions[n].end_lineno]).rstrip()
 run_stage=segment('run_stage');same('engine/run_stage_bytes',len((run_stage+'\n').encode()),2118)
 for tag,needle in {
 'snapshot_before':'check_snapshots(snapshots)','memory_cpu':'preexec_fn=limits','isolated_process_group':'start_new_session=True',
 'wall_timeout':'process.wait(timeout=SECONDS)','timeout_group_kill':'os.killpg(process.pid, signal.SIGKILL)',
 'counter':'NATIVE_PROCESSES += 1','same_object':"record.get('input_object_sha256') == record.get('object_sha256')",
 'save_on_failure':"save(args.output / 'evidence' / (stage + '.json'), record)",
 'fail_closed':"require(record['status'] == 'PASS', stage + ' failed; exact stage receipt and raw log retained')"}.items():check('engine/run_stage/'+tag,needle in run_stage)
 same('engine/two_snapshot_checks',run_stage.count('check_snapshots(snapshots)'),2)
 check('engine/memory_limit','resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))' in segment('limits'))
 check('engine/cpu_limit','resource.setrlimit(resource.RLIMIT_CPU, (SECONDS, SECONDS))' in segment('limits'))
 check('engine/axioms_exact_output',"not AXIOMS.sub('', text).strip()" in segment('parse_axioms'))
 check('engine/axioms_forbidden',"set(axioms) - ALLOWED" in segment('parse_axioms'))
 ast.parse(driver)
 driver_anchors={
 'explicit_local_mode':"parser.add_argument('--execute-local',action='store_true',required=True)",
 'activation_exact':"hashlib.sha256(activation_path.read_bytes()).hexdigest()=='a6b297920e133e500d0785a18414fcf6d58402d78e6e0a7f8e74595503418902'",
 'helper_exact':"hashlib.sha256(helper.read_bytes()).hexdigest()==activation['stage_helper_sha256']",
 'old_native_start_zero':"h.NATIVE_PROCESSES==0",
 'strict_caps':"h.LIMITS=={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200}",
 'fresh_output':"assert not output.exists()",
 'actual_source_guard':"h.digest(src/'OneLowTwoBackNineCorridor.lean')==activation['source']['sha256']",
 'actual_audit_guard':"h.digest(src/'ImportedAudit.lean')==activation['audit']['sha256']",
 'actual_endpoints_guard':"h.digest(src/'ENDPOINTS.json')==activation['endpoints']['sha256']",
 'cpu_affinity':"os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})",
 'all_three_sequence':"stages=[('compile',",
 'single_native_loop':"for stage,command in stages:h.run_stage(stage,command,work,args,env,source,obj,audit,snapshots)",
 'all_old_snapshots':"for item in reuse.values():snapshots[item['destination']]=item['sha256']",
 'failure_records':"except Exception as e:error=repr(e)",
 'source_only_no_admission':"'acceptance_credit':0"}
 for tag,needle in driver_anchors.items():same('driver/'+tag,driver.count(needle),1)
 same('driver/runtime_prepost_checks',driver.count('h.validate_runtime(args,control)'),2)
 same('driver/only_run_stage_call',len(re.findall(r'\bh\.run_stage\(',driver)),1)
 same('driver/stage_literal_order',re.findall(r"\('(compile|replay|audit)',\[",driver),['compile','replay','audit'])
 same('driver/no_provider_fetch',bool(re.search(r'\b(requests|urllib|curl|wget)\b',driver)),False)
 old_result=json.loads(packet['files']['history/attempt1/RESULT.json']['content']);old_log=packet['files']['history/attempt1/evidence/compile.log']['content']
 same('history/v1_failed',old_result['status'],'FAILED');same('history/v1_native1',old_result['native_processes'],1);same('history/v1_no_acceptance',old_result['acceptance_credit'],0)
 same('history/v1_source_distinct',old_result['source_sha256']!=res['source_sha256'],True)
 same('history/v1_audit_same',old_result['audit_sha256'],res['audit_sha256']);same('history/v1_errors',old_log.count(': error:'),4)
 same('history/v1_object_absent',data['observed_absences']['v1_new_object'],True)
 for k in ['native_executions','old_proof_executions','network_requests','provider_original_acquisitions']:same('reviewer/'+k,data['scope'][k],0)
 same('reviewer/runtime_inventory_not_reexecuted',data['scope']['runtime_whole_manifest_revalidation'],False)
 findings=[
 ('Original identity','The exact local attempt2 activation, source owner, full source/audit/metadata, saved result and individual receipts bind the reviewed V2 module. This is not a GitHub Actions run.'),
 ('Three stages','The original driver runs compile, replay, then audit exactly once. The saved result lists receipts alphabetically; the report normalizes them by stage name rather than treating that listing as chronological.'),
 ('Same object','The whole 1,268,104-byte local object was read and hashed. Compile output and both replay/audit input/output hashes are identical; no binary was fabricated or rebuilt.'),
 ('Strict commands','Actual compile/audit argv contain warningAsError and -j1. Source-local autoImplicit=false and maxHeartbeats=4000000 are preserved; no nonexistent autoImplicit argv flag is claimed.'),
 ('Resources','The unchanged accepted run_stage supplies 8GiB address-space, 1200-second CPU and wall limits, process-group timeout handling, complete logs, exact snapshot guards and same-object replay/audit checks.'),
 ('Full types','The unchanged 6,615-byte audit contains the three independently expanded 20-argument examples, and the actual original audit stage compiled that exact file successfully.'),
 ('Axioms','The complete audit log contains exactly the three intended names and only propext, Classical.choice and Quot.sound. No extra output or sorryAx is accepted.'),
 ('Accepted copies','All five old source/object/trace source locations and all five staged copies were wholly read and hash-bound. Foundation and accepted Boundary remain old2/native0; only the new target is executed.'),
 ('Runtime','Both actual runtime executables were wholly read and match the pinned control, original runtime receipt/manifest and replacement restoration record. The full old runtime inventory is hash-bound as text, not re-executed or rebuilt.'),
 ('Failure retained','V1 remains a distinct compile-only failed attempt with four preserved diagnostics and no object. V2 has a new activation/source and unchanged full audit; no prior failure is rewritten.'),
 ('Reproduction scope','This pure checker validates retained raw original records and direct whole-file hash observations. Replaying it does not itself claim a new binary read; the separate read-only collector can reproduce those observations from saved originals.'),
 ('Admission boundary','All three original stages and three full endpoints pass independent evidence validation. Final admission and count mutation remain Root-owned; reviewer native/provider/ref activity is zero.')]
 report=dict(schema='p196-independent-nine-corridor-v2-original-review-v1',status='PASS_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL3_TYPE_AXIOM_EVIDENCE',
 reviewer='/root/verification_route',module=MODULE,source_review=pin(text('source/SOURCE_REVIEW.json')),inputs=pin(raw),
 original=dict(kind='Root authorized local attempt2',activation=pin(text('original/ACTIVATION.json')),result=pin(text('original/RESULT.json')),source_owner=act['source_commit'],stages=stage_table),
 source=act['source'],audit=act['audit'],endpoints_metadata=act['endpoints'],public_endpoints=sr['public_endpoints'],object=current,
 axioms=parsed,accepted_dependencies=old_table,runtime=runtime_table,stage_helper=dict(whole=pin(helper),run_stage=pin(run_stage+'\n')),driver=pin(driver),
 runtime_provenance=dict(receipt=pin(text('runtime/export_receipt.json')),manifest=pin(text('runtime/runtime_manifest.json')),restoration=pin(text('runtime/RESTORATION.json'))),
 scope=dict(original_new_native=3,original_old_native=0,new_modules=1,full_endpoints=3,old_modules=2,closure=3,reviewer_native=0,provider_original_acquisitions=0,ref_mutations=0,acceptance_credit=0),
 preserved_v1_failure=dict(result=pin(packet['files']['history/attempt1/RESULT.json']['content']),log=pin(old_log),native=1,old_native=0,object_absent_observed=True,acceptance=0),
 checks_passed=len(checks),checks=checks,findings_count=len(findings),findings=[dict(topic=t,finding=f) for t,f in findings],
 recommendation='Original V2 evidence is eligible for Root final admission of one module/full3. No reviewer admission or execution was performed.')
 b=(json.dumps(report,ensure_ascii=False,indent=2)+'\n').encode();pathlib.Path(output).write_bytes(b)
 print(json.dumps(dict(status=report['status'],checks=len(checks),findings=len(findings),report=pin(b))))
if __name__=='__main__':
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--input',required=True);p.add_argument('--output',required=True);a=p.parse_args();main(a.input,a.output)
