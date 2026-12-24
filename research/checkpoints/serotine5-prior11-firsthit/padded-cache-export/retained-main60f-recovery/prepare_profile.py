#!/usr/bin/env python3
"""A distinct retained-cache profile; original eleven proof bindings stay fixed."""
from pathlib import Path
import ast,difflib,hashlib,importlib.util,json,os,shutil,subprocess
HERE=Path(__file__).resolve().parent;BASE=HERE.parent
PREVIOUS=BASE/'later-main-recovery';ORIGIN=BASE/'retained-main60f-origin'
REL='research/ci/serotine5_rank_certificate/padded_cache_export'
OLD=PREVIOUS/'packet'/REL;PACKET=HERE/'packet';NEW=PACKET/REL
OLD_SOURCE='4d219dbfe530d4063d786e89e74e37b2c4582076';NEW_SOURCE='60f846f71b8d872c2ae59fbd8968ee9ae3860442'
OLD_RUN=51602517348;NEW_RUN=51680675507;OLD_JOB=159494527693;NEW_JOB=159755072149
OLD_KEY='lake-86fb0afe31431406bdc5b1691b843128a5731c4792d5e6c1bbcd745af8097b7d-'+OLD_SOURCE+'-'+str(OLD_RUN)+'-1'
NEW_KEY='lake-86fb0afe31431406bdc5b1691b843128a5731c4792d5e6c1bbcd745af8097b7d-'+NEW_SOURCE+'-'+str(NEW_RUN)+'-1'
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def pin(p,root=None):
 raw=p.read_bytes();v={'bytes':len(raw),'sha256':sha(raw)}
 if root is not None:v['path']=p.relative_to(root).as_posix()
 return v
def record(p):return {**pin(p),'local_path':str(p),'git_blob':blob(p.read_bytes())}
def save(p,value):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(value,indent=2,sort_keys=True)+'\n')
def once(text,old,new):
 assert text.count(old)==1,repr(old)
 return text.replace(old,new,1)
assert not PACKET.exists(),'Preserve an existing preparation; do not repeat it'
old_exporter=(OLD/'export_cache.py').read_text();old_inputs=json.loads((OLD/'inputs.json').read_text())
old_reader=(PREVIOUS/'intake/export_intake.py').read_text()
assert sha(old_exporter.encode())=='79e5393d73111e0d8e7d5de3bc5627a74445fc4f6b9797578fec680507fa917a'
assert sha(old_reader.encode())=='e972537fda851528ccbfecce097a9abebf861ec75e68142fd0b463f0e2cd672d'
assert sha((OLD/'inputs.json').read_bytes())=='bd11b4725ab24db29aca72130e2057647264975468f4978a56055f1d5435ea85'
for path in OLD.rglob('*'):
 if not path.is_file():continue
 relative=path.relative_to(OLD)
 if path.name in ('export_cache.py','inputs.json') or relative.as_posix().startswith('evidence/later-main/'):continue
 dest=NEW/relative;dest.parent.mkdir(parents=True,exist_ok=True);os.link(path,dest)
names=('run_metadata.json','verify_job.log','verify_workflow.yml.txt','jobs_metadata.json','artifacts_metadata.json')
for name in names:
 dest=NEW/'evidence/retained-main60f'/name;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ORIGIN/name,dest)
workflow_origin=(ORIGIN/'verify_workflow.yml.txt').read_bytes()
assert len(workflow_origin)==4503 and blob(workflow_origin)=='4b1212f44706d204d02f5c3402eab42d29220f15'
inspection=json.loads((ORIGIN/'report-inspection/inspection_receipt.json').read_text())
assert inspection['all_eleven_sources_match'] is True
assert inspection['kernel_summary']['module_count']==0
assert all(x['reported_accepted_key'] is None for x in inspection['original_eleven_modules'].values())

def rebind(text):
 return text.replace(OLD_SOURCE,NEW_SOURCE).replace(str(OLD_RUN),str(NEW_RUN)).replace(str(OLD_JOB),str(NEW_JOB))
exporter=rebind(old_exporter)
exporter=once(exporter,"'event':'push','cache_key':CACHE_KEY}","'event':'push','cache_key':CACHE_KEY,'run_conclusion':'failure'}")
exporter=once(exporter,"run['event'] == 'push' and run['status'] == 'completed' and run['conclusion'] == 'success'", "run['event'] == 'push' and run['status'] == 'completed' and run['conclusion'] == expected['run_conclusion']")
ast.parse(exporter);(NEW/'export_cache.py').write_text(exporter)
plan=json.loads(json.dumps(old_inputs));plan['cache_key']=NEW_KEY
origin=plan['transport_cache_origin']
origin.update(source_commit=NEW_SOURCE,workflow_run=NEW_RUN,verify_job=NEW_JOB,cache_key=NEW_KEY,run_conclusion='failure',
 role='Retained main cache is transport only. The exact verify job and cache-save step must pass; all original 92af proof acceptance remains unchanged.',
 original_workflow_git_blob=blob(workflow_origin),original_workflow_bytes=4503,
 report_assessment={'report_status':'passed','kernel_module_count':0,'old_source_hashes_matching':11,
                    'old_accepted_keys_present':0,'replacement_proof_acceptance':False,
                    'report_sha256':'4bdc89180525d349150d4094ddcdf2b1a86da7d4988a758a89e939075b5ffe6a',
                    'report_artifact_id':17807307092,'report_zip_sha256':'7df8c1ba743f2041801ca3405a9a02e3ef60781efceb952d629dc09392bc6a65'})
for slot,name in [('run_metadata','run_metadata.json'),('verify_job_log','verify_job.log'),('verify_workflow','verify_workflow.yml.txt'),('jobs_metadata','jobs_metadata.json'),('artifacts_metadata','artifacts_metadata.json')]:origin[slot]=pin(NEW/'evidence/retained-main60f'/name,NEW)
plan['control_files']['export_cache.py']=pin(NEW/'export_cache.py',NEW)
unchanged_fields=['modules','import_order','foundation_context','report','original_verifier','toolchain_file','original_cache_origin','proof_acceptance_origin']
assert all(plan[k]==old_inputs[k] for k in unchanged_fields)
save(NEW/'inputs.json',plan);inputs_sha=sha((NEW/'inputs.json').read_bytes())
wf_path='.github/workflows/research-serotine5-rank-certificate.yml'
old_wf=(PREVIOUS/'packet'/wf_path).read_text();workflow=old_wf
workflow=once(workflow,'Recover original Padded bytes from later main cache','Recover original Padded bytes from retained main cache')
workflow=once(workflow,'Restore only the exact later main cache','Restore only the exact retained main cache')
workflow=once(workflow,OLD_KEY,NEW_KEY)
workflow=once(workflow,sha((OLD/'inputs.json').read_bytes()),inputs_sha)
workflow=once(workflow,sha(old_exporter.encode()),sha(exporter.encode()))
wf=PACKET/wf_path;wf.parent.mkdir(parents=True,exist_ok=True);wf.write_text(workflow)

reader=rebind(old_reader)
reader=once(reader,sha((OLD/'inputs.json').read_bytes()),inputs_sha)
reader=once(reader,sha(old_exporter.encode()),sha(exporter.encode()))
reader=once(reader,sha(old_wf.encode()),sha(workflow.encode()))
reader=once(reader,blob(old_wf.encode()),blob(workflow.encode()))
reader=once(reader,'Restore only the exact later main cache','Restore only the exact retained main cache')
reader=once(reader,"'event':'push','cache_key':CACHE_KEY}","'event':'push','cache_key':CACHE_KEY,'run_conclusion':'failure'}")
reader=once(reader,"later['event']=='push' and later['status']=='completed' and later['conclusion']=='success'", "later['event']=='push' and later['status']=='completed' and later['conclusion']==expected_transport['run_conclusion']")
ast.parse(reader);(HERE/'intake').mkdir();(HERE/'intake/export_intake.py').write_text(reader)
binding=json.loads((PREVIOUS/'intake/binding.pending.json').read_text())
binding['activation'].update(workflow_git_blob=blob(workflow.encode()),workflow_sha256=sha(workflow.encode()),inputs_sha256=inputs_sha,exporter_sha256=sha(exporter.encode()),reviewed_freeze_checkpoint=None)
binding['later_transport_source']=NEW_SOURCE;binding['pinned_transport_run_conclusion']='failure'
save(HERE/'intake/binding.pending.json',binding)

# A single source-only preparation check. No cache, artifact or proof action.
spec=importlib.util.spec_from_file_location('retained_main_copy_export',NEW/'export_cache.py')
module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
checked,_,_=module.check_packet(NEW,inputs_sha);assert checked==plan
scripts=[];lines=workflow.splitlines(True);i=0
while i<len(lines):
 if lines[i]=='        run: |\n':
  i+=1;s=''
  while i<len(lines) and (lines[i].startswith('          ') or lines[i].strip()==''):
   s+=lines[i][10:] if lines[i].startswith('          ') else lines[i];i+=1
  subprocess.run(['bash','-n'],input=s,text=True,capture_output=True,check=True);scripts.append(s)
 else:i+=1
assert len(scripts)==3
for s in scripts:
 if "<<'PY'\n" in s:ast.parse(s.split("<<'PY'\n",1)[1].rsplit('\nPY',1)[0])
def functions(s):
 t=ast.parse(s);return {n.name:ast.get_source_segment(s,n) for n in t.body if isinstance(n,ast.FunctionDef)}
old_ef,new_ef=functions(old_exporter),functions(exporter)
unchanged_helpers=[n for n in old_ef if n!='check_transport_origin']
assert all(old_ef[n]==new_ef[n] for n in unchanged_helpers)
old_rf,new_rf=functions(old_reader),functions(reader)
unchanged_reader=[n for n in old_rf if n!='validate_payload']
assert all(old_rf[n]==new_rf[n] for n in unchanged_reader)
assert old_rf['require_complete']==new_rf['require_complete']
assert old_rf['validate_binding']==new_rf['validate_binding']
assert (OLD/'export_cache.py').read_text()==old_exporter and (PREVIOUS/'intake/export_intake.py').read_text()==old_reader
for name,left,right in [('exporter.patch',old_exporter,exporter),('workflow.patch',old_wf,workflow),('inputs.patch',(OLD/'inputs.json').read_text(),(NEW/'inputs.json').read_text()),('intake.patch',old_reader,reader)]:
 (HERE/name).write_text(''.join(difflib.unified_diff(left.splitlines(True),right.splitlines(True),fromfile='reviewed4d/'+name,tofile='retained60f/'+name)))
files=[]
for p in sorted(PACKET.rglob('*')):
 if p.is_file():files.append({'path':p.relative_to(PACKET).as_posix(),**record(p)})
assert len(files)==26 and not any('__pycache__' in x['path'] for x in files)
save(HERE/'publication_files.json',files)
save(HERE/'packet_tree_entries.json',[{'path':x['path'],'mode':'100644','type':'blob','sha':x['git_blob']} for x in files])
report_dir=ORIGIN/'report-inspection'
evidence={
 'actual_report/original.zip':record(report_dir/'original-report-51680675507.zip'),
 'actual_report/p196-active-verification.json':record(report_dir/'original/p196-active-verification.json'),
 'actual_report/inspection_receipt.json':record(report_dir/'inspection_receipt.json'),
 'actual_report/inspect_report.py':record(ORIGIN/'inspect_report.py'),
 'cache_ui_observation.json':record(ORIGIN/'cache_ui_observation.json')}
save(HERE/'preparation_evidence.json',evidence)
receipt={'schema':'p196-retained-main60f-preparation-v1','status':'PASSED_SOURCE_ONLY_PREPARATION',
 'original_proof_source':'92af573a93dc23479019fd189ca711318fb086a1','unchanged_old_modules':11,
 'unchanged_original_input_fields':unchanged_fields,'transport_source':NEW_SOURCE,'transport_run':NEW_RUN,
 'transport_run_conclusion':'failure','verify_job_and_save_required_success':True,
 'transport_report_kernel_module_count':0,'transport_report_old_keys_present':0,
 'transport_report_does_not_replace_original_acceptance':True,
 'actual_workflow_identity':{'bytes':len(workflow_origin),'git_blob':blob(workflow_origin),'sha256':sha(workflow_origin)},
 'prior_snapshot_policy':'Reviewed 4d packet is retained unchanged. The supplied actual 60f workflow bytes are pinned separately; no earlier added-LF snapshot is relabelled.',
 'exporter_sha256':sha(exporter.encode()),'inputs_sha256':inputs_sha,'workflow_sha256':sha(workflow.encode()),
 'workflow_git_blob':blob(workflow.encode()),'intake_reader_sha256':sha(reader.encode()),'packet_files':26,
 'unchanged_exporter_functions':unchanged_helpers,'unchanged_reader_functions':unchanged_reader,
 'new_export_workflow_requires_success':True,'python_ast_checks':4,'bash_syntax_checks':3,
 'source_only_preflight_calls':1,'prior_intake_repeats':0,'synthetic_fixture_repeats':0,
 'native_proof_calls':0,'cache_restore_calls':0,'workflow_activations':0,'git_mutations':0,
 'report_download':{'root_owned_github_downloads':1,'local_materializations':1,'narrow_original_report_inspections':1},
 'actual_objects_and_ledger_available':False,'new_mathematical_credit':False,'publication_parent':None}
save(HERE/'preparation_receipt.json',receipt)
print(json.dumps(receipt,sort_keys=True))
