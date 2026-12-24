#!/usr/bin/env python3
"""Freeze a distinct later-cache transport; original proof acceptance is unchanged."""
from pathlib import Path
import ast,difflib,hashlib,importlib.util,json,os,shutil,subprocess
HERE=Path(__file__).resolve().parent
BASE=HERE.parent
REL='research/ci/serotine5_rank_certificate/padded_cache_export'
OLD=BASE/'packet'/REL
PACKET=HERE/'packet';NEW=PACKET/REL
OLD_KEY='lake-86fb0afe31431406bdc5b1691b843128a5731c4792d5e6c1bbcd745af8097b7d-92af573a93dc23479019fd189ca711318fb086a1-51571338698-1'
NEW_KEY='lake-86fb0afe31431406bdc5b1691b843128a5731c4792d5e6c1bbcd745af8097b7d-4d219dbfe530d4063d786e89e74e37b2c4582076-51602517348-1'
TRANSPORT='4d219dbfe530d4063d786e89e74e37b2c4582076'
SOURCE='92af573a93dc23479019fd189ca711318fb086a1'
PROOF={'source_commit':SOURCE,'canonical_run':51571338698,'canonical_attempt':1,
 'report_sha256':'8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d',
 'report_git_blob':'fe957dc781a172e73ced728f21e2f10a62d5a337'}
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def save(p,v):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(v,indent=2,sort_keys=True)+'\n')
def pin(p,root=None):
 b=p.read_bytes();v={'bytes':len(b),'sha256':sha(b)}
 if root is not None:v['path']=p.relative_to(root).as_posix()
 return v
def once(s,old,new):
 assert s.count(old)==1,repr(old)
 return s.replace(old,new,1)
assert not PACKET.exists(),'New recovery packet already exists; preserve it instead of repeating preparation'
old_source=(OLD/'export_cache.py').read_text()
assert sha(old_source.encode())=='dcb9c6dc969512b9ce559725f426d8c68dca71d564c82b34dbbaa080a69b8e9c'
old_inputs=json.loads((OLD/'inputs.json').read_text())
assert sha((OLD/'inputs.json').read_bytes())=='7bf39a53295223acd5dcea0919489e57e50f161817c7d28cfe96cda46f37e8c1'
for p in OLD.rglob('*'):
 if p.is_file() and p.name not in ('export_cache.py','inputs.json'):
  dst=NEW/p.relative_to(OLD);dst.parent.mkdir(parents=True,exist_ok=True);os.link(p,dst)
for name in ('run_metadata.json','verify_job.log','verify_workflow.yml.txt','jobs_metadata.json','artifacts_metadata.json'):
 dst=NEW/'evidence/later-main'/name;dst.parent.mkdir(parents=True,exist_ok=True)
 shutil.copyfile(BASE/'later-main-origin'/name,dst)

source=once(old_source,"CACHE_KEY = '"+OLD_KEY+"'", "ORIGINAL_CACHE_KEY = '"+OLD_KEY+"'\nCACHE_KEY = '"+NEW_KEY+"'\nTRANSPORT_SOURCE = '"+TRANSPORT+"'")
source=once(source,"need(('Cache saved with key: '+CACHE_KEY) in read_pin(packet, origin['verify_job_log']).decode(), 'Original cache-save evidence missing')", "need(('Cache saved with key: '+ORIGINAL_CACHE_KEY) in read_pin(packet, origin['verify_job_log']).decode(), 'Original cache-save evidence missing')")
source=once(source,"    read_pin(packet, origin['verify_workflow'])\n", "    read_pin(packet, origin['verify_workflow'])\n    need(plan['proof_acceptance_origin'] == "+repr(PROOF)+", 'Original proof origin changed')\n    check_transport_origin(packet, plan['transport_cache_origin'])\n")
transport_check='''def check_transport_origin(packet, origin):
    expected = {'source_commit':TRANSPORT_SOURCE,'workflow_run':51602517348,
                'workflow_attempt':1,'verify_job':159494527693,'head_branch':'main',
                'event':'push','cache_key':CACHE_KEY}
    need(all(origin[k] == v for k,v in expected.items()), 'Wrong later transport identity')
    run = json.loads(read_pin(packet, origin['run_metadata']))
    need(run['id'] == expected['workflow_run'] and run['run_attempt'] == 1 and
         run['head_sha'] == TRANSPORT_SOURCE and run['head_branch'] == 'main' and
         run['event'] == 'push' and run['status'] == 'completed' and run['conclusion'] == 'success',
         'Later transport run provenance differs')
    jobs = json.loads(read_pin(packet, origin['jobs_metadata']))['jobs']
    selected = [j for j in jobs if j['id'] == expected['verify_job']]
    need(len(selected) == 1, 'Later cache-save job is missing or ambiguous')
    job = selected[0]
    need(job['run_id'] == expected['workflow_run'] and job['run_attempt'] == 1 and
         job['head_sha'] == TRANSPORT_SOURCE and job['status'] == 'completed' and job['conclusion'] == 'success',
         'Later cache-save job provenance differs')
    saved = [s for s in job['steps'] if s['name'] == 'Save built modules (also after a failure or timeout, so progress is kept)']
    need(len(saved) == 1 and saved[0]['status'] == 'completed' and saved[0]['conclusion'] == 'success', 'Later cache-save step did not pass')
    need(('Cache saved with key: '+CACHE_KEY) in read_pin(packet, origin['verify_job_log']).decode(), 'Later exact cache-save log missing')
    need('path: lean/.lake' in read_pin(packet, origin['verify_workflow']).decode(), 'Later original cache path differs')
    read_pin(packet, origin['artifacts_metadata'])

'''
source=once(source,'def original_replay_key(toolchain_text, object_path, trace_path):',transport_check+'def original_replay_key(toolchain_text, object_path, trace_path):')
source=once(source,"        need(plan['base_commit'] == 'f98bf49ee17b27b43eac1abc5da8835ca7191971', 'Wrong preparation base')\n", "        need(plan['base_commit'] == 'f98bf49ee17b27b43eac1abc5da8835ca7191971', 'Wrong preparation base')\n        result['proof_acceptance_origin'] = plan['proof_acceptance_origin']\n        result['transport_cache_origin'] = plan['transport_cache_origin']\n")
old_loop="""        for name, pin in plan['original_cache_origin'].items():
            if isinstance(pin, dict) and 'path' in pin:
                write_bytes(out, pin['path'], read_pin(packet, pin))
"""
new_loop=old_loop+"""        for name, pin in plan['transport_cache_origin'].items():
            if isinstance(pin, dict) and 'path' in pin:
                write_bytes(out, pin['path'], read_pin(packet, pin))
"""
source=once(source,old_loop,new_loop)
ast.parse(source);(NEW/'export_cache.py').write_text(source)
plan=json.loads(json.dumps(old_inputs));plan['cache_key']=NEW_KEY
plan['proof_acceptance_origin']=PROOF
plan['transport_cache_origin']={'source_commit':TRANSPORT,'workflow_run':51602517348,'workflow_attempt':1,
 'verify_job':159494527693,'head_branch':'main','event':'push','cache_key':NEW_KEY,
 'role':'Later existing cache is transport only; all proof acceptance remains bound to the original92af report and keys.',
 'run_metadata':pin(NEW/'evidence/later-main/run_metadata.json',NEW),
 'verify_job_log':pin(NEW/'evidence/later-main/verify_job.log',NEW),
 'verify_workflow':pin(NEW/'evidence/later-main/verify_workflow.yml.txt',NEW),
 'jobs_metadata':pin(NEW/'evidence/later-main/jobs_metadata.json',NEW),
 'artifacts_metadata':pin(NEW/'evidence/later-main/artifacts_metadata.json',NEW)}
plan['control_files']['export_cache.py']=pin(NEW/'export_cache.py',NEW)
for name in ('modules','import_order','foundation_context','report','original_verifier','toolchain_file','original_cache_origin'):
 assert plan[name]==old_inputs[name]
save(NEW/'inputs.json',plan);inputs_sha=sha((NEW/'inputs.json').read_bytes())
wf_path='.github/workflows/research-serotine5-rank-certificate.yml'
old_wf=(BASE/'packet'/wf_path).read_text();workflow=old_wf
workflow=once(workflow,'name: Recover original Padded accepted cache','name: Recover original Padded bytes from later main cache')
workflow=once(workflow,'Restore only the exact original default-branch cache','Restore only the exact later main cache')
workflow=once(workflow,OLD_KEY,NEW_KEY)
workflow=once(workflow,sha((OLD/'inputs.json').read_bytes()),inputs_sha)
workflow=once(workflow,sha(old_source.encode()),sha(source.encode()))
wf=PACKET/wf_path;wf.parent.mkdir(parents=True,exist_ok=True);wf.write_text(workflow)

# Preserve the old data-only reader. This is a source-bound new producer profile.
old_reader=(BASE/'intake/export_intake.py').read_text()
assert sha(old_reader.encode())=='6416b036f78b51f40df7946d17dee494bb4a2d875b67620163f4ef72f4ed3137'
reader=once(old_reader,sha((OLD/'inputs.json').read_bytes()),inputs_sha)
reader=once(reader,sha(old_source.encode()),sha(source.encode()))
reader=once(reader,sha(old_wf.encode()),sha(workflow.encode()))
reader=once(reader,blob(old_wf.encode()),blob(workflow.encode()))
reader=once(reader,"CACHE_KEY = '"+OLD_KEY+"'", "ORIGINAL_CACHE_KEY = '"+OLD_KEY+"'\nCACHE_KEY = '"+NEW_KEY+"'\nTRANSPORT_SOURCE = '"+TRANSPORT+"'")
reader=once(reader,'Restore only the exact original default-branch cache','Restore only the exact later main cache')
reader=once(reader,"need(('Cache saved with key: '+CACHE_KEY) in raw(plan['original_cache_origin']['verify_job_log']['path']).decode(),'Original cache-save provenance')", "need(('Cache saved with key: '+ORIGINAL_CACHE_KEY) in raw(plan['original_cache_origin']['verify_job_log']['path']).decode(),'Original cache-save provenance')")
reader_insert="""    need(plan['proof_acceptance_origin']=="""+repr(PROOF)+""" and result['proof_acceptance_origin']==plan['proof_acceptance_origin'],'Original proof origin unchanged')
    transport=plan['transport_cache_origin']
    need(result['transport_cache_origin']==transport,'Later transport provenance binding')
    expected_transport={'source_commit':TRANSPORT_SOURCE,'workflow_run':51602517348,'workflow_attempt':1,'verify_job':159494527693,'head_branch':'main','event':'push','cache_key':CACHE_KEY}
    need(all(transport[k]==v for k,v in expected_transport.items()),'Expected later transport identity')
    for p in transport.values():
        if isinstance(p,dict) and 'path' in p:expect(p['path'],{'bytes':p['bytes'],'sha256':p['sha256']})
    later=js(transport['run_metadata']['path'])
    need(later['id']==51602517348 and later['run_attempt']==1 and later['head_branch']=='main' and later['head_sha']==TRANSPORT_SOURCE and later['event']=='push' and later['status']=='completed' and later['conclusion']=='success','Later main cache origin')
    need(('Cache saved with key: '+CACHE_KEY) in raw(transport['verify_job_log']['path']).decode(),'Later cache-save provenance')
"""
reader=once(reader,"    ledger_name='evidence/original-cache-kernel-replay-ok.json'\n",reader_insert+"    ledger_name='evidence/original-cache-kernel-replay-ok.json'\n")
reader=once(reader,"             'original_source_commit':SOURCE,'original_report_sha256':REPORT_SHA,'new_mathematical_credit':False,", "             'original_source_commit':SOURCE,'original_report_sha256':REPORT_SHA,'new_mathematical_credit':False,\n             'proof_acceptance_origin':plan['proof_acceptance_origin'],'transport_cache_origin':plan['transport_cache_origin'],")
ast.parse(reader);(HERE/'intake').mkdir();(HERE/'intake/export_intake.py').write_text(reader)
binding=json.loads((BASE/'intake/binding.pending.json').read_text())
binding['activation'].update(workflow_git_blob=blob(workflow.encode()),workflow_sha256=sha(workflow.encode()),inputs_sha256=inputs_sha,exporter_sha256=sha(source.encode()),reviewed_freeze_checkpoint=None)
binding['original_proof_acceptance_source']=SOURCE;binding['later_transport_source']=TRANSPORT
save(HERE/'intake/binding.pending.json',binding)

# One new source-only control preflight; existing rejection fixtures are not rerun.
spec=importlib.util.spec_from_file_location('later_cache_copy_only',NEW/'export_cache.py')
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
def functions(text):
 tree=ast.parse(text);return {x.name:ast.get_source_segment(text,x) for x in tree.body if isinstance(x,(ast.FunctionDef,ast.AsyncFunctionDef))}
old_functions=functions(old_source);new_functions=functions(source)
unchanged=['need','sha','safe_rel','regular','read_pin','write_bytes','save_json','original_replay_key','copy_regular','finish']
assert all(old_functions[n]==new_functions[n] for n in unchanged)
old_reader_functions=functions(old_reader);new_reader_functions=functions(reader)
reader_unchanged=[n for n in old_reader_functions if n not in ('validate_payload','create_carrier')]
assert all(old_reader_functions[n]==new_reader_functions[n] for n in reader_unchanged)
assert (OLD/'export_cache.py').read_text()==old_source and (BASE/'intake/export_intake.py').read_text()==old_reader

diffs={'exporter.patch':(old_source,source),'workflow.patch':(old_wf,workflow),'inputs.patch':((OLD/'inputs.json').read_text(),(NEW/'inputs.json').read_text()),'intake.patch':(old_reader,reader)}
for name,(left,right) in diffs.items():
 (HERE/name).write_text(''.join(difflib.unified_diff(left.splitlines(True),right.splitlines(True),fromfile='previous/'+name,tofile='later-main/'+name)))
files=[]
for p in sorted(PACKET.rglob('*')):
 if p.is_file():
  raw=p.read_bytes();files.append({'path':p.relative_to(PACKET).as_posix(),'local_path':str(p),'bytes':len(raw),'sha256':sha(raw),'git_blob':blob(raw)})
assert len(files)==26 and not any('__pycache__' in x['path'] for x in files)
save(HERE/'publication_files.json',files)
save(HERE/'packet_tree_entries.json',[{'path':x['path'],'mode':'100644','type':'blob','sha':x['git_blob']} for x in files])
receipt={'schema':'p196-later-cache-source-only-preparation-v1','status':'PASSED_NEW_SOURCE_ONLY_PREFLIGHT',
 'original_proof_source':SOURCE,'transport_source':TRANSPORT,'transport_run':51602517348,
 'original_source_key_modules_unchanged':11,'foundation_context_unchanged':True,'original_report_unchanged':True,
 'original_files_unchanged':True,'exporter_sha256':sha(source.encode()),'inputs_sha256':inputs_sha,
 'workflow_sha256':sha(workflow.encode()),'workflow_git_blob':blob(workflow.encode()),
 'intake_reader_sha256':sha(reader.encode()),'packet_files':26,
 'unchanged_exporter_helper_functions':unchanged,'unchanged_reader_functions':reader_unchanged,
 'python_source_ast_checks':4,'bash_syntax_checks':3,'new_control_preflight_calls':1,
 'prior_intake_repeats':0,'rejection_fixture_repeats':0,'artifact_downloads':0,'cache_restore_calls':0,
 'native_proof_calls':0,'ref_mutations':0,'workflow_launches':0,'new_acceptance':False,
 'publication_parent':None,'cache_availability':'UNKNOWN_UNTIL_EXACT_NEW_KEY_RESTORE'}
save(HERE/'preparation_receipt.json',receipt)
print(json.dumps(receipt,sort_keys=True))
