#!/usr/bin/env python3
"""Freeze source-only cache-export inputs; runs no proof or cache operations."""
from pathlib import Path
import ast, hashlib, importlib.util, json, subprocess, sys
BASE = Path(__file__).resolve().parent
PACKET = BASE/'packet'
REL = 'research/ci/serotine5_rank_certificate/padded_cache_export'
ROOT = PACKET/REL
def sha(raw): return hashlib.sha256(raw).hexdigest()
def blob(raw): return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
def pin(name):
    raw=(ROOT/name).read_bytes()
    return {'path':name,'bytes':len(raw),'sha256':sha(raw)}
def save(path,data):
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
closure=json.loads((BASE/'source_closure_progress.json').read_text())
assert closure['status']=='SOURCE_CLOSURE_COMPLETE' and not closure['missing_modules']
source=(ROOT/'export_cache.py').read_text(); ast.parse(source)
ast.parse((ROOT/'lean_source.py').read_text())
spec=importlib.util.spec_from_file_location('padded_copy_export',ROOT/'export_cache.py')
mod=importlib.util.module_from_spec(spec); spec.loader.exec_module(mod)
plan={'schema':'p196-original-cache-export-v1','base_commit':'f98bf49ee17b27b43eac1abc5da8835ca7191971',
      'base_commit_semantics':'Source-preparation baseline; publication parent is chosen separately by the root after immutable review.',
      'source_commit':mod.SOURCE,'root_module':mod.ROOT_MODULE,'cache_key':mod.CACHE_KEY,
      'cache_path':'lean/.lake','toolchain':mod.TOOLCHAIN,
      'control_files':{n:pin(n) for n in ('export_cache.py','lean_source.py')},
      'report':pin('evidence/original_92af_verification.json'),
      'original_verifier':pin('evidence/verify_92af.py.txt'),
      'toolchain_file':pin('evidence/lean-toolchain'),
      'foundation_context':mod.FOUNDATION_CONTEXT,
      'expected_module_count':11,'external_imports':['Std'],
      'modules':closure['modules'],'import_order':closure['import_order'],
      'original_cache_origin':{
          'run':51571338698,'attempt':1,'verify_job':159390537147,'head_branch':'main',
          'original_verify_job_conclusion':'success','original_cache_save_conclusion':'success',
          'cache_retention_status':'UNCONFIRMED_UNTIL_EXACT_RESTORE',
          'run_metadata':pin('evidence/original_run_metadata.json'),
          'verify_job_log':pin('evidence/original_verify_job.log'),
          'verify_workflow':pin('evidence/original_verify_workflow.yml.txt')},
      'new_mathematical_credit':False,'proof_invocations':0}
assert plan['report']['sha256']==mod.REPORT_SHA
assert blob((ROOT/plan['report']['path']).read_bytes())=='fe957dc781a172e73ced728f21e2f10a62d5a337'
save(ROOT/'inputs.json',plan)
inputs_sha=sha((ROOT/'inputs.json').read_bytes())
workflow=(BASE/'workflow.template.yml').read_text().replace('__INPUTS_SHA256__',inputs_sha).replace('__EXPORTER_SHA256__',plan['control_files']['export_cache.py']['sha256'])
assert '__INPUTS_SHA256__' not in workflow and '__EXPORTER_SHA256__' not in workflow
wf=PACKET/'.github/workflows/research-serotine5-rank-certificate.yml'
wf.parent.mkdir(parents=True,exist_ok=True); wf.write_text(workflow)
scripts=[]
lines=workflow.splitlines(True)
i=0
while i<len(lines):
    if lines[i]=='        run: |\n':
        i+=1; script=''
        while i<len(lines) and (lines[i].startswith('          ') or lines[i].strip()==''):
            script+=lines[i][10:] if lines[i].startswith('          ') else lines[i]
            i+=1
        subprocess.run(['bash','-n'],input=script,text=True,check=True,capture_output=True)
        scripts.append(script)
    else: i+=1
assert len(scripts)==3
for script in scripts:
    if "<<'PY'\n" in script:
        embedded=script.split("<<'PY'\n",1)[1].rsplit('\nPY',1)[0]
        ast.parse(embedded)
checked,original,_=mod.check_packet(ROOT,inputs_sha)
assert checked==plan and original['status']=='passed'
files=[]
for p in sorted(PACKET.rglob('*')):
    if p.is_file():
        raw=p.read_bytes(); files.append({'path':p.relative_to(PACKET).as_posix(),'local_path':str(p),'bytes':len(raw),'sha256':sha(raw),'git_blob':blob(raw)})
assert all('__pycache__' not in x['path'] for x in files)
save(BASE/'publication_files.json',files)
save(BASE/'packet_tree_entries.json',[{'path':x['path'],'mode':'100644','type':'blob','sha':x['git_blob']} for x in files])
receipt={'schema':'p196-copy-only-preparation-v1','status':'PASSED_SOURCE_ONLY_PREFLIGHT','packet_root':str(PACKET),
         'inputs_sha256':inputs_sha,'exporter_sha256':plan['control_files']['export_cache.py']['sha256'],
         'workflow_sha256':sha(wf.read_bytes()),'files':len(files),'source_modules':11,
         'original_report_sha256':mod.REPORT_SHA,'original_report_git_blob':'fe957dc781a172e73ced728f21e2f10a62d5a337',
         'python_ast_checks':4,'bash_syntax_checks':len(scripts),'source_control_preflight_calls':1,
         'cache_restore_calls':0,'object_copy_calls':0,'proof_invocations':0,'compiler_invocations':0,'checker_invocations':0,
         'new_acceptance':False,'source_closure_review_owner':'rank_formalization','workflow_review_owner':'manager83',
         'publication_parent':None,'publication_parent_status':'ROOT_TO_BIND_AFTER_REVIEW','ref_mutations':0,'workflow_runs_launched':0}
save(BASE/'preflight_receipt.json',receipt)
print(json.dumps(receipt,sort_keys=True))
