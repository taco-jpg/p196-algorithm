#!/usr/bin/env python3
"""Run the repository's unchanged mandatory maintenance gates in a full checkout."""
from pathlib import Path
import hashlib,json,os,re,signal,subprocess,sys,time,traceback
from io_exact import pin,relative,write_new
D=Path(__file__).resolve().parent;p=json.loads((D/'activation_policy.json').read_bytes())
root=Path(os.environ['GITHUB_WORKSPACE']).resolve()
E=Path(os.environ['RUNNER_TEMP'])/'p196-two-independent-maintenance';E.mkdir(exist_ok=False)
review_path=Path(os.environ['RUNNER_TEMP'])/'p196-two-independent-activation/detached_review_manifest.json'
review=json.loads(review_path.read_bytes());base=review['expected_parent'];commands=[];errors=[];outputs=[]
def save(status):
 record=dict(schema='p196.two-independent.actual-maintenance.v2',status=status,expected_parent=base,commit=os.environ['GITHUB_SHA'],run_id=os.environ['GITHUB_RUN_ID'],run_attempt=os.environ['GITHUB_RUN_ATTEMPT'],commands=commands,errors=errors,generated_catalog_outputs=outputs,proof_compilations=0,accepted_provider_replays=0,ref_mutations=0)
 (E/'result.json').write_text(json.dumps(record,indent=2)+'\n')
 return record
def run(name,args,timeout=900):
 log=E/(name+'.log');start=time.monotonic();timed_out=False
 with log.open('wb') as out:
  proc=subprocess.Popen(args,cwd=root,stdout=out,stderr=subprocess.STDOUT,start_new_session=True)
  try:code=proc.wait(timeout=timeout)
  except subprocess.TimeoutExpired:
   timed_out=True;os.killpg(proc.pid,signal.SIGKILL);code=proc.wait()
 row=dict(name=name,command=args,exit_code=code,wall_timeout=timed_out,seconds=time.monotonic()-start,log=pin(log.read_bytes()))
 commands.append(row);save('RUNNING')
 return code==0 and not timed_out
def git(*args):return subprocess.check_output(['git','-C',str(root),*args])
try:
 assert os.environ['GITHUB_JOB']=='maintenance' and os.environ['GITHUB_RUN_ATTEMPT']=='1'
 assert not (root/'.git/info/sparse-checkout').exists(),'Maintenance requires a complete working checkout'
 assert git('status','--porcelain')==b''
 sys.path.insert(0,str(root/'tools'));import research_catalog
 declared=tuple(research_catalog.OUTPUTS);assert declared and len(set(map(str,declared)))==len(declared)
 output_paths=[]
 for item in declared:
  q=Path(item);q=q if q.is_absolute() else root/q
  name=q.resolve().relative_to(root).as_posix();relative(name)
  assert not name.startswith(('lean/','tools/','.git/')) and name!='.github/workflows/verify.yml'
  output_paths.append(name)
 assert set(review['generated_catalog_files'])<=set(output_paths),'Only actual research_catalog.OUTPUTS may be staged as generated files'
 (E/'catalog_outputs.declared.json').write_text(json.dumps(dict(source='tuple(research_catalog.OUTPUTS)',paths=output_paths),indent=2)+'\n')
 commits={'4d4dd7f7a6b7310187c28fd19a79ecd81b584b27','ac6c154bdc8d5c9a4dafc08ffba9e34579f28476','39e7ef50f24e0034472ea72c41fae81991c9eba7','3f9c7b11fd03445bef34094afc33fdd6512778e1','8f7276c5772cedfd5fdc7e7c0b9b9198bd08eaa7','9ff57c54751da220f1d2b1bac9e7774ccca7d0e6','c479ac69d22ef7313c70b64769ce94ab1021c59f','e879d8e8ca113534f8f0ad56649d1719d42c3b74','ea713112f7766907e748751b1c599da42edd0c15','f53d96cfc8711d27bf2c3088667bcd0af26a66ed'}
 for q in root.rglob('source_manifest.json'):
  j=json.loads(q.read_bytes());v=j.get('verified_source_commit') or j.get('source_commit')
  if v is not None:
   assert isinstance(v,str) and re.fullmatch('[0-9a-f]{40}',v);commits.add(v)
 for commit in sorted(commits):
  if not run('fetch_'+commit,['git','fetch','--no-tags','--depth=1','origin',commit],300):errors.append('immutable snapshot fetch failed: '+commit)
 run('maintenance_tests',[sys.executable,'-B','-m','unittest','discover','-s','tools','-p','test_*.py'])
 run('catalog_write',[sys.executable,'-B','tools/research_catalog.py','--write'])
 for name in ['research_catalog','check_references','audit_checkpoints','audit_preservation','check_documentation_language']:
  run(name,[sys.executable,'-B','tools/'+name+'.py','--check'])
 # The exact parent files and registry policy must remain byte-identical before --changed.
 canonical=['lean','tools/verify.py','tools/lean_source.py']
 assert subprocess.run(['git','diff','--quiet',base,'--',*canonical],cwd=root).returncode==0
 assert git('status','--porcelain=v1','-z','--',*canonical)==b''
 assert git('cat-file','-t',base+':lean/registry.json').strip()==b'blob'
 for packet in (p['packet_path'],p['original_packet_path']):
  assert not any(q.suffix=='.lean' for q in (root/packet).rglob('*') if q.is_file())
 ok=run('changed_only_no_active_modules',[sys.executable,'-B','tools/verify.py','--changed',base])
 text=(E/'changed_only_no_active_modules.log').read_text()
 marker='[changed] against '+base+': 0 new/changed Lean file(s), 0 removed module(s); building 0 module(s); auditing 0 project(s)'
 assert ok and marker in text and 'full verification required by' not in text and '[axioms] 0 endpoints checked' in text
 assert 'ALL CHECKS PASSED (changed files only, against '+base+')' in text
except BaseException as e:
 errors.append(dict(type=type(e).__name__,message=str(e),traceback=traceback.format_exc()))
finally:
 try:
  (E/'working_tree_status.nul').write_bytes(git('status','--porcelain=v1','-z'))
  (E/'generated.diff').write_bytes(git('diff','--binary','--full-index'))
  for name in locals().get('output_paths',[]):
   q=root/name
   if q.exists():
    assert q.is_file() and not q.is_symlink()
    b=q.read_bytes();write_new(E/'generated_files'/name,b);outputs.append(dict(path=name,bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=pin(b)['git_blob'],mode='100644'))
   else:outputs.append(dict(path=name,status='ABSENT_AFTER_CHECKS'))
  if (E/'working_tree_status.nul').read_bytes():errors.append('Generated or other working-tree changes require Root review and a newly sealed successor; nothing was staged or applied')
 except BaseException as e:errors.append(dict(type=type(e).__name__,message=str(e)))
 status='PASS_REPOSITORY_MAINTENANCE_ZERO_PROOF_ACTIONS' if commands and all(x['exit_code']==0 and not x['wall_timeout'] for x in commands) and not errors else 'FAILED_MAINTENANCE_PRESERVED_NO_NATIVE'
 record=save(status);print(json.dumps(dict(status=status,command_count=len(commands),error_count=len(errors),proof_actions=0)),flush=True)
if status!='PASS_REPOSITORY_MAINTENANCE_ZERO_PROOF_ACTIONS':raise SystemExit(1)
