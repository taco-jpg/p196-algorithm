#!/usr/bin/env python3
"""Run and record every organization gate before committing final bytes."""
import hashlib,json,os,subprocess,sys
from pathlib import Path
ROOT=Path(os.environ.get('GITHUB_WORKSPACE','.')).resolve()
OUT=Path(os.environ.get('RUNNER_TEMP','/tmp'))/'p196-organization-final'
OUT.mkdir(parents=True,exist_ok=True)
env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',TMPDIR=str(OUT))
records=[]
def run(name,args,allow_failure=False):
 path=OUT/(name+'.log')
 with path.open('wb') as f:p=subprocess.run(args,cwd=ROOT,env=env,stdout=f,stderr=subprocess.STDOUT)
 data=path.read_bytes()
 records.append({'name':name,'argv':args,'exit_code':p.returncode,'log_sha256':hashlib.sha256(data).hexdigest()})
 (OUT/'pipeline.json').write_text(json.dumps(records,indent=2)+'\n')
 print('GATE',name,'EXIT',p.returncode,flush=True)
 lines=data.decode('utf-8','replace').splitlines()
 print('\n'.join(lines[-60 if p.returncode else -8:]),flush=True)
 if p.returncode and name.startswith('scope-'):
  report=OUT/name/'physical_source_audit.json'
  if report.is_file():
   detail=json.loads(report.read_text())
   print('SCOPE_FAILURE_DETAIL',json.dumps({k:detail.get(k) for k in ['status','errors','endpoint_package_mapping_warnings','counts']},sort_keys=True),flush=True)
 if p.returncode and not allow_failure:raise SystemExit(p.returncode)
 return p.returncode
def python(name,path,*args,allow_failure=False):
 return run(name,[sys.executable,'-B',path,*map(str,args)],allow_failure)
def scope(name):
 receipt=json.loads((ROOT/'docs/audit/lean_ci_verification.json').read_text())
 review=json.loads((ROOT/'docs/audit/organization_merge_sources.json').read_text())['annotation']
 counts=receipt['counts']
 return python(name,'tools/audit_organization_snapshot.py','--output',OUT/name,'--fetch-missing-history','--snapshot',receipt['audited_commit'],'--expected-reviews',review['reviews'],'--expected-clusters',review['clusters'],'--expected-modules',counts['active_lean_modules'],'--expected-projects',counts['registered_projects'],'--expected-endpoint-entries',counts['endpoint_entries'],'--expected-inputs',counts['mathematical_inputs'],allow_failure=name.endswith('first'))
python('prepare','tools/maintenance/finalize_organization.py','prepare')
python('maintenance','-m','unittest','discover','-s','tools','-p','test_*.py')
python('source-rules','tools/verify.py','--rules-only','--report-json',OUT/'source-rules.json')
python('composition-first','tools/check_composed_evidence.py','--include-inputs')
python('identity-first','tools/check_lean_evidence.py')
python('catalog-write-first','tools/research_catalog.py','--write')
failure=python('references-first','tools/check_references.py','--write','--json',OUT/'references-first.json',allow_failure=True)
failure |= python('checkpoints-first','tools/audit_checkpoints.py','--write','--check',allow_failure=True)
python('catalog-after-audits','tools/research_catalog.py','--write')
python('catalog-check-first','tools/research_catalog.py','--check')

failure |= python('preservation-first','tools/audit_preservation.py','--check',allow_failure=True)
failure |= scope('scope-first')
failure |= python('payload-first','tools/audit_catalog_payloads.py','--output',OUT/'payload-first.json',allow_failure=True)
if failure:raise SystemExit('An independent gate failed; no completion record or commit is produced.')
python('record','tools/maintenance/finalize_organization.py','record')
python('catalog-after-record','tools/research_catalog.py','--write')
python('references-refresh','tools/check_references.py','--write')
python('checkpoints-refresh','tools/audit_checkpoints.py','--write','--check')
python('catalog-write-final','tools/research_catalog.py','--write')
python('catalog-check-final','tools/research_catalog.py','--check')
python('composition-final','tools/check_composed_evidence.py','--include-inputs')
python('identity-final','tools/check_lean_evidence.py')
python('references-final','tools/check_references.py','--check','--json',OUT/'references-final.json')
python('reference-inventory-current','-c',"import json,sys; from pathlib import Path; current=json.loads(Path('docs/audit/reference_audit.json').read_text()); final=json.loads(Path(sys.argv[1]).read_text()); assert current==final, 'Saved reference inventory differs from final scan'; print('Saved reference inventory exactly matches the final independent scan')",OUT/'references-final.json')
python('checkpoints-final','tools/audit_checkpoints.py','--check')
python('preservation-final','tools/audit_preservation.py','--check')
scope('scope-final')
python('payload-final','tools/audit_catalog_payloads.py','--output',OUT/'payload-final.json')
print('ALL_FINAL_ORGANIZATION_GATES_PASSED',flush=True)
