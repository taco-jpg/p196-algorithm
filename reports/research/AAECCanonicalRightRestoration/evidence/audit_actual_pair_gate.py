#!/usr/bin/env python3
"""Read-only independent binding of the completed canonical pair gate."""
import hashlib,json,resource,stat,time,zipfile
from pathlib import Path,PurePosixPath
resource.setrlimit(resource.RLIMIT_AS,(512*1024**2,512*1024**2))
resource.setrlimit(resource.RLIMIT_CPU,(60,60))
R=Path('/workspace/scratch/aaec22e94ece/repo_audit_native_review/canonical_pair_actual01')
P='_temp/aaec-canonical-pair-evidence/'
def h(b):return hashlib.sha256(b).hexdigest()
def read(p,pin=None):
 b=Path(p).read_bytes()
 if pin is not None:assert h(b)==pin,str(p)
 return b
start=time.monotonic()
archive=read(R/'P196_CanonicalPairGate_51654400414.zip','813dc80849f889859882782b7497eb22abf99a7bc1b7bece657ff69d0b268b82')
assert len(archive)==10379285
ex=json.loads(read(R/'REVIEW_EXPECTED.json','af8dd3bb140fb40854088d62d67d5eff1527c56d243cd25ffc2acb568a49f908'))
prior=json.loads(read(R/'PRIOR_51_REPORT.json','5e51eb06cb926d2e40d899f77ed4ad701da53b151f132aabf726bd7a518c3dc7'))
with zipfile.ZipFile(R/'P196_CanonicalPairGate_51654400414.zip') as z:
 entries=z.infolist()
 assert len(entries)==51 and len({x.filename for x in entries})==51
 assert sum(x.file_size for x in entries)<=48*1024**2
 hashes={}
 for x in entries:
  p=PurePosixPath(x.filename)
  assert not p.is_absolute() and '..' not in p.parts and not stat.S_ISLNK(x.external_attr>>16)
  assert x.file_size<=32*1024**2
  b=z.read(x);assert len(b)==x.file_size
  hashes[x.filename]={'sha256':h(b),'bytes':len(b)}
 def obj(name):return json.loads(z.read(P+name))
 raw=z.read(P+'changed_gate/verification_report.json')
 assert h(raw)=='28e8178c57eb124af5fb07a9da5a73a8ef7fe62522233c6c12135f7584d9bdf8'
 report=json.loads(raw);receipt=obj('changed_gate/receipt.json');pairs=obj('ACCEPTED_PAIRS.json')
 assert report['status']=='passed' and report['errors']==[]
 assert report['mode']=='changed' and report['base']=='3f9c7b11fd03445bef34094afc33fdd6512778e1'
 assert report['source_commit']=='bda1a0c169131c1970327fdbf53c553123af75a8'
 assert report['requested_build_modules']==ex['modules'] and report['requested_audit_projects']==['UniformCapPairConstraints']
 assert all(v['status']=='passed' for v in report['phases'].values())
 assert report['phases']['build']['returncode']==0 and report['phases']['build']['selected_module_count']==4
 kr=report['phases']['kernel_replay']
 assert kr['module_count']==kr['requested_replay_count']==4 and kr['incomplete_count']==kr['accepted_unchanged_count']==0
 assert kr['errors']==[] and kr['batch_size']==1 and set(kr['accepted_module_keys'])==set(ex['modules'])
 assert report['toolchain']=='leanprover/lean4:v4.19.0' and 'version 4.19.0' in report['compiler_version']
 assert report['verification_script_sha256']=='825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9'
 assert report['verification_support_sha256']=={'lean_source.py':'95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'}
 assert len(prior['source_modules_sha256'])==6948 and len(report['source_modules_sha256'])==6952
 assert all(report['source_modules_sha256'][k]==v for k,v in prior['source_modules_sha256'].items())
 assert set(report['source_modules_sha256'])-set(prior['source_modules_sha256'])==set(ex['modules'])
 ep=report['endpoint_audits']['UniformCapPairConstraints']
 assert ep['requested']==ex['endpoints'] and set(ep['observed_axioms'])==set(ex['endpoints'])
 assert report['phases']['axioms']['endpoint_entries_checked']==15
 assert all(set(a)<= {'propext','Quot.sound'} for a in ep['observed_axioms'].values())
 assert receipt['status']=='PASS' and receipt['native_returncode']==0 and receipt['watchdog_trigger'] is None
 assert receipt['canonical_changed_only'] is True and receipt['source_inputs_unchanged'] is True
 assert receipt['verification_report_sha256']==h(raw)
 receipt_hash=h(z.read(P+'changed_gate/receipt.json'))
 assert receipt_hash=='d49adde85bbd4323711191b02c0bf770dea91fb64048f628d18ff616ce895df0'
 assert h(z.read(P+'changed_gate/stdout.log'))==receipt['stdout_sha256']
 assert h(z.read(P+'changed_gate/stderr.log'))==receipt['stderr_sha256']
 stdout=z.read(P+'changed_gate/stdout.log').decode()
 assert 'building 4 module(s); auditing 1 project(s)' in stdout and 'ALL CHECKS PASSED (changed files only' in stdout
 assert pairs['status']=='ACTUAL_CANONICAL_CHANGED_GATE_PASS' and len(pairs['accepted_pairs'])==4
 assert pairs['actual_receipt_sha256']==receipt_hash and pairs['official_report_sha256']==h(raw)
 assert pairs['source_commit']==report['source_commit'] and pairs['compiler_sha256']==ex['compiler_sha256'] and pairs['checker_sha256']==ex['checker_sha256']
 assert {x['module'] for x in pairs['accepted_pairs']}==set(ex['modules'])
 for pair in pairs['accepted_pairs']:
  mod=pair['module']
  for kind in ['source','object']:
   pin=pair[kind];assert hashes[P+pin['path']]=={'sha256':pin['sha256'],'bytes':pin['bytes']}
  assert pair['source']['sha256']==report['source_modules_sha256'][mod]
  assert pair['source']['sha256']==next(x['sha256'] for x in ex['source_records'] if x['module']==mod)
  assert pair['object']['sha256']==ex['previous_objects'][mod]
 assert sum(x[k]['bytes'] for x in pairs['accepted_pairs'] for k in ['source','object'])==pairs['total_retained_bytes']
 inputs=obj('changed_gate/input_hashes.json')
 for path,pin in ex['source_intake_files'].items():assert inputs[path]==pin['sha256'],path
 for path,pin in ex['protected_source_pins'].items():assert inputs[path]==pin,path
 meta=obj('METADATA_RECEIPT.json');pre=obj('SOURCE_PREFLIGHT.json');catalog=obj('GENERATED_CATALOG.json')
 assert meta['status']==pre['status']=='PASS' and meta['source_inputs_unchanged'] is True
 assert len(meta['steps'])==7 and all(x['returncode']==0 for x in meta['steps'])
 for i,step in enumerate(meta['steps']):assert hashes[P+f'metadata_{i:02d}.log']['sha256']==step['log_sha256']
 assert 'Ran 493 tests' in z.read(P+'metadata_00.log').decode()
 assert pre['manifest_sha256']=='e172b6e8799d46f68b154c2281b84b39bc236587f3c936b97a7442bd1433ba5a'
 assert pre['source_intake_files']==51 and pre['root_reports']==58
 assert catalog['status']=='GENERATED_AND_CHECKED' and len(catalog['files'])==14 and catalog['manual_generated_edits'] is False
 for path,pin in catalog['files'].items():assert hashes[P+'generated_catalog/'+path]==pin,path
 assert h(z.read(P+'generated_catalog.patch'))==catalog['patch_sha256']
 observed=receipt['observed_processes'];checks=[x for x in observed if x['comm']=='lean4checker']
 assert len(checks)==4 and {x['command'].split()[-1] for x in checks}==set(ex['modules'])
 compiles=[x for x in observed if x['comm']=='lean' and '.lean -R ' in x['command']]
 result={'schema':'p196.repo_audit.canonical_pair_actual_review.v1','status':'PASS','reviewer':'repo_audit',
 'run_id':51654400414,'job_id':159668072712,'source_commit':report['source_commit'],'base':report['base'],
 'artifact_id':17796247472,'artifact_sha256':h(archive),'artifact_bytes':len(archive),'archive_members_crc_checked':51,
 'report_sha256':h(raw),'native_receipt_sha256':receipt_hash,'native_returncode':0,'native_wall_seconds':receipt['wall_seconds'],
 'selected_build_modules':4,'actual_requested_kernel_replays':4,'endpoint_entries':15,'observed_endpoint_axioms':ep['observed_axioms'],
 'previous6948_source_hashes_unchanged':True,'current_source_modules':6952,'accepted_pairs':pairs['accepted_pairs'],'objects_identical_to_prior_standalone_acceptance':True,
 'compiler_sha256':pairs['compiler_sha256'],'checker_sha256':pairs['checker_sha256'],
 'metadata':{'tests':493,'steps':7,'all_native_returncodes':0,'generated_catalog_files':14,'catalog_hash_inventory_verified':True},
 'source_input_pins_checked':len(ex['source_intake_files']),'prior_protected_pins_checked':len(ex['protected_source_pins']),
 'observed_process_accounting':{'sampled_process_records':len(observed),'sampled_source_compiles':len(compiles),'sampled_checker_processes':len(checks),'qualification':'Four modules were selected. Necessary imported recompilation is visible in genuine Lake observations; this does not claim only four total compiler processes. No original51 whole replay was requested.'},
 'kernel_key_qualification':'accepted_module_keys are kernel ledger identities, not object-file hashes; four object byte hashes were checked separately.',
 'retention_qualification':'Complete artifact preserves reports, four selected source/object pairs, generated catalog and logs; it is not a fabricated complete dependency-object cache.',
 'review_elapsed_seconds':time.monotonic()-start,'checker_sha256':h(Path(__file__).read_bytes()),'new_Lean_builds':0,'new_solver_queries':0,'new_algorithm_calls':0,'P196_decided':False,
 'scope':'Actual canonical changed-closure acceptance binding. Fresh-main metadata/publication remains a separate gate.'}
out=R/'ACTUAL_REVIEW.json';out.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':'PASS','path':str(out),'sha256':h(out.read_bytes()),'bytes':out.stat().st_size,'observed_source_compiles':len(compiles),'review_seconds':result['review_elapsed_seconds']},sort_keys=True))
