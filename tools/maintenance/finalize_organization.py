#!/usr/bin/env python3
"""Validate the reviewed organization merge and retain its audit provenance."""
import argparse,copy,csv,gzip,hashlib,io,json,os,re,subprocess,tarfile
from pathlib import Path
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('phase',choices=['prepare','record'])
a=ap.parse_args()
ROOT=Path(os.environ.get('GITHUB_WORKSPACE','.')).resolve()
OUT=Path(os.environ.get('RUNNER_TEMP','/tmp'))/'p196-organization-final'
OUT.mkdir(parents=True,exist_ok=True)
def require(v,m):
 if not v:raise ValueError(m)
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def readj(p):return json.loads((ROOT/p).read_text())
def encode(v):return (json.dumps(v,indent=2,sort_keys=True)+'\n').encode()
def put(p,v):
 p=ROOT/p;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(encode(v))
def git(*args):return subprocess.check_output(['git',*args],cwd=ROOT,stderr=subprocess.DEVNULL)
def at(ref,path):
 r=subprocess.run(['git','show',ref+':'+path],cwd=ROOT,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL)
 return r.stdout if r.returncode==0 else None
def identity(path):
 raw=(ROOT/path).read_bytes();return {'git_blob':blob(raw),'sha256':sha(raw),'bytes':len(raw)}
def retain_recovered_archive(root,data):
 directory=root/'docs/audit/history'
 directory.mkdir(parents=True,exist_ok=True)
 original=directory/'organization_merge_historical_sources.tar.gz'
 target=original
 if original.exists():
  if original.read_bytes()==data:return original
  target=directory/('organization_merge_historical_sources_'+sha(data)+'.tar.gz')
 if target.exists():require(target.read_bytes()==data,'Historical recovery archive has conflicting bytes')
 else:target.write_bytes(data)
 return target
def record_intake_first_pass(intake,audit):
 """Preserve prior intake statuses without claiming the final workflow passed."""
 require(isinstance(intake,dict) and isinstance(audit,dict),'First-pass intake metadata must be objects')
 require(audit.get('status')=='passed-independent-first-pass'
         and audit.get('final_audit_claimed',False) is False
         and audit.get('publication_claimed_at_write',False) is False,
         'Only an observed first independent pass may be recorded here')
 for key in ('organization_audit_history','organization_status_history'):
  require(key not in intake or isinstance(intake[key],list),'Intake history must remain a list: '+key)
 audit=copy.deepcopy(audit)
 state={
  'status':'first-independent-pass-recorded',
  'final_whole_repository_organization_audit':'bound-to-enclosing-workflow-final-gates-and-publication-record',
  'final_organization_acceptance':{
   'recorded_stage':'first-independent-pass-recorded',
   'mathematical_snapshot':audit.get('snapshot'),
   'first_pass_record':audit.get('record'),
   'workflow_run_id':audit.get('final_workflow_run_id'),
   'publication_record_member':'publication.json',
   'publication_record_location':'Immutable enclosing-workflow artifact',
   'acceptance_requires':[
    'Every final whole-repository gate completed successfully after this metadata write.',
    'The enclosing workflow completed successfully.',
    'Its immutable publication record binds the checked commit and records the actual publication outcome.'
   ],
   'final_audit_claimed_at_write':False,
   'publication_claimed_at_write':False
  }
 }
 previous={key:copy.deepcopy(intake[key]) for key in state if key in intake}
 if previous and previous!=state:
  history=intake.setdefault('organization_status_history',[])
  if previous not in history:history.append(previous)
 if 'current_organization_audit' in intake and intake['current_organization_audit']!=audit:
  previous_audit=copy.deepcopy(intake['current_organization_audit'])
  history=intake.setdefault('organization_audit_history',[])
  if previous_audit not in history:history.append(previous_audit)
 intake.update(state)
 intake['current_organization_audit']=audit
def current_proof():
 r=readj('docs/audit/lean_ci_verification.json')
 m=readj('docs/audit/lean_input_manifest.json')
 v=readj('docs/audit/current_composition_validation.json')
 require(r['status']=='passed' and v['status']=='passed' and not v['errors'],'Current proof evidence is not accepted')
 require(r['identity']['input_manifest_sha256']==sha((ROOT/'docs/audit/lean_input_manifest.json').read_bytes()),'Receipt/manifest digest differs')
 require(r['composition_validation']['sha256']==sha((ROOT/'docs/audit/current_composition_validation.json').read_bytes()),'Receipt/composition digest differs')
 require(r.get('single_full_ci_run_claimed',r.get('ci',{}).get('single_full_ci_run_claimed')) is False,'Unexpected single-current-full-run claim')
 return r,m,v
receipt,manifest,composition=current_proof()
if a.phase=='prepare':
 source=readj('docs/audit/organization_merge_sources.json')
 nav=readj('docs/audit/organization_merge_navigation.json')
 changes=[]
 def validate(row,base):
  p=row['path'];raw=(ROOT/p).read_bytes()
  require(blob(raw)==row['after_git_blob'],'Unreviewed replacement: '+p)
  require(sha(raw)==row['after_sha256'],'Replacement SHA-256 differs: '+p)
  old=at(row.get('before_ref',base),p)
  require((blob(old) if old is not None else None)==row['before_git_blob'],'Guarded base differs: '+p)
  require((sha(old) if old is not None else None)==row.get('before_sha256'),'Guarded base SHA-256 differs: '+p)
  changes.append({'path':p,'before_ref':row.get('before_ref',base),'before_git_blob':row['before_git_blob'],'after_git_blob':row['after_git_blob'],'before_sha256':row.get('before_sha256'),'after_sha256':row['after_sha256'],'reason':row.get('reason') or row.get('resolution') or row['preservation_update']['reason']})
 for row in source['source_replacements']:validate(row,source['base_ref'])
 for row in nav['entries']:validate(row,nav['base_ref'])
 ann=source['annotation'];raw=(ROOT/ann['path']).read_bytes()
 require(blob(raw)==ann['after_git_blob'],'Unreviewed merged annotations')
 require(sha(raw)==ann['sha256'],'Merged annotation SHA-256 differs')
 for row in source['exact_unchanged_registry_proofs']:
  require(blob((ROOT/row['path']).read_bytes())==row['git_blob'],'Approved scope metadata changed')
 for row in readj('docs/audit/organization_merge_evidence_updates.json')['entries']:
  require(blob((ROOT/row['path']).read_bytes())==row['sha'],'Unreviewed evidence-ledger replacement')
 import sys
 sys.path.insert(0,str(ROOT/'tools'))
 from audit_checkpoints import archive17_status_bindings, ARCHIVE17_STATUS_PATH, ARCHIVE17_ACCEPTED10_PATH
 ten_path='docs/audit/archive_continuation10_integration_manifest.json'
 seventeen_path='docs/audit/archive_continuation17_integration_manifest.json'
 ten,seventeen=readj(ten_path),readj(seventeen_path)
 archive17_status_bindings(ten,seventeen)
 for manifest_path in ['docs/audit/archive_serial_integration_manifest.json',ten_path,seventeen_path,'docs/audit/archive_input_gate_integration.json']:
  for row in readj(manifest_path)['entries']:
   target=ARCHIVE17_ACCEPTED10_PATH if manifest_path==ten_path and row['path']==ARCHIVE17_STATUS_PATH else row['path']
   raw=(ROOT/target).read_bytes()
   require(blob(raw)==row['git_blob_sha1'] and sha(raw)==row['sha256'] and len(raw)==row['bytes'],'Archive evidence identity: '+target)
 preservation=readj('docs/audit/preservation_changes.json')
 with (ROOT/'docs/audit/original-tree.tsv').open(newline='') as f:baseline=list(csv.DictReader(f,delimiter='\t'))
 original_to_current={}
 for row in baseline:
  p=row['original_path']
  for mapping in preservation.get('path_mappings',[]):
   if p.startswith(mapping['original_prefix']):p=mapping['current_prefix']+p[len(mapping['original_prefix']):];break
  require(p not in original_to_current,'Ambiguous original path mapping')
  original_to_current[p]=row
 reviewed={r['path']:r for r in preservation['changes']}
 updated=[]
 for change in changes:
  p=change['path']
  if p not in original_to_current:continue
  original=original_to_current[p];old=reviewed.get(original['original_path'])
  if old:
   require(old['original_git_blob']==original['git_blob_sha1'],'Wrong original receipt: '+p)
   require(old['current_sha256'] in {change['before_sha256'],change['after_sha256']},'Unreviewed intermediate preservation bytes: '+p)
   if old['current_sha256']==change['after_sha256']:
    updated.append(p)
    continue
   new=copy.deepcopy(old)
   prior={k:copy.deepcopy(v) for k,v in old.items() if k!='review_history'}
   new.setdefault('review_history',[]).append(prior)
   new['current_sha256']=change['after_sha256']
   new['reason']=old['reason']+' Follow-up: '+change['reason']
  else:
   require(change['before_git_blob']==original['git_blob_sha1'],'Unrecorded earlier edit: '+p)
   new={'path':original['original_path'],'current_path':p,'original_git_blob':original['git_blob_sha1'],'current_sha256':change['after_sha256'],'reason':change['reason']}
  reviewed[original['original_path']]=new;updated.append(p)
 preservation['changes']=sorted(reviewed.values(),key=lambda r:r['path'])
 preservation['organization_merge']={'base':source['base_ref'],'source_manifest':'docs/audit/organization_merge_sources.json','navigation_manifest':'docs/audit/organization_merge_navigation.json','reviewed_preservation_updates':updated,'original_baseline_unchanged':True}
 put('docs/audit/preservation_changes.json',preservation)
 record={'schema':1,'stage':'reviewed-source-merge-prepared','status':'pending-independent-final-audit','organization_base':source['base_ref'],'mathematical_snapshot':receipt['audited_commit'],'current_proof_counts':receipt['counts'],'reviewed_sources':len(readj(ann['path'])['reviewed_sources']),'claim_clusters':len(readj(ann['path'])['canonical_claim_clusters']),'authorized_changes':changes,'preservation_updates':updated,'no_new_lean_execution':True,'single_full_ci_run_claimed':False,'final_audit_claimed':False}
 put('docs/audit/organization_merge_validation.json',record)
 print(json.dumps({k:v for k,v in record.items() if k not in {'authorized_changes','preservation_updates'}},sort_keys=True))

else:
 record=readj('docs/audit/organization_merge_validation.json')
 scope=json.loads((OUT/'scope-first/physical_source_audit.json').read_text())
 payload=json.loads((OUT/'payload-first.json').read_text())
 references=json.loads((OUT/'references-first.json').read_text())
 rules=json.loads((OUT/'source-rules.json').read_text())
 tests=(OUT/'maintenance.log').read_bytes()
 require(scope['status']=='passed' and not scope['errors'] and not scope['endpoint_package_mapping_warnings'],'Curated source audit did not pass')
 require(payload['status']=='passed' and not payload['errors'],'Independent payload audit did not pass')
 require(not references['errors'] and not references['unresolved_literal_paths'],'Reference audit did not pass')
 require(rules['mode']=='rules-only' and rules['status']=='passed' and not rules['errors'] and rules['phases']['rules']['status']=='passed','Whole-source rules gate did not pass')
 require(all(rules['phases'][k]['status']=='not-run' for k in ['build','kernel_replay','axioms']),'Unexpected proof execution in the source-only gate')
 matches=list(re.finditer(rb'(?m)^Ran (\d+) tests in ([0-9.]+)s\s*\n\s*\nOK(?:\s*\n|$)',tests))
 require(len(matches)==1,'Maintenance suite lacks one unambiguous complete successful summary')
 matched=matches[0]
 maintenance=[x for x in json.loads((OUT/'pipeline.json').read_text()) if x['name']=='maintenance']
 require(len(maintenance)==1 and maintenance[0]['exit_code']==0 and maintenance[0]['log_sha256']==sha(tests),'Maintenance process or log binding failed')
 recovered=OUT/'scope-first/recovered_historical_sources'
 historical=[]
 if recovered.is_dir():
  for p in sorted(recovered.glob('*.txt')):
   raw=p.read_bytes();require(blob(raw)==p.stem,'Recovered historical blob differs')
   historical.append({'git_blob':p.stem,'sha256':sha(raw),'bytes':len(raw),'member':'sources/'+p.name})
 if historical:
  content=io.BytesIO()
  with tarfile.open(fileobj=content,mode='w') as tf:
   data=[('manifest.json',encode({'schema':1,'meaning':'Exact historical source bytes recovered and hash-checked during the independent scope audit.','sources':historical}))]
   data.extend((x['member'],(recovered/(x['git_blob']+'.txt')).read_bytes()) for x in historical)
   for name,raw in data:
    info=tarfile.TarInfo(name);info.size=len(raw);info.mode=0o644;info.mtime=0
    tf.addfile(info,io.BytesIO(raw))
  data=gzip.compress(content.getvalue(),mtime=0)
  target=retain_recovered_archive(ROOT,data)
  record['recovered_history_archive']={'path':target.relative_to(ROOT).as_posix(),'sha256':sha(data),'bytes':len(data)}
 record.update({'stage':'first-complete-independent-pass-retained','status':'passed-before-final-regeneration','current_proof_counts':receipt['counts'],'mathematical_snapshot':receipt['audited_commit'],'maintenance_tests':int(matched[1]),'maintenance_seconds':float(matched[2]),'maintenance_log_sha256':sha(tests),'scope_audit':{'status':scope['status'],'counts':scope['counts'],'raw_sha256':sha((OUT/'scope-first/physical_source_audit.json').read_bytes())},'payload_audit':{'status':payload['status'],'counts':payload['counts'],'raw_sha256':sha((OUT/'payload-first.json').read_bytes())},'references':{'documents':references['document_count'],'references':references['reference_count'],'errors':0,'unresolved_literal_paths':0,'raw_sha256':sha((OUT/'references-first.json').read_bytes())},'recovered_history':historical,'final_audit_claimed':False,'final_audit_policy':'The enclosing workflow regenerates all outputs and repeats independent audits after this record is written. Its immutable artifact and resulting commit bind the final tree.','workflow_run_id':os.environ.get('GITHUB_RUN_ID'),'workflow_head':os.environ.get('GITHUB_SHA'),'workflow_conclusion_at_write':'not claimed; enclosing workflow is still running','no_new_lean_execution':True,'single_full_ci_run_claimed':False})
 put('docs/audit/organization_merge_validation.json',record)
 evidence=readj('docs/verification_evidence.json')
 previous=copy.deepcopy(evidence.get('current_organization_checks'))
 history=evidence.setdefault('organization_merge_check_history',[])
 if previous not in history:history.append(previous)
 evidence['current_organization_checks']={'source_rules_status':'passed','source_rules_lean_modules':len(rules['source_modules_sha256']),'source_rules_registered_groups':rules['registered_projects'],'source_rules_prove_compilation':False,'source_rules_report_sha256':sha((OUT/'source-rules.json').read_bytes()),'source_rules_worktree_base_commit':os.environ.get('GITHUB_SHA'),'mathematical_snapshot':receipt['audited_commit'],'tooling_regression_command':"python3 -B -m unittest discover -s tools -p 'test_*.py'",'tooling_regression_status':'passed','tooling_regression_tests':int(matched[1]),'tooling_regression_seconds':float(matched[2]),'tooling_log_sha256':sha(tests),'tooling_inputs':{p.relative_to(ROOT).as_posix():sha(p.read_bytes()) for p in sorted((ROOT/'tools').rglob('*.py'))},'organization_merge_validation':'docs/audit/organization_merge_validation.json','final_publication_gate':'The enclosing workflow repeats all whole-tree gates after these metadata writes and publishes only after they pass. Its immutable artifact and resulting commit bind the final bytes.','fresh_Lean_execution_claimed':False}
 evidence['current_organization_audit']={'status':'passed-independent-first-pass','record':'docs/audit/organization_merge_validation.json','snapshot':receipt['audited_commit'],'scope_report_sha256':record['scope_audit']['raw_sha256'],'payload_report_sha256':record['payload_audit']['raw_sha256'],'final_workflow_run_id':os.environ.get('GITHUB_RUN_ID'),'publication_gate':'All whole-tree checks are repeated after final metadata and catalog regeneration; their immutable workflow result binds the published commit.'}
 put('docs/verification_evidence.json',evidence)
 intake=readj('docs/audit/post_review_intake.json')
 record_intake_first_pass(intake,evidence['current_organization_audit'])
 put('docs/audit/post_review_intake.json',intake)
 print(json.dumps({'stage':record['stage'],'maintenance_tests':record['maintenance_tests'],'source_counts':scope['counts'],'payload_counts':payload['counts'],'recovered_historical_sources':len(historical),'final_audit_claimed':False},sort_keys=True))
