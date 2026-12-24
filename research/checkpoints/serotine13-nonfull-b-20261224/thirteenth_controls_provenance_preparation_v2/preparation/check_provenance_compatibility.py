from pathlib import Path
from datetime import datetime,timezone
import copy,hashlib,json,re,sys,zipfile
R=Path('/workspace/scratch/4b38b451f007')
base=R/'nonfull_b_thirteenth_controls_provenance_v2'
gate=base/'gate';ci=base/'ci'
sys.path.insert(0,str(gate))
from accepted_research import AcceptedResearch
sha=lambda b:hashlib.sha256(b).hexdigest()
p=json.loads((gate/'pins.json').read_text())
previous=json.loads((R/'nonfull_b_thirteenth_controls_release_v1/gate/pins.json').read_text())
current={r['module']:r for r in p['dependencies']}
extras={r['module']:r for r in p['original_job_provenance_only_dependencies']}
current_research={r['module']:r for r in p['accepted_research_modules']}
assert len(current)==91 and len(current_research)==61 and len(extras)==2
assert not set(extras)&set(current)
for key in ['dependencies','accepted_research_artifacts','accepted_research_modules','modules','runtime','toolchain','resource_limits','scope']:
 assert p[key]==previous[key]
original_zip=R/'nonfull_b_thirteenth_run51680417434/artifact17805479900.zip'
assert sha(original_zip.read_bytes())==p['prior_restoration_failure']['zip_sha256']
with zipfile.ZipFile(original_zip) as z:
 meta={}
 for label in ['accepted_A6','accepted_Gate5']:
  pin=p[label];meta[label]={}
  for filename,key in [('manifest.json','manifest_sha256'),('verification.json','report_sha256'),('kernel-replay-ok.json','ledger_sha256'),('native_replay_ledger_binding.json','binding_sha256')]:
   raw=z.read('original_metadata/'+label+'/'+filename)
   assert sha(raw)==pin[key]
   meta[label][filename]=json.loads(raw)
  report=meta[label]['verification.json'];binding=meta[label]['native_replay_ledger_binding.json']
  assert report['status']=='passed' and report['errors']==[]
  assert report['source_commit']==pin['source_commit'] and report['toolchain']==p['toolchain']
  assert binding['status']=='EXACT_OFFICIAL_LEDGER_COPY' and binding['entries_created_or_modified'] is False
 raw=z.read('original_metadata/accepted_Gate12/direct196-e764-verification.json')
 assert sha(raw)==p['accepted_Gate12']['report_sha256']
 gate12=json.loads(raw)
 assert gate12['status']=='passed' and gate12['errors']==[]
 assert gate12['source_commit']==p['accepted_Gate12']['source_commit']
gm={r['module']:r for r in meta['accepted_Gate5']['manifest.json']['modules']}
am={r['module']:r for r in meta['accepted_A6']['manifest.json']['modules']}
for module,row in extras.items():
 original=gm[module]
 assert original['files']==row['files'] and original['imports']==row['imports']
 assert original['computed_kernel_key']==row['accepted_kernel_key']
 source=next(x['sha256'] for x in row['files'] if x['path'].endswith('.lean'))
 obj=next(x['sha256'] for x in row['files'] if x['path'].endswith('.olean'))
 assert original['source_sha256']==source and original['olean_sha256']==obj
 if row['evidence']=='A6 original ledger':
  assert meta['accepted_A6']['kernel-replay-ok.json'][module]==row['accepted_kernel_key']
  assert am[module]['source_sha256']==source and am[module]['olean_sha256']==obj
  assert meta['accepted_A6']['verification.json']['source_modules_sha256'][module]==source
 else:
  assert row['evidence']=='Gate12 original accepted report; exact source/object key reused'
  assert gate12['phases']['kernel_replay']['accepted_module_keys'][module]==row['accepted_kernel_key']
  assert gate12['source_modules_sha256'][module]==source
class Check(AcceptedResearch):
 def __init__(self):
  self.p=p;self.report={};self.validated_provenance_only_dependencies=extras
 def save(self):pass
carrier_paths={
 'accepted_twelfth_control':R/'nonfull_b_twelfth_final_run51678333356/artifact17806057316.zip',
 'accepted_twelfth_profiles':R/'nonfull_b_twelfth_run51674375237/artifact17804501963.zip',
 'accepted_twelfth_prefix_interfaces':R/'nonfull_b_twelfth_continuation_run51676309238/artifact17804674385.zip'
}
root_raw=(gate/'provenance/original_selected_closure_review.json').read_bytes()
assert sha(root_raw)=='7b56945becc37b08dad1088553fad63589bbff4235c98eb9c74dba7824495ab5'
root={r['label']:r for r in json.loads(root_raw)['carriers']}
closure_checks=[];originals={}
checker=Check()
for label,path in carrier_paths.items():
 pin=p['accepted_research_artifacts'][label]
 assert sha(path.read_bytes())==pin['zip_sha256']
 with zipfile.ZipFile(path) as z:
  raw=z.read('pins.json');assert sha(raw)==pin['pins_sha256'];original=json.loads(raw);originals[label]=original
  assert sha(z.read('receipt.json'))==pin['receipt_sha256']
  assert sha(z.read('frozen_packet/runner.py'))==pin['runner_sha256']
  checker.check_original_dependency_provenance(label,pin,original)
  dep={r['module']:r for r in original['dependencies']}
  research={r['module']:r for r in original['modules']+original['accepted_research_modules']+original.get('accepted_phase_modules',[])}
  remaining=list(p['original_job_provenance_compatibility'][label]['selected_modules'])
  reached_p196=set();reached_research=set();sources={}
  while remaining:
   module=remaining.pop()
   if module in reached_p196 or module in reached_research:continue
   if module in dep:
    assert module in current and dep[module]==current[module],module
    reached_p196.add(module);remaining.extend(dep[module]['imports'])
   elif module in research:
    row=research[module];raw=z.read('frozen_packet/'+row['source_file'])
    assert sha(raw)==row['source_sha256']
    assert module in current_research and row['source_sha256']==current_research[module]['source_sha256']
    assert raw==(gate/current_research[module]['source_file']).read_bytes()
    reached_research.add(module);sources[module]=sha(raw)
    remaining.extend(re.findall(r'^import\s+([^\s]+)',raw.decode(),re.M))
   else:
    assert module in ['Lean','Std','Init'] or module.startswith(('Lean.','Std.','Init.')),module
  assert not reached_p196 & set(extras)
  assert sorted(reached_p196)==root[label]['selected_original_p196_closure']
  assert sorted(reached_research)==root[label]['selected_original_research_closure']
  closure_checks.append(dict(artifact_label=label,original_pins_sha256=pin['pins_sha256'],selected_p196_count=len(reached_p196),selected_research_count=len(reached_research),unused_modules_absent=sorted(extras),source_hashes=sources))

label='accepted_twelfth_control';pin=p['accepted_research_artifacts'][label];original=originals[label]
negative=[]
def reject(name,label,pin,oldpins,validated=None):
 c=Check()
 if validated is not None:c.validated_provenance_only_dependencies=validated
 try:c.check_original_dependency_provenance(label,pin,oldpins)
 except ValueError as exc:negative.append(dict(case=name,rejected=True,error=str(exc)))
 else:raise AssertionError('guard accepted '+name)
bad=copy.deepcopy(original);next(r for r in bad['dependencies'] if r['module'] in current)['accepted_kernel_key']='0'*64
reject('changed shared accepted tuple',label,pin,bad)
bad=copy.deepcopy(original);next(r for r in bad['dependencies'] if r['module'] in extras)['files'][0]['sha256']='0'*64
reject('changed unused original tuple',label,pin,bad)
reject('unreviewed original carrier label','unreviewed_carrier',pin,original)
badpin=copy.deepcopy(pin);badpin['pins_sha256']='0'*64
reject('different original pins identity',label,badpin,original)
reject('missing original acceptance validation',label,pin,original,{})
result=dict(status='DATA_ONLY_PROVENANCE_COMPATIBILITY_CHECK_PASSED',utc=datetime.now(timezone.utc).isoformat(),original_failure_run=51680417434,original_failure_zip_sha256=sha(original_zip.read_bytes()),runner_sha256=sha((gate/'runner.py').read_bytes()),pins_sha256=sha((gate/'pins.json').read_bytes()),current_p196_count=91,current_research_count=61,original_metadata_provenance_records_verified=list(extras.values()),original_job_checks=checker.report['original_job_provenance_checks'],selected_original_closure_checks=closure_checks,fail_closed_checks=negative,new_native_processes=0,current_objects_materialized=0,network_requests=0,scope_limit='This check reads original hash-bound acceptance metadata, actual original selected source bytes, and the narrow Python compatibility method. The hosted gate retains all original source/object/trace byte and replay-key checks; it does not materialize the two unused provenance records.')
(ci/'provenance_compatibility_check.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
print(json.dumps(dict(status=result['status'],carriers=len(closure_checks),negative_guards=len(negative),current_p196=91,research=61,native=0,receipt_sha256=sha((ci/'provenance_compatibility_check.json').read_bytes()))))
