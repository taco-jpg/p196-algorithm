#!/usr/bin/env python3
"""Bounded source/byte review only. Does not call any gate, restorer, or native tool."""
import ast,hashlib,json,tarfile
from common import *

def main():
 plan=read_json(CONTROL/'plan.json');inventory=read_json(CONTROL/'input_inventory.json')
 assert sha(CONTROL/'input_inventory.json')==plan['input_inventory_sha256']
 parsed=[]
 for p in sorted(CONTROL.rglob('*')):
  if p.is_file() and (p.suffix=='.py' or p.name.endswith('.py.txt')):
   ast.parse(p.read_text(),filename=str(p));parsed.append(str(p.relative_to(CONTROL)))
 assert sha(COMPLETE/'run_gate.py')==WRAPPER_SHA and sha(BASE/'grouped/run_gate.py')==CONTROLLER_SHA
 assert sha(COMPLETE/'driver_freeze.json')==FREEZE_SHA
 delta=read_json(CONTROL/'controller_delta.json')
 hosted=(CONTROL/'controllers/complete_interface_hosted.py.txt').read_text()
 restored=hosted.replace("ROOT / 'hosted_preflight.json'","ROOT / 'preflight.json'")
 for row in reversed(delta['deltas']):
  if row['label']=='Execution evidence field':continue
  assert restored.count(row['after'])==1,row['label'];restored=restored.replace(row['after'],row['before'])
 assert hashlib.sha256(restored.encode()).hexdigest()==WRAPPER_SHA
 original=(BASE/'grouped/run_gate.py').read_text().split('\ndef main():\n')[0]
 helper=(CONTROL/'controllers/grouped_controller_hosted.py.txt').read_text().split("\nif __name__ == '__main__':")[0]
 assert helper.replace("'hosted_execution':permit,","'native_slot':permit,")==original
 for short,pin in [('SavedRupGroup19735_19847',LOCAL_SHA),('SavedRup19720_19847CompleteInterface',SOURCE_SHA)]:
  assert sha(CONTROL/'sources'/(short+'.lean.txt'))==pin
 assert len(inventory['imports'])==51 and len(inventory['group113_imports'])==3
 assert inventory['imports'][LOCAL]['object'] is None
 assert len(inventory['required_files'])==312
 for row in inventory['required_files']:
  origin=row['origin']
  if 'archive' in origin:assert origin['archive'] in plan['checkpoints']
  if 'artifact' in origin:assert origin['artifact'] in plan['artifacts']
  if origin['kind']=='pending_supplemental_publication':assert plan['supplemental_input']['commit']=='2293f52ff20b2e57d7f3006a10a4fc5f415d63b6'
 supplement=Path('/tmp/p196-root23-complete-interface-supplemental-inputs/complete-interface-supplemental-inputs.tar.gz')
 assert sha(supplement)==plan['supplemental_input']['sha256']
 with tarfile.open(supplement) as t:
  raw=t.extractfile('INPUTS.json').read();assert hashlib.sha256(raw).hexdigest()==plan['supplemental_input']['manifest_sha256']
  m=json.loads(raw);assert m['input_inventory_sha256']==plan['supplemental_input']['original_inventory_sha256']
  required={r['path']:r for r in inventory['required_files']}
  for row in m['files']:
   assert all(required[row['path']][key]==row[key] for key in ['sha256','bytes'])
   raw=t.extractfile(row['member']).read();assert len(raw)==row['bytes'] and hashlib.sha256(raw).hexdigest()==row['sha256']
 limits=plan['limits'];assert limits['overall_controller_wall_seconds']<limits['gate_step_minutes']*60
 assert limits['restore_step_minutes']+limits['gate_step_minutes']+limits['upload_step_minutes']<limits['workflow_job_minutes']
 assert limits['address_space_bytes']==3*1024**3 and limits['stage_seconds']==1200 and limits['stack_bytes']==64*1024**2
 assert plan['native_targets']==[LOCAL,MODULE] and plan['combined_endpoint_count']==3458
 assert read_json(CONTROL/'activation.json')['enabled'] is False
 report={'schema':'p196-root23-hosted-preparation-source-check-v1','status':'PASS_SOURCE_AND_BYTE_CORRESPONDENCE_ONLY','parsed_python_files':parsed,'exact_wrapper_inverse_delta':True,'exact_helper_preservation_except_evidence_key':True,'target_sources_unchanged':True,'input_count':312,'inherited_accepted_imports':50,'new_ordered_targets':[LOCAL,MODULE],'endpoint_counts':[336,3122],'actual_source_acceptances':0,'no_native_invocations':True,'no_restore_invocations':True,'runtime_archives_extracted':0,'independent_review':'PENDING','inputs_have_immutable_published_origins':True,'root_workflow_activation_required':True}
 save(CONTROL/'source_check.json',report);print(json.dumps({k:v for k,v in report.items() if k!='parsed_python_files'},sort_keys=True))
if __name__=='__main__':main()
