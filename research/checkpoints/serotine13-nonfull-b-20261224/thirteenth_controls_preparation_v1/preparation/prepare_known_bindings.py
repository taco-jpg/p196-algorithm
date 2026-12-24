from pathlib import Path
from collections import Counter
import json,hashlib,re,copy
R=Path('/workspace/scratch/4b38b451f007');base=R/'nonfull_b_thirteenth_controls_hosted_v1';gate=base/'gate';ci=base/'ci'
old=R/'nonfull_b_twelfth_boundary_final_release_v3/gate';p=json.loads((old/'pins.json').read_text())
closure=json.loads((ci/'source_closure_pending.json').read_text());sha=lambda b:hashlib.sha256(b).hexdigest()
deps=[copy.deepcopy(x) for x in p['dependencies'] if x['module'] in closure['p196']]
assert len(deps)==91
research=copy.deepcopy(p['accepted_research_modules']);artifacts=copy.deepcopy(p['accepted_research_artifacts'])
for x in research:
 b=(old/x['source_file']).read_bytes();assert sha(b)==x['source_sha256']
 d=gate/x['source_file'];d.parent.mkdir(parents=True,exist_ok=True);d.write_bytes(b)
inputs=[
(R/'nonfull_b_twelfth_run51674375237','accepted_twelfth_profiles',['P196Research13.BDeltaOneTwelfthClock']),
(R/'nonfull_b_twelfth_continuation_run51676309238','accepted_twelfth_prefix_interfaces',['P196Research13.BTwelfthGrowthPrefixDefs','P196Research13.BTwelfthOddCenterDefs'])]
for source,label,targets in inputs:
 data=json.loads((source/'accepted_tuples.json').read_text())
 if label in artifacts:assert artifacts[label]==data['artifact_pin']
 else:artifacts[label]=data['artifact_pin']
 for module in targets:
  x=next(x for x in data['modules'] if x['module']==module)
  b=(source/'evidence'/x['source_file_in_artifact']).read_bytes();assert sha(b)==x['source_sha256']
  rel='accepted_research_sources/'+module.replace('.','/')+'.lean.txt'
  d=gate/rel;d.parent.mkdir(parents=True,exist_ok=True);d.write_bytes(b)
  keys=['module','module_status','source_file_in_artifact','source_bytes','source_sha256','object_file_in_artifact','object_bytes','object_sha256','audited_endpoints']
  row={k:x[k] for k in keys};row.update(artifact_label=label,source_file=rel,imports=re.findall(r'^import\s+([^\s]+)',b.decode(),re.M))
  research.append(row)
assert len(research)==60 and len({x['module'] for x in research})==60
pending_module='P196Research13.BTwelfthGrowthControl'
origin=old/'sources/P196Research13/BTwelfthGrowthControl.lean.txt';b=origin.read_bytes()
assert sha(b)=='5a73bfc5a58672e18f37f07a4b45a3c8a07149b6d4168e56e9c85c1a82c3db8d'
rel='pending_dependency_sources/P196Research13/BTwelfthGrowthControl.lean.txt';d=gate/rel;d.parent.mkdir(parents=True,exist_ok=True);d.write_bytes(b)
report=dict(status='KNOWN_BINDINGS_ONLY_ONE_NATIVE_OBJECT_STILL_PENDING',dependencies=deps,accepted_research_modules=research,accepted_research_artifacts=artifacts,accepted_phase_modules=[],known_accepted_research_count=60,expected_final_research_count=61,pending=[dict(module=pending_module,source_file=rel,source_sha256=sha(b),source_bytes=len(b),imports=re.findall(r'^import\s+([^\s]+)',b.decode(),re.M),status='WAITING_FOR_ORIGINAL_NATIVE_ACCEPTANCE',object_sha256=None)],native_processes_started=0)
(ci/'dependency_bindings_pending.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps(dict(accepted_p196=len(deps),evidence=dict(Counter(x['evidence'] for x in deps)),genuine_research=len(research),pending_objects=1,old_phase_objects=0,native_processes_started=0)))
