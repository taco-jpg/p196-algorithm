from pathlib import Path
import hashlib,json
p=Path('/workspace/scratch/4b38b451f007/nonfull_b_twelfth_growth_hosted_v1')
pins=json.loads((p/'pins.scaffold.json').read_text())
files=[p/x for x in ['runner.py','accepted_objects.py','accepted_research.py','accepted_phase.py','runtime_reuse.py','README.md','source_closure.json']]
for d in ['sources','audits','accepted_research_sources','accepted_phase_sources']:files+=list((p/d).rglob('*.lean.txt'))
pins['prepared_files']={x.relative_to(p).as_posix():hashlib.sha256(x.read_bytes()).hexdigest() for x in sorted(files)}
(p/'pins.json').write_text(json.dumps(pins,indent=2,sort_keys=True)+'\n')
print(json.dumps({'prepared_files':len(files),'pins_sha256':hashlib.sha256((p/'pins.json').read_bytes()).hexdigest(),'runner_sha256':hashlib.sha256((p/'runner.py').read_bytes()).hexdigest(),'phase_helper_sha256':hashlib.sha256((p/'accepted_phase.py').read_bytes()).hexdigest(),'scope':pins['scope']}))
