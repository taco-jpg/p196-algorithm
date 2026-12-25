from pathlib import Path
import hashlib, json, os, re

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
def require(ok, message):
    if not ok:
        raise RuntimeError(message)
def digest(data):
    return hashlib.sha256(data).hexdigest()
raw = (HERE / 'inputs.json').read_bytes()
require(digest(raw) == os.environ['INPUTS_SHA256'], 'exact input pin mismatch')
spec = json.loads(raw)
require(os.environ.get('GITHUB_EVENT_NAME') == 'push', 'creation push required')
require(os.environ.get('GITHUB_RUN_ATTEMPT') == '1', 'first attempt required')
require(os.environ.get('GITHUB_REPOSITORY') == 'taco-jpg/p196-algorithm', 'repository mismatch')
require(os.environ.get('GITHUB_REF') == 'refs/heads/' + spec['branch'], 'branch mismatch')
event = json.loads(Path(os.environ['GITHUB_EVENT_PATH']).read_bytes())
require(event.get('created') is True and event.get('deleted') is False, 'first branch creation required')
require(event.get('after') == os.environ.get('GITHUB_SHA'), 'event/head mismatch')
for rel, wanted in spec['file_sha256'].items():
    path = (ROOT / rel).resolve()
    require(path.is_relative_to(ROOT), 'input path outside repository')
    require(path.is_file() and digest(path.read_bytes()) == wanted, 'input mismatch: ' + rel)
binding = json.loads((HERE / 'UPSTREAM_BINDING.json').read_bytes())
require(spec['upstream_actual_acceptance_hold'] is False, 'upstream input HOLD remains')
require(binding['satisfied'] is True and binding['status'] == 'ACTUAL_ACCEPTANCE_BOUND', 'upstream binding HOLD remains')
require(binding['source_commit'] == spec['parent_actual_gate']['source_commit'], 'accepted parent source mismatch')
require(spec['base'] == spec['current_main_transport']['verification_base'], 'current main verification base mismatch')
require(spec['original_failure_intake_hold'] is False, 'complete original timeout member intake HOLD remains')
required = binding['required_module_source_sha256']
require(len(required) == 197, 'CountFlux parent count mismatch')
for module, wanted in required.items():
    require(spec['source_closure'][module]['sha256'] == wanted, 'CountFlux parent source mismatch')
def original_record(name):
    item = binding[name]
    require(isinstance(item, dict) and re.fullmatch(r'[0-9a-f]{64}', item.get('sha256', '')), 'missing original pin: ' + name)
    path = (ROOT / item['path']).resolve()
    require(path.is_relative_to(HERE / 'upstream' / 'accepted'), 'original record outside accepted evidence directory')
    data = path.read_bytes()
    require(digest(data) == item['sha256'], 'original record hash mismatch: ' + name)
    return json.loads(data)
report = original_record('official_report')
wrapper = original_record('wrapper_receipt')
for name in ('final_manifest', 'actual_byte_intake', 'final_proof'):
    original_record(name)
require(report.get('status') == 'passed' and report.get('mode') == 'changed', 'upstream official gate not passed')
require(report.get('source_commit') == binding['source_commit'], 'upstream official source mismatch')
require(all(report.get('phases', {}).get(p, {}).get('status') == 'passed' for p in ('rules', 'build', 'kernel_replay', 'axioms')), 'upstream official phases incomplete')
require(wrapper.get('status') == 'PASS' and wrapper.get('exit_code') == 0, 'upstream wrapper not passed')
require(wrapper.get('official_report_sha256') == binding['official_report']['sha256'], 'upstream wrapper/report mismatch')
for module, wanted in required.items():
    require(report.get('source_modules_sha256', {}).get(module) == wanted, 'upstream actual source pin mismatch: ' + module)
print(json.dumps({'status': 'UPSTREAM_ACTUAL_ACCEPTANCE_AND_EXACT_INPUT_PASS', 'countflux_source': binding['source_commit'], 'source_modules': len(spec['source_closure']), 'countflux_parents': len(required), 'new_source_execution': 0}), flush=True)
