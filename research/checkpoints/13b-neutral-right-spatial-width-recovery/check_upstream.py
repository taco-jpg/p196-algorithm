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
require(binding['canonical_base_commit'] == spec['base'], 'canonical base mismatch')
require(binding['source_commit'] == 'fd855042af5158873a28e17cf47b3314be40e1e5', 'accepted source snapshot mismatch')
required = binding['required_module_source_sha256']
catalog_only = binding['main_catalog_only_module_source_sha256']
require(len(required) == 100 and len(catalog_only) == 25, 'classified parent counts mismatch')
require(not (set(required) & set(catalog_only)), 'overlapping parent classifications')
new_modules = ['P196.NeutralNineCap.SpatialSplice', 'P196.NeutralNineCap.SpatialWidthBound']
structural_roots = ['P196.Agent117P2641.Agent124CodeCert',
                    'P196.FoldedDFAMonitor.FinitePrefixCertificate.Core']
require(spec['qualified_structural_replay_roots'] == structural_roots, 'structural root selection mismatch')
require(spec['target_modules'] == sorted(new_modules + structural_roots), 'selected roots mismatch')
require(set(required) | set(catalog_only) | set(new_modules) == set(spec['source_closure']),
        'classified source closure mismatch')
require(len(spec['source_closure']) == 127, 'actual source closure count mismatch')
for module, wanted in {**required, **catalog_only}.items():
    require(spec['source_closure'][module]['sha256'] == wanted, 'parent source mismatch: ' + module)
require(all(module in catalog_only for module in structural_roots), 'structural root classification mismatch')
require(all('Data40' not in module and module != 'P196.NeutralNineRightFiniteSearch.Closed'
            for module in spec['source_closure']), 'held dependency entered closure')
registry = json.loads((ROOT / spec['registry_path']).read_bytes())
require(list(registry) == ['NeutralRightSpatialWidth'], 'single project fragment mismatch')
project = registry['NeutralRightSpatialWidth']
require(project['modules'] == new_modules and project['roots'] == spec['target_modules'],
        'unchanged official registry selection mismatch')
require('endpoint_modules' not in project, 'root selection would be bypassed by endpoint_modules')
require(project['endpoints'] == spec['new_endpoints'] and len(project['endpoints']) == 10,
        'ten new endpoint contract mismatch')
require(binding['old_individual_object_reuse_claimed'] is False,
        'unsupported old individual object claim')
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
for name in ('final_manifest', 'actual_byte_intake'):
    original_record(name)
proof = original_record('final_proof')
require(report.get('status') == 'passed' and report.get('mode') == 'changed', 'upstream official gate not passed')
require(report.get('source_commit') == binding['source_commit'], 'upstream official source mismatch')
require(all(report.get('phases', {}).get(p, {}).get('status') == 'passed' for p in ('rules', 'build', 'kernel_replay', 'axioms')), 'upstream official phases incomplete')
require(wrapper.get('status') == 'PASS' and wrapper.get('exit_code') == 0, 'upstream wrapper not passed')
require(wrapper.get('official_report_sha256') == binding['official_report']['sha256'], 'upstream wrapper/report mismatch')
for module, wanted in required.items():
    require(report.get('source_modules_sha256', {}).get(module) == wanted, 'upstream actual source pin mismatch: ' + module)
require(proof.get('source_commit') == binding['source_commit'], 'final proof source mismatch')
accepted_closure = proof['source_identity']['source_closure']
for module, wanted in required.items():
    require(accepted_closure.get(module, {}).get('sha256') == wanted, 'parent absent from accepted selected closure: ' + module)
for module, wanted in catalog_only.items():
    require(module not in accepted_closure, 'inaccurate catalog-only classification: ' + module)
    require(report.get('source_modules_sha256', {}).get(module) == wanted, 'historical catalog identity mismatch: ' + module)
print(json.dumps({'status': 'UPSTREAM_ACTUAL_ACCEPTANCE_AND_EXACT_INPUT_PASS', 'accepted_source': binding['source_commit'], 'canonical_base': spec['base'], 'source_modules': len(spec['source_closure']), 'accepted_closure_parent_pins': len(required), 'catalog_only_parent_pins': len(catalog_only), 'qualified_structural_roots': structural_roots, 'new_source_execution': 0}), flush=True)
