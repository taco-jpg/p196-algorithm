"""Serialize supplied Root645 metadata. No remote or original acquisition."""
from pathlib import Path
import hashlib
import json

base = Path(__file__).resolve().parents[2]
dest = base / 'native634_root_scope'
dest.mkdir(exist_ok=True)
def js(value): return json.dumps(value, indent=2, ensure_ascii=False) + '\n'
def ident(raw):
    if isinstance(raw, str): raw = raw.encode()
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}
def read(path): return json.loads((base / path).read_text())
def save(name, value): (dest / name).write_text(value if isinstance(value, str) else js(value))
publication = read('native633_original_intake/PUBLICATION_AUTHENTICATION.json')
parent = '1094d26a54f9fa650ec6b1413d8babaf385e964c'
tree = '7524827d61dd206fd507002a7f59c9f3310a76f3'
assert publication['status'] == 'PASS' and publication['commit'] == parent and publication['tree'] == tree
assert publication['workflow_count'] == 66 and len(publication['checks']) == 274 and all(x['ok'] is True for x in publication['checks'])
actual = read('native633_root_activation/actual_candidate.json')
intake = read('native633_original_intake/intake_inputs.json')
assert actual == intake['candidate'] and len(actual['checks']) == 219 and all(x['pass'] for x in actual['checks'])
assert actual['candidate'] == 'daec48b1e631a7fa79a9b517548d2fad3923a981' and actual['tree'] == '63b45716971ad8ff5a8340c32906803b97c8f149'
peer = read('native633_cap_peer/review.json')
assert peer == intake['cap_report'] and peer['independent_validation']['checks'] == 2830
scope = read('native633_original_intake/remaining8_accepted310_scope.json')
assert len(scope['targets']) == 8 and len(scope['accepted_closure']) == 310 and scope['accepted_count'] == 645
raw_inventory = (base / 'root105_checkpoint/actual_accepted645_workflow_inventory.json').read_bytes()
inventory = json.loads(raw_inventory)
assert isinstance(inventory, list) and len(inventory) == 66
for row in inventory:
    assert row['type'] == 'file' and row['mode'] == '100644' and row['observed_commit'] == parent
previous = read('native633/controls/inherited65_workflow_inventory.json')
expected = {row['path']: (row['git_blob'], row['bytes']) for row in previous['files']}
wfraw = (base / 'native633/controls/workflow.template.yml.txt').read_bytes()
expected['.github/workflows/ffba-phase40-sources-native633.yml'] = (ident(wfraw)['git_blob'], len(wfraw))
assert {row['path']: (row['sha'], row['size']) for row in inventory} == expected
save('actual_base66_workflow_inventory_raw.json', raw_inventory.decode())
save('actual_base66_workflow_inventory.json', {
    'schema': 'p196-native634-actual-base66-root-observation-binding/v1',
    'base_commit': parent, 'base_tree': tree, 'workflows': inventory,
    'raw_root_file': {'path': 'root105_checkpoint/actual_accepted645_workflow_inventory.json', **ident(raw_inventory)},
    'serialization': 'Exact Root authenticated-tree inventory wrapped without changing any observed row. No remote read by Env.'})
save('PUBLICATION_AUTHENTICATION645.json', (base / 'native633_original_intake/PUBLICATION_AUTHENTICATION.json').read_text())
save('ROOT_SCOPE.json', {
    **scope, 'source_publication_parent_pending': False,
    'candidate_parent_rule': 'Root fixed accepted645 intake publication1094d26a; preserve all66 actual workflows and add only634.',
    'candidate_parent': parent, 'candidate_parent_tree': tree, 'inherited_workflows': 66, 'candidate_workflows': 67,
    'branch': 'ci/ffba-phase42-preimages-repair634-20261223', 'workflow_path': '.github/workflows/ffba-phase42-preimages-native634.yml',
    'explicit_expanded_member_bound': 1019885159, 'minimum_disk_free_bytes': 1873594891,
    'input_provenance': 'Original Root remaining8 scope copied literally, with supplied immutable publication, exact executed roots and confirmed branch/workflow fields attached by Env. All original fields retained except superseded pending-publication labels.',
    'original_intake_scope': {'path': 'native633_original_intake/remaining8_accepted310_scope.json', **ident((base / 'native633_original_intake/remaining8_accepted310_scope.json').read_bytes())},
    'publication_authentication': ident((base / 'native633_original_intake/PUBLICATION_AUTHENTICATION.json').read_bytes())})
save('executed633_candidate_binding.json', {
    'schema': 'p196-native633-complete-executed-root-binding-for634/v1',
    'status': 'PASS_COMPLETE_FIXED_CANDIDATE_AND_ONCE_EXECUTION_BINDING',
    'candidate': actual, 'complete_cap_report': peer,
    'root_static_report': read('native633_root_peer/review.json'),
    'root_static_validation': intake['root_static'], 'root_cap_adoption': intake['cap_adoption'],
    'run': intake['run'], 'artifact': scope['original_artifact'],
    'original_endpoint': 'PERMANENTLY_CLOSED_NO_REACQUISITION',
    'serialization': 'Exact retained Root actual-candidate/intake metadata and complete Cap report. No new native, original-console or remote observation.'})
names = ['ROOT_SCOPE.json', 'actual_base66_workflow_inventory_raw.json', 'actual_base66_workflow_inventory.json',
         'PUBLICATION_AUTHENTICATION645.json', 'executed633_candidate_binding.json']
pins = {'schema': 'p196-native634-fixed-root-input-pins/v1', 'accepted_count': 645,
        'candidate_parent': parent, 'candidate_parent_tree': tree, 'inherited_workflows': 66,
        'branch': 'ci/ffba-phase42-preimages-repair634-20261223', 'workflow_path': '.github/workflows/ffba-phase42-preimages-native634.yml',
        'files': {name: ident((dest / name).read_bytes()) for name in names}}
save('ENV_FIXED_INPUT_PINS.json', pins)
print(js(pins))
