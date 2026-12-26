"""Serialize supplied Root metadata; no remote read or original acquisition."""
from pathlib import Path
import hashlib
import json

base = Path(__file__).resolve().parents[2]
dest = base / 'native633_root_scope'
dest.mkdir(exist_ok=True)
def js(value): return json.dumps(value, indent=2, ensure_ascii=False) + '\n'
def ident(raw):
    if isinstance(raw, str): raw = raw.encode()
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}
def read(path): return json.loads((base / path).read_text())
def save(name, value): (dest / name).write_text(value if isinstance(value, str) else js(value))
publication = read('native632_original_intake/PUBLICATION_AUTHENTICATION.json')
parent = '1417e38ee6c77dfac50ddfdcac0d2ff0fccda7d0'
tree = '3b4c565cdc3153a773255e73826d8f2cb22837d4'
assert publication['status'] == 'PASS_ACTUAL_PUBLICATION' and publication['commit'] == parent and publication['tree'] == tree
assert publication['workflow_count'] == 65 and len(publication['checks']) == 110 and all(x['pass'] for x in publication['checks'])
actual = read('native632_root_activation/actual_candidate.json')
intake = read('native632_original_intake/intake_inputs.json')
assert actual == intake['candidate'] and actual['checks'] == 218
assert actual['candidate'] == '70f83148cc11fb2fd234fdeaed9bdf8b8ebd9e27' and actual['tree'] == 'aa1d42813f034f11532ffa78f1215178b097c06d'
peer = read('native632_cap_peer/review.json')
assert peer == intake['cap_report'] and peer['independent_validation']['checks'] == 2854
scope = read('native632_original_intake/remaining9_accepted309_scope.json')
assert len(scope['targets']) == 9 and len(scope['accepted_closure']) == 309 and scope['accepted_count'] == 644
raw_inventory = (base / 'native633_root_peer/actual_base_workflow_inventory.json').read_bytes()
inventory = json.loads(raw_inventory)
assert isinstance(inventory, list) and len(inventory) == 65
for row in inventory:
    assert row['type'] == 'file' and row['url'].endswith('?ref=' + parent)
previous = read('native632/controls/inherited64_workflow_inventory.json')
expected = {row['path']: (row['git_blob'], row['bytes']) for row in previous['files']}
wfraw = (base / 'native632/controls/workflow.template.yml.txt').read_bytes()
expected['.github/workflows/ffba-two-late-zero-native632.yml'] = (ident(wfraw)['git_blob'], len(wfraw))
assert {row['path']: (row['sha'], row['size']) for row in inventory} == expected
save('actual_base65_workflow_inventory_raw.json', raw_inventory.decode())
save('actual_base65_workflow_inventory.json', {
    'schema': 'p196-native633-actual-base65-root-observation-binding/v1',
    'base_commit': parent, 'base_tree': tree, 'workflows': inventory,
    'raw_root_file': {'path': 'native633_root_peer/actual_base_workflow_inventory.json', **ident(raw_inventory)},
    'serialization': 'Exact Root contents-API array wrapped without changing any observed row. No remote read by Env.'})
save('PUBLICATION_AUTHENTICATION644.json', (base / 'native632_original_intake/PUBLICATION_AUTHENTICATION.json').read_text())
save('ROOT_SCOPE.json', {
    **scope, 'source_publication_parent_pending': False,
    'candidate_parent_rule': 'Root fixed accepted644 intake publication1417e38; preserve all65 actual workflows and add only633.',
    'candidate_parent': parent, 'candidate_parent_tree': tree, 'inherited_workflows': 65, 'candidate_workflows': 66,
    'branch': 'ci/ffba-phase40-sources-repair633-20261223', 'workflow_path': '.github/workflows/ffba-phase40-sources-native633.yml',
    'audits': 44, 'proof_archive_suffix_root': 'p196_native632_two_late_zero_remaining/lean',
    'runtime_archive_suffix': 'p196_native632_original631_copy301/runtime/P196_Completion36_Runtime_51818078399.zip',
    'explicit_expanded_member_bound': 997355313, 'minimum_disk_free_bytes': 1849967810,
    'input_provenance': 'Original Root remaining9 scope copied literally, with the now-supplied immutable publication, exact executed roots and confirmed branch/workflow fields attached by Env. All original scope fields retained except the superseded pending-publication labels.',
    'original_intake_scope': {'path': 'native632_original_intake/remaining9_accepted309_scope.json', **ident((base / 'native632_original_intake/remaining9_accepted309_scope.json').read_bytes())},
    'publication_authentication': ident((base / 'native632_original_intake/PUBLICATION_AUTHENTICATION.json').read_bytes())})
save('executed632_candidate_binding.json', {
    'schema': 'p196-native632-complete-executed-root-binding-for633/v1',
    'status': 'PASS_COMPLETE_FIXED_CANDIDATE_AND_ONCE_EXECUTION_BINDING',
    'candidate': actual, 'complete_cap_report': peer,
    'root_static_report': read('native632_root_peer/review.json'),
    'root_static_validation': intake['root_static'], 'root_cap_adoption': intake['cap_adoption'],
    'run': intake['run'], 'artifact': scope['original_artifact'],
    'original_endpoint': 'PERMANENTLY_CLOSED_NO_REACQUISITION',
    'serialization': 'Exact retained Root actual-candidate/intake metadata and complete Cap report. No new native or remote observation.'})
names = ['ROOT_SCOPE.json', 'actual_base65_workflow_inventory_raw.json', 'actual_base65_workflow_inventory.json',
         'PUBLICATION_AUTHENTICATION644.json', 'executed632_candidate_binding.json']
pins = {'schema': 'p196-native633-fixed-root-input-pins/v1', 'accepted_count': 644,
        'candidate_parent': parent, 'candidate_parent_tree': tree, 'inherited_workflows': 65,
        'branch': 'ci/ffba-phase40-sources-repair633-20261223', 'workflow_path': '.github/workflows/ffba-phase40-sources-native633.yml',
        'files': {name: ident((dest / name).read_bytes()) for name in names}}
save('ENV_FIXED_INPUT_PINS.json', pins)
print(js(pins))
