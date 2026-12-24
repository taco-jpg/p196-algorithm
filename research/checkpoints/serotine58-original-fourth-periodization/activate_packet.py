from pathlib import Path
import argparse
import hashlib
import json
import re
import shutil

parser = argparse.ArgumentParser()
parser.add_argument('--release-reference', required=True)
args = parser.parse_args()
assert re.fullmatch(r'https://github\.com/taco-jpg/p196-algorithm/issues/\d+#issuecomment-\d+', args.release_reference)
root = Path('/tmp/p196-r58-la2tsyro')
packet = root / 'hosted'
pins_path = packet / 'pins.json'
workflow_path = packet / 'workflow.yml.txt'
sha = lambda data: hashlib.sha256(data).hexdigest()
old_pins = pins_path.read_bytes()
assert sha(old_pins) == '4cbd19a39142576e370a2d9b57d73686f86d06bea7361ba338a2deb5127eff5d'
old_workflow = workflow_path.read_bytes()
assert sha(old_workflow) == '51604aa2ebb810abc1ed4a0e79fdd4e4fe4e2e7537875897f61cc85fd0c21c7e'
assert sha((packet/'runner.py').read_bytes()) == 'e86124ecb6e99db9fb7a4a7b336f1652eeb622ec9a73cddd22f81de1e357e568'
old_publication = (packet/'PUBLICATION_FILES.json').read_bytes()
assert sha(old_publication) == '96b453195d04dde049e465d0f0cd6818d39c473b02a5d6f925eddd4b7fc4e225'
history = root / 'activation_history'
history.mkdir(exist_ok=False)
for name in ['pins.json', 'workflow.yml.txt', 'PUBLICATION_FILES.json']:
    shutil.copyfile(packet/name, history/name)

before = 'on:\n  workflow_dispatch:\n'
after = '''on:
  push:
    branches: [research/serotine58-returned-twelve-verify-20261224]
    paths:
      - .github/workflows/serotine58-returned-twelve-hosted.yml
      - research/checkpoints/serotine58-returned-twelve/hosted/**
  workflow_dispatch:
'''
workflow = old_workflow.decode()
assert workflow.count(before) == 1
workflow = workflow.replace(before, after)
workflow_path.write_text(workflow)
pins = json.loads(old_pins)
assert pins['preparation_hold'] is True and pins['release_reference'] == ''
pins['preparation_hold'] = False
pins['release_reference'] = args.release_reference
pins['remaining_execution_blocker'] = 'Coordination release and source/control reviews are recorded; actual hosted execution and its proof outcomes remain pending. No native verification has run.'
pins['prepared_files']['workflow.yml.txt'] = sha(workflow_path.read_bytes())
pins_path.write_text(json.dumps(pins, indent=2, sort_keys=True)+'\n')

publication_path = packet/'PUBLICATION_FILES.json'
publication = json.loads(publication_path.read_text())
assert publication['workflow_installation']['source_packet_relative_path'] == 'workflow.yml.txt'
assert publication['workflow_installation']['repository_path'] == '.github/workflows/serotine58-returned-twelve-hosted.yml'
assert publication['workflow_installation']['sha256'] == sha(old_workflow)
publication['workflow_installation']['sha256'] = sha(workflow_path.read_bytes())
publication['status'] = 'SOURCE_ONLY_RELEASED_PENDING_NATIVE'
changed = []
for row in publication['files']:
    path = packet/row['packet_relative_path']
    data = path.read_bytes()
    if row['packet_relative_path'] in ['pins.json','workflow.yml.txt']:
        row['bytes'] = len(data)
        row['sha256'] = sha(data)
        row['git_blob_sha'] = hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
        changed.append(row['packet_relative_path'])
    else:
        assert len(data) == row['bytes'] and sha(data) == row['sha256']
assert sorted(changed) == ['pins.json','workflow.yml.txt']
if 'total_bytes' in publication:
    publication['total_bytes'] = sum(row['bytes'] for row in publication['files'])
if 'publication_bytes' in publication:
    publication['publication_bytes'] = sum(row['bytes'] for row in publication['files'])
publication_path.write_text(json.dumps(publication, indent=2, sort_keys=True)+'\n')
receipt = {
    'schema': 'r58-reviewed-activation-delta-v1',
    'release_reference': args.release_reference,
    'held_commit': 'ca0afa15290ad0c3edae058a381a1f0a67b5006d',
    'only_changed_packet_files': sorted(changed + ['PUBLICATION_FILES.json']),
    'unchanged_runner_sha256': sha((packet/'runner.py').read_bytes()),
    'released_pins_sha256': sha(pins_path.read_bytes()),
    'released_workflow_sha256': sha(workflow_path.read_bytes()),
    'source_dependency_runtime_endpoint_changes': False,
    'native_calls_in_activation': 0,
}
(root/'activation_delta_receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt,indent=2))
