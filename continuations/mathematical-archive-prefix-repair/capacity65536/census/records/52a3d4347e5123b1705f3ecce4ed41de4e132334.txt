import json, sys
from pathlib import Path
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(sys.argv[1]).resolve(strict=True)))
import final_full_gate as G
root = Path(sys.argv[2]).resolve(strict=True)
binding_path = Path(sys.argv[3]).resolve(strict=True)
destination = Path(sys.argv[4]).resolve()
G.require(not destination.is_relative_to(root), 'Snapshot must remain outside the candidate')
binding_pin, raw = G.policy_guard.read_file(binding_path, G.policy_guard.MAX_BINDING, keep=True)
binding = G.load_binding(binding_path)
G.require(G.policy_guard.parse(raw) == binding, 'Binding changed between complete reads')
G.assert_source(root, binding)
snapshot = G.load_pinned_composer(G.PACKAGE / 'vendor').snapshot(root)
state = binding['source']
G.require(snapshot['input_git_blob_sha1'] == state['mathematical_inputs'], 'Snapshot mathematical map differs')
G.require(snapshot['source_modules_sha256'] == state['source_modules_sha256'], 'Snapshot module map differs')
G.require(snapshot['toolchain'] == state['toolchain'], 'Snapshot toolchain differs')
G.require(G.sha(json.dumps(snapshot['registry'], sort_keys=True).encode()) == state['registry_sha256'], 'Snapshot registry differs')
G.require(len(snapshot['registry']['projects']) == state['counts']['registered_projects'], 'Project census differs')
G.require(sum(len(row['endpoints']) for row in snapshot['registry']['projects'].values()) == state['counts']['registered_endpoints'], 'Endpoint census differs')
G.require(set(snapshot['origins']) == set(snapshot['registry']['projects']), 'Project origin domain differs')
snapshot_pin = G.write_new(destination, snapshot)
G.require(G.policy_guard.read_file(binding_path, G.policy_guard.MAX_BINDING)[0] == binding_pin, 'Binding changed during snapshot export')
print(json.dumps({'binding': binding_pin, 'snapshot': snapshot_pin, 'source': state['counts'], 'native_verification': 'not-run'}, sort_keys=True))
