#!/usr/bin/env python3
"""Inspect only existing saved edges; no transition evaluation or census."""
from pathlib import Path
import hashlib, json
BASE = Path('/workspace/scratch/494839441414')
old_path = BASE/'w20_forward_profile/inputs/backward_four.json'
forward_path = BASE/'w20_forward_profile/forward_domains.json'
old = json.loads(old_path.read_text())
forward = json.loads(forward_path.read_text())
selected = {}
for t, target in [(51,[13,8,9]),(50,[6,4,4]),(49,[0,13,9])]:
    selected[str(t)] = [
        edge for edge in old['edges'][str(t)]
        if edge[0] in forward[str(t)] and edge[2] == target
    ]
inputs = {
    str(p.relative_to(BASE)): hashlib.sha256(p.read_bytes()).hexdigest()
    for p in [old_path,forward_path]
}
saved_support_counts = {}
for head in [4,9]:
    p = BASE/f'p196_saved5_projection_intake/head{head}_complete_viable_graph.json'
    graph = json.loads(p.read_text())
    inputs[str(p.relative_to(BASE))] = hashlib.sha256(p.read_bytes()).hexdigest()
    saved_support_counts[str(head)] = sum(
        q[:3] == [13,8,9] for q in graph['viable_states']['52'])
result = {
    'status': 'COMPUTATIONAL SAVED-DATA INSPECTION ONLY; not a Lean proof',
    'input_sha256': inputs,
    'selected_existing_edges': selected,
    'existing_graph_bad52_prefix_counts': saved_support_counts,
    'transition_evaluations': 0,
    'new_state_enumerations': 0,
    'producer_mutations': 0
}
out = Path(__file__).with_name('saved_edge_selection.json')
out.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,separators=(',',':')))
