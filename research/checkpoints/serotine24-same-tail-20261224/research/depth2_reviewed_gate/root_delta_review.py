#!/usr/bin/env python3
"""Independent source/control review. This program forbids native subprocesses."""
import ast
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess

ROOT = Path('/workspace/scratch/ee28969dc423')
OUT = ROOT / 'evidence/depth2_gate'
PARENT = ROOT / 'evidence/continuation_v2_gate/gate.py'
CURRENT = OUT / 'gate.py'

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def write_exact(path, value):
    data = (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()
    if path.exists():
        assert path.read_bytes() == data, str(path)
    else:
        with path.open('xb') as handle:
            handle.write(data)

def deny_process(*args, **kwargs):
    raise AssertionError('Native subprocess forbidden during independent source review')

subprocess.Popen = deny_process
assert digest(PARENT) == '223af09fd108f40a46988b01cbfdcf03e960acb3cea0394902de27f8a2b353c6'
assert digest(CURRENT) == 'f7a96e44674c73c7a8fae8476d88efc5cb909c238d5c06271b50a3d14be15363'
parent = {node.name: node for node in ast.parse(PARENT.read_text()).body if isinstance(node, ast.FunctionDef)}
current = {node.name: node for node in ast.parse(CURRENT.read_text()).body if isinstance(node, ast.FunctionDef)}
unchanged = ['verify_stage_timing', 'verify_completion', 'accepted_stage', 'state_check',
             'promote', 'child_limits', 'kill_child', 'stage_remaining', 'expected_command',
             'axiom_inventory', 'slot_reference']
for name in unchanged:
    assert ast.dump(parent[name], include_attributes=False) == ast.dump(current[name], include_attributes=False), name

class WithoutLabels(ast.NodeTransformer):
    def visit_Constant(self, node):
        return ast.copy_location(ast.Constant(value='<label>'), node) if isinstance(node.value, str) else node

for name in ['run_stage', 'verify_success']:
    a = WithoutLabels().visit(ast.parse(ast.unparse(parent[name])))
    b = WithoutLabels().visit(ast.parse(ast.unparse(current[name])))
    assert ast.dump(a, include_attributes=False) == ast.dump(b, include_attributes=False), name

spec = importlib.util.spec_from_file_location('depth2_gate_independent_review', CURRENT)
gate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gate)
review = {
    **gate.review_identities(),
    'status': 'PASS',
    'reviewer': 'researcher24/root independent review of dependency_audit adaptation',
    'native_processes_launched': 0,
    'graph_queries': 0,
    'new_mathematical_credit': 0,
    'parent_controller_sha256': digest(PARENT),
    'unchanged_execution_functions': unchanged,
    'source_review_sha256': '227ec8f9463ce856399fe57b90baf0c798de3138af6f26db5080a926332db9f1',
    'source_api_binding_sha256': 'ee7b97b40404a5dad51e06799be23d2c546891b64b864d5e87d19e480d368b8b',
    'reviewed_adaptation': [
        'Exact source703e,31 theorem declarations,8 strict-build printed summaries, literal24 phase domains, original source/API reviews.',
        '103 exact existing accepted source/object pairs, transitive closure without unused modules; one overlay and no extra object or descendant.',
        'Original103 provenance map and four additional original completed target receipts plus12 raw logs and source/object invariance.',
        'Compile then SAME-object official replay then11 imported audit groups covering every31 endpoint exactly once.',
        'Native process and accepted-success/recovery promotion paths unchanged; run_stage and verify_success changes only accurate labels.',
        '1200-second per-stage real monotonic deadline covers setup, child, checks and completion-seal observation;1CPU/thread and3GiB.',
        'All identities, runtime, inputs, prior success receipts and independent review remain checked before execution; failed/unknown attempts retained.',
        'Preparation grants no slot or native acceptance. The separate physical2 consumer is excluded from this31-endpoint target.'
    ],
    'verification_status': 'CONTROLLER_SOURCE_REVIEW_ONLY_LEAN_COMPILATION_PENDING'
}
write_exact(OUT / 'delta_review.json', review)
plan, config, snapshot = gate.prepare()
assert plan['blockers'] == [], plan['blockers']
assert plan['readiness'] == 'READY_FOR_EXPLICIT_SLOT_RUN'
assert plan['native_processes_launched'] == 0
assert len(gate.stage_specs(config)) == 13
assert len(config['target']['endpoints']) == 31
assert len(snapshot['imports']) == 103
assert plan['reuse'] == {}
assert not Path(config['target']['object']).exists()
assert not list((OUT / 'attempts').rglob('receipt.json'))
preflight = {
    'status': 'PASS_SOURCE_ONLY_READY_FOR_ONE_AUTHORIZED_ROUTE',
    'controller_sha256': digest(CURRENT),
    'independent_review_sha256': digest(OUT / 'delta_review.json'),
    'prepared_sha256': digest(OUT / 'prepared.json'),
    'input_snapshot_sha256': gate.json_sha(snapshot),
    'accepted_pairs': len(snapshot['imports']),
    'pinned_input_files': len(snapshot['files']),
    'native_processes_launched': 0,
    'graph_queries': 0,
    'native_process_creation_forbidden': True,
    'actual_attempts': 0,
    'new_mathematical_credit': 0,
    'blockers': plan['blockers'],
    'stage_count': len(gate.stage_specs(config)),
    'theorem_endpoints': len(config['target']['endpoints']),
    'strict_compile_prints': len(config['target']['compile_endpoints'])
}
write_exact(OUT / 'root_review_preflight.json', preflight)
files = []
for path in sorted(OUT.rglob('*')):
    if path.is_file() and not path.is_relative_to(OUT / 'overlay') and '__pycache__' not in path.parts and path.name != 'post_review_freeze.json':
        files.append({'path': str(path.relative_to(OUT)), 'bytes': path.stat().st_size, 'sha256': digest(path)})
freeze = {'status': 'REVIEWED_SOURCE_ONLY_FROZEN_NO_NATIVE_RUN', 'controller_sha256': digest(CURRENT),
          'source_sha256': gate.SOURCE_SHA, 'files': files, 'native_processes_launched': 0,
          'graph_queries': 0, 'new_mathematical_credit': 0}
write_exact(OUT / 'post_review_freeze.json', freeze)
print(json.dumps({'review': digest(OUT / 'delta_review.json'), 'preflight': preflight,
                  'freeze_sha256': digest(OUT / 'post_review_freeze.json'),
                  'nonoverlay_files': len(files), 'nonoverlay_bytes': sum(x['bytes'] for x in files)}, indent=2))
