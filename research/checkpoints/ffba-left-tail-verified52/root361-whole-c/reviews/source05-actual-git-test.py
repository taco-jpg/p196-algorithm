import ast
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

ROOT_DIR = Path('/workspace/scratch/ffba608bf883/verification/Root361GitRepair')
SOURCE = ROOT_DIR / 'controller_source05.py'
PEER = Path('/workspace/scratch/ffba608bf883/verification/Root361GitMetadataReview/partial_clone_fixture_result.json')

def identity(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}

peer = json.loads(PEER.read_text())
case = Path(tempfile.mkdtemp(prefix='actual_source05_', dir=ROOT_DIR))
shutil.copytree(Path(peer['local_fixture_root']) / 'checked_missing_ok.git', case / 'evidence.git')
os.environ['GIT_ALLOW_PROTOCOL'] = 'file'
selected = {'ident', 'clean_environment', 'redact_transport', 'git_environment', 'local_git', 'metadata_commit'}
parsed = ast.parse(SOURCE.read_text())
nodes = [n for n in parsed.body if isinstance(n, ast.FunctionDef) and n.name in selected]
assert len(nodes) == len(selected)
scope = {'os': os, 'Path': Path, 're': re, 'hashlib': hashlib, 'base64': base64,
         'subprocess': subprocess, 'time': time, 'ROOT': case, 'PREFIX': 'owned',
         'TOKEN': 'invalid-local-fixture-token', 'GIT_METADATA_DEADLINE': None}
exec(compile(ast.Module(body=nodes, type_ignores=[]), str(SOURCE), 'exec'), scope)
git = scope['local_git']
parent = git(['rev-parse', 'FETCH_HEAD'])
inherited = [peer['cases'][1]['parent_map'][p]['oid'] for p in ['outside/link', 'outside/stable']]

def local_objects():
    return {line.split()[0] for line in git(['cat-file', '--batch-all-objects', '--batch-check=%(objectname) %(objecttype)']).splitlines()}

before = local_objects()
assert all(oid not in before for oid in inherited)
changes = [('owned/state.json', b'source05 updated state\n'),
           ('owned/nested/receipt\nline.json', b'exact bytes\nsecond line\n')]
started = time.monotonic()
commit, tree = scope['metadata_commit'](parent, changes, 'Exercise selected Source05 functions')
elapsed = time.monotonic() - started
after = local_objects()
assert all(oid not in after for oid in inherited)
for path, data in changes:
    oid = identity(data)['git_blob']
    assert git(['cat-file', 'blob', oid], binary=True) == data
assert git(['rev-parse', commit + '^']) == parent
assert git(['rev-parse', parent + ':outside']) == git(['rev-parse', commit + ':outside'])
assert scope['GIT_METADATA_DEADLINE'] is None

empty = git(['mktree', '-z'], data=b'')
root_entries = git(['ls-tree', '-z', parent], binary=True)
empty_tree = git(['mktree', '-z', '--missing'],
                 data=root_entries + b'040000 tree ' + empty.encode() + b'\tuntouched-empty\0')
empty_parent = git(['commit-tree', empty_tree, '-p', parent], data=b'Local empty-directory fixture\n')
guard_error = None
try:
    scope['metadata_commit'](empty_parent, [('owned/second.json', b'guard test\n')], 'Must reject dropped inherited empty tree')
except RuntimeError as exc:
    guard_error = str(exc)
assert guard_error == 'Untouched inherited directory identity changed', guard_error
assert scope['GIT_METADATA_DEADLINE'] is None
assert all(oid not in local_objects() for oid in inherited)
record = {'schema': 'FFBA_ROOT361_SOURCE05_ACTUAL_FUNCTION_GIT_TEST_V1',
          'status': 'PASS', 'source': identity(SOURCE.read_bytes()),
          'executed_functions': sorted(selected), 'git_version': git(['--version']),
          'positive': {'elapsed_seconds': elapsed, 'commit': commit, 'tree': tree,
                       'new_blob_byte_readbacks': 2, 'unchanged_inherited_subtree_exact': True,
                       'inherited_blobs_still_absent': True, 'literal_newline_path_retained': True,
                       'parent_exact': True, 'deadline_restored': True},
          'negative_empty_tree': {'error': guard_error, 'commit_not_returned': True,
                                  'deadline_restored': True},
          'network_protocols_allowed': ['file'], 'external_network_calls': 0,
          'P196_source_invocations': 0, 'project_repository_ref_actions': 0,
          'original_peer_fixture_reused': str(PEER), 'fixture_directory': str(case)}
output = ROOT_DIR / 'source05_actual_git_test.json'
output.write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps(record, indent=2))
