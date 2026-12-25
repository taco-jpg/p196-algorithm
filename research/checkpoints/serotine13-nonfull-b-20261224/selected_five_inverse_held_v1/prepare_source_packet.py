"""Prepare held source metadata only; no database, driver, or primitive import."""
from pathlib import Path
import ast
import difflib
import hashlib
import json

W = Path('/workspace/scratch/4b38b451f007')
O = Path(__file__).resolve().parent
OLD = W / 'p196_thirteenth_backward_zero_v1'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write(name, value):
    p = O / name
    assert not p.exists(), str(p)
    p.write_text(json.dumps(value, indent=2) + '\n')


original_driver = OLD / 'discover_backward_zero.py'
driver = O / 'discover_selected_five.py'
original_pins = OLD / 'pins.json'
intersection = W / 'p196_backward_forward_intersection_v1/receipt.json'
window = OLD / 'result/window0010.json'
latest = OLD / 'result/latest.json'
assert sha(original_driver) == '09101ed086ed11426eeb67424d08972443bb39506242b283017ee26bad5c2509'
assert sha(original_pins) == 'ef8647498d31ff05e2581a0b839dadd5ebba3f1dee5385915c15345d1623c7cc'
assert sha(intersection) == 'be4d2efc1c5d442da78b6ac5c81a703dcb2a96acd3811605c16bf74198ce44da'
assert sha(window) == '1919a9571670a68952f697e1d9f065384daab5d5ed60109faef71f0a62279d57'
assert sha(latest) == '8609341be142298adac83a201cb3472973382cbfa1836b5e0f955da650cfa9c0'
ast.parse(driver.read_text())
ast.parse(original_driver.read_text())
oldpins = json.loads(original_pins.read_text())
win = json.loads(window.read_text())
inter = json.loads(intersection.read_text())
clock = [0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0]
labels = []
for label, row in enumerate(inter['first_matches']):
    raw = bytes.fromhex(row['ports_hex'])
    assert len(raw) == 13 and [x & 1 for x in raw] == clock
    digit = row['representative_terminal_digit']
    labels.append({'terminal_label': label, 'forward_id': row['forward_id'],
                   'global_root_id': row['root_id'], 'ports_hex': row['ports_hex'],
                   'centre_digit': digit, 'terminal_residue': (11 - digit) % 11,
                   'clock': clock, 'source_tail': {'pairs': [], 'center': 2 * digit},
                   'cut12_tail': {'pairs': [15, 5], 'center': 0},
                   'final_tail': {'pairs': [11, 11], 'center': 0}})
assert [r['forward_id'] for r in labels] == [34834, 34862, 34900, 34932, 169932]
assert [r['global_root_id'] for r in labels] == [40932, 101086, 117314, 52479, 121319]
write('terminal_labels.json', labels)
pins = {
    'schema': 'p196-selected-five-held-pins-v1',
    'preparation_hold': True,
    'driver_sha256': sha(driver),
    'execution_status': 'NOT_EXECUTED_SOURCE_PREPARATION_ONLY',
    'coordination': {'numerical_owner': '/root/frontier_audit',
                     'source_owner': '/root/nonfull_b_math',
                     'existing_task': oldpins['task_id'],
                     'existing_fence': oldpins['claimed_fence'],
                     'original_fifo_paused_after_window': 10},
    'engine': {'path': str(original_driver), 'sha256': sha(original_driver)},
    'original_pins': {'path': str(original_pins), 'sha256': sha(original_pins)},
    'terminal_labels': {'path': str(O / 'terminal_labels.json'), 'sha256': sha(O / 'terminal_labels.json')},
    'intersection_receipt': {'path': str(intersection), 'sha256': sha(intersection)},
    'authoritative': {'database': str(OLD / 'result/backward_zero.sqlite3'),
                      'execution_lock': str(OLD / 'execution.lock'),
                      'initial_database_sha256': win['database_sha256'],
                      'initial_database_bytes': win['database_bytes'],
                      'initial_latest_sha256': sha(latest),
                      'initial_report_sha256': sha(window),
                      'initial_journal_sequence': win['journal_sequence'],
                      'initial_journal_head': win['journal_head'],
                      'frozen_window': 10,
                      'frozen_next_source': 24050, 'frozen_active_source': 24050,
                      'frozen_child_cursor': 0,
                      'frozen_nodes': win['counts']['nodes'],
                      'frozen_edges': win['counts']['edges']},
    'limits': oldpins['limits'],
    'node_edge_budget': 'Conservative sum of retained global rows plus selected rows; shared states may be counted twice.',
    'global_resume': 'Distinct cache-handoff schema. The old window-number snapshot wrapper must not be reused without explicit handoff review.',
    'verification': 'SOURCE_ONLY_PENDING_REVIEW_AND_EXECUTION'
}
write('pins.json', pins)
(O / 'discover_selected_five.additive.diff').write_text(''.join(difflib.unified_diff(
    [], driver.read_text().splitlines(keepends=True),
    fromfile='/dev/null', tofile='discover_selected_five.py')))
old_methods = {}
tree = ast.parse(original_driver.read_text())
search = next(n for n in tree.body if isinstance(n, ast.ClassDef) and n.name == 'Search')
for node in search.body:
    if isinstance(node, ast.FunctionDef) and node.name in {
            'component_table', 'query', 'ensure_query', 'advance_query', 'check', 'begin', 'commit'}:
        text = ast.get_source_segment(original_driver.read_text(), node)
        old_methods[node.name] = hashlib.sha256(text.encode()).hexdigest()
assert len(old_methods) == 7
newtree = ast.parse(driver.read_text())
borrow = next(n for n in newtree.body if isinstance(n, ast.FunctionDef) and n.name == 'borrow_cache')
cache_class = next(n for n in borrow.body if isinstance(n, ast.ClassDef))
assert [n.name for n in cache_class.body if isinstance(n, ast.FunctionDef)] == ['commit']
assert ast.unparse(cache_class.bases[0]) == 'engine.Search'
assert 'engine.Search.commit(self, kind, payload)' in ast.unparse(cache_class)
receipt = {
    'status': 'HELD_SOURCE_AST_AND_IDENTITY_PREFLIGHT_PASSED_NO_QUERY',
    'driver_sha256': sha(driver), 'pins_sha256': sha(O / 'pins.json'),
    'terminal_labels_sha256': sha(O / 'terminal_labels.json'),
    'original_engine_sha256': sha(original_driver),
    'original_unmodified_method_source_sha256': old_methods,
    'query_methods': 'Inherited unchanged; only commit adds an event allowlist and unchanged-FIFO assertion before and after the original commit method.',
    'original_constructor_seed_graph_run_called': False,
    'selected_graph_key': ['terminal_label', 'ports'],
    'terminal_labels': 5, 'clock': clock,
    'global_fifo_input': {'window': 10, 'active_source': 24050, 'child_cursor': 0,
                          'nodes': 163892, 'edges': 38624},
    'authoritative_database_opened': False,
    'physical_engine_imports': 0, 'physical_queries': 0,
    'native_processes': 0, 'rank_recomputations': 0,
    'no_original_source_pin_or_latest_changes': True,
    'original_engine_after_sha256': sha(original_driver),
    'original_pins_after_sha256': sha(original_pins),
    'original_latest_after_sha256': sha(latest),
    'pending': ['Independent source review', 'Root release', 'Numerical window',
                'Independent saved-data replay', 'Lean verification of any new certificate']
}
write('source_preflight.json', receipt)
print(json.dumps({'status': receipt['status'], 'driver_sha256': sha(driver),
                  'pins_sha256': sha(O / 'pins.json'),
                  'receipt_sha256': sha(O / 'source_preflight.json')}))
