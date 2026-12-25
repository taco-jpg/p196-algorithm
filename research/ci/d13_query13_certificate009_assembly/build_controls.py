#!/usr/bin/env python3
"""Prepare inert controls from exact accepted metadata; never import or run them."""
from pathlib import Path
import ast, hashlib, json, shutil

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / 'certificate009_leaf136'
PKG = 'research/ci/d13_query13_certificate009_assembly'
SLUG = 'd13-query13-certificate009-assembly'
BRANCH = 'research/' + SLUG + '-ci'
MODULE = 'P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009'
META = json.loads((HERE / 'COPY_PLAN_HEADER.json').read_text())
IDENTITIES = json.loads((HERE / 'INPUT_IDENTITIES.json').read_text())
CTX = json.loads((HERE / 'CONTEXT534.json').read_text())
GROUPS = json.loads((HERE / 'GROUPS14.json').read_text())

def raw(value):
    return json.dumps(value, ensure_ascii=False, indent=2) + '\n'

def ident(text):
    b = text.encode()
    return {'blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(),
            'sha256': hashlib.sha256(b).hexdigest(), 'bytes': len(b)}

def save(name, text):
    p = HERE / name
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(text)
    return ident(text)

cp = dict(META['header'])
ordered = {}
for k, v in cp.items():
    if k == 'counts':
        ordered['groups'] = [
            {'leaf': r['leaf'], 'group_pin': {'path': PKG + '/accepted/leaf' + str(r['leaf']) + '/COPY_GROUP.json', **r['identity']},
             'group': r['group']} for r in GROUPS]
        ordered['added_order'] = [m for r in GROUPS for m in r['group']['modules']]
    ordered[k] = v
assert ident(raw(ordered)) == META['identity'], 'Copy-plan reconstruction must be exact metadata'
save('COPY_PLAN.json', raw(ordered))

source = (HERE / 'Certificate009.lean').read_text()
audit = (HERE / 'Certificate009.audit.txt').read_text()
assert ident(source) == META['source'] and ident(audit) == META['audit']
endpoints = audit.strip().splitlines()
assert len(endpoints) == 16
save('sources/' + MODULE.replace('.', '/') + '.lean', source)
save('audits/Certificate009.txt', audit)

delta = {'schema': 'p196-whole009-exact-control-successor-delta-v1',
         'status': 'PREPARED_SOURCE_ONLY_NO_INVOCATION', 'baseline': {}, 'successor': {}, 'files': {}}

def begin(name):
    text = (BASE / name).read_text()
    save('baseline_' + name, text)
    delta['baseline'][name] = ident(text)
    return text, []

def replace(text, edits, old, new, count=1):
    assert text.count(old) == count, (old[:120], text.count(old), count)
    edits.append({'old': old, 'new': new, 'count': count})
    return text.replace(old, new)

def finish(name, output, before, edits):
    x = before
    for e in edits:
        assert x.count(e['old']) == e['count']
        x = x.replace(e['old'], e['new'])
    assert x == output
    for e in reversed(edits):
        assert x.count(e['new']) == e['count'], ('ambiguous inverse', name, e['new'][:100])
        x = x.replace(e['new'], e['old'])
    assert x == before
    delta['files'][name] = edits
    delta['successor'][name] = save(name, output)

# The outer copy layer receives the entire original Leaf136 caller unchanged.
# Its original seventeen source slots now belong to already accepted Leaf136.
# No accepted target enters the new gate target list.
old, edits = begin('restore_accepted296.py')
s = old
s = replace(s, edits,
    '"""Copy-only296 pairs: unchanged279 restoration plus the seventeen original Leaf135 pairs; seventeen new Leaf136 sources."""',
    '"""Copy-only534 accepted pairs: exact296 delegate, fourteen original leaf groups, one new whole assembler."""')
s = replace(s, edits, "CONTEXT_SHA = '14418efb69d99bc6106084e340b5197e731ec0c61f70b642f0ed1d817772704d'",
    "CONTEXT_SHA = '" + IDENTITIES['context']['sha256'] + "'")
s = replace(s, edits, "BASE279_SHA = 'c39e36415f43ddde9aeaab1332cb06ccc2211eb946d9bd582b86b259d68e493a'",
    "BASE296_SHA = '14418efb69d99bc6106084e340b5197e731ec0c61f70b642f0ed1d817772704d'")
s = replace(s, edits, "BASE_HELPER_SHA = '7aa4eb509c591ba3463ee633f08b2ec4167e1279fc1acff572ed7e618d483915'",
    "BASE_HELPER_SHA = '45db838e041c657ffeebd05882e863e44f93dcf6be6b5ebdf233654e813eccaa'")
start = s.index('ADDED_ORDER = [')
end = s.index('\nADDED = set(ADDED_ORDER)', start)
s = replace(s, edits, s[start:end], 'ADDED_ORDER = ' + json.dumps(ordered['added_order'], indent=2))
start = s.index('    context_raw = public(')
end = s.index('    publisher_raw = public(', start)
old_prefix = s[start:end]
new_prefix = '''    context_raw = public(c['accepted_context'])
    base296_raw = public(c['base296_context'])
    assert digest(context_raw) == CONTEXT_SHA
    assert digest(base296_raw) == BASE296_SHA
    ctx, base296 = json.loads(context_raw), json.loads(base296_raw)
    assert ctx['modules'] == c['modules'] and len(ctx['modules']) == 534
    assert len(ctx['files']) == 1248
    assert len(base296['modules']) == 296 and len(base296['files']) == 772
    assert set(ctx['modules']) == set(base296['modules']) | ADDED
    for module, row in base296['modules'].items():
        assert ctx['modules'][module] == row
    for name, pin in base296['files'].items():
        assert ctx['files'][name] == pin
    assert ctx['runtime'] == base296['runtime']
    assert ctx['runtime']['compiler_sha256'] == c['expected_compiler_sha256']
    assert ctx['runtime']['checker_sha256'] == c['expected_checker_sha256']
    assert ctx['runtime']['checker_commit'] == c['checker_source_commit']
    expected_accepted = dict(base296['files'])
    for module in ADDED_ORDER:
        row = ctx['modules'][module]
        assert row['new_compilation'] is False
        for kind in ('source', 'object'):
            assert row[kind] not in expected_accepted
            pin = ctx['files'][row[kind]]
            assert pin == {'sha256': row[kind + '_sha256'], 'bytes': row[kind + '_bytes']}
            expected_accepted[row[kind]] = pin
    assert expected_accepted == ctx['files']

    # Delegate the exact original Leaf136 caller, without any metadata rewrite.
    # Its seventeen accepted source slots are copied before their objects below.
    assert c['target_order'] == ['P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009']
    assert set(c['targets']) == set(c['target_order'])
    assert not set(c['targets']) & set(ctx['modules'])
    copy_plan = json.loads(public(c['copy_plan']))
    assert copy_plan['accepted_context']['sha256'] == CONTEXT_SHA
    assert copy_plan['base_context']['sha256'] == BASE296_SHA
    assert copy_plan['added_order'] == ADDED_ORDER
    groups = copy_plan['groups']
    assert len(groups) == 14
    for leaf, entry in zip(range(136, 150), groups):
        assert entry['leaf'] == leaf
        group = entry['group']
        assert json.loads(public(entry['group_pin'])) == group
        expected = ['P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row' + str(i)
                    for i in range(16 * leaf, 16 * leaf + 16)]
        expected.append('P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Leaf' + str(leaf))
        assert group['modules'] == expected
        assert group['original_dependency_count'] == 296
        assert group['original_master_status'] == 'passed'
    original_caller_raw = public(c['base296_original_caller'])
    assert c['base296_original_caller'] == copy_plan['base296_caller']
    old_plan = json.loads(original_caller_raw)
    assert old_plan['accepted_context'] == c['base296_context']
    assert old_plan['modules'] == base296['modules']
    assert old_plan['restoration_helper'] == c['base296_restoration_helper'] == copy_plan['base296_helper']
    assert old_plan['verified_dependency_count'] == 296
    assert old_plan['target_order'] == groups[0]['group']['modules']
    assert len(old_plan['target_order']) == len(old_plan['targets']) == 17
    for module in old_plan['target_order']:
        assert pair_tuple(old_plan['targets'][module])[:1] == pair_tuple(ctx['modules'][module])[:1]
        assert old_plan['targets'][module]['imports'] == ctx['modules'][module]['imports']
    for name, pin in old_plan['public_files'].items():
        assert c['public_files'][name] == pin
    old_helper_raw = public(c['base296_restoration_helper'])
    assert digest(old_helper_raw) == BASE_HELPER_SHA
    original = runpy.run_path(str(repo / c['base296_restoration_helper']['path']),
                              run_name='unchanged_accepted296_original_leaf136_source_staging')
    payload, archive_path, recovery296, base_unchanged = original['restore'](
        old_plan, repo, out, download, sha)
    assert recovery296['status'] == 'EXACT_296_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS'
    base_recovery = recovery296['base279_recovery']['base278_recovery']['base261_recovery']['base248_recovery']['base246_recovery']['base245_recovery']['base241_recovery']['base188_recovery']['base148_recovery']
'''
# Target specifications have no object hash until compilation; compare only their source/import fields.
new_prefix = new_prefix.replace("        assert pair_tuple(old_plan['targets'][module])[:1] == pair_tuple(ctx['modules'][module])[:1]",
    "        assert old_plan['targets'][module]['source_sha256'] == ctx['modules'][module]['source_sha256']")
s = replace(s, edits, old_prefix, new_prefix)
s = replace(s, edits, "    for group in [c['accepted_leaf135_group']]:\n        label = group['label']",
    "    for entry in groups:\n        group = entry['group']\n        label = group['label']")
s = replace(s, edits, "        assert master['completed_targets'] == ADDED_ORDER", "        assert master['completed_targets'] == group['modules']")
s = replace(s, edits, "        assert pins['target_order'] == c['historical_leaf135_target_order']", "        assert pins['target_order'] == group['modules']")
s = replace(s, edits,
    '    # All seventeen new sources were staged once by the unchanged279 delegate.\n    # Every one of the296 accepted source/object pairs is an original copy.\n    expected_files = dict(ctx[\'files\'])',
    '''    # Stage only the one unaccepted compatibility source after all original copies.
    for module in c['target_order']:
        row = c['targets'][module]
        source = public({'path': row['public_source_path'], 'sha256': row['source_sha256'], 'bytes': row['source_bytes']})
        assert re.findall(r'^\\s*import\\s+([A-Za-z0-9_.]+)\\s*$', source.decode(), re.M) == row['imports']
        put(payload, row['source'], source)
    expected_files = dict(ctx['files'])''')
s = replace(s, edits, "    assert expected_files == c['files'] and len(expected_files) == 789", "    assert expected_files == c['files'] and len(expected_files) == 1249")
s = replace(s, edits, "        'status': 'EXACT_296_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS',\n        'base279_recovery': recovery279,", "        'status': 'EXACT_534_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS',\n        'base296_recovery': recovery296,")
s = replace(s, edits, "        'base279_context_sha256': digest(base279_raw),\n        'copied_original_pairs': 279,", "        'base296_context_sha256': digest(base296_raw),\n        'copied_original_pairs': 296,")
s = replace(s, edits, "    (out / 'accepted296-recovery.json').write_text", "    (out / 'accepted534-recovery.json').write_text")
# Keep the historical delta key tied to its exact baseline filename; publish under the new helper name.
finish('restore_accepted296.py', s, old, edits)
(HERE / 'restore_accepted296.py').rename(HERE / 'restore_accepted534.py')
delta['successor']['restore_accepted534.py'] = delta['successor'].pop('restore_accepted296.py')

old, edits = begin('gate.py')
s = old
s = replace(s, edits, '"""Only the sixteen original Leaf136 rows and their assembler; all296 accepted dependencies are copied only."""',
    '"""Only the preserved whole Certificate009 assembler; all534 accepted dependencies are copied only."""')
s = replace(s, edits, "DIR = REPO / 'research/ci/d13_query13_certificate009_leaf136'", "DIR = REPO / '" + PKG + "'")
s = replace(s, edits, "CONTEXT_SHA = '14418efb69d99bc6106084e340b5197e731ec0c61f70b642f0ed1d817772704d'", "CONTEXT_SHA = '" + IDENTITIES['context']['sha256'] + "'")
start = s.index('TARGET_SOURCE_PINS = ')
end = s.index('\ndef sha(', start)
new_tables = 'TARGET_SOURCE_PINS = ' + json.dumps({MODULE: META['source']['sha256']}, indent=2) + '\n'
new_tables += 'TARGET_ENDPOINTS = ' + json.dumps({MODULE: endpoints}, indent=2) + '\n'
new_tables += 'LANE_TARGETS = ' + json.dumps({'coverage': [MODULE]}, indent=2) + '\n'
s = replace(s, edits, s[start:end], new_tables)
s = replace(s, edits, "len(c['modules']) == c['verified_dependency_count'] == 296", "len(c['modules']) == c['verified_dependency_count'] == 534")
s = replace(s, edits, "('d13-query13-certificate009-leaf136-' + lane)", "('" + SLUG + "-' + lane)")
s = replace(s, edits, "run_name='copy_only_accepted296'", "run_name='copy_only_accepted534'")
s = replace(s, edits, 'accepted296_recovery=recovery,', 'accepted534_recovery=recovery,')
s = replace(s, edits, "'verified_dependency_count': 296,", "'verified_dependency_count': 534,")
finish('gate.py', s, old, edits)

old, edits = begin('make_report.py')
s = old
s = replace(s, edits, "('d13-query13-certificate009-leaf136-' + lane)", "('" + SLUG + "-' + lane)")
s = replace(s, edits, "'reports/research/Query13Certificate009Leaf136/'", "'reports/research/Query13Certificate009Assembly/'")
s = replace(s, edits, "'research/ci/d13_query13_certificate009_leaf136'", "'" + PKG + "'")
s = replace(s, edits, "'accepted296-recovery.json', 'legacy-five-recovery.json'", "'accepted296-recovery.json', 'accepted534-recovery.json', 'legacy-five-recovery.json'")
finish('make_report.py', s, old, edits)

old, edits = begin('publish_lane.py')
s = old
s = replace(s, edits, "'research/d13-query13-certificate009-leaf136-ci'", "'" + BRANCH + "'")
s = replace(s, edits, "'reports/research/Query13Certificate009Leaf136/'", "'reports/research/Query13Certificate009Assembly/'")
s = replace(s, edits, "'Record actual Certificate009 Leaf136 cohort '", "'Record actual whole Certificate009 assembler '")
s = replace(s, edits, "('d13-query13-certificate009-leaf136-' + lane)", "('" + SLUG + "-' + lane)")
finish('publish_lane.py', s, old, edits)

# No helper imports or runtime calls: only Python AST and text identities are inspected.
for name in ['restore_accepted534.py', 'gate.py', 'make_report.py', 'publish_lane.py']:
    ast.parse((HERE / name).read_text(), filename=name)
old_tree = ast.parse((BASE / 'gate.py').read_text())
new_tree = ast.parse((HERE / 'gate.py').read_text())
proof_names = ['sha', 'utc', 'atomic', 'query', 'imports', 'run', 'audit_axioms', 'download_pinned_artifact', 'verify_input_files', 'run_targets']
for name in proof_names:
    before = next(n for n in old_tree.body if isinstance(n, ast.FunctionDef) and n.name == name)
    after = next(n for n in new_tree.body if isinstance(n, ast.FunctionDef) and n.name == name)
    assert ast.get_source_segment((BASE / 'gate.py').read_text(), before) == ast.get_source_segment((HERE / 'gate.py').read_text(), after)
delta['ten_proof_functions_exact'] = proof_names
delta['compiler_calls'] = 0
delta['helper_calls'] = 0
delta['query_calls'] = 0
save('CONTROLLER_DELTA.json', raw(delta))

workflow = (BASE / 'workflow.yml').read_text()
workflow = workflow.replace('d13-query13-certificate009-leaf136', SLUG)
workflow = workflow.replace('d13_query13_certificate009_leaf136', 'd13_query13_certificate009_assembly')
workflow = workflow.replace('Verify only the sixteen Leaf136 rows and their assembler', 'Verify only the whole Certificate009 assembler')
workflow = workflow.replace('ddc695964a7e76175d795d6dd714652ebe3bb2e46fc3252a4b92bb9fcef10969', '__FINAL_CALLER_SHA256__')
workflow = workflow.replace('fd4a1a8cacd23c2350756e436a60a095999b1a52eaf9a49e2cd03a0d998e35a2', ident((HERE / 'make_report.py').read_text())['sha256'])
workflow = workflow.replace('967d959293c4c711160718bef5b11e790427687d4332e415f16f9e97f00778cf', ident((HERE / 'publish_lane.py').read_text())['sha256'])
workflow = workflow.replace('37715aef86667ec8665a96215ee8d8609ee11e6a11f15b754e59338590b99178', ident((HERE / 'CONTROLLER_DELTA.json').read_text())['sha256'])
save('workflow.template.yml', workflow)
save('BASELINE_IDENTITIES.json', raw(json.loads((BASE / 'RUNTIME_INDEX.json').read_text())))
print(json.dumps({'status': 'INERT_CONTROLS_PREPARED', 'files': delta['successor'], 'delta': ident(raw(delta)), 'context': IDENTITIES['context'],
                  'targets': 1, 'audits': 16, 'accepted_modules': 534, 'accepted_files': 1248, 'total_inputs': 1249,
                  'project_import_closure': 465, 'new_source_bytes': META['source']['bytes'], 'helper_calls': 0, 'proof_calls': 0}))
