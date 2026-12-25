"""Source-only audit alpha-renaming for the actual strict-linter failure.

This script reads preserved evidence and text. It never invokes Lean, an
official checker, a mathematical query, or a Git operation.
"""
from pathlib import Path
import difflib
import hashlib
import json
import re

BASE = Path('/workspace/scratch/4b38b451f007')
ROOT = Path(__file__).resolve().parent
EVIDENCE = BASE/'nonfull_b_fourteenth_provenance_run51691883935/evidence'
PACKET = EVIDENCE/'frozen_packet'

def digest(data):
    return hashlib.sha256(data).hexdigest()

def write_once(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    if isinstance(data, str):
        data = data.encode()
    if path.exists():
        assert path.read_bytes() == data, path
    else:
        path.write_bytes(data)

def dump(path, obj):
    write_once(path, json.dumps(obj, indent=2)+'\n')

def scan_audit(path):
    text = path.read_text()
    risks = []
    examples = list(re.finditer(
        r'(?m)^example\b[\s\S]*?(?=^example\b|^#print|^end\b|\Z)', text))
    for block in examples:
        body = block.group()
        seen = set()
        for binder in re.finditer(
                r'\(\s*([A-Za-z_][A-Za-z_0-9]*(?:\s+[A-Za-z_][A-Za-z_0-9]*)*)\s*:', body):
            for name in binder.group(1).split():
                if name.startswith('_') or name in seen:
                    continue
                seen.add(name)
                if len(re.findall(r'\b'+re.escape(name)+r'\b', body)) == 1:
                    risks.append({'name': name,
                        'line': text[:block.start()+binder.start()].count('\n')+1})
    return {'path': str(path), 'sha256': digest(path.read_bytes()),
        'examples': len(examples), 'same_unused_named_binder_candidates': risks}

raw_receipt = (EVIDENCE/'receipt.json').read_bytes()
receipt = json.loads(raw_receipt)
raw_pins = (EVIDENCE/'pins.json').read_bytes()
pins = json.loads(raw_pins)
log_path = EVIDENCE/'logs/00_P196Research13.BDeltaOneFourteenthProfiles_imported_audit.log'
log = log_path.read_bytes()
assert receipt['workflow_run'] == '51691883935'
assert receipt['status'] == 'FAILED'
assert [s['exit'] for s in receipt['steps']] == [0, 0, 1]
assert digest(log) == '5c37ae24bb12d6fb7f19b315d142cf4711f59ba99d39a6ff7e27ca19c66b51b1'
for name in ['ha', 'hL', 'hp']:
    assert f'error: unused variable `{name}`' in log.decode()

write_once(ROOT/'original_failure/receipt.json', raw_receipt)
write_once(ROOT/'original_failure/imported_audit.log', log)

before = []
for module in pins['modules']:
    source = PACKET/module['source_file']
    audit = PACKET/module['audit_file']
    assert digest(source.read_bytes()) == module['source_sha256']
    assert digest(audit.read_bytes()) == module['audit_sha256']
    row = scan_audit(audit)
    row.update({'module': module['module'],
        'proof_source_sha256': module['source_sha256'],
        'audited_endpoints': module['audited_endpoints']})
    before.append(row)
assert len(before) == 21 and sum(r['examples'] for r in before) == 43

changes = []
for short, names, status in [
    ('BDeltaOneFourteenthProfiles', ['ha','hL','hp'], 'OBSERVED_FAILURE_REPAIR'),
    ('BDeltaOneFourteenthClock', ['ht','hcan','hp'], 'PREVENTIVE_SAME_PATTERN_REPAIR')]:
    module = next(m for m in pins['modules'] if m['module'] == 'P196Research13.'+short)
    path = PACKET/module['audit_file']
    old = path.read_text()
    new = old
    for name in names:
        assert len(re.findall(r'\b'+name+r'\b', old)) == 1
        new, count = re.subn(r'(?<=\()'+name+r'(?=\s*:)', '_'+name, new)
        assert count == 1
    restored = new
    for name in names:
        restored = re.sub(r'(?<=\()_'+name+r'(?=\s*:)', name, restored)
    assert restored == old
    assert 'set_option linter.unusedVariables false' not in new
    name = path.name
    write_once(ROOT/'original'/name, old)
    write_once(ROOT/'repaired'/name, new)
    write_once(ROOT/'unchanged_sources'/Path(module['source_file']).name,
        (PACKET/module['source_file']).read_bytes())
    diff = ''.join(difflib.unified_diff(old.splitlines(keepends=True),
        new.splitlines(keepends=True), fromfile='original/'+name, tofile='repaired/'+name))
    write_once(ROOT/'diffs'/(short+'.diff'), diff)
    assert not scan_audit(ROOT/'repaired'/name)['same_unused_named_binder_candidates']
    changes.append({'module': module['module'], 'status': status,
        'old_audit_sha256': digest(old.encode()), 'new_audit_sha256': digest(new.encode()),
        'old_audit_bytes': len(old.encode()), 'new_audit_bytes': len(new.encode()),
        'renamed_binders': {n:'_'+n for n in names},
        'proof_source_sha256_unchanged': module['source_sha256'],
        'full_types_alpha_equivalent': True, 'proof_term_unchanged': True,
        'print_axioms_commands_unchanged': True,
        'repaired_path': str(ROOT/'repaired'/name), 'native_status': 'PENDING'})

affected = {r['module'] for r in before if r['same_unused_named_binder_candidates']}
assert affected == {r['module'] for r in changes}

pending_paths = [
    'p196_later_start_potentials/BOriginalFrom100WidthBounds.ImportedAudit.lean.txt',
    'p196_original_time113/BOriginalTime113.ImportedAudit.lean.txt',
    'p196_from100_fourteenth_window/BOriginalFrom100FourteenthWindow.ImportedAudit.lean.txt',
    'p196_fourteenth_complementary_rejection/BFourteenthComplementaryRejectedPrefixDefs.ImportedAudit.lean.txt',
    'p196_fourteenth_complementary_rejection/BFourteenthComplementaryRejectedPrefixActual.ImportedAudit.lean.txt',
    'p196_fourteenth_complementary_rejection/BDeltaOneFourteenthGrowthRefined.ImportedAudit.lean.txt',
    'p196_fourteenth_fixed_word_inverse/BFourteenthFixedWordQuerySpec.ImportedAudit.lean.txt',
    'p196_fourteenth_fixed_word_inverse/BFourteenthFixedWordControl.ImportedAudit.lean.txt',
    'p196_thirteenth_center_control/BThirteenthCenterControl.ImportedAudit.lean.txt']
pending = [scan_audit(BASE/path) for path in pending_paths]
assert not any(r['same_unused_named_binder_candidates'] for r in pending)

for module in pins['modules']:
    assert digest((PACKET/module['source_file']).read_bytes()) == module['source_sha256']
    assert digest((PACKET/module['audit_file']).read_bytes()) == module['audit_sha256']

result = {
    'status': 'SOURCE_ONLY_ALPHA_REPAIR_COMPLETE_NATIVE_PENDING',
    'original_run': receipt['workflow_run'], 'original_commit': receipt['workflow_commit'],
    'original_aggregate_status': 'FAILED',
    'original_receipt_sha256': digest(raw_receipt), 'original_pins_sha256': digest(raw_pins),
    'original_audit_log_sha256': digest(log),
    'original_native_exits': [0,0,1],
    'original_module_not_fully_accepted': True,
    'original_partial_object_sha256': receipt['modules'][0]['object_sha256_after_replay'],
    'new_compile_or_replay_required_for_unchanged_Profiles_object': False,
    'missing_stage_for_Profiles': 'Corrected complete-type imported audit only',
    'fixed_scope_modules': 21, 'fixed_scope_endpoints': 43,
    'changed_audits': changes, 'all_21_original_proof_sources_unchanged': True,
    'all_21_original_audits_preserved': True, 'original_audit_scan': before,
    'newer_pending_audits_scanned_read_only': pending,
    'scan_scope': 'Named parenthesized binders inside complete example declarations; lexical singleton occurrences identify the observed strict-unused-variable pattern. This is a source inspection, not a Lean linter execution or a claim that every possible later diagnostic is excluded.',
    'mathematical_effect': 'None. Six proof-variable binder labels receive leading underscores. Domains, quantifier order, conclusions, theorem references, arguments, imports and #print axioms commands are unchanged. Binder alpha-renaming preserves complete theorem types.',
    'native_processes': 0, 'proof_source_mutations': 0, 'ref_mutations': 0,
    'workflow_changes': 0, 'new_query_or_graph_evaluations': 0}
dump(ROOT/'repair_receipt.json', result)
print(json.dumps({'status': result['status'], 'changed_audits': changes,
    'fixed_audit_scan': [len(before),sum(r['examples'] for r in before)],
    'newer_audit_scan': [len(pending),sum(r['examples'] for r in pending)],
    'receipt_sha256': digest((ROOT/'repair_receipt.json').read_bytes()),
    'native_processes': 0}, indent=2))
