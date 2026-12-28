"""Text/custody checks only. This does not certify or execute the Lean proof."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
PARENT = Path('/home/agent/uniform-upper-ten-small-phase-successor-0001')
MODULE = 'UpperTenLowerReturnInterior'
OLD_NAME = 'same_u26_nine_one_fourteen_upper_ten_small_phase_successor'
NAME = 'same_u26_nine_one_fourteen_upper_ten_lower_return_interior'

def bind(path):
    body = Path(path).read_bytes()
    return {'bytes': len(body), 'sha256': hashlib.sha256(body).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob '+str(len(body)).encode()+b'\0'+body).hexdigest(),
            'mode': '100644'}

def split(header):
    depth = 0
    for index, character in enumerate(header):
        depth += (character == '(')-(character == ')')
        if character == ':' and depth == 0:
            return header[:index], header[index+1:].strip()
    raise ValueError('Missing result delimiter')

records = []
def check(name, condition):
    records.append({'name': name, 'pass': bool(condition)})

source = (ROOT/(MODULE+'.lean')).read_text()
audit = (ROOT/(MODULE+'Audit.lean')).read_text()
interfaces = json.loads((ROOT/'PUBLIC_INTERFACES.json').read_text())
parent_interfaces = json.loads((PARENT/'PUBLIC_INTERFACES.json').read_text())
prior = parent_interfaces[OLD_NAME]
current = interfaces[NAME]
preserved = json.loads((ROOT/'PARENT_CONCLUSION_PRESERVATION.json').read_text())
added = (ROOT/'ADDED_CONCLUSION.lean.txt').read_text().strip()
old_pre, old_conclusion = split(prior['header'])
old_literal_pre, old_literal_conclusion = split(prior['literal_audit_header'])
new_pre, new_conclusion = split(current['header'])
new_literal_pre, new_literal_conclusion = split(current['literal_audit_header'])
check('exact_51_argument_names', current['argument_names'] == prior['argument_names'] and len(current['argument_names']) == 51)
check('exact_51_input_telescope', new_pre.replace(NAME, OLD_NAME, 1) == old_pre)
check('exact_literal_input_telescope', new_literal_pre.replace(NAME, OLD_NAME, 1) == old_literal_pre)
check('whole_parent_first_conjunct', new_conclusion == '('+old_conclusion+') ∧\n    '+added)
check('whole_expanded_parent_first_conjunct', new_literal_conclusion.startswith('('+old_literal_conclusion+') ∧\n    '))
check('zero_new_actual_hypotheses', preserved['new_actual_hypotheses'] == 0)
check('no_invented_parent_publication', preserved['parent_commit'] is None)
check('two_current_public_interfaces', list(interfaces) == ['same_eleven_two_forces_ten', NAME])
check('generic_fifteen_inputs', len(interfaces['same_eleven_two_forces_ten']['argument_names']) == 15)
check('exact_parent_import', source.startswith('import UpperTenSmallPhaseSuccessor\n'))
check('exact_parent_application', source.count(OLD_NAME+' '+' '.join(prior['argument_names'])) == 1)
check('same_parent_projection', '(previous.1.1.2 pTen qEleven uSixteen qTen).2.2 zero' in source)
check('no_admit_or_sorry', re.search(r'\b(?:sorry|admit|axiom)\b', source) is None)
check('same_width_derived_in_conclusion', '37 < V ∧' in added and '37 < V' not in new_pre)
check('terminal_case_removed_by_actual_future_join', 'noTwo qSixteen uEleven (by simpa only [Nat.reduceAdd] using uTwo)' in source)
check('zero_normal_base_excluded_from_same_join', 'have positive : 1 ≤ base' in source and 'have notTwo := noTwo qSixteen uEleven' in source)
check('future_classifier_reused', 'two_nongrowth_profile_adjacent (nextColumns q L) (L + 1)' in source)
check('exact_future_object_value', 'nextColumns q L (i + 1) = 8' in source)
check('generic_same_history_result', 'Q U L i = 10 := by' in source)
check('scalar_context_clears_large_parent_phase', 'have noTwo : Q U L 35 = 16 → U 36 = 11 → U 37 ≠ 2 := by\n    clear phase' in source)
for name, interface in interfaces.items():
    check('source_header.'+name, source.count(interface['header']+' := by') == 1)
    compact = 'example'+interface['header'][len('theorem '+name):]
    literal = 'example'+interface['literal_audit_header'][len('theorem '+name):]
    expected = 2 if compact == literal else 1
    check('compact_audit_header.'+name, audit.count(compact+' :=') == expected)
    check('literal_audit_header.'+name, audit.count(literal+' :=') == expected)
    check('two_complete_audit_applications.'+name,
          audit.count(name+' '+' '.join(interface['argument_names'])) == 2)
    check('one_axiom_query.'+name, audit.count('#print axioms '+name+'\n') == 1)
check('four_examples_two_queries', len(re.findall(r'^example\b', audit, re.M)) == 4 and len(re.findall(r'^#print axioms ', audit, re.M)) == 2)
expanded_names = ['Matched','LowerMismatch','UpperMismatch','FourteenNextValues','FourteenAncestorRows',
                  'FourteenFilteredRows','FourteenWrapRows','HighExitBad','UpperFiveRows',
                  'UpperFiveHighProfiles','EightMatchedPorts','UpperTenNextValues','ElevenZeroProfiles']
check('fully_expanded_public_literal_type', all(re.search(r'\b'+name+r'\b', current['literal_audit_header']) is None for name in expanded_names))
check('native_driver_requires_parent_audit_pass', "['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'" in (ROOT/'verify_three_stages.py').read_text())
check('no_current_compiled_object', not (ROOT/(MODULE+'.olean')).exists())
check('no_current_native_report', not (ROOT/'LEAN_VERIFICATION.json').exists())
parent_status = json.loads((PARENT/'CURRENT_STATUS.json').read_text())
check('parent_audit_remains_unresolved', parent_status['full_literal_audit_pass'] is False)
deps = json.loads((ROOT/'INPUT_OBJECT_BINDINGS.json').read_text())
old_deps = json.loads((PARENT/'INPUT_OBJECT_BINDINGS.json').read_text())
expected = dict(old_deps)
expected[str(PARENT/'UpperTenSmallPhaseSuccessor.olean')] = bind(PARENT/'UpperTenSmallPhaseSuccessor.olean')['sha256']
check('exact_dependency_extension', deps == expected and len(deps) == 58)
for path, digest in deps.items():
    check('pinned_object.'+path, bind(path)['sha256'] == digest)

report = {
    'schema': 1, 'status': 'PASS_PREPARED_SOURCE_TEXT_AND_CUSTODY_ONLY' if all(r['pass'] for r in records) else 'FAILED',
    'source': bind(ROOT/(MODULE+'.lean')), 'audit': bind(ROOT/(MODULE+'Audit.lean')),
    'parent_source': bind(PARENT/'UpperTenSmallPhaseSuccessor.lean'),
    'parent_object': bind(PARENT/'UpperTenSmallPhaseSuccessor.olean'),
    'parent_current_status': bind(PARENT/'CURRENT_STATUS.json'),
    'checker': bind(__file__), 'checks': records,
    'passed': sum(r['pass'] for r in records), 'failed': sum(not r['pass'] for r in records),
    'native_launches': 0, 'proof_acceptance': False,
    'qualification': 'These are exact text and saved-byte checks. Both new proofs remain uncompiled. The parent component compiled and replayed, but its required literal audit remains unresolved. No mathematical result or global admission is inferred.'
}
out = ROOT/'PREPARED_STRUCTURE_REPORT.json'
assert not out.exists()
out.write_text(json.dumps(report, indent=2)+'\n')
print(json.dumps({'status': report['status'], 'passed': report['passed'], 'failed': report['failed'],
                  'failures': [r['name'] for r in records if not r['pass']],
                  'source': report['source'], 'audit': report['audit'], 'native_launches': 0}))
