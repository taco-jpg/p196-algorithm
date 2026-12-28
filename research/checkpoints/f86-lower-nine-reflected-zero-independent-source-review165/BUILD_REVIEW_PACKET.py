from pathlib import Path
import hashlib, json

BASE = Path(__file__).resolve().parent
PACKET = BASE / 'packet'
PACKET.mkdir(exist_ok=True)
inp = json.loads((BASE / 'REVIEW_INPUTS.json').read_text())
data = json.loads((BASE / 'INDEPENDENT_DATA.json').read_text())
bindings = json.loads((BASE / 'INDEPENDENT_BINDINGS.json').read_text())
assert data['passed'] == 278 and data['failed'] == 0

def fp(text):
    b = text.encode()
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(), 'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(), 'mode': '100644'}

files = {}
for path, body in inp['source_files'].items(): files['candidate/' + path] = body
for path, body in inp['parent_files'].items(): files['parent_checked/' + path] = body
for path, body in inp['parent_readback'].items(): files['parent_readback/' + path] = body
for path in ['REVIEW_INPUTS.json', 'INDEPENDENT_SOURCE_CHECKER.py', 'INDEPENDENT_DATA.json', 'INDEPENDENT_BINDINGS.json']:
    files[path] = (BASE / path).read_text()
files['CANDIDATE_WHOLE_READBACK.json'] = json.dumps(inp['source_authentication'], indent=2) + '\n'
assessment = [
 {'scope': 'reflected_step', 'finding': 'The complete helper is the already checked parent row_high statement and proof under the recorded variable/name substitution. The reflected index is W - (k + 1), and the symmetry projection is unchanged.'},
 {'scope': 'same_lower_nine_reflected_carry_one', 'finding': 'The induction fixes the same A/P/U/V/W/L witnesses and decreases the natural measure V-k. In a zero-reflected state, the checked reflected equation gives 0=(9+b)/10, so b=0. The checked successor terminal and matched branches each give b=1. Its continuing branch preserves lower mismatch, P-next=9 and low-P-after-next=0 at a strictly smaller measure. The original Admissible carry bound then turns nonzero into exactly one.'},
 {'scope': 'same_lower_nine_next_eighteen_impossible', 'finding': 'The same imported successor has terminal U-next=0, matched U-next=base<=8, or continuing lower mismatch. Only the continuing eighteen alternative could remain; its reflected carry zero contradicts the preceding theorem instantiated at the interior successor. No extra width or realizability premise is added.'},
 {'scope': 'actual51', 'finding': 'The complete checked parent is called with all 51 original arguments and retained as the first conjunct. The final parent projection supplies 38<V and the actual lower-38 alternatives under the existing seven guards. The matched alternative bounds U38 by eight; the continuing alternative supplies P38=9, lowP39=0 and LowerMismatch at38. The generic reflected-one theorem excludes its eighteen/zero-reflected alternative on these same witnesses.'},
 {'scope': 'literal audit', 'finding': 'Both generic audits expand LowerMismatch in their hypotheses and apply all20 arguments. The actual audit retains the exact complete33803-byte expanded parent conclusion, expands both newly used lower-mismatch guards, and applies all51 arguments using the unchanged13-definition expansion list. All three source and all three literal axiom queries remain present.'}
]
scope = {
 'schema': 1,
 'selected_candidate': inp['source_candidate'],
 'reviewer': '/root/uniform_gluing',
 'selected_author': '/root',
 'prior_involvement': inp['prior_authorship'],
 'reviewed_now': ['Complete new private helper and both generic proofs', 'Complete actual51 proof and its exact parent projection', 'Full source and expanded literal headers', 'Whole five-file candidate, raw commit, actual packet tree and exact addition boundary', 'Exact saved parent source/audit, checked report and readback identity joins'],
 'reused_without_rerun': ['Imported UpperTenLowerNineSuccessor mathematical proof and closed three-stage evidence', 'Prior source and native review suites'],
 'executions': {'current_independent_DATA': 1, 'author_checkers': 0, 'historical_suites': 0, 'Lean': 0, 'official_replay': 0, 'native_controller': 0, 'original_provider_requests': 0, 'decoder': 0},
 'qualification': 'This is a genuine independent source review of the selected new component, with imported-supplier authorship disclosed. It does not claim an independent recreation of the supplier proof or a native acceptance of the new source.'
}
files['REVIEW_SCOPE_AND_AUTHORSHIP.json'] = json.dumps(scope, indent=2) + '\n'
recipe = {'schema': 1, 'entrypoint': 'python3 INDEPENDENT_SOURCE_CHECKER.py', 'input': 'REVIEW_INPUTS.json', 'outputs': ['INDEPENDENT_DATA.json', 'INDEPENDENT_BINDINGS.json'], 'exact_executed_checker': fp(files['INDEPENDENT_SOURCE_CHECKER.py']), 'exact_input': fp(files['REVIEW_INPUTS.json']), 'current_execution': {'passed': 278, 'failed': 0}, 'qualification': 'Pure source parsing, byte identities and saved-evidence joins. No Lean, author builder, native runner or historical checker is imported or invoked.'}
files['INDEPENDENT_DATA_INPUT_RECIPE.json'] = json.dumps(recipe, indent=2) + '\n'
review = {
 'schema': 1, 'status': 'PASS_UNCOMPILED', 'candidate': inp['source_candidate'],
 'selected_source': bindings['source'], 'selected_audit': bindings['audit'],
 'reviewer': '/root/uniform_gluing', 'prior_involvement_disclosed': True,
 'authorship_disclosure': inp['prior_authorship'],
 'candidate_corrections_requested': 0,
 'complete_source_reading': True, 'complete_public_composition_reading': True,
 'complete_literal_interface_review': True,
 'public_interfaces': {'same_lower_nine_reflected_carry_one': 20, 'same_lower_nine_next_eighteen_impossible': 20, 'same_u26_nine_one_fourteen_lower_nine_eighteen_excluded': 51},
 'full_types_file': 'INDEPENDENT_BINDINGS.json',
 'same_actual_witnesses': ['A', 'P', 'U', 'V', 'W', 'L'],
 'complete_parent_conclusion_retained': True,
 'complete_expanded_parent_conclusion_retained': True,
 'parent_source_conclusion': json.loads(inp['source_files']['SOURCE_CONSTRUCTION.json'])['parent_conclusion'],
 'parent_literal_conclusion': json.loads(inp['source_files']['SOURCE_CONSTRUCTION.json'])['expanded_parent_conclusion'],
 'additional_public_premises': 0, 'new_public_premises': [],
 'new_result_guard_count': 7,
 'mathematical_assessment': assessment,
 'independent_DATA': {'passed': 278, 'failed': 0, 'report': fp(files['INDEPENDENT_DATA.json']), 'checker': fp(files['INDEPENDENT_SOURCE_CHECKER.py']), 'executions': 1, 'selector_corrections': []},
 'whole_candidate_authentication': {'files': 5, 'fresh_whole_reads': 5, 'exact_additions': 5, 'packet_tree': inp['source_candidate']['packet_tree'], 'raw_parent': 'e59adb3b486d6d0c71d40a537643394e834f7061', 'outside_changes': 0},
 'checked_parent_reuse': {'commit': '39098c5f440c4258a8d8d4550306384fbd0ecf0b', 'readback': 'e59adb3b486d6d0c71d40a537643394e834f7061', 'root': inp['parent_candidate']['root'], 'whole_saved_bodies_read': 7, 'source': fp(inp['parent_files']['source/UpperTenLowerNineSuccessor.lean']), 'audit': fp(inp['parent_files']['source/UpperTenLowerNineSuccessorAudit.lean']), 'saved_stage_count': 3, 'closed_session': 92032, 'native_reruns': 0},
 'compiled': False, 'new_object': None, 'native_acceptance': False, 'control_approval': False,
 'canonical_pool_admission': False, 'P196': 'UNDECIDED',
 'qualifications': [
  'All 278 predicates are source/DATA observations, not a Lean proof execution.',
  'The selected component remains uncompiled. Its checked parent is a separate exact dependency.',
  'The actual theorem has the same 51 binders as its parent. This packet does not itself compile a new original17 endpoint.',
  'Existing branch guards remain conclusions. No existence or realizability of the retained branches is asserted.',
  'The imported parent supplier was authored earlier by this reviewer. The selected new descent and actual wrapper were authored by Root.',
  'Earlier parent failures, unknown historical wrapper overhead and unestablished timeout cause remain preserved in the exact saved evidence.',
  'Earlier tool writes were aborted before dispatch by collaboration messages. No checker or native execution failed. The independent checker ran once with 278 passes.'
 ]
}
files['INDEPENDENT_SOURCE_REVIEW.json'] = json.dumps(review, indent=2) + '\n'
files['README.md'] = '# Lower-nine reflected-zero source review\n\nStatus: PASS_UNCOMPILED. The selected immutable candidate is 3d81569cc4230b6222d262c4f355fbb7cf22c4c2.\n\nThe finite descent keeps the same witnesses 和 decreases V-k. Its checked successor excludes terminal 和 matched exits under reflected zero; continuation strictly decreases the measure. The complete actual51 parent 和 its fully expanded literal conclusion remain first conjuncts. All 278 current independent source/DATA checks pass. No source correction is requested.\n\nImported-supplier authorship is disclosed in REVIEW_SCOPE_AND_AUTHORSHIP.json. No Lean, official replay, native controller, author checker, historical suite or original-provider operation was run. P196 remains UNDECIDED.\n'
files['BUILD_REVIEW_PACKET.py'] = Path(__file__).read_text()
for path, body in files.items():
    p = PACKET / path
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(body)
rows = [{'path': path, **fp(body)} for path, body in sorted(files.items())]
(BASE / 'PUBLICATION_BUNDLE.json').write_text(json.dumps({'files': files, 'rows': rows}, indent=2) + '\n')
print(json.dumps({'paths': len(rows), 'bytes': sum(r['bytes'] for r in rows), 'main': fp(files['INDEPENDENT_SOURCE_REVIEW.json']), 'bindings': fp(files['INDEPENDENT_BINDINGS.json'])}))
