from pathlib import Path
import ast
import hashlib
import importlib.util
import json
import re

ROOT = Path(__file__).resolve().parent
BASE = ROOT.parent
PARENT_DIR = BASE / 'after_first_four_next'
GAP_DIR = BASE / 'after_four_center_gap_r2'
CORE_DIR = BASE / 'after_first_four_phase5_center'
PARENT_MOD = 'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineAfterFirstFourContinuation'
PARENT_NAME = 'actual196_q_sixteen_five_nine_after_first_four_continuation'
GAP_MOD = 'P196.Direct196Nongrowth.ElevenSixFourteenAfterFirstFourCenterGap'
CORE_MOD = 'P196.Direct196Nongrowth.ElevenSixFourteenAfterFourPhaseFiveCCenterCore'
MOD = 'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNinePhaseFiveCCenterGap'
NAME = 'actual196_q_sixteen_five_nine_phase_five_c_center_gap'
ENDPOINT = MOD + '.' + NAME
SOURCE_NAME = 'ElevenSixFourteenQSixteenFiveNinePhaseFiveCCenterGap.lean.txt'


def pin(raw):
    b = raw.encode('utf-8') if isinstance(raw, str) else raw
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}


def dump(name, value):
    (ROOT / name).write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n')


parent = (PARENT_DIR / 'ElevenSixFourteenQSixteenFiveNineAfterFirstFourContinuation.lean.txt').read_text()
parent_meta_raw = (PARENT_DIR / 'ENDPOINTS.json').read_text()
parent_meta = json.loads(parent_meta_raw)
parent_con_raw = (PARENT_DIR / 'CONSTRUCTION.json').read_text()
parent_con = json.loads(parent_con_raw)
parent_review = (BASE / 'after_first_four_next_review/support_full_source_review.json').read_text()
gap = (GAP_DIR / 'ElevenSixFourteenAfterFirstFourCenterGap.lean.txt').read_text()
gap_meta = (GAP_DIR / 'ENDPOINTS.json').read_text()
gap_audit = (GAP_DIR / 'ImportedAudit.lean.txt').read_text()
gap_review = (GAP_DIR / 'support_source_review.json').read_text()
core = (CORE_DIR / 'ElevenSixFourteenAfterFourPhaseFiveCCenterCore.lean.txt').read_text()
core_meta = (CORE_DIR / 'ENDPOINTS.json').read_text()
core_audit = (CORE_DIR / 'ImportedAudit.lean.txt').read_text()
core_note = (CORE_DIR / 'MATHEMATICAL_NOTE.md').read_text()
core_review = (BASE / 'verification_route/phase_five_c_center/verification_source_review.json').read_text()
assert pin(parent)['sha256'] == 'e7d30959ce87cfb38ee48d30a737dcb4191c4039dfa7cec6699f75976df558c1'
assert pin(parent_review)['sha256'] == '8f9c1ef56f1d72af40497347af5a3d821245e9c09eb44a8b50c1d25356211ed7'
assert pin(gap)['sha256'] == '9f027f1cd60673936055951adf4c278dacaeec7c77b79d9e4d36144b8b29c619'
assert pin(gap_audit)['sha256'] == '349f0e24f844dd06336072386d84744cbcd14718a6aa3fa2b171f1f702fd7f58'
assert pin(core)['sha256'] == 'e341e31ddaed21c9c43d26a593b111c66282698ffc3a33633494e77b850fd14c'
assert pin(core_audit)['sha256'] == 'eea2179c072c2c0f4a67fc41c9497486b03500fc527a19eb95ca1d64bbd0395d'
assert pin(core_review)['sha256'] == '6ab8a72aa23d39995cde4c12f9d723fb4d1585a390bb9ced95bcba99c4bf7bb0'

parent_decl = parent.split('theorem ' + PARENT_NAME + '\n', 1)[1].split(' := by\n', 1)[0]
premises, parent_goal = parent_decl.split(' :\n', 1)
audit_decl = parent_meta['type_examples'][0].removeprefix('example\n').split(' := by\n', 1)[0]
audit_premises, expanded_parent_goal = audit_decl.split(' :\n', 1)
assert premises == audit_premises
new_piece = '        (Q (x+1)=9 → u (x+1)=8 → alternatingPhase 4 r=5 → x+2<A/2)'
added = parent_con['added_conclusion'].rstrip() + ' ∧\n' + new_piece
expanded_added = parent_con['expanded_added_conclusion'].rstrip() + ' ∧\n' + new_piece
goal = '    (\n' + parent_goal + '\n    ) ∧ (\n' + added + '\n    )'
expanded_goal = '    (\n' + expanded_parent_goal + '\n    ) ∧ (\n' + expanded_added + '\n    )'

imports = [PARENT_MOD, GAP_MOD, CORE_MOD]
opens = '''open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection
open P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun
open P196.Direct196Nongrowth.ElevenSixFourteenUniformFirstFourTransition
open P196.Direct196Nongrowth.ElevenSixFourteenAfterFirstFour
open P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineAfterFirstFourContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
'''
header = ''.join('import ' + m + '\n' for m in imports) + '''
/-! A conditional second center gap for the exact phase-five C arm.
The whole actual continuation and its selected witnesses are retained. The new
inequality uses only existing SAME-row profiles and the inherited final small row. -/
namespace ''' + MOD + '\n' + opens + '\n'
copied = (PARENT_DIR / 'COPIED_CANONICAL_HELPERS.lean.txt').read_text()
index_helpers = (ROOT / 'INDEX_HELPERS.lean.txt').read_text()
proof = (ROOT / 'PUBLIC_PROOF.lean.txt').read_text()
public_header = 'theorem ' + NAME + '\n' + premises + ' :\n' + goal + ' := by\n'
trailer = '\n#print axioms ' + NAME + '\n\nend ' + MOD + '\n'
sections = [header, copied, index_helpers, '\n', public_header, proof, trailer]
source = ''.join(sections)
audit_header = 'import ' + MOD + '\n' + opens + '\n'
example = 'example\n' + premises + ' :\n' + expanded_goal + ' := by\n  exact ' + ENDPOINT + ' t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n'
audit = audit_header + example + '\n#print axioms ' + ENDPOINT + '\n'
meta = {'module': MOD, 'imports': imports, 'endpoints': [ENDPOINT], 'audit_layout': 'batched',
        'audit_header': audit_header, 'type_examples': [example], 'source': pin(source), 'audit': pin(audit),
        'status': 'SOURCE_ONLY_COMPLETE_PARENT_SAME_SELECTED_PHASE5_C_NATIVE_PENDING'}
(ROOT / SOURCE_NAME).write_text(source)
(ROOT / 'ImportedAudit.lean.txt').write_text(audit)
(ROOT / 'ADDED_CONCLUSION.lean.txt').write_text(added + '\n')
(ROOT / 'PARENT_PUBLIC_TYPE.lean.txt').write_text(parent_decl + '\n')
(ROOT / 'COPIED_CANONICAL_HELPERS.lean.txt').write_text(copied)
dump('ENDPOINTS.json', meta)

guard_raw = (PARENT_DIR / 'lean_source.py').read_text()
(ROOT / 'lean_source.py').write_text(guard_raw)
spec = importlib.util.spec_from_file_location('phase5_actual_guard', ROOT / 'lean_source.py')
guard = importlib.util.module_from_spec(spec)
spec.loader.exec_module(guard)
checks = []


def check(name, value):
    checks.append({'name': name, 'passed': bool(value)})


check('frozen b17 continuation source exact', pin(parent)['bytes'] == 77338)
check('frozen independent full source review exact', pin(parent_review)['bytes'] == 93659)
check('Root thin first-gap source exact local R2', pin(gap)['bytes'] == 2196)
check('new core source exact diagnosed bytes', pin(core)['bytes'] == 9782)
check('new core full1 audit exact', pin(core_audit)['bytes'] == 2060)
check('new core independent211 plus19 review exact', pin(core_review)['bytes'] == 40146)
check('public premises byte-identical to parent', source.split('theorem ' + NAME + '\n', 1)[1].split(' :\n', 1)[0] == premises)
check('expanded public premises byte-identical', audit_premises == premises)
check('entire parent source goal is first conjunct', goal.startswith('    (\n' + parent_goal + '\n    ) ∧ (\n'))
check('entire expanded parent is first conjunct', expanded_goal.startswith('    (\n' + expanded_parent_goal + '\n    ) ∧ (\n'))
check('all previous selected x/r fields retained', added.startswith(parent_con['added_conclusion'].rstrip() + ' ∧\n'))
check('all expanded selected x/r fields retained', expanded_added.startswith(parent_con['expanded_added_conclusion'].rstrip() + ' ∧\n'))
check('new condition only conclusion-side', new_piece in added and 'alternatingPhase' not in premises)
check('same parent witness selection once', proof.count('hparent.2 h16 hU10 hQ11 f a e F A E hf ha he') == 1)
check('no new choice of selected exit', not re.search(r'\b(?:choose|Classical\.choose)\b', proof))
check('entire hNext profile retained', 'hAfter,hNo,hNext,?_⟩' in proof)
check('C profile taken from same hNext', 'hCont.2.2 hU8' in proof and 'hC.2.2.2 hPhase5' in proof)
check('E cuts follow exact retained three-way disjunction', 'rcases hC.2.1' in proof and 'hU9.symm.trans h12' in proof and 'hU9.symm.trans h13' in proof)
check('all21 exact core profile clauses assembled', 'hPrev,hQL,hQBP,hQB,hSL,hSB,hZL,hZB' in proof)
check('Root first-gap endpoint reused once', proof.count('same_rows_first_four_center_gap') == 1)
check('new core endpoint reused once', proof.count('exact_phase_five_c_profile_forces_second_center_gap') == 1)
check('first-gap upper bound supplies core nonstrict bound', 'advance_half x A hGapAt' in proof)
check('same canonical growth helpers copied verbatim', copied in source)
check('three SAME supplied rows get admissibility', proof.count('NormalizationBridge.canonical_admissible') == 3)
check('W-small projected from complete original parent', 'have hSmall : ∀ j, j<L+1 → W j≤9 := hGeneric.2.1' in proof)
check('clock hypotheses normalized to exact local aliases', all(s in proof for s in ['change carry u L=0 at hcU', 'change carry T L=0 at hcT', 'change carry R L=0 at hcR', 'change carry Q L=1 at hcQ', 'change carry S (L+1)=0 at hcS', 'change carry Z (L+1)=0 at hcZ']))
check('public wrapper has no broad arithmetic tactic', 'omega' not in proof)
check('only2 small arithmetic helpers are new', len(re.findall(r'^private theorem ', index_helpers, re.M)) == 2)
check('all other arms remain unchanged', added[:-len(' ∧\n' + new_piece)] == parent_con['added_conclusion'].rstrip())
check('no A coefficient restriction introduced', 'a ' not in new_piece and 'columnSum a' not in new_piece)
check('source imports only3 direct mathematical parents', guard.imports(source) == imports)
check('audit imports only target', guard.imports(audit) == [MOD])
check('one full public endpoint', len(re.findall(r'^theorem ', source, re.M)) == 1)
check('one full imported type', len(re.findall(r'^example\b', audit, re.M)) == 1)
check('all named profiles expanded in full audit', not re.search(r'\b(?:AfterFourNine\w+|NineRunState|OutgoingNineProfile|FirstFourPhaseProfile|AfterFourOutgoingProfile|AfterFourEProfile|AfterFourAProfile|OrdinaryNinePorts|OrdinaryNineStepProfile)\b', example))
check('native audit renderer exact', audit == audit_header + '\n'.join(meta['type_examples']) + '\n' + ''.join('#print axioms ' + n + '\n' for n in meta['endpoints']))
check('canonical audit renderer exact', audit == audit_header + example.rstrip() + '\n\n#print axioms ' + ENDPOINT + '\n')
check('one example-terminal LF', example.endswith('\n') and not example.endswith('\n\n'))
check('source parentheses balanced', source.count('(') == source.count(')'))
check('audit parentheses balanced', audit.count('(') == audit.count(')'))
check('source lexical guard passes', not list(guard.banned_matches(guard.strip(source))) and not list(guard.meta_matches(guard.strip(source))))
check('audit lexical guard passes', not list(guard.banned_matches(guard.strip(audit))) and not list(guard.meta_matches(guard.strip(audit))))
ast.parse(Path(__file__).read_text())
check('generator syntax checked without executing Lean', True)
assert all(c['passed'] for c in checks), [c for c in checks if not c['passed']]

activity = {'canonical_native_executions': 0, 'diagnostic_compiler_processes': 0,
            'old_native_executions': 0, 'checker_executions': 0, 'ref_mutations': 0,
            'canonical_acceptance_claim': False}
dump('AUTHOR_CHECKS.json', {'schema': 'p196-phase5-c-center-actual-author-checks-v1',
                         'status': 'PASS_STATIC_SOURCE_CHECKS_NO_NATIVE', 'count': len(checks),
                         'checks': checks, 'source': pin(source), 'audit': pin(audit), **activity})
dump('CONSTRUCTION.json', {'schema': 'p196-phase5-c-center-actual-construction-v1', 'module': MOD,
                         'original_public_arguments': premises, 'retained_parent_goal': parent_goal,
                         'retained_expanded_parent_goal': expanded_parent_goal, 'added_conclusion': added,
                         'expanded_added_conclusion': expanded_added, 'new_piece': new_piece,
                         'source_sections': sections, 'source': pin(source), 'audit': pin(audit)})
dump('PROVENANCE.json', {'schema': 'p196-phase5-c-center-actual-provenance-v1',
                       'status': 'SOURCE_ONLY_INDEPENDENT_REVIEW_AND_NATIVE_PENDING',
                       'author': 'direct196_frontier', 'source': pin(source), 'audit': pin(audit),
                       'full_public_types': 1,
                       'direct_parents': [
                           {'module': PARENT_MOD, 'owner': 'b17ac29be05cb01ce3ce1412177ba68fb9b77074',
                            'directory': 'research/checkpoints/serotine91-after-first-four-continuation-20261224',
                            'source': pin(parent), 'independent_review': pin(parent_review),
                            'review_blob': 'a8478555aec0cad1ef10c7a01364f0792cb845a9',
                            'status': 'SOURCE_PASS189_PLUS24_NATIVE_PENDING_ALIAS_FOLLOWUP_ROOT_OWNED'},
                           {'module': GAP_MOD, 'owner': '1c81bec7bd6b5b2c859d3249c8812242dd6d1e7f',
                            'directory': 'research/checkpoints/serotine91-after-first-four-center-gap-r2-20261224',
                            'source': pin(gap), 'audit': pin(gap_audit), 'review': pin(gap_review),
                            'review_owner': 'b17ac29be05cb01ce3ce1412177ba68fb9b77074',
                            'review_path': 'research/checkpoints/serotine91-after-first-four-center-gap-r2-20261224/independent_review.json',
                            'status': 'SOURCE_PASS44_PLUS8_THIN_WRAPPER_NATIVE_PENDING'},
                           {'module': CORE_MOD, 'owner': None, 'source': pin(core), 'audit': pin(core_audit),
                            'packet_blob': '2db2173092cdf4daa3d62fa75fc76fc832076607',
                            'packet': pin((CORE_DIR / 'SOURCE_PACKET.json').read_bytes()),
                            'independent_review': pin(core_review),
                            'review_blob': '6c4b80de80061de56b13c882e84b6478a9f23ac1',
                            'status': 'SOURCE_PASS211_PLUS19_CANONICAL_NATIVE_PENDING_DIAGNOSTIC_ONLY'}],
                       'scope': 'Conditional second center gap only for SAME selected Q(x+1)=9, U(x+1)=8, phase5 C; full parent and every alternative retained.',
                       'parent_alias_followup': {'blob': '7d017b3727ce6d39b8332eb683dd3b86af396823',
                                                 'status': 'ROOT_OWNS_SEPARATE_FROZEN_PARENT_REVISION_NOT_APPLIED_HERE'},
                       'diagnostic_separation': 'No compiler/checker invocation for this actual wrapper. The new core has separate bounded diagnostic evidence only.',
                       **activity})

contexts = {
    'Continuation.lean.txt': parent,
    'Continuation.ENDPOINTS.json': parent_meta_raw,
    'Continuation.support_full_source_review.json': parent_review,
    'CenterGap.r2.lean.txt': gap,
    'CenterGap.r2.ENDPOINTS.json': gap_meta,
    'CenterGap.r2.ImportedAudit.lean.txt': gap_audit,
    'CenterGap.r2.support_source_review.json': gap_review,
    'PhaseFiveCCenterCore.lean.txt': core,
    'PhaseFiveCCenterCore.ENDPOINTS.json': core_meta,
    'PhaseFiveCCenterCore.ImportedAudit.lean.txt': core_audit,
    'PhaseFiveCCenterCore.MATHEMATICAL_NOTE.md': core_note,
    'PhaseFiveCCenterCore.verification_source_review.json': core_review,
}
(ROOT / 'context').mkdir(exist_ok=True)
for name, raw in contexts.items():
    (ROOT / 'context' / name).write_text(raw)
names = [SOURCE_NAME, 'ImportedAudit.lean.txt', 'ENDPOINTS.json', 'PUBLIC_PROOF.lean.txt',
         'INDEX_HELPERS.lean.txt', 'COPIED_CANONICAL_HELPERS.lean.txt', 'PARENT_PUBLIC_TYPE.lean.txt',
         'ADDED_CONCLUSION.lean.txt', 'AUTHOR_CHECKS.json', 'CONSTRUCTION.json', 'PROVENANCE.json',
         'PROOF.md', 'build_source.py', 'lean_source.py'] + ['context/' + n for n in contexts]
files = {n: (ROOT / n).read_text() for n in names}
dump('SOURCE_PACKET.json', {'schema': 'p196-phase5-c-center-actual-source-packet-v1',
                          'status': 'SOURCE_ONLY_REVIEW_PENDING', 'module': MOD,
                          'files': files, 'pins': {n: pin(s) for n, s in files.items()},
                          'source': pin(source), 'audit': pin(audit), 'file_count': len(files),
                          'author_check_count': len(checks), **activity})
print(json.dumps({'source': pin(source), 'audit': pin(audit), 'metadata': pin((ROOT / 'ENDPOINTS.json').read_bytes()),
                  'packet': pin((ROOT / 'SOURCE_PACKET.json').read_bytes()), 'files': len(files),
                  'author_checks': len(checks)}, indent=2))
