from pathlib import Path
import ast
import hashlib
import importlib.util
import json
import re

ROOT = Path(__file__).resolve().parent
BASE = ROOT.parent
ORIGINAL = BASE / 'after_first_four_next'
REVISED = BASE / 'after_first_four_next_r1_review'
GAP = BASE / 'after_four_center_gap_r2'
CORE = BASE / 'after_four_universal_second_center'
PARENT_MOD = 'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineAfterFirstFourContinuation'
PARENT_NAME = 'actual196_q_sixteen_five_nine_after_first_four_continuation'
GAP_MOD = 'P196.Direct196Nongrowth.ElevenSixFourteenAfterFirstFourCenterGap'
CORE_MOD = 'P196.Direct196Nongrowth.ElevenSixFourteenAfterFourUniversalSecondCenterCore'
MOD = 'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineUniversalSecondCenterGap'
NAME = 'actual196_q_sixteen_five_nine_universal_second_center_gap'
ENDPOINT = MOD + '.' + NAME
SOURCE_NAME = 'ElevenSixFourteenQSixteenFiveNineUniversalSecondCenterGap.lean.txt'


def pin(raw):
    b = raw.encode('utf-8') if isinstance(raw, str) else raw
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}


def dump(name, value):
    (ROOT / name).write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n')


parent_packet = json.loads((REVISED / 'SOURCE_PACKET.corrected.json').read_text())
parent = parent_packet['files']['ElevenSixFourteenQSixteenFiveNineAfterFirstFourContinuation.lean.txt']
parent_meta_raw = parent_packet['files']['ENDPOINTS.json']
parent_meta = json.loads(parent_meta_raw)
parent_audit = parent_packet['files']['ImportedAudit.lean.txt']
parent_con = json.loads((ORIGINAL / 'CONSTRUCTION.json').read_text())
parent_original = (ORIGINAL / 'ElevenSixFourteenQSixteenFiveNineAfterFirstFourContinuation.lean.txt').read_text()
parent_review = (BASE / 'after_first_four_next_review/support_full_source_review.json').read_text()
parent_r1_review = (REVISED / 'support_source_r1_review.json').read_text()
gap = (GAP / 'ElevenSixFourteenAfterFirstFourCenterGap.lean.txt').read_text()
gap_meta = (GAP / 'ENDPOINTS.json').read_text()
gap_audit = (GAP / 'ImportedAudit.lean.txt').read_text()
gap_review = (GAP / 'support_source_review.json').read_text()
core = (CORE / 'ElevenSixFourteenAfterFourUniversalSecondCenterCore.lean.txt').read_text()
core_meta = (CORE / 'ENDPOINTS.json').read_text()
core_audit = (CORE / 'ImportedAudit.lean.txt').read_text()
core_symbolic = (CORE / 'root_symbolic_review.json').read_text()
assert pin(parent)['sha256'] == '832b949237b03bbb5b42434d24efbcfd279bb3915f982f534588dc19da9af81f'
assert pin(parent_r1_review)['sha256'] == 'b7a47e1be097b98baf6a2116feeb129dd7df2d82f86b2f7a46c54972b027cdf0'
assert pin(gap)['sha256'] == '9f027f1cd60673936055951adf4c278dacaeec7c77b79d9e4d36144b8b29c619'
assert pin(core)['sha256'] == '5e2844a5d64c7db21f66a891eccfd904ea463e2cefcc9b14a205ce0e49c6f70b'
assert pin(core_audit)['sha256'] == '1273eda61503d478437d8e51e6d329252aa73bb8e69ebf9c47fbc753429c2496'

parent_decl = parent.split('theorem ' + PARENT_NAME + '\n', 1)[1].split(' := by\n', 1)[0]
original_decl = parent_original.split('theorem ' + PARENT_NAME + '\n', 1)[1].split(' := by\n', 1)[0]
assert parent_decl == original_decl
premises, parent_goal = parent_decl.split(' :\n', 1)
audit_decl = parent_meta['type_examples'][0].removeprefix('example\n').split(' := by\n', 1)[0]
audit_premises, expanded_parent_goal = audit_decl.split(' :\n', 1)
assert premises == audit_premises
new_piece = '        (Q (x+1)=9 → x+2<A/2 ∧ 34≤L)'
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
/-! Universal conditional second center gap at the same selected first-four exit.
The full continuation, all twenty correlated rows, and both phase aliases remain
in the conclusion. No extra orbit, age, or carry premise is introduced. -/
namespace ''' + MOD + '\n' + opens + '\n'
copied = (ORIGINAL / 'COPIED_CANONICAL_HELPERS.lean.txt').read_text()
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
        'status': 'SOURCE_ONLY_COMPLETE_PARENT_SAME_SELECTED_UNIVERSAL_SECOND_GAP_NATIVE_PENDING'}
(ROOT / SOURCE_NAME).write_text(source)
(ROOT / 'ImportedAudit.lean.txt').write_text(audit)
(ROOT / 'ADDED_CONCLUSION.lean.txt').write_text(added + '\n')
(ROOT / 'PARENT_PUBLIC_TYPE.lean.txt').write_text(parent_decl + '\n')
(ROOT / 'COPIED_CANONICAL_HELPERS.lean.txt').write_text(copied)
dump('ENDPOINTS.json', meta)
guard_raw = (ORIGINAL / 'lean_source.py').read_text()
(ROOT / 'lean_source.py').write_text(guard_raw)
spec = importlib.util.spec_from_file_location('universal_actual_guard', ROOT / 'lean_source.py')
guard = importlib.util.module_from_spec(spec)
spec.loader.exec_module(guard)
checks = []


def check(name, value):
    checks.append({'name': name, 'passed': bool(value)})


check('exact R1 continuation and unchanged public type', pin(parent)['bytes'] == 77422 and parent_decl == original_decl)
check('exact prior189+24 and R184+8 reviews retained', pin(parent_review)['bytes'] == 93659 and pin(parent_r1_review)['bytes'] == 11373)
check('first center gap uses exact thin R2', pin(gap)['bytes'] == 2196)
check('universal core uses exact layout-only successor', pin(core)['bytes'] == 21998 and pin(core_audit)['bytes'] == 6344)
check('public premises byte-identical', source.split('theorem ' + NAME + '\n', 1)[1].split(' :\n', 1)[0] == premises)
check('expanded public premises byte-identical', audit_premises == premises)
check('complete parent goal first', goal.startswith('    (\n' + parent_goal + '\n    ) ∧ (\n'))
check('complete expanded parent goal first', expanded_goal.startswith('    (\n' + expanded_parent_goal + '\n    ) ∧ (\n'))
check('all selected fields retained', added.startswith(parent_con['added_conclusion'].rstrip() + ' ∧\n'))
check('all expanded selected fields retained', expanded_added.startswith(parent_con['expanded_added_conclusion'].rstrip() + ' ∧\n'))
check('only Q-next-nine condition added conclusion-side', new_piece == '        (Q (x+1)=9 → x+2<A/2 ∧ 34≤L)')
check('same parent witness selected once', proof.count('hparent.2 h16 hU10 hQ11 f a e F A E hf ha he') == 1)
check('no new choice of exit', not re.search(r'\b(?:choose|Classical\.choose)\b', proof))
check('complete old hNext retained', 'hAfter,hNo,hNext,?_⟩' in proof)
check('seed cover comes from same retained outgoing row', 'rcases hAfter.2.1.1 with hFourSeed | hSevenSeed | hEightSeed' in proof)
check('all three continuation branches reused', all(s in proof for s in ['hCont.1 hFourSeed', 'hCont.2.1 hSevenSeed', 'hCont.2.2 hEightSeed']))
check('Four E projection keeps actual reflected cut', 'Or.inl ⟨h.1,h.2.1,h.2.2.1⟩' in proof)
check('Seven E projection keeps all three fields', 'Or.inl ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩' in proof)
check('Eight E projection retains entire three-way cover', 'Or.inr (Or.inr ⟨h.1,h.2.1⟩)' in proof)
check('ordinary ports copied from same boundary', 'hAtPorts\n' in proof and 'OrdinaryCenterPorts Q L (x+2)' in proof)
check('first center gap reused once', proof.count('same_rows_first_four_center_gap') == 1)
check('universal core reused once', proof.count('exact_continuation_profiles_force_second_center_gap') == 1)
check('nonstrict bound derived from previous strict gap', 'advance_half x A hGapAt' in proof)
check('width34 derives from same x bound and strict gap', 'strict_second_gap_width x A E L hx13 hEA hLE hGap2' in proof)
check('canonical helpers copied verbatim', copied in source)
check('same supplied ancestor rows admissible', proof.count('NormalizationBridge.canonical_admissible') == 3)
check('all-small W retains exact ancestral projection', 'have hSmall : ∀ j, j<L+1 → W j≤9 := hGeneric.2.1' in proof)
check('all clocks normalized to local rows', all(s in proof for s in ['change carry u L=0 at hcU', 'change carry T L=0 at hcT', 'change carry R L=0 at hcR', 'change carry Q L=1 at hcQ', 'change carry S (L+1)=0 at hcS', 'change carry Z (L+1)=0 at hcZ']))
check('public proof has no broad arithmetic tactic', 'omega' not in proof)
check('three small index helpers only', len(re.findall(r'^private theorem ', index_helpers, re.M)) == 3)
check('all prior arms and aliases unchanged', added[:-len(' ∧\n' + new_piece)] == parent_con['added_conclusion'].rstrip())
check('no A coefficient or phase restriction added', 'alternatingPhase' not in new_piece and 'columnSum a' not in new_piece)
check('only three direct mathematical imports', guard.imports(source) == imports)
check('audit imports only target', guard.imports(audit) == [MOD])
check('one public endpoint and one full type', len(re.findall(r'^theorem ', source, re.M)) == 1 and len(re.findall(r'^example\b', audit, re.M)) == 1)
check('all named parent profiles expanded', not re.search(r'\b(?:AfterFourNine\w+|NineRunState|OutgoingNineProfile|FirstFourPhaseProfile|AfterFourOutgoingProfile|AfterFourEProfile|AfterFourAProfile|OrdinaryNinePorts|OrdinaryNineStepProfile)\b', example))
check('native audit renderer exact', audit == audit_header + '\n'.join(meta['type_examples']) + '\n' + ''.join('#print axioms ' + n + '\n' for n in meta['endpoints']))
check('canonical audit renderer exact', audit == audit_header + example.rstrip() + '\n\n#print axioms ' + ENDPOINT + '\n')
check('single example terminal LF', example.endswith('\n') and not example.endswith('\n\n'))
check('balanced source and audit parentheses', source.count('(') == source.count(')') and audit.count('(') == audit.count(')'))
check('source lexical guard', not list(guard.banned_matches(guard.strip(source))) and not list(guard.meta_matches(guard.strip(source))))
check('audit lexical guard', not list(guard.banned_matches(guard.strip(audit))) and not list(guard.meta_matches(guard.strip(audit))))
ast.parse(Path(__file__).read_text())
check('generator syntax valid without Lean execution', True)
assert all(c['passed'] for c in checks), [c for c in checks if not c['passed']]

activity = {'canonical_native_executions': 0, 'diagnostic_compiler_processes': 0,
            'old_native_executions': 0, 'checker_executions': 0, 'ref_mutations': 0,
            'canonical_acceptance_claim': False}
dump('AUTHOR_CHECKS.json', {'status': 'PASS_STATIC_SOURCE_CHECKS_NO_NATIVE', 'count': len(checks),
                         'checks': checks, 'source': pin(source), 'audit': pin(audit), **activity})
dump('CONSTRUCTION.json', {'module': MOD, 'original_public_arguments': premises,
                         'retained_parent_goal': parent_goal, 'retained_expanded_parent_goal': expanded_parent_goal,
                         'added_conclusion': added, 'expanded_added_conclusion': expanded_added,
                         'new_piece': new_piece, 'source_sections': sections,
                         'source': pin(source), 'audit': pin(audit)})
dump('PROVENANCE.json', {'status': 'SOURCE_ONLY_INDEPENDENT_REVIEW_AND_NATIVE_PENDING',
                       'author': 'direct196_frontier', 'source': pin(source), 'audit': pin(audit), 'full_public_types': 1,
                       'direct_parents': [
                           {'module': PARENT_MOD, 'owner': '279499d252be589d369cdd237fb1d049610a5b26',
                            'directory': 'research/checkpoints/serotine91-after-first-four-continuation-r1-20261224',
                            'source': pin(parent), 'audit': pin(parent_audit),
                            'historical_full_review': pin(parent_review), 'R1_review': pin(parent_r1_review),
                            'status': 'SOURCE_PASS189_PLUS24_AND_R1_PASS84_PLUS8_NATIVE_PENDING'},
                           {'module': GAP_MOD, 'owner': '1c81bec7bd6b5b2c859d3249c8812242dd6d1e7f',
                            'directory': 'research/checkpoints/serotine91-after-first-four-center-gap-r2-20261224',
                            'source': pin(gap), 'audit': pin(gap_audit), 'review': pin(gap_review),
                            'review_owner': 'b17ac29be05cb01ce3ce1412177ba68fb9b77074',
                            'status': 'SOURCE_PASS44_PLUS8_NATIVE_PENDING'},
                           {'module': CORE_MOD, 'owner': None, 'source': pin(core), 'audit': pin(core_audit),
                            'packet_blob': '6366005e25c2e544e47b586e38940f439b64b653',
                            'packet': pin((CORE / 'SOURCE_PACKET.json').read_bytes()),
                            'symbolic_review': pin(core_symbolic),
                            'symbolic_review_blob': '7cb7ff3af8f2842482cd23aa8da3faa95e1871f9',
                            'status': 'SYMBOLIC_PASS124_PLUS18_HELPER_DIAGNOSTIC_PASS_FULL_SOURCE_REVIEW_PENDING_NATIVE_PENDING'}],
                       'scope': 'Same selected x,r; Q(x+1)=9 implies x+2<A/2 and34<=L across all20 correlated rows and both phases; complete parent retained.',
                       'diagnostic_separation': 'No compiler/checker invocation for this actual wrapper. Universal core helper diagnostics remain separate.',
                       **activity})
contexts = {
    'Continuation.r1.lean.txt': parent, 'Continuation.r1.ENDPOINTS.json': parent_meta_raw,
    'Continuation.r1.ImportedAudit.lean.txt': parent_audit,
    'Continuation.original_full_source_review.json': parent_review,
    'Continuation.r1.support_source_review.json': parent_r1_review,
    'CenterGap.r2.lean.txt': gap, 'CenterGap.r2.ENDPOINTS.json': gap_meta,
    'CenterGap.r2.ImportedAudit.lean.txt': gap_audit, 'CenterGap.r2.support_source_review.json': gap_review,
    'UniversalSecondCenterCore.lean.txt': core, 'UniversalSecondCenterCore.ENDPOINTS.json': core_meta,
    'UniversalSecondCenterCore.ImportedAudit.lean.txt': core_audit,
    'UniversalSecondCenterCore.root_symbolic_review.json': core_symbolic,
}
(ROOT / 'context').mkdir(exist_ok=True)
for name, raw in contexts.items():
    (ROOT / 'context' / name).write_text(raw)
names = [SOURCE_NAME, 'ImportedAudit.lean.txt', 'ENDPOINTS.json', 'PUBLIC_PROOF.lean.txt',
         'INDEX_HELPERS.lean.txt', 'COPIED_CANONICAL_HELPERS.lean.txt', 'PARENT_PUBLIC_TYPE.lean.txt',
         'ADDED_CONCLUSION.lean.txt', 'AUTHOR_CHECKS.json', 'CONSTRUCTION.json', 'PROVENANCE.json',
         'PROOF.md', 'build_source.py', 'lean_source.py'] + ['context/' + n for n in contexts]
files = {n: (ROOT / n).read_text() for n in names}
dump('SOURCE_PACKET.json', {'schema': 'p196-universal-second-center-actual-source-packet-v1',
                          'status': 'SOURCE_ONLY_REVIEW_PENDING', 'module': MOD, 'files': files,
                          'pins': {n: pin(s) for n, s in files.items()}, 'source': pin(source), 'audit': pin(audit),
                          'file_count': len(files), 'author_check_count': len(checks), **activity})
print(json.dumps({'source': pin(source), 'audit': pin(audit), 'metadata': pin((ROOT / 'ENDPOINTS.json').read_bytes()),
                  'packet': pin((ROOT / 'SOURCE_PACKET.json').read_bytes()), 'files': len(files),
                  'author_checks': len(checks)}, indent=2))
