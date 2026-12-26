from pathlib import Path
import ast
import hashlib
import importlib.util
import json
import re

ROOT = Path(__file__).resolve().parent
BASE = ROOT.parent
PARENT = BASE / 'after_four_universal_second_center_actual'
UNIFORM = BASE.parent / 'support_recovery_v16/uniform_nine_run_center_review/context/ElevenSixFourteenUniformNineRun.lean.txt'
PARENT_MOD = 'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineUniversalSecondCenterGap'
PARENT_NAME = 'actual196_q_sixteen_five_nine_universal_second_center_gap'
MOD = 'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineNoSecondReturn'
NAME = 'actual196_q_sixteen_five_nine_no_second_return'
ENDPOINT = MOD + '.' + NAME
SOURCE_NAME = 'ElevenSixFourteenQSixteenFiveNineNoSecondReturn.lean.txt'


def pin(raw):
    b = raw.encode() if isinstance(raw, str) else raw
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}


def dump(name, value):
    (ROOT / name).write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n')


parent = (PARENT / 'ElevenSixFourteenQSixteenFiveNineUniversalSecondCenterGap.lean.txt').read_text()
parent_meta_raw = (PARENT / 'ENDPOINTS.json').read_text()
parent_meta = json.loads(parent_meta_raw)
parent_audit = (PARENT / 'ImportedAudit.lean.txt').read_text()
parent_con = json.loads((PARENT / 'CONSTRUCTION.json').read_text())
uniform = UNIFORM.read_text()
assert pin(parent)['sha256'] == '51b6212d1381a6e0964371158ba5ee303769a1aa7ef379ff7fbc78a854cfb913'
assert pin(parent_audit)['sha256'] == 'b89f079a344c61268c46712d9f09a49a127a3ddf21d22986d301c223e006af30'
assert pin(uniform)['sha256'] == 'b7061b76884f419d0beb6193a55475b2ebc5e37d596f033ceb4a78586c15f921'
parent_decl = parent.split('theorem ' + PARENT_NAME + '\n', 1)[1].split(' := by\n', 1)[0]
premises, parent_goal = parent_decl.split(' :\n', 1)
audit_decl = parent_meta['type_examples'][0].removeprefix('example\n').split(' := by\n', 1)[0]
audit_premises, expanded_parent_goal = audit_decl.split(' :\n', 1)
assert premises == audit_premises
state_decl = uniform.split('def NineRunState ', 1)[1].split('\n\n', 1)[0]
state_body = state_decl.split(' : Prop :=\n', 1)[1]
new_state = 'NineRunState (columnSum a A) (columnSum e E) u A E L (x+2) nextPhase'
expanded_state = ('let a := columnSum a A\n'
                  '          let e := columnSum e E\n'
                  '          let i := x+2\n'
                  '          let k := nextPhase\n' + state_body)
new_piece = '        (Q (x+1)=9 → ∀ nextPhase, ¬ ' + new_state + ')'
expanded_piece = new_piece.replace(new_state, '(' + expanded_state + ')')
added = parent_con['added_conclusion'].rstrip() + ' ∧\n' + new_piece
expanded_added = parent_con['expanded_added_conclusion'].rstrip() + ' ∧\n' + expanded_piece
goal = '    (\n' + parent_goal + '\n    ) ∧ (\n' + added + '\n    )'
expanded_goal = '    (\n' + expanded_parent_goal + '\n    ) ∧ (\n' + expanded_added + '\n    )'
opens = parent_meta['audit_header'].split('\n', 1)[1]
header = 'import ' + PARENT_MOD + '''

/-! No NineRunState return at the SAME second column after the selected four.
The complete actual universal-gap conclusion remains unchanged. This bounded
statement uses only retained E/R cuts and makes no claim about later positions. -/
namespace ''' + MOD + '\n' + opens
helpers = (ROOT / 'PROJECTION_HELPERS.lean.txt').read_text()
proof = (ROOT / 'PUBLIC_PROOF.lean.txt').read_text()
public_header = 'theorem ' + NAME + '\n' + premises + ' :\n' + goal + ' := by\n'
trailer = '\n#print axioms ' + NAME + '\n\nend ' + MOD + '\n'
sections = [header, helpers, '\n', public_header, proof, trailer]
source = ''.join(sections)
audit_header = 'import ' + MOD + '\n' + opens
example = 'example\n' + premises + ' :\n' + expanded_goal + ' := by\n  exact ' + ENDPOINT + ' t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n'
audit = audit_header + example + '\n#print axioms ' + ENDPOINT + '\n'
meta = {'module': MOD, 'imports': [PARENT_MOD], 'endpoints': [ENDPOINT],
        'audit_layout': 'batched', 'audit_header': audit_header, 'type_examples': [example],
        'source': pin(source), 'audit': pin(audit),
        'status': 'SOURCE_ONLY_BOUNDED_SAME_SELECTED_SECOND_COLUMN_NO_RETURN_NATIVE_PENDING'}
(ROOT / SOURCE_NAME).write_text(source)
(ROOT / 'ImportedAudit.lean.txt').write_text(audit)
(ROOT / 'ADDED_CONCLUSION.lean.txt').write_text(added + '\n')
(ROOT / 'PARENT_PUBLIC_TYPE.lean.txt').write_text(parent_decl + '\n')
dump('ENDPOINTS.json', meta)
dump('STATE_EXPANSION.json', {'original_definition': 'def NineRunState ' + state_decl,
                            'source': pin(uniform), 'application': new_state,
                            'expanded_application': expanded_state})
guard_raw = (PARENT / 'lean_source.py').read_text()
(ROOT / 'lean_source.py').write_text(guard_raw)
spec = importlib.util.spec_from_file_location('no_second_return_guard', ROOT / 'lean_source.py')
guard = importlib.util.module_from_spec(spec)
spec.loader.exec_module(guard)
checks = []


def check(name, value):
    checks.append({'name': name, 'passed': bool(value)})


check('exact frozen actual universal parent source', pin(parent)['bytes'] == 24066)
check('exact frozen parent full1 audit', pin(parent_audit)['bytes'] == 60153)
check('exact reviewed UniformNineRun definition', pin(uniform)['bytes'] == 19288)
check('original public premises byte-identical', source.split('theorem ' + NAME + '\n', 1)[1].split(' :\n', 1)[0] == premises)
check('expanded public premises unchanged', audit_premises == premises)
check('entire parent first conjunct', goal.startswith('    (\n' + parent_goal + '\n    ) ∧ (\n'))
check('entire expanded parent first conjunct', expanded_goal.startswith('    (\n' + expanded_parent_goal + '\n    ) ∧ (\n'))
check('every selected parent field retained', added.startswith(parent_con['added_conclusion'].rstrip() + ' ∧\n'))
check('every expanded selected field retained', expanded_added.startswith(parent_con['expanded_added_conclusion'].rstrip() + ' ∧\n'))
check('condition stays Q(x+1)=9 at exact x+2', new_piece == '        (Q (x+1)=9 → ∀ nextPhase, ¬ ' + new_state + ')')
check('all phases quantified without added premise', '∀ nextPhase' in new_piece and 'nextPhase' not in premises)
check('same witness selection occurs once', proof.count('hparent.2 h16 hU10 hQ11 f a e F A E hf ha he') == 1)
check('no new witness choice', not re.search(r'\b(?:choose|Classical\.choose)\b', proof))
check('conditional strict gap and width retained', 'hNo,hNext,hSecondGap,?_⟩' in proof)
check('same continuation derived under retained Q condition', 'hNext hQNextNine' in proof)
check('seed cover projected from same parent', 'hAfter.2.1.1 hCont nextPhase hCandidateState' in proof)
check('private consequence remains at z+1 only', '∀ nextPhase, ¬ NineRunState a e u A E L (z+1) nextPhase' in helpers)
check('Four exact E-back cut used', '(hContinuation.1 hFour).2.2.1' in helpers)
check('Seven exact E-back cut used', '(hContinuation.2.1 hSeven).2.2.1' in helpers)
check('Eight exact six-row R-low projection used', 'eight_outgoing_r_low_one u L (z+1) (hContinuation.2.2 hEight).1' in helpers)
check('only six supplied row alternatives destructed', 'rcases hRows.2 with h | h | h | h | h | h' in helpers)
check('last tuple field returned literally', 'exact hRL' in helpers)
check('13 actual state fields destructed in original order', '⟨_hk,_ha,_hAL,_he,_hEL,hEB,_hEBNext,_hUL,_hUB,_hTL,_hTB,hRL,_hRB⟩' in helpers)
check('only contradictory actual0/1 cuts used', helpers.count('hZero.symm.trans hEB') == 2 and helpers.count('hOne.symm.trans hRL') == 1)
check('no scalar arithmetic tactic', 'omega' not in source and 'native_decide' not in source)
check('no new orbit transport or center proof', 'canonical_admissible' not in proof and 'center_gap' not in helpers)
check('sole direct parent import', guard.imports(source) == [PARENT_MOD])
check('audit imports target only', guard.imports(audit) == [MOD])
check('one public endpoint', len(re.findall(r'^theorem ', source, re.M)) == 1)
check('one expanded full type', len(re.findall(r'^example\b', audit, re.M)) == 1)
check('every named state/profile expanded', not re.search(r'\b(?:AfterFourNine\w+|NineRunState|OutgoingNineProfile|FirstFourPhaseProfile|AfterFourOutgoingProfile|AfterFourEProfile|AfterFourAProfile|OrdinaryNinePorts|OrdinaryNineStepProfile)\b', example))
check('native renderer exact', audit == audit_header + '\n'.join(meta['type_examples']) + '\n' + ''.join('#print axioms ' + n + '\n' for n in meta['endpoints']))
check('canonical renderer exact', audit == audit_header + example.rstrip() + '\n\n#print axioms ' + ENDPOINT + '\n')
check('single example-terminal LF', example.endswith('\n') and not example.endswith('\n\n'))
check('source and audit parentheses balanced', source.count('(') == source.count(')') and audit.count('(') == audit.count(')'))
check('source lexical guard', not list(guard.banned_matches(guard.strip(source))) and not list(guard.meta_matches(guard.strip(source))))
check('audit lexical guard', not list(guard.banned_matches(guard.strip(audit))) and not list(guard.meta_matches(guard.strip(audit))))
ast.parse(Path(__file__).read_text())
check('generator syntax valid', True)
assert all(c['passed'] for c in checks), [c for c in checks if not c['passed']]
activity = {'canonical_native_executions': 0, 'diagnostic_compiler_processes': 0,
            'old_native_executions': 0, 'checker_executions': 0, 'ref_mutations': 0,
            'assignment_searches': 0, 'inverse_orbit_queries': 0, 'canonical_acceptance_claim': False}
dump('AUTHOR_CHECKS.json', {'status': 'PASS_STATIC_SOURCE_CHECKS_NO_NATIVE', 'count': len(checks),
                         'checks': checks, 'source': pin(source), 'audit': pin(audit), **activity})
dump('CONSTRUCTION.json', {'module': MOD, 'original_public_arguments': premises,
                         'retained_parent_goal': parent_goal, 'retained_expanded_parent_goal': expanded_parent_goal,
                         'added_conclusion': added, 'expanded_added_conclusion': expanded_added,
                         'new_piece': new_piece, 'expanded_new_piece': expanded_piece,
                         'source_sections': sections, 'source': pin(source), 'audit': pin(audit)})
dump('PROVENANCE.json', {'status': 'SOURCE_ONLY_INDEPENDENT_REVIEW_AND_NATIVE_PENDING',
                       'author': 'direct196_frontier', 'source': pin(source), 'audit': pin(audit),
                       'direct_parent': {'module': PARENT_MOD, 'owner': None,
                                         'packet_blob': 'fefef10c1ee46d795c1f10468b66e90eece1783b',
                                         'source': pin(parent), 'audit': pin(parent_audit),
                                         'status': 'SOURCE_ONLY_ROOT_INDEPENDENT_REVIEW_PENDING'},
                       'definition_source': {'module': 'P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun',
                                             'owner': 'f38cc3bbc436d84ccf8efccb9afcfcb078ae8c8f',
                                             'source': pin(uniform), 'use': 'EXACT_IMPORTED_STATE_DEFINITION_ONLY'},
                       'scope': 'Only w=x+2 under Q(x+1)=9; every phase excluded as a NineRunState at this one selected position. All earlier actual parent fields preserved.',
                       **activity})
contexts = {'ActualUniversalSecondCenter.lean.txt': parent,
            'ActualUniversalSecondCenter.ENDPOINTS.json': parent_meta_raw,
            'ActualUniversalSecondCenter.ImportedAudit.lean.txt': parent_audit,
            'UniformNineRun.lean.txt': uniform,
            'PROSPECTIVE_NO_SECOND_RETURN.json': (BASE / 'after_four_universal_second_center/PROSPECTIVE_NO_SECOND_RETURN.json').read_text()}
(ROOT / 'context').mkdir(exist_ok=True)
for name, raw in contexts.items():
    (ROOT / 'context' / name).write_text(raw)
names = [SOURCE_NAME, 'ImportedAudit.lean.txt', 'ENDPOINTS.json', 'PUBLIC_PROOF.lean.txt',
         'PROJECTION_HELPERS.lean.txt', 'ADDED_CONCLUSION.lean.txt', 'PARENT_PUBLIC_TYPE.lean.txt',
         'STATE_EXPANSION.json', 'AUTHOR_CHECKS.json', 'CONSTRUCTION.json', 'PROVENANCE.json',
         'PROOF.md', 'build_source.py', 'lean_source.py'] + ['context/' + n for n in contexts]
files = {n: (ROOT / n).read_text() for n in names}
dump('SOURCE_PACKET.json', {'schema': 'p196-bounded-no-second-return-source-packet-v1',
                          'status': 'SOURCE_ONLY_REVIEW_PENDING', 'module': MOD, 'files': files,
                          'pins': {n: pin(s) for n, s in files.items()}, 'source': pin(source), 'audit': pin(audit),
                          'file_count': len(files), 'author_check_count': len(checks), **activity})
print(json.dumps({'source': pin(source), 'audit': pin(audit), 'metadata': pin((ROOT / 'ENDPOINTS.json').read_bytes()),
                  'packet': pin((ROOT / 'SOURCE_PACKET.json').read_bytes()), 'files': len(files), 'checks': len(checks)}, indent=2))
