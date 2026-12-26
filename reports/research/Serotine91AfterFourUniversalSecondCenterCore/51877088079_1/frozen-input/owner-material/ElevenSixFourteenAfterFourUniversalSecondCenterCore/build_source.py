from pathlib import Path
import ast
import hashlib
import importlib.util
import json
import re

ROOT = Path(__file__).resolve().parent
BASE = ROOT.parent
MOD = 'P196.Direct196Nongrowth.ElevenSixFourteenAfterFourUniversalSecondCenterCore'
NAME = 'exact_continuation_profiles_force_second_center_gap'
ENDPOINT = MOD + '.' + NAME
SOURCE_NAME = 'ElevenSixFourteenAfterFourUniversalSecondCenterCore.lean.txt'
IMPORTS = ['P196.Direct196Nongrowth.Q1127161716NineExitCenter',
           'P196.Direct196Nongrowth.ElevenSixFourteenAfterFourPhaseFiveCCenterCore']


def pin(raw):
    b = raw.encode() if isinstance(raw, str) else raw
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}


def dump(name, value):
    (ROOT / name).write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n')


def definition(raw, name):
    start = raw.index('def ' + name + ' ')
    rest = raw[start:].split(' : Prop :=\n', 1)[1]
    return rest.split('\n\n', 1)[0]


profiles = (ROOT / 'PROFILES.lean.txt').read_text()
arithmetic = (ROOT / 'ARITHMETIC_HELPERS.lean.txt').read_text()
classification = (ROOT / 'CLASSIFICATION.lean.txt').read_text()
physical = (ROOT / 'PHYSICAL_HELPERS.lean.txt').read_text()
decl = (ROOT / 'PUBLIC_DECLARATION.lean.txt').read_text().rstrip()
proof = (ROOT / 'PUBLIC_PROOF.lean.txt').read_text()
opens = '''open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
'''
header = ''.join('import ' + m + '\n' for m in IMPORTS) + '''
/-! Universal second center gap for the literal retained continuation rows.
All cuts are actual. The prior C-center proof and accepted ordinary center
restriction are reused; the only new downstream obstruction is Q2/center6. -/
namespace ''' + MOD + '\n' + opens + '\n'
trailer = '\n#print axioms ' + NAME + '\n\nend ' + MOD + '\n'
sections = [header, profiles, arithmetic, classification, physical,
            decl + ' := by\n', proof, trailer]
source = '\n'.join(sections)
expanded_profile = definition(profiles, 'ContinuationCenterProfile')
expansions = []
for kind in ['Four', 'Seven', 'Eight']:
    for suffix, args in [('Outgoing', 'u L w'), ('Incoming', 'e u E w')]:
        name = kind + 'Center' + suffix
        old = name + ' ' + args
        body = definition(profiles, name)
        assert expanded_profile.count(old) == 1
        expanded_profile = expanded_profile.replace(old, '(' + body.strip() + ')')
        expansions.append({'name': name, 'application': old, 'body': body})
ports = definition(profiles, 'OrdinaryCenterPorts')
decl_audit = decl.replace('theorem ' + NAME, 'example', 1)
old_profile = 'ContinuationCenterProfile e u E L w'
old_ports = 'OrdinaryCenterPorts (nextColumns (nextColumns (nextColumns u L) L) L) L w'
assert decl_audit.count(old_profile) == 1 and decl_audit.count(old_ports) == 1
decl_audit = decl_audit.replace(old_profile, '(' + expanded_profile.strip() + ')')
expanded_ports = 'let q := nextColumns (nextColumns (nextColumns u L) L) L\n' + ports
decl_audit = decl_audit.replace(old_ports, '(' + expanded_ports + ')')
example = decl_audit + ' := by\n  exact ' + ENDPOINT + ' e u A E L w he hu hAE hEL hw0 hHalf heg heu hU0 hT0 hR0 hQ1 hS0 hZ0 hProfile hPorts hsmall\n'
audit_header = 'import ' + MOD + '\n' + opens + '\n'
audit = audit_header + example + '\n#print axioms ' + ENDPOINT + '\n'
meta = {'module': MOD, 'imports': IMPORTS, 'endpoints': [ENDPOINT], 'audit_layout': 'batched',
        'audit_header': audit_header, 'type_examples': [example], 'source': pin(source), 'audit': pin(audit),
        'status': 'SOURCE_ONLY_GENERIC_ACTUAL_PROFILE_CENTER_GAP_NATIVE_PENDING'}
(ROOT / SOURCE_NAME).write_text(source)
(ROOT / 'ImportedAudit.lean.txt').write_text(audit)
dump('ENDPOINTS.json', meta)
dump('TYPE_EXPANSIONS.json', {'children': expansions, 'profile': expanded_profile, 'ports': expanded_ports})

guard_raw = (BASE / 'after_first_four_next/lean_source.py').read_text()
(ROOT / 'lean_source.py').write_text(guard_raw)
spec = importlib.util.spec_from_file_location('universal_second_center_guard', ROOT / 'lean_source.py')
guard = importlib.util.module_from_spec(spec)
spec.loader.exec_module(guard)
checks = []


def check(name, value):
    checks.append({'name': name, 'passed': bool(value)})


check('three exact literal outgoing definitions retained modulo names', all(x['original_body'].replace(x['old'], x['new']) in profiles for x in json.loads((ROOT / 'PROFILE_COPY_RECORD.json').read_text())['outgoing_copies']))
check('source imports only exact center parents', guard.imports(source) == IMPORTS)
check('one public theorem', len(re.findall(r'^theorem ', source, re.M)) == 1)
check('one complete full-type audit', len(re.findall(r'^example\b', audit, re.M)) == 1)
check('all public profile definitions expanded', not re.search(r'\b(?:ContinuationCenterProfile|OrdinaryCenterPorts|FourCenterOutgoing|SevenCenterOutgoing|EightCenterOutgoing|FourCenterIncoming|SevenCenterIncoming|EightCenterIncoming)\b', example))
check('actual carry definitions retained in all tables', all(s in profiles for s in ['carry u (L-(w+1))', 'carry u (w+1)', 'carry e (E-w)']))
check('both width parities explicitly covered', 'center_width_cases' in proof and 'hLEven' in proof and 'hLOdd' in proof)
check('public proof contains no broad-context arithmetic tactic', 'omega' not in proof)
check('accepted ordinary center endpoint reused twice', proof.count('ordinary_nine_exit_center_restriction') == 2)
check('accepted ordinary point endpoint reused once', proof.count('growth_two_nongrowths_nine_tail_step') == 1)
check('reviewed C core reused once', proof.count('exact_phase_five_c_profile_forces_second_center_gap') == 1)
check('C reflected E cut retained', 'hEBack' in proof and 'carry e (E-w)=0' in profiles)
check('shared Q2 helper used once', proof.count('odd_q_two_center_six_impossible') == 1)
check('Q2 contradiction uses actual Z reflected recurrence', 'folded_carry_transition Z (L+1) (w+1)' in physical and 'rw [hGamma,hZ17] at hBack' in physical)
check('no C proof body copied', 'odd_ancestor_center_impossible' not in source)
check('no actual196 selector or age premise introduced', 'orbit 196' not in source and 'Canonical ' not in source)
check('no recursion or global realization assertion', 'induction ' not in source and 'Nat.rec' not in source)
check('native renderer reproduces audit', audit == audit_header + '\n'.join(meta['type_examples']) + '\n' + ''.join('#print axioms ' + x + '\n' for x in meta['endpoints']))
check('canonical renderer reproduces audit', audit == audit_header + example.rstrip() + '\n\n#print axioms ' + ENDPOINT + '\n')
check('single terminal LF in example', example.endswith('\n') and not example.endswith('\n\n'))
check('source parentheses balanced', source.count('(') == source.count(')'))
check('audit parentheses balanced', audit.count('(') == audit.count(')'))
check('source lexical guard', not list(guard.banned_matches(guard.strip(source))) and not list(guard.meta_matches(guard.strip(source))))
check('audit lexical guard', not list(guard.banned_matches(guard.strip(audit))) and not list(guard.meta_matches(guard.strip(audit))))
ast.parse(Path(__file__).read_text())
check('text-only source generator parses', True)
assert all(x['passed'] for x in checks), [x for x in checks if not x['passed']]
diagnostic_results = []
for result_path in sorted((ROOT / 'diagnostics').glob('helpers_*/RESULT.json')):
    result = json.loads(result_path.read_text())
    diagnostic_results.append({'directory': str(result_path.parent.relative_to(ROOT)),
                               'result': result,
                               'source': json.loads((result_path.parent / 'PLAN.json').read_text())['source']})
activity = {'canonical_native_executions': 0,
            'diagnostic_compiler_processes': sum(x['result']['compiler_processes'] for x in diagnostic_results),
            'old_native_executions': 0, 'checker_executions': 0, 'ref_mutations': 0,
            'global_realization_claim': False,
            'full_core_native_execution': False,
            'diagnostics': diagnostic_results}
dump('AUTHOR_CHECKS.json', {'status': 'PASS_STATIC_ONLY', 'checks': checks, 'count': len(checks),
                           'source': pin(source), 'audit': pin(audit), **activity})
dump('CONSTRUCTION.json', {'sections': sections, 'source': pin(source), 'audit': pin(audit),
                          'public_declaration': decl, 'expanded_audit_declaration': decl_audit})
dump('PROVENANCE.json', {'status': 'SOURCE_ONLY_INDEPENDENT_SOURCE_REVIEW_PENDING', 'module': MOD,
                       'source': pin(source), 'audit': pin(audit),
                       'ordinary_center': {'source_owner': 'a123255e1c62da290d1e43515ee3e403352f91df',
                                           'original_intake_archive': 'cf92c63a065d266663b90fc5cf9f06af7ad78000',
                                           'status': 'GENUINE_ORIGINAL_ACCEPTED_NO_REPLAY'},
                       'C_core': {'source_owner': '279499d252be589d369cdd237fb1d049610a5b26',
                                  'directory': 'research/checkpoints/serotine91-after-four-phase5-c-center-core-20261224',
                                  'review_blob': '6c4b80de80061de56b13c882e84b6478a9f23ac1',
                                  'status': 'SOURCE_PASS211_PLUS19_CANONICAL_NATIVE_PENDING'},
                       'symbolic_assessment_blob': 'bf15f24e2f708893b52a4bacd581963ea92b30dd',
                       'independent_symbolic_review_blob': '7cb7ff3af8f2842482cd23aa8da3faa95e1871f9',
                       'new_inverse_orbit_queries': 0, 'free_bit_assignment_searches': 0, **activity})
names = [SOURCE_NAME, 'ImportedAudit.lean.txt', 'ENDPOINTS.json', 'PROFILES.lean.txt',
         'ARITHMETIC_HELPERS.lean.txt', 'CLASSIFICATION.lean.txt', 'PHYSICAL_HELPERS.lean.txt',
         'PUBLIC_DECLARATION.lean.txt', 'PUBLIC_PROOF.lean.txt', 'make_profiles.py',
         'make_classification.py', 'build_source.py', 'lean_source.py', 'TYPE_EXPANSIONS.json',
         'PROFILE_COPY_RECORD.json', 'AUTHOR_CHECKS.json', 'CONSTRUCTION.json', 'PROVENANCE.json',
         'MATHEMATICAL_ASSESSMENT.md', 'PER_ROW_TABLE.md', 'SUPPLIED_CENTER_SUBSTITUTIONS.json',
         'ORIGINAL_SUPPLIED_TABLES.json', 'check_supplied_centers.py', 'OVERLAP_CHECK.json',
         'root_symbolic_review.json', 'ACCEPTED_ORDINARY_EXIT_CENTER.lean.txt']
names += ['DIAGNOSTIC_LAYOUT_REPAIR.json']
for history_path in sorted((ROOT / 'history/source_v0').glob('*')):
    if history_path.is_file():
        names.append(str(history_path.relative_to(ROOT)))
for result in diagnostic_results:
    diagnostic_dir = ROOT / result['directory']
    for name in ['PLAN.json', 'RESULT.json', 'run_diagnostic.py',
                 'UniversalSecondCenterHelpersDiagnostic.lean', 'compile.log']:
        names.append(str((diagnostic_dir / name).relative_to(ROOT)))
files = {n: (ROOT / n).read_text() for n in names}
dump('SOURCE_PACKET.json', {'schema': 'p196-universal-second-center-source-packet-v1',
                          'status': 'SOURCE_ONLY_REVIEW_PENDING', 'module': MOD, 'files': files,
                          'pins': {n: pin(s) for n, s in files.items()}, 'file_count': len(files),
                          'author_check_count': len(checks), **activity})
print(json.dumps({'source': pin(source), 'audit': pin(audit), 'metadata': pin((ROOT / 'ENDPOINTS.json').read_bytes()),
                  'packet': pin((ROOT / 'SOURCE_PACKET.json').read_bytes()), 'checks': len(checks), 'files': len(files)}, indent=2))
