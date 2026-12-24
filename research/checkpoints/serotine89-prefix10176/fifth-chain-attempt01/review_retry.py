#!/usr/bin/env python3
"""Narrow two-hunk Fifth repair review; no scaffold rerun or native proof execution."""
from pathlib import Path
import difflib, hashlib, json, re, types

ATTEMPT = Path(__file__).resolve().parent
BASE = ATTEMPT.parent
GATE = BASE / 'fifth-chain-gate'
SOURCE = BASE / '7114-fifth-chain'
checks = []
def sha(raw): return hashlib.sha256(raw).hexdigest()
def read(path): return json.loads(path.read_text())
def check(name, condition, evidence=None):
    assert condition, name
    checks.append({'check': name, 'status': 'PASS', 'evidence': evidence})
def differences(old, new, prefix=''):
    if isinstance(old, dict) and isinstance(new, dict):
        out = []
        for key in old.keys() | new.keys():
            name = prefix + '/' + str(key)
            if key not in old or key not in new: out.append(name)
            else: out.extend(differences(old[key], new[key], name))
        return sorted(out)
    if isinstance(old, list) and isinstance(new, list) and len(old) == len(new):
        return sorted(path for index, pair in enumerate(zip(old, new)) for path in differences(*pair, prefix + '/' + str(index)))
    return [] if old == new else [prefix]

old_path = ATTEMPT / 'work/sources/P196/Prefix10176/FifthChain7114.lean'
new_path = SOURCE / 'FifthChain7114.lean.txt'
audit_path = SOURCE / 'FifthChain7114.expected-audit.lean.txt'
old = old_path.read_bytes(); new = new_path.read_bytes(); audit = audit_path.read_bytes()
check('original_failed_source_identity', len(old) == 9679 and sha(old) == '62e17aa6f80bd5ca8992b8230926a5c155d0862f89266f8634c7de16dd33db96')
check('author_original_matches_actual_failed_source', old == (SOURCE / 'attempts/compile01/FifthChain7114.original.lean.txt').read_bytes())
check('repaired_source_identity', len(new) == 10671 and sha(new) == 'f5dbb97b11d07ca25908bc6fbb3819b4e4de4e98cfc8e2ad0c9bebaf23eff256')
new_blob = hashlib.sha1(b'blob ' + str(len(new)).encode() + b'\0' + new).hexdigest()
check('repaired_git_blob_identity', new_blob == '454ebcb831e44515f2e729da119266cf3397eacb')
raw_log = (ATTEMPT / '01-FifthChain7114/compile.stdout.log').read_bytes()
receipt = read(ATTEMPT / '01-FifthChain7114/compile.json')
check('actual_provider_compile_log_binding', len(raw_log) == receipt['stdout']['bytes'] == 1630 and
      sha(raw_log) == receipt['stdout']['sha256'] == 'b7ade8eb4789649f90e748452beb7ecb0945a054cb323e1a06e986572cdedcb4')
check('exact_two_original_error_sites', re.findall(r'FifthChain7114\.lean:(\d+):\d+: error:', raw_log.decode()) == ['31', '225'])
check('compile_failed_not_accepted', receipt['status'] == 'FAILED' and receipt['returncode'] == 1 and
      b'sorryAx' in raw_log and not list((ATTEMPT / 'work').rglob('*.olean')))
result = read(ATTEMPT / 'result.json'); provenance = read(ATTEMPT / 'original-artifact-manifest.json')
check('original_attempt_provenance', provenance['run_id'] == 51680464986 and provenance['job_id'] == 159754379137 and
      provenance['artifact_id'] == 17807400343 and result['source_commit'] == provenance['source_commit'] == 'a6370ecb089b0b1245957dc87f66485f14cb41a8')
check('no_original_successful_proof_stages', result['status'] == 'FAILED' and
      result['new_compiles'] == result['new_replays'] == result['new_imported_audits'] == result['old_dependency_compiles'] == result['old_dependency_replays'] == 0)
old_text, new_text = old.decode(), new.decode()
patch = ''.join(difflib.unified_diff(old_text.splitlines(True), new_text.splitlines(True),
                                   fromfile='FifthChain7114.original.lean.txt', tofile='FifthChain7114.lean.txt'))
check('saved_patch_is_exact_source_delta', patch == (SOURCE / 'attempts/compile01/explicit-scalar-cases.patch').read_text())
edits = [(tag, i + 1, j, k + 1, l) for tag, i, j, k, l in difflib.SequenceMatcher(a=old_text.splitlines(), b=new_text.splitlines()).get_opcodes() if tag != 'equal']
check('exactly_two_proof_body_replacements', edits == [('replace', 31, 31, 31, 43), ('replace', 225, 225, 237, 247)], edits)
header_pattern = r'^(?:private )?theorem\s+(\w+)(.*?)\s*:= by'
old_headers = re.findall(header_pattern, old_text, re.M | re.S)
new_headers = re.findall(header_pattern, new_text, re.M | re.S)
check('all_five_theorem_headers_byte_identical', len(old_headers) == len(new_headers) == 5 and old_headers == new_headers)
name = 'physical_fifth_chain_correlations'
public_type = dict(new_headers)[name]
check('public_type_byte_identical', public_type == dict(old_headers)[name])
check('audit_byte_identical_to_actual_attempt', len(audit) == 1750 and sha(audit) == '1a9d910668ccb1b0257010b11d739c0e61ed92c813f8bf0cf51fc4edec09b890' and
      audit == (ATTEMPT / 'work/audits/FifthChain7114Audit.lean').read_bytes())
example = re.findall(r'^example\s+(.*?)\s*:= by', audit.decode(), re.M | re.S)
check('full_audit_type_still_exact', len(example) == 1 and re.sub(r'\s+', ' ', public_type).strip() == re.sub(r'\s+', ' ', example[0]).strip())
check('imports_options_namespace_queries_unchanged',
      re.findall(r'^(?:import|namespace|open|set_option|#print axioms|end)\b.*$', old_text, re.M) ==
      re.findall(r'^(?:import|namespace|open|set_option|#print axioms|end)\b.*$', new_text, re.M))
saved = read(Path('/tmp/r89-fourth-gate-review-inputs.json'))['small_inputs']
helper = saved['research/checkpoints/serotine69-twozero-20261224/lean_source.py']['content']
assert sha(helper.encode()) == '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'
rules = types.ModuleType('retry_lexical_rules'); exec(compile(helper, '<pinned-original-helper>', 'exec'), rules.__dict__)
clean = rules.strip(new_text)
check('repaired_source_admission_no_banned_constructs', rules.imports(new_text) == ['P196.Prefix10176.FourthChain7114'] and
      not list(rules.banned_matches(clean)) and not list(rules.meta_matches(clean)) and
      not re.search(r'^[ \t]*(?:macro|macro_rules|syntax|declare_syntax_cat)\b', clean, re.M))
check('unchanged_single_public_endpoint', re.findall(r'^theorem\s+(\w+)', clean, re.M) == [name] and
      re.findall(r'^[ \t]*#print axioms\s+(\S+)', clean, re.M) == [name])

lower_private = [{'X': x, 'a': a, 'quotient': (x + a) // 10, 'Y': (x + 1) % 10 + (x + a) % 10}
                 for x in (9, 10) for a in (0, 1)]
upper_private = [{'X': x, 'a': a, 'Y': (x + 1) % 10 + (x + a) % 10}
                 for x in (15, 16, 17, 18) for a in (0, 1)]
lower_physical = [{'C4': x, 'carry': a, 'quotient': (x + a) // 10, 'D4': (x + 1) % 10 + (x + a) % 10}
                  for x in (9, 10, 11, 12, 13) for a in (0, 1)]
check('first_hunk_exhaustive_arithmetic_cases', all(r['quotient'] != 1 or r['Y'] < 4 for r in lower_private) and
      all(r['Y'] > 9 for r in upper_private))
check('second_hunk_exhaustive_arithmetic_cases', all(r['quotient'] != 1 or r['D4'] < 9 for r in lower_physical))
old_plan = read(ATTEMPT / 'original-plan.json'); plan = read(GATE / 'plan.json')
old_freeze = read(ATTEMPT / 'original-source-freeze.json'); freeze = read(GATE / 'source-freeze.json')
check('original_plan_and_freeze_preserved', sha((ATTEMPT / 'original-plan.json').read_bytes()) == '2fbb0116daa330b989a069fddd6762923f6e24cad0e27463ac07731237c92ca3' and
      sha((ATTEMPT / 'original-source-freeze.json').read_bytes()) == '9b678e846351381edef70c98418cea63c07ea6d3cb3798aec84e6747c7c0e39d')
check('plan_only_three_source_pins_changed', differences(old_plan, plan) == ['/modules/0/source/bytes', '/modules/0/source/git_blob', '/modules/0/source/sha256'])
check('freeze_only_three_source_pins_changed', differences(old_freeze, freeze) == ['/source/bytes', '/source/git_blob', '/source/sha256'])
check('new_plan_and_freeze_exact_bindings', sha((GATE / 'plan.json').read_bytes()) == '97c6c20a4af9a252ac5b11f7b375de1cf7e3cd1fe72d2933b882994f02b5d649' and
      sha((GATE / 'source-freeze.json').read_bytes()) == '3be5daaca33b3c6339767a02a0aa83a9385afe24bb36312df82ad3bcb10076f5' and
      freeze == plan['modules'][0] and freeze['source']['bytes'] == len(new) and freeze['source']['sha256'] == sha(new) and freeze['source']['git_blob'] == new_blob)
check('frozen_scope_one_one_five', plan['status'] == 'FROZEN_SOURCE_ONLY' and plan['expected_module_count'] == len(plan['modules']) == plan['expected_endpoint_count'] == len(freeze['endpoints']) == 1 and
      len(plan['accepted_project_modules']) == 5 and plan['original_dependency_proofs'] == 0)
original_preflight = read(ATTEMPT / 'preflight.json')
check('unchanged_original62_intake_scope', original_preflight['status'] == 'READY' and original_preflight['selected_member_count'] == 62 and
      len(original_preflight['dependencies']) == 5 and [d['module'] for d in original_preflight['dependencies']] == plan['accepted_project_modules'])
baseline = {
    'preflight_inputs.py': '95c2cd8b947a7915f367770d857d04639acb5b57887931caaed4e8e0ff7d66ec',
    'verify_fifth_chain.py': '1cb910927d579d6596fccd8786ef3a7e9fe319017039c59356b39a05cbb14fd9',
    'workflow.yml.txt': '1f84e5c11085f4b38fcff8aa2517d5b9bb378c5c8eb0eeaaa3f856d8efd9fbbd',
    'fourthchain-intake.json': '75cda396580cf08e9b7e109edbe9f1c5f61292049828c866c2723a59632af25d',
    'ninefourth-intake.json': '79ab6b11885e1ec7b748c07bb8d822d4787e6c43c71511daa89dab5b103e98c3',
    'furthergrowth-intake.json': '284b7b5c2220bed108f3ab71e702ec8c4fe87a740f76e2202d25a0b75c8c927b'}
for filename, expected in baseline.items():
    check('unchanged_' + filename, sha((GATE / filename).read_bytes()) == expected)
check('old_freeze_review_preserved_historically', (ATTEMPT / 'original-freeze-review.json').read_bytes() == (GATE / 'freeze-review.json').read_bytes())
report = {'status': 'NARROW_RETRY_STATIC_REVIEW_PASS_NATIVE_RETRY_REQUIRED', 'checks_passed': len(checks),
    'findings': [], 'checks': checks, 'native_invocations': 0, 'original51_scaffold_review_rerun': False,
    'original_source_sha256': sha(old), 'repaired_source_sha256': sha(new), 'repaired_source_bytes': len(new),
    'repaired_source_git_blob': new_blob, 'unchanged_audit_sha256': sha(audit),
    'patch_sha256': sha(patch.encode()), 'plan_sha256': sha((GATE / 'plan.json').read_bytes()),
    'source_freeze_sha256': sha((GATE / 'source-freeze.json').read_bytes()),
    'public_type': public_type, 'original_compile_stdout_sha256': sha(raw_log),
    'arithmetic_review': {'status': 'STATIC_EXACT_INTEGER_CASE_CHECKS_ONLY',
        'first_hunk_lower_cases': lower_private, 'first_hunk_upper_cases': upper_private,
        'second_hunk_lower_cases': lower_physical},
    'scope': {'new_modules': 1, 'new_endpoints': 1, 'accepted_imports': 5, 'selected_original_members': 62},
    'limitations': ['Repaired Lean has not been compiled or replayed by this review.',
                    'Original failed axiom output contains error-generated sorryAx; no accepted theorem/object is inferred.',
                    'No source/controller edits, workflow activation, ref mutation, or scaffold rerun.']}
(ATTEMPT / 'retry-review.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'status': report['status'], 'checks_passed': len(checks), 'findings': [], 'native_invocations': 0,
                  'original51_scaffold_review_rerun': False, 'plan_sha256': report['plan_sha256']}))
