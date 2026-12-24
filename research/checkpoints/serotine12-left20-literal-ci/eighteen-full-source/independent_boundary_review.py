"""Read-only source partition audit. Never imports or evaluates P196 dynamics."""
from pathlib import Path
from collections import Counter
import hashlib
import json
import re
import sys

WORK = Path('/workspace/scratch/a43c7950c7f3/lean-work')
OUT = WORK / 'evidence/EighteenLiteralSplit'
LEAN = WORK / 'lean'
PREFIX = 'P196.NeutralNineBoundaryClock.EighteenLiteral'
NS = 'NeutralNineBoundaryClock.EighteenLiteral'
OLD = 'NeutralNineBoundaryClock.NineteenLiteral.originalFollows'
AA = list(range(19))
BB = [b for b in range(19) if b != 9]
checks = []


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(name, condition, details=None):
    item = {'check': name, 'passed': bool(condition)}
    if details is not None:
        item['details'] = details
    checks.append(item)


def compact(text):
    # Generated modules use only simple documentation comments. This
    # normalizer is used for these new module templates, not Lean parsing.
    text = re.sub(r'/\-.*?\-/', '', text, flags=re.S)
    text = re.sub(r'--[^\n]*', '', text)
    return ''.join(text.split())


def imports(text):
    result = []
    for match in re.finditer(r'^import\s+([^\n]+)', text, flags=re.M):
        result.extend(match.group(1).split('--', 1)[0].split())
    return result


manifest_path = OUT / 'manifest.json'
registry_path = OUT / 'registry-fragment.json'
closure_path = OUT / 'source-closure.json'
manifest = json.loads(manifest_path.read_text())
registry_all = json.loads(registry_path.read_text())
registry = registry_all['NeutralNineEighteenLiteralSplit']
closure = json.loads(closure_path.read_text())
modules = manifest['modules']
check('frozen_manifest_identity', sha(manifest_path) ==
      '73cb9193d32b4d10ee55f2ebafcf4dfbd12169a250b3bfd2271eac00bb9e43ad')

expected_cases = {
    f'{PREFIX}.Cases.A{a:02}B{b:02}': (a, b) for a in AA for b in BB
}
expected_rows = {f'{PREFIX}.Rows.A{a:02}': a for a in AA}
expected_modules = set(expected_cases) | set(expected_rows) | {
    f'{PREFIX}.{name}' for name in ['Domain', 'Certificate', 'Actual', 'Exclusion']
}
check('exact_365_module_domain', set(modules) == expected_modules)
check('exact_342_disjoint_fresh_pairs', len(expected_cases) == 342)
check('exact_25992_fresh_starts', len(expected_cases) * 76 == 25992)
check('full_27436_including_1444_reused', 342 * 76 + 19 * 76 == 27436)

options = '''
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
'''
all_declared = {}

for module, item in modules.items():
    source = WORK / item['relative_path']
    snapshot = OUT / item['snapshot']
    check(f'{module}:source_hash', sha(source) == item['source_sha256'])
    check(f'{module}:snapshot_bytes', source.read_bytes() == snapshot.read_bytes())
    check(f'{module}:absolute_path', source.resolve() == Path(item['path']).resolve())
    check(f'{module}:byte_count', source.stat().st_size == item['bytes'])
    text = source.read_text()
    names = re.findall(r'^theorem\s+(\w+)', text, flags=re.M)
    full_names = [f'{NS}.{name}' for name in names]
    check(f'{module}:public_endpoint_manifest', full_names == item['endpoints'])
    for endpoint in full_names:
        check(f'{endpoint}:unique', endpoint not in all_declared)
        all_declared[endpoint] = module

for module, (a, b) in expected_cases.items():
    item = modules[module]
    text = (WORK / item['relative_path']).read_text()
    name = f'case_a{a:02}_b{b:02}_follows_228_eq_false'
    expected = f'''
import P196.NeutralNineBoundaryClock.NineteenLiteral.Domain
namespace {NS}
{options}
theorem {name} :
    ∀ t : Fin 76,
      {OLD} 228 t.val
        ([{a},{b}]++List.replicate 18 9) = false := by
  decide +kernel
#print axioms {name}
end {NS}
'''
    check(f'{module}:entire_code_template', compact(text) == compact(expected))
    check(f'{module}:pair_metadata',
          (item['coefficient_a'], item['coefficient_b']) == (a, b))
    check(f'{module}:phase_horizon_metadata',
          item['phase_count'] == 76 and item['trajectory_horizon'] == 228)

for module, a in expected_rows.items():
    text = (WORK / modules[module]['relative_path']).read_text()
    import_text = '\n'.join(
        f'import {PREFIX}.Cases.A{a:02}B{b:02}' for b in BB)
    disjunction = ' ∨ '.join(f'b = {b}' for b in BB)
    branches = ' | '.join('rfl' for _ in BB)
    calls = '\n'.join(
        f'  · exact case_a{a:02}_b{b:02}_follows_228_eq_false ⟨t,ht⟩'
        for b in BB)
    name = f'fresh_row{a:02}_rejects'
    expected = f'''
{import_text}
namespace {NS}
{options}
theorem {name} (b t : Nat)
    (hb : b < 19) (hbnine : b ≠ 9) (ht : t < 76) :
    {OLD} 228 t
      ([{a},b]++List.replicate 18 9) = false := by
  have hcases : {disjunction} := by omega
  rcases hcases with {branches}
{calls}
#print axioms {name}
end {NS}
'''
    check(f'{module}:entire_code_template', compact(text) == compact(expected))

certificate_path = LEAN / 'P196/NeutralNineBoundaryClock/EighteenLiteral/Certificate.lean'
certificate = certificate_path.read_text()
old_path = OUT / 'monolithic-uncompiled/Certificate.lean.txt'
old = old_path.read_text()
check('old_candidate_archived_exactly', sha(old_path) ==
      '3098520ee8eaadcca8b6a02e0f63098743efd7642d59c758ad50862f02fce0d3')
check('new_certificate_identity', sha(certificate_path) ==
      '48ebdba91f5dadebfcb8dcdfbe6fc500eb033052ce8fcd1b64bede2ee3afec9f')
tail_marker = 'private theorem rejects (a b t : Nat)'
check('old_b9_and_survivor_tail_byte_identical',
      certificate[certificate.index(tail_marker):] == old[old.index(tail_marker):])
sig_marker = 'private theorem fresh_rejects :'
old_signature = old[old.index(sig_marker):].split(':= by', 1)[0]
new_signature = certificate[certificate.index(sig_marker):].split(':= by', 1)[0]
check('fresh_rejects_interface_byte_identical', old_signature == new_signature)

cert_imports = [f'{PREFIX}.Domain',
                'P196.NeutralNineBoundaryClock.NineteenLiteral.Certificate']
cert_imports += [f'{PREFIX}.Rows.A{a:02}' for a in AA]
check('certificate_imports_exact', imports(certificate) == cert_imports)
helper = certificate[certificate.index('private theorem fresh_rejects_by_coefficients'):]
helper = helper[:helper.index('/-- Preserve the original fresh-domain interface')]
disjunction = ' ∨ '.join(f'a = {a}' for a in AA)
branches = ' | '.join('rfl' for _ in AA)
calls = '\n'.join(
    f'  · exact fresh_row{a:02}_rejects b t hb hbnine ht' for a in AA)
expected_helper = f'''
private theorem fresh_rejects_by_coefficients (a b t : Nat)
    (ha : a < 19) (hb : b < 19) (hbnine : b ≠ 9) (ht : t < 76) :
    {OLD} 228 t
      ([a,b]++List.replicate 18 9) = false := by
  have hcases : {disjunction} := by omega
  rcases hcases with {branches}
{calls}
'''
check('symbolic_first_coefficient_assembly_exact',
      compact(helper) == compact(expected_helper))
fresh_body = certificate[certificate.index(sig_marker):certificate.index(tail_marker)]
expected_fresh = f'''
{new_signature}:= by
  intro a b hb t
  have hblt : b < 19 := List.mem_range.mp (List.mem_filter.mp hb).1
  have hbnine : b ≠ 9 := by
    intro heq
    subst b
    simp at hb
  exact fresh_rejects_by_coefficients a.val b t.val
    a.isLt hblt hbnine t.isLt
'''
check('symbolic_fresh_interface_assembly_exact',
      compact(fresh_body) == compact(expected_fresh))
check('no_decide_in_symbolic_certificate', 'decide' not in compact(certificate))

unchanged = {
    'Domain': 'c46e9792db65d2a9a8e36261acdc42b11cc6dff93a3061194a352485b40ce076',
    'Actual': '37bd1d68e98d533cb05255094b6131eb7425bc47b2802be8182bfead74830bfc',
    'Exclusion': 'dc93a0a26df2da1e4891b66b0f74b28d014545c56880986191faf22d6d849478',
}
for name, expected_hash in unchanged.items():
    source = LEAN / f'P196/NeutralNineBoundaryClock/EighteenLiteral/{name}.lean'
    archive = OUT / f'checkpoint7-unchanged/{name}.lean.txt'
    check(f'unchanged_{name}_identity', sha(source) == expected_hash)
    check(f'unchanged_{name}_archive', source.read_bytes() == archive.read_bytes())

check('registry_exact_module_set', set(registry['modules']) == expected_modules)
check('registry_no_duplicate_module', len(registry['modules']) == 365)
check('registry_roots_exact', registry['roots'] == registry['modules'])
check('registry_exact_367_endpoints',
      len(registry['endpoints']) == len(set(registry['endpoints'])) == 367)
check('registry_endpoint_names_exact', set(registry['endpoints']) == set(all_declared))
check('registry_endpoint_ownership_exact', registry['endpoint_modules'] == all_declared)
order = {module: i for i, module in enumerate(registry['modules'])}
for module in registry['modules']:
    source = WORK / modules[module]['relative_path']
    for dependency in imports(source.read_text()):
        if dependency in order:
            check(f'{module}:topological:{dependency}', order[dependency] < order[module])

check('closure_exact_count', len(closure) == 505)
statuses = Counter(item['status'] for item in closure.values())
check('closure_status_partition', dict(statuses) == manifest['closure_status_counts'])
for module, item in closure.items():
    source = WORK / item['path']
    check(f'{module}:closure_hash', sha(source) == item['source_sha256'])
    actual_imports = sorted(set(imports(source.read_text())))
    check(f'{module}:closure_imports', actual_imports == sorted(item['imports']))
    for dependency in actual_imports:
        if dependency.startswith('P196.'):
            check(f'{module}:closure_complete:{dependency}', dependency in closure)

for module, expected_hash in manifest['active_nineteen_source_hashes_unchanged'].items():
    source = LEAN / (module.replace('.', '/') + '.lean')
    check(f'{module}:active_nineteen_unchanged', sha(source) == expected_hash)

failed = [item for item in checks if not item['passed']]
result = {
    'status': 'PASS_STATIC_SOURCE_PARTITION_ONLY' if not failed else 'FAIL_STATIC_SOURCE_PARTITION',
    'reviewer': 'root/boundary_converse under root Agent12 task',
    'audit_script_sha256': sha(Path(__file__)),
    'inputs_sha256': {
        'manifest.json': sha(manifest_path),
        'registry-fragment.json': sha(registry_path),
        'source-closure.json': sha(closure_path),
        'Certificate.lean': sha(certificate_path),
    },
    'counts': {
        'fresh_fixed_pairs': 342, 'phases_each': 76, 'horizon': 228,
        'fresh_starts': 25992, 'nineteen_reused_starts': 1444, 'complete_starts': 27436,
        'symbolic_row_modules': 19, 'eighteen_modules': 365,
        'eighteen_endpoints': 367, 'source_closure_modules': 505,
        'checks': len(checks), 'failed_checks': len(failed),
    },
    'closure_status_counts': dict(statuses),
    'native_invocations': 0, 'trajectory_evaluations': 0, 'source_mutations': 0,
    'scope_limit': 'Source text, coverage, reuse, hashes, dependency closure and registry only. No Lean elaboration, kernel acceptance, finite trajectory result, or runtime/resource sufficiency is established.',
    'failed_checks': failed,
    'checks': checks,
}
report_path = OUT / 'independent-boundary-review.json'
report_path.write_text(json.dumps(result, indent=2, ensure_ascii=False) + '\n')
print(json.dumps({
    'status': result['status'], 'counts': result['counts'],
    'report_path': str(report_path), 'report_sha256': sha(report_path),
    'failed_checks': failed,
}, indent=2, ensure_ascii=False))
sys.exit(1 if failed else 0)
