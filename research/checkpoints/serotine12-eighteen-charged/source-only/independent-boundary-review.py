"""Read-only source/coverage review; never evaluate an original trajectory.

This script writes only its review receipts. It does not run the generator,
Lean, a checker, a compiler, a native decision procedure, or a graph scan.
"""
from pathlib import Path
import ast
import hashlib
import json
import re
import runpy
import sys

sys.dont_write_bytecode = True
ROOT = Path('/workspace/scratch/a43c7950c7f3/lean-work')
ARCH = ROOT / 'evidence/EighteenCharged/source-only'
PREFIX = 'P196.NeutralNineBoundaryClock.EighteenCharged'
NS = 'NeutralNineBoundaryClock.EighteenCharged'
EXPECTED_MANIFEST = '788b40881c29d057b4ac55db5b64e25b39959a47314bce1198175c3439dda6a8'
LEX_PATH = ROOT / 'evidence/PositiveTargetNative/lean_source.py'
lex = runpy.run_path(str(LEX_PATH))
checks = []


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(label, condition):
    checks.append({'check': label, 'passed': bool(condition)})
    if not condition:
        raise AssertionError(label)


manifest_path = ARCH / 'manifest.json'
manifest = json.loads(manifest_path.read_text())
check('exact requested manifest', sha(manifest_path) == EXPECTED_MANIFEST)
generator = ROOT / 'prepare_eighteen_charged_sources.py'
ast.parse(generator.read_text())
checks.append({'check': 'generator Python syntax only; generator not executed', 'passed': True})
expected_modules = ([PREFIX + '.Domain'] +
                    [PREFIX + f'.Cases.Pair{q:02d}' for q in range(38)] +
                    [PREFIX + '.Certificate', PREFIX + '.Actual'])
bindings = manifest['all_source_bindings']
check('exact 41-module inventory', [x['module'] for x in bindings] == expected_modules)
check('declared 41 modules', manifest['new_module_count'] == 41)
check('declared 42 endpoints', manifest['new_endpoint_count'] == 42)
source = {}
flat = {}
for item in bindings:
    path = ROOT / item['path']
    snapshot = ARCH / (str(path.relative_to(ROOT / 'lean/P196/NeutralNineBoundaryClock/EighteenCharged')) + '.txt')
    raw = path.read_bytes()
    check(item['module'] + ': source hash', sha(path) == item['sha256'])
    check(item['module'] + ': source byte count', len(raw) == item['bytes'])
    check(item['module'] + ': frozen snapshot identity', snapshot.read_bytes() == raw)
    src = raw.decode()
    clean = lex['strip'](src)
    check(item['module'] + ': no forbidden proof placeholders', not list(lex['banned_matches'](clean)))
    check(item['module'] + ': no forbidden metaprogramming', not list(lex['meta_matches'](clean)))
    prints = re.findall(r'^#print axioms (\w+)$', clean, re.M)
    check(item['module'] + ': exact endpoint inventory', [NS + '.' + n for n in prints] == item['endpoints'])
    source[item['module']] = src
    flat[item['module']] = ''.join(clean.split())
check('aggregate endpoint inventory', [n for x in bindings for n in x['endpoints']] == manifest['registered_endpoints'])
check('42 unique endpoints', len(set(manifest['registered_endpoints'])) == 42)

domain = source[PREFIX + '.Domain']
check('Domain imports original predicate and accepted charge theorem', lex['imports'](domain) == [
    'P196.NeutralNineBoundaryClock.NineteenLiteral.Domain', 'P196.NeutralNineLeftCharge.Main'])
check('remaining first coefficient range is exactly 4..18', '∀a:Fin15,∀b:Fin19,' in flat[PREFIX + '.Domain'])
check('charge is signed Int subtraction before modulo',
      'b.val≠9→(((a.val+4:Nat):Int)-(b.val:Int))%11=rhot→' in flat[PREFIX + '.Domain'])
check('same original 228-edge word predicate',
      'NineteenLiteral.originalFollows228t([a.val+4,b.val]++List.replicate189)=false' in flat[PREFIX + '.Domain'])
phases = []
for q in range(38):
    name = PREFIX + f'.Cases.Pair{q:02d}'
    check(name + ': only Domain import', lex['imports'](source[name]) == [PREFIX + '.Domain'])
    check(name + ': exact two-phase statement and kernel candidate',
          f'theoremphase_pair_{q:02d}_rejects:∀j:Fin2,RemainingAt({2*q}+j.val):=bydecide+kernel' in flat[name])
    phases.extend([2*q, 2*q+1])
check('38 disjoint pairs cover all 76 phases exactly once', phases == list(range(76)))
cert = source[PREFIX + '.Certificate']
expected_imports = [PREFIX + f'.Cases.Pair{q:02d}' for q in range(38)] + [
    f'P196.NeutralNineBoundaryClock.EighteenLiteral.Rows.A{a:02d}' for a in range(4)] + [
    'P196.NeutralNineBoundaryClock.NineteenLiteral.Certificate']
check('Certificate imports exactly the 38 new pairs and five reuse modules', lex['imports'](cert) == expected_imports)
range_line = next(line for line in cert.splitlines() if 'have hcases : q=' in line)
check('symbolic q disjunction is exhaustive 0..37', [int(x) for x in re.findall(r'q=(\d+)', range_line)] == list(range(38)))
check('symbolic assembly uses each phase pair once',
      re.findall(r'using phase_pair_(\d\d)_rejects', cert) == [f'{q:02d}' for q in range(38)])
check('phase reconstruction keeps original t', '2*(t/2)+t%2=t' in flat[PREFIX + '.Certificate'])
check('second coefficient9 reuses accepted nineteen theorem',
      'exactNineteenLiteral.follows_228_eq_falseathaht' in flat[PREFIX + '.Certificate'])
check('first coefficients0..3 each reuse the original row theorem',
      re.findall(r'exact EighteenLiteral.fresh_row(\d\d)_rejects b t hb hnine ht', cert) == ['00', '01', '02', '03'])
check('remaining coefficient is exactly a-4 with reconstruction',
      'remaining_rejectstht⟨a-4,byomega⟩⟨b,hb⟩hnine' in flat[PREFIX + '.Certificate'] and
      'a-4+4=a' in flat[PREFIX + '.Certificate'])
check('certificate retains explicit charge premise',
      '(hcharge:((a:Int)-(b:Int))%11=rhot)' in flat[PREFIX + '.Certificate'])
check('no unrestricted survivors emptiness is asserted', 'survivors' not in lex['strip'](cert))
actual = source[PREFIX + '.Actual']
check('Actual imports certificate and accepted nineteen exclusion', lex['imports'](actual) == [
    PREFIX + '.Certificate', 'P196.NeutralNineBoundaryClock.NineteenLiteral.Exclusion'])
check('no odd carry-clock hypothesis is introduced', re.search(r'\bhC\b', lex['strip'](actual)) is None)
check('physical charge comes from accepted left20_charge_rows', 'left20_charge_rows P hw hL t ht' in actual)
check('phase change uses rho definition and modulo idempotence', 'simpa only [rho,Nat.mod_mod] using hc' in actual)
check('physical original trajectory uses 228 edges and actual t', 'physical_follows P hw hL 228 t' in actual)
check('original private physical theorem is reused verbatim by name',
      '`P196.NeutralNineBoundaryClock.NineteenLiteral.Actual' in actual and
      '`NeutralNineBoundaryClock.NineteenLiteral.physical_follows' in actual)
check('tail17 derives accepted tail18 first', 'NineteenLiteral.tail_at_most_eighteen P hw hL t ht' in actual)

charge_path = ROOT / 'lean/P196/NeutralNineLeftCharge/Data.lean'
charge_source = charge_path.read_text()
residues = ast.literal_eval(re.search(r'def residues : List Int :=\s*(\[[^]]+\])', charge_source).group(1))
check('exact accepted residue source hash', sha(charge_path) == manifest['accepted_charge_source_sha256'])
check('76 residue values in the canonical nonnegative range', len(residues) == 76 and all(0 <= x < 11 for x in residues))
# Only static coefficient/charge arithmetic is counted here. No follows call.
compatible = {(a,b,t) for a in range(4,19) for b in range(19) if b != 9
              for t in range(76) if (a-b) % 11 == residues[t]}
counts = [sum(1 for _,_,t in compatible if t in (2*q,2*q+1)) for q in range(38)]
check('charge-compatible input count is exactly 1865', len(compatible) == 1865 == manifest['charge_compatible_input_count'])
check('per-pair counts match frozen manifest', counts == manifest['per_phase_pair_counts'])
check('shard compatible-input range is 44..52', min(counts) == 44 and max(counts) == 52)
check('Python positive-divisor modulo matches Lean Int.emod definition',
      all((d % 11) == (d % 11 if d >= 0 else 11 - ((-d-1) % 11 + 1)) for d in range(-18,19)))

batch_path = ROOT / 'evidence/EighteenBatch1Static/serotine12-left20-literal/inputs.json'
batch = json.loads(batch_path.read_text())
expected_pending = (['P196.NeutralNineBoundaryClock.EighteenLiteral.Domain'] +
                    [f'P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A{a:02d}B{b:02d}'
                     for a in range(4) for b in range(19) if b != 9] +
                    [f'P196.NeutralNineBoundaryClock.EighteenLiteral.Rows.A{a:02d}' for a in range(4)])
check('reuse batch contains exactly the expected 77 pending modules', set(batch['target_modules']) == set(expected_pending))
for name in expected_pending:
    rec = batch['source_closure'][name]
    check(name + ': unchanged frozen batch source', sha(ROOT / rec['path']) == rec['sha256'])

known = {}
for p, key in [(ROOT/'closure_ready.json','modules'),
               (ROOT/'evidence/ci-run-51648398273/local_intake_receipt.json','objects'),
               (ROOT/'evidence/ci-run-51655106518/local_acceptance_receipt.json','pairs')]:
    for name, rec in json.loads(p.read_text())[key].items():
        known[name] = {'sha256': rec['source_sha256'], 'receipt': str(p), 'receipt_sha256': sha(p)}
new_names = set(expected_modules)
pending_names = set(expected_pending)
closure = {}


def visit(name):
    if not name.startswith('P196.') or name in closure:
        return
    path = ROOT / 'lean' / Path(*name.split('.')).with_suffix('.lean')
    text = path.read_text()
    digest = sha(path)
    if name in new_names:
        status = 'new source-only candidate'
    elif name in pending_names:
        status = 'existing batch1 source; acceptance still required'
    else:
        check(name + ': accepted dependency source binding', name in known and digest == known[name]['sha256'])
        status = 'existing accepted dependency source matches receipt'
    closure[name] = {'source_path': str(path), 'source_sha256': digest, 'status': status,
                     'imports': lex['imports'](text)}
    for dep in closure[name]['imports']:
        visit(dep)


visit(PREFIX + '.Actual')
check('all new modules occur in the actual-consumer dependency closure', new_names <= set(closure))
essential_pending = pending_names - {'P196.NeutralNineBoundaryClock.EighteenLiteral.Domain'}
check('all 76 reused pending case and row modules occur in the closure', essential_pending <= set(closure))
check('old eighteen Domain is unnecessary for this consumer', 'P196.NeutralNineBoundaryClock.EighteenLiteral.Domain' not in closure)
check('no old unfiltered eighteen Certificate is imported',
      'P196.NeutralNineBoundaryClock.EighteenLiteral.Certificate' not in closure)
check('no eighteen uncharged Actual or Exclusion is imported',
      not ({'P196.NeutralNineBoundaryClock.EighteenLiteral.Actual',
            'P196.NeutralNineBoundaryClock.EighteenLiteral.Exclusion'} & set(closure)))
closure_path = ARCH / 'independent-source-closure.json'
closure_path.write_text(json.dumps(closure, indent=2, sort_keys=True) + '\n')

result = {
    'status': 'PASS_SOURCE_SEMANTICS_AND_STATIC_COVERAGE_ONLY_NOT_LEAN_ACCEPTANCE',
    'manifest_sha256': EXPECTED_MANIFEST,
    'generator_sha256': sha(generator),
    'review_script_sha256': sha(Path(__file__)),
    'canonical_source_parser_sha256': sha(LEX_PATH),
    'new_module_count': 41, 'new_endpoint_count': 42,
    'charge_compatible_inputs': 1865, 'per_phase_pair_counts': counts,
    'source_closure_modules': len(closure),
    'accepted_dependency_source_count': sum(x['status'].startswith('existing accepted') for x in closure.values()),
    'pending_batch1_dependency_count': 76,
    'unchanged_batch1_sources_checked': 77,
    'review_script_correction': 'First static run expected all77 batch targets in the closure; source inspection showed the unused Domain is omitted, leaving72 cases plus4 rows. Failed script/log preserved; mathematical sources unchanged.',
    'source_closure_path': str(closure_path), 'source_closure_sha256': sha(closure_path),
    'native_invocations': 0, 'checker_invocations': 0, 'trajectory_evaluations': 0,
    'static_charge_arithmetic_only': True,
    'checks_passed': len(checks), 'checks_failed': 0, 'checks': checks,
    'semantic_findings': [
        'The eighteen trailing nines have alternating sum zero. The signed coefficient difference a-b is the exact original full-row charge.',
        'left20_charge_rows derives the charge from only original width20 and LeftCaps228; no hC or extra physical charge premise enters Actual.',
        'Only the frame phase is reduced modulo76. physical_follows begins at the same P(t%228), and no rows separated by76 are identified.',
        'The proof partitions b=9 first, then a<4, then a=4..18 and b!=9. The first two branches reuse existing results; the last branch retains the exact signed charge.',
        'Every original phase0..75 occurs exactly once in the38 two-phase candidates. The horizon remains228 and originalFollows is the accepted transparent original predicate.',
        'The certificate states only charge-compatible rejection, not unrestricted free-domain emptiness. The physical no-row and tail17 statements nevertheless keep exactly hw and hL.',
        'The accepted nineteen tail bound removes tails19 and20; the run18 decomposition has a one-cell prefix and is rejected by the new physical two-coefficient theorem.'
    ],
    'remaining_verification': [
        'The76 reused batch1 sources must actually pass their outstanding native build/replay/audit gate before dependency acceptance can be claimed; the surrounding batch has77 targets.',
        'All41 charged modules require strict Lean compilation, official same-object replay and exact imported endpoint audits.',
        'Source-level elaboration review found no concrete blocker; this is not compiler evidence. Closed-numeral conversion, private-name reuse and tactic simplifications remain subject to real compilation.',
        'The44..52 figures count only charge-compatible follows obligations. Every two-phase Fin15*Fin19 decision also checks implication antecedents; no runtime or memory bound is inferred.'
    ],
    'P196': 'UNRESOLVED'
}
receipt = ARCH / 'independent-boundary-review.json'
receipt.write_text(json.dumps(result, indent=2) + '\n')
md = '''# Charged eighteen-tail source review

Status: PASS for source semantics and static coverage only. No Lean build,
checker replay, trajectory evaluation, or acceptance claim occurred.

The reviewed manifest is `%s`. All41 new source files match their frozen
snapshots and all42 endpoint declarations. All77 batch1 source files remain
byte-identical. This consumer imports76 of them:72 cases and4 rows; it does
not need their standalone Domain. Native acceptance is still required.

The actual-row theorem uses only the original width and closed LEFT20 cap.
It derives the signed charge from the accepted left20_charge_rows theorem.
The eighteen-nine suffix cancels in alternatingSum, so the condition is
exactly `(a-b) %% 11 = rho(t)`, with subtraction in Int. It does not truncate
negative differences to zero.

The coefficient partition is complete: b=9 reuses nineteen-tail rejection;
a=0..3 with b!=9 reuses the four existing row assemblies; a=4..18 with b!=9
uses the charge-compatible domain. The38 disjoint phase pairs cover all76
literal phases. Static charge arithmetic gives1865 compatible starts and
44..52 per pair. No original transition was evaluated by this review.

The proof carries the same original physical word at t%%228 into the same
228-edge originalFollows predicate. Modulo76 is used only for frame phase
and rho. The retained physical theorem therefore does not identify rows
76 apart and adds no odd carry-clock hypothesis.

The unfiltered free-domain emptiness claim is deliberately absent. The
charge-compatible certificate is sufficient for the same physical row
exclusion and tail<=17 statement because the charge is derived internally.
The old unfiltered eighteen Certificate, Actual and Exclusion are not in
the dependency closure.

All source-level proof/API checks found no concrete blocker. The two-phase
decision candidates, symbolic assembly and physical wrapper remain
uncompiled. Closed-numeral conversion, private theorem reuse and tactic
simplification must still be checked by the real gate. The compatible
input counts do not establish a runtime or memory guarantee.

The read-only source closure has%d modules:41 new candidates,76 pending
batch1 reuse modules and%d accepted dependency sources whose exact hashes
match their existing receipts. The review passed%d static checks.
P196 remains unresolved.
''' % (EXPECTED_MANIFEST, len(closure), result['accepted_dependency_source_count'], len(checks))
(ARCH / 'independent-boundary-review.md').write_text(md)
print(json.dumps({'status': result['status'], 'checks_passed': len(checks),
                  'closure_modules': len(closure), 'accepted_dependencies': result['accepted_dependency_source_count'],
                  'receipt_sha256': sha(receipt),
                  'markdown_sha256': sha(ARCH/'independent-boundary-review.md'),
                  'closure_sha256': sha(closure_path)}, indent=2))
