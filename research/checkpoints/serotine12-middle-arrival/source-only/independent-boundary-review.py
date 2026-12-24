"""Source review and later-gate inventory only; no native or census calls."""
from pathlib import Path
import hashlib
import json
import re
import runpy
import sys

sys.dont_write_bytecode = True
WORK = Path('/workspace/scratch/a43c7950c7f3')
ROOT = WORK / 'lean-work'
OUT = ROOT / 'evidence/MiddleArrival/source-only'
H = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
lex = runpy.run_path(str(ROOT / 'evidence/PositiveTargetNative/lean_source.py'))
manifest_path = OUT / 'manifest.json'
assert H(manifest_path) == 'e01ae93082c407ad89989d5b7913f1a9f850aa75026815587754e6c0415e8ca9'
manifest = json.loads(manifest_path.read_text())
records = []
overrides = {}
for item in manifest['modules']:
    path = WORK / item['source']
    snapshot = WORK / item['snapshot']
    assert H(path) == item['sha256'] == H(snapshot)
    assert path.stat().st_size == item['bytes']
    overrides[item['module']] = path
    records.append({'module': item['module'], 'source': str(path), 'snapshot': str(snapshot),
                    'source_sha256': H(path), 'source_bytes': path.stat().st_size})

for stem, digest in [
    ('MiddleDefectScalar', '855083dd20df213b8f300fab34fe3c54ea59acf8f71ec534b964f8efb872c11a'),
    ('MiddleDefectPhysical', '1f9a2d02b91c6f32cbcc180657ed8f61daef81ca836d5d1a8dab1b0767405fd9')
]:
    name = 'P196.NeutralNineBoundaryClock.PredecessorTrace.' + stem
    path = ROOT / 'lean' / Path(*name.split('.')).with_suffix('.lean')
    snapshot = ROOT / 'evidence/MiddleDefect/source-only' / (stem + '.lean.txt')
    assert H(path) == digest == H(snapshot)
    overrides[name] = path
    records.append({'module': name, 'source': str(path), 'snapshot': str(snapshot),
                    'source_sha256': digest, 'source_bytes': path.stat().st_size})

all_endpoints = []
for rec in records:
    src = Path(rec['source']).read_text()
    clean = lex['strip'](src)
    assert not list(lex['banned_matches'](clean))
    assert not list(lex['meta_matches'](clean))
    namespace = re.search(r'^namespace (\S+)', clean, re.M).group(1)
    rec['endpoints'] = [namespace + '.' + n for n in re.findall(r'^#print axioms (\w+)$', clean, re.M)]
    rec['imports'] = lex['imports'](src)
    rec['status'] = 'SOURCE_ONLY_UNCOMPILED_NOT_ACCEPTED'
    all_endpoints.extend(rec['endpoints'])
assert [len(r['endpoints']) for r in records] == [6,2,2,1,2,2]
assert len(set(all_endpoints)) == 15

positive_hashes = {
    'PositiveTarget': 'a3e44d075eda8b9bc438702d6553f60062dc79d2ca08d3ebc42ba045d00ce155',
    'PositiveTargetPorts': 'cf2d79646dba75d3a64656501b57d9c5be0bf1385702d61058b696d828d9e079',
    'PositiveTargetExtreme': '35d8a068f22fbc58c12f4c217132c93eb4bdfa64b73cd4a275efde202545d6a8',
    'PositiveTargetTwoGain': '02c7fad6fef9ecbe1966268c2ac461d6da5db9a088bb57ca7ed42903bcdaa137',
    'PositiveTargetRetained': '83a3105eb2abf7799591d30960e4c4f0d1ac186df32fb9904c6eb90abbbfb6a5'
}
positive = {'P196.NeutralNineBoundaryClock.PredecessorTrace.' + k: v for k,v in positive_hashes.items()}
for name, digest in positive.items():
    path = ROOT / 'lean' / Path(*name.split('.')).with_suffix('.lean')
    assert H(path) == digest

accepted = {}
for p, key in [(ROOT/'closure_ready.json','modules'),
               (ROOT/'evidence/ci-run-51648398273/local_intake_receipt.json','objects'),
               (ROOT/'evidence/ci-run-51655106518/local_acceptance_receipt.json','pairs')]:
    for name, rec in json.loads(p.read_text())[key].items():
        accepted[name] = {'source_sha256': rec['source_sha256'], 'receipt': str(p), 'receipt_sha256': H(p)}

closure = {}
order = []


def visit(name):
    if not name.startswith('P196.') or name in closure:
        return
    path = overrides.get(name, ROOT / 'lean' / Path(*name.split('.')).with_suffix('.lean'))
    digest = H(path)
    if name in overrides:
        state = 'new pending later-gate source'
    elif name in positive:
        assert digest == positive[name]
        state = 'separate frozen030 pending prerequisite; excluded from new-target scope'
    else:
        assert name in accepted and digest == accepted[name]['source_sha256'], name
        state = 'accepted dependency source matches exact existing receipt'
    closure[name] = {'source': str(path), 'source_sha256': digest,
                     'status': state, 'imports': lex['imports'](path.read_text())}
    for dep in closure[name]['imports']:
        visit(dep)
    order.append(name)


for rec in records:
    visit(rec['module'])
assert set(overrides) <= set(closure)
assert set(positive) <= set(closure)
assert not any('.EighteenCharged.' in x or '.EighteenLiteral.' in x for x in closure)
assert 'P196.NeutralNineBoundaryClock.PredecessorTrace.PositiveTargetLocalControl' not in closure
closure_path = OUT / 'later-six-module-source-closure.json'
closure_path.write_text(json.dumps(closure, indent=2, sort_keys=True) + '\n')
new_order = [m for m in order if m in overrides]
inventory = {
    'status': 'SOURCE_INVENTORY_ONLY_NO_GATE_LAUNCH_OR_NATIVE_ACCEPTANCE',
    'scope': 'Six new modules and15 public endpoints; five frozen030 sources are pending prerequisites, never silently added to030 or to these new targets.',
    'modules': records, 'new_module_count': 6, 'new_endpoint_count': 15,
    'topological_new_module_order': new_order,
    'endpoints': all_endpoints,
    'separate030_pending_prerequisites': positive,
    'accepted_dependency_source_count': sum(r['status'].startswith('accepted') for r in closure.values()),
    'full_source_closure_count': len(closure),
    'full_source_closure_path': str(closure_path), 'full_source_closure_sha256': H(closure_path),
    'native_invocations': 0, 'checker_invocations': 0, 'trajectory_evaluations': 0,
    'frozen030_modified': False, 'active_registry_or_build_modified': False,
    'P196': 'UNRESOLVED'
}
inventory_path = OUT / 'later-six-module-inventory.json'
inventory_path.write_text(json.dumps(inventory, indent=2) + '\n')

review = {
    'status': 'PASS_SOURCE_SEMANTICS_AND_API_REVIEW_ONLY_NOT_LEAN_ACCEPTANCE',
    'reviewed_gain2_manifest_sha256': H(manifest_path),
    'source_bindings': records,
    'review_script_sha256': H(Path(__file__)),
    'native_invocations': 0, 'checker_invocations': 0, 'trajectory_evaluations': 0,
    'findings': {
        'EvenEntryRange': 'Already independently reviewed exact d77f7293 source: real high digit, raw reverse exits, original crop and pair cancellation give outputs>=3 or<=15, contradicting0 or18.',
        'EvenEntryPhysical': [
            'Accepted GainTwo.left20_two_gain_previous_nine supplies the same actual P(t-1), its predecessor9, original prefix carry and defect4/14. It needs no hC and none is added here.',
            'Odd t<228 implies0<t and t-1 even. The original hL edge from t-1 has target exactly t; the forward gain target remains(t+1)%228, including227->0.',
            'Both actual width equations, the four-cell source shape and the exact even run relation force the old prefix E nonempty. Splitting E=F++[z] therefore does not assume an exterior coefficient.',
            'The prefix exit is transported by exit_append. Actual even_defect_transport supplies the carry flip and run relation needed by the raw/crop obstruction.',
            'The two public source-shape exclusions hold for gain>=2, with the actual carry and full physical cap retained. No independent previous row is selected.'
        ],
        'MiddleArrival': [
            'The exact gain-two ports and retained-coefficient result force b13 when target defect6, then source a0 and w=1+i for w1/2.',
            'The complementary ports force b5 when target defect12, then a18 and w=16+i for w16/17.',
            'Both proofs keep a,b<=18 and the same inlet i<=1; no new pin witness or local carry choice is introduced. Their imported five-module positive-target chain remains pending030.'
        ],
        'MiddleArrivalPhysical': [
            'The actual_two_gain_target_pair witness retains the same P,s,z,p,q and source E,a,b. Option.some injectivity identifies its w with the supplied q.previous.',
            'The supplied refined odd edge identifies source and target carry. The supplied target strict band therefore selects carry0 for defect6 and carry1 for defect12.',
            'Exact target outputs and low port feed the two scalar entry lemmas, yielding the same actual source rows E++[0,13,4,4]++9^run or E++[18,5,14,14]++9^run.',
            'The new physical source exclusions eliminate both patterns using the original preceding even edge. The target remains(t+1)%228; the loop predecessor is not replaced.',
            'The refined edge and target strict band remain explicit hypotheses. A global actual trace still obtains these through the original hC assumption; the final consumer does not silently prove them from hw/hL alone.',
            'This excludes exact gain-two arrival into defect6/previous1,2 and defect12/previous16,17, only with target run<=18. It does not exclude longer positive gains, other middle predecessors or all cycles.'
        ],
        'MiddleDefectScalar': 'The public APIs use bounded actual coefficients/inlets and pin the same output z. Each private76-input Fin19*Fin2*Fin2 decide+kernel candidate remains uncompiled; its status is not promoted by this source review.',
        'MiddleDefectPhysical': 'Exact1f9a2d02 source was independently reviewed by research_map: all three same supplied states become total via accepted nineteen exclusion; actual pair equations and target pin retain original hC; Fin228 wrapper preserves226->227->0.'
    },
    'source_level_risks': [
        'No concrete semantic or API blocker was found. Elaborator/tactic behavior remains subject to the actual later native gate.',
        'The six new modules are not a two-module scope. They have15 public endpoints and depend on all five pending030 targets; the inventory records these separately.',
        'The preserved phase5 local Accept control is compatible with the new exclusion, which additionally requires a complete physical returning cap and its actual preceding edge.'
    ],
    'inventory_path': str(inventory_path), 'inventory_sha256': H(inventory_path),
    'P196': 'UNRESOLVED'
}
receipt = OUT / 'independent-boundary-review.json'
receipt.write_text(json.dumps(review, indent=2) + '\n')
print(json.dumps({'status': review['status'], 'new_modules': 6, 'new_endpoints': 15,
                  'accepted_dependency_sources': inventory['accepted_dependency_source_count'],
                  'full_source_closure': len(closure),
                  'receipt_sha256': H(receipt), 'inventory_sha256': H(inventory_path),
                  'closure_sha256': H(closure_path)}, indent=2))
