"""Bind the new K3 rows to accepted606 and the exact repaired-parent API."""
from pathlib import Path
import hashlib
import json
import re

B = Path('/workspace/library-files/.p196-ffba-runtime39-private')
D = B / 'root61/review_k3_rows'
A = B / 'accepted606_original_annex'
H = lambda x: hashlib.sha256(x).hexdigest()
core = json.loads((A / 'core606.json').read_text())
origins = json.loads((A / 'accepted606_origins.json').read_text())
assert H((A / 'core606.json').read_bytes()) == '0b0c58ebffd3957fbe4a7a114d4d42e8992f9ddd8214263752ab9e86fad9711b'
source = (D / 'source.lean').read_text()
apis = json.loads((D / 'api_contracts.json').read_text())
binding = json.loads((D / 'author_binding.json').read_text())
checks, suppliers, texts = [], [], {}

def check(name, condition):
    checks.append({'name': name, 'passed': bool(condition)})
    assert condition, name

check('entire new source', H(source.encode()) == 'dbf1ac7ddf5f5077698f6dc6baa64e91a4a24102d36bbbf0859236e3f84dd5d4')
check('entire author binding', H((D / 'author_binding.json').read_bytes()) == '024056aed8852a13399a9f134fe27e8b9518a4d0d6dadfa7ad1edf8670e9e604')
check('complete API packet', H((D / 'api_contracts.json').read_bytes()) == 'f87e9e4f27faf6b706f4cb04e7ed6d11e66731efbd4b2ac883ca39aa99df2871')
parent = 'P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeLater'
failed = (B / 'root61/k3_projection_repair/failed_source.lean.txt').read_text()
repair = json.loads((B / 'root61/k3_projection_repair/repair.json').read_text())
check('exact prior failed parent source', H(failed.encode()) == '2abb2f4a654e82b743d510bf846cf51a410744c4c90b7bb982f62603a10835e0')
for module in sorted({api['module'] for api in apis}):
    matches = [(i, p, o) for i, (p, o) in enumerate(zip(core['pairs'], origins), 1)
               if p['module'] == o['module'] == module]
    check('unique accepted supplier: ' + module, len(matches) == 1)
    number, p, o = matches[0]
    data = Path(o['source']).read_bytes()
    check('full accepted source pin: ' + module, H(data) == p['source_sha256'] == o['source_sha256'])
    texts[module] = data.decode()
    declared = {x['source_sha256'] for x in apis if x['module'] == module}
    if module == parent:
        check('explicit failed-to-corrected parent binding',
              declared == {repair['original_source_sha256']} and
              p['source_sha256'] == repair['corrected_source_sha256'] and number == 606)
        check('exact proof-local inverse', texts[module].replace(repair['after'], repair['before']) == failed)
    else:
        check('unchanged supplier identity: ' + module, declared == {p['source_sha256']})
    out = D / 'support' / (module.replace('.', '/') + '.lean')
    out.parent.mkdir(parents=True, exist_ok=True)
    assert not out.exists()
    out.write_bytes(data)
    suppliers.append({'accepted_number': number, 'module': module, 'source_sha256': p['source_sha256'],
                      'object_sha256': p['object_sha256'], 'source_path': o['source'],
                      'declared_author_source_sha256': sorted(declared), 'review_snapshot': str(out.relative_to(D))})

for api in apis:
    check('complete actual API: ' + api['name'], api['full_text'] in texts[api['module']])
    if api['module'] == parent:
        check('identical historical/current API: ' + api['name'], api['full_text'] in failed)

headers = []
for m in re.finditer(r'^(?:private )?theorem ([A-Za-z0-9_]+)', source, re.M):
    headers.append({'name': m.group(1), 'header': source[m.start():source.index(':= by', m.end()) + 2]})
check('four new bodies', len(headers) == 4)
check('three new definitions', len(re.findall(r'^(?:def|abbrev) ', source, re.M)) == 3)
check('two exact endpoint audits', re.findall(r'^#print axioms (\S+)', source, re.M) == [
    'nine_downstream_head_rows', 'returning_phase43_three_later_rows'])
check('no proof escape', re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b', source) is None)
check('fixed options', all(x in source for x in ['set_option autoImplicit false',
    'set_option Elab.async false', 'set_option maxHeartbeats 4000000']))
check('literal complete parent output retained',
      '∧ ThreeActualTrace Q ∧ ThreeLaterTrace Q ∧ ThreeLaterHeadTrace Q' in source)
check('actual W identified before result', 'have hWactual : (Q 45).tail.tail=W' in source)
check('neutral target bit preserved', 'z=9 ∧ s=d' in source)
check('true following inlet preserved by whole contract',
      'exitCarry R (z/10)=0' in texts[parent] and 'have hkeep := hwords' in source)

result = {'status': 'PASS', 'checks': len(checks), 'supplier_sources': len(suppliers),
          'full_api_contracts': len(apis), 'new_bodies': len(headers), 'accepted_context': 606,
          'parent_original': 606, 'parent_original_source_sha256': repair['corrected_source_sha256'],
          'failed_parent_preserved_unaccepted': repair['original_source_sha256'],
          'compiler_calls': 0, 'checker_calls': 0, 'object_reads': 0,
          'accepted_replays': 0, 'checks_detail': checks}
for name, obj in [('validation.json', result), ('supplier_bindings.json', suppliers), ('complete_headers.json', headers)]:
    (D / name).write_text(json.dumps(obj, indent=2) + '\n')
print(json.dumps({k: v for k, v in result.items() if k != 'checks_detail'}))
