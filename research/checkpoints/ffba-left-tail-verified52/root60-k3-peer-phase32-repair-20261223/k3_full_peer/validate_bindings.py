"""Data-only binding of the complete K3 source review to accepted suppliers."""
from pathlib import Path
import hashlib, json, re

B = Path('/workspace/library-files/.p196-ffba-runtime39-private')
D = B / 'root60/review_k3'
H = lambda data: hashlib.sha256(data).hexdigest()
source = (D / 'source.lean').read_text()
binding = json.loads((D / 'author_binding.json').read_text())
apis = json.loads((D / 'api_contracts.json').read_text())
A = B / 'accepted600_original_annex'
core = json.loads((A / 'core600.json').read_text())
origins = json.loads((A / 'accepted600_origins.json').read_text())
assert len(core['pairs']) == len(origins) == 600
assert H((A / 'core600.json').read_bytes()) == '317b532b6b3275f485868cf25cd4dea70f9bc28117db8f5e614309c53c91b67a'
assert H(source.encode()) == '8d0750633e8dd0b071dea231dad6f0d3b0e4d22430f3798a705846ff879a7ceb'
assert H((D / 'api_contracts.json').read_bytes()) == 'db9c007c80da6a3c9fb7fa623db662e67f335dde1d461a89d9c46f0e4b3ff7e0'
assert H((D / 'author_binding.json').read_bytes()) == '544f1479d25bd1db51abe4c4bae4652effc4c4f7ecfc10729a92e1c05af5d04b'
checks, suppliers, texts = [], [], {}

def check(name, condition):
    checks.append({'name': name, 'passed': bool(condition)})
    assert condition, name

for row in binding['files']:
    if not row['path'].startswith('support/'):
        continue
    matches = [(i, pair, origin) for i, (pair, origin) in enumerate(zip(core['pairs'], origins), 1)
               if pair['source_sha256'] == row['sha256'] and pair['module'] == origin['module']]
    check('accepted supplier exists: ' + row['path'], len(matches) == 1)
    number, pair, origin = matches[0]
    data = Path(origin['source']).read_bytes()
    check('full accepted source exact: ' + pair['module'], H(data) == row['sha256'] and len(data) == row['bytes'])
    path = D / row['path']
    path.parent.mkdir(parents=True, exist_ok=True)
    assert not path.exists()
    path.write_bytes(data)
    texts[pair['module']] = data.decode()
    suppliers.append({'accepted_number': number, 'module': pair['module'], 'source_sha256': row['sha256'], 'object_sha256': pair['object_sha256'], 'source_git_blob': row['git_blob'], 'local_source': origin['source'], 'review_snapshot': row['path'], 'bytes': len(data)})

for api in apis:
    text = texts.get(api['module'])
    check('complete API text: ' + api['module'] + '.' + api['name'], text is not None and api['full_text'] in text and H(text.encode()) == api['source_sha256'])

headers = []
for match in re.finditer(r'^(?:private )?theorem ([A-Za-z0-9_]+)', source, re.M):
    end = source.index(':= by', match.end())
    headers.append({'name': match.group(1), 'header': source[match.start():end + 2]})
check('eight complete new theorem bodies', len(headers) == 8)
check('two public endpoint audits', re.findall(r'^#print axioms (\S+)', source, re.M) == ['phase40_phase42_three_refinement', 'returning_phase43_three_refinement'])
check('no proof escape token', re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b', source) is None)
check('fixed options', all(s in source for s in ['set_option autoImplicit false', 'set_option Elab.async false', 'set_option maxHeartbeats 4000000']))
check('new private alias resolves to exact590', '`P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFourTailUpper\n    `UniformCapLeftTailDynamics.PhaseFortyThreeFourTailUpper.phase40_two_twelve_factor' in source)
check('same U identification precedes transfer', 'have hUsame : U=U1 := (List.cons.inj (h45.symm.trans h45one)).2' in source)
check('same actual K3 source witness', 'have hThreeActual : ThreeSources L U := hThree' in source)
check('literal complete terminals', all(s in source for s in ['phase40ThreeResidual B=C++[10]', 'phase42ThreeResidual N=L++[4]', '(8::U)++[16]']))
check('actual reverse inlet preserved', '(a+exitCarry P.reverse 1)/10=0' in source)
check('C following forward0 port retained', 'exitCarry P 0=1' in source)

result = {'status': 'PASS', 'checks': len(checks), 'all_passed': all(x['passed'] for x in checks), 'accepted_context': 600, 'source_sha256': H(source.encode()), 'supplier_sources': len(suppliers), 'full_api_contracts': len(apis), 'theorem_bodies': len(headers), 'checks_detail': checks, 'compiler_calls': 0, 'checker_calls': 0, 'object_reads': 0, 'accepted_replays': 0, 'scalar_enumeration_calls': 0}
(D / 'validation.json').write_text(json.dumps(result, indent=2) + '\n')
(D / 'supplier_bindings.json').write_text(json.dumps(suppliers, indent=2) + '\n')
(D / 'complete_headers.json').write_text(json.dumps(headers, indent=2) + '\n')
print(json.dumps({k: v for k, v in result.items() if k != 'checks_detail'}))
