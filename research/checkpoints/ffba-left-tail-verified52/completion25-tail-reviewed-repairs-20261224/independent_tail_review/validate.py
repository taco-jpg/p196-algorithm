from pathlib import Path
import hashlib
import json
import re
import shutil

BASE = Path('/workspace/scratch/ffba608bf883/provenance')
AUTHOR = BASE / 'completion25_tail_repairs'
ORIGINAL = BASE / 'completion25_original_stdout'
FROZEN = Path('/tmp/p196_completion25_source_preparation/frozen/source_text/P196/UniformCapLeftTailDynamics')
OUT = Path('/tmp/p196_completion25_tail_delta_static_review')
sha = lambda b: hashlib.sha256(b).hexdigest()
jdump = lambda x: json.dumps(x, ensure_ascii=False, indent=2) + '\n'
entries = json.loads((ORIGINAL / 'receipts.json').read_bytes())
gate = next(e for e in entries if e['path'] == 'new_target_gate/receipt.json')
assert sha(gate['raw'].encode()) == gate['sha256']
stdout_bytes = (ORIGINAL / 'job159865672109.log').read_bytes()
assert sha(stdout_bytes) == '6787836c258b168b9df46b3e7684021da13530031663475ba54c4a60be3ad8f2'
lines = [re.sub(r'^\d{4}-\d\d-\d\dT\S+Z ', '', s) for s in stdout_bytes.decode().splitlines()]

def jl(s):
    try:
        return json.loads(s)
    except ValueError:
        return None

def original_log(module, expected):
    starts = [i for i, s in enumerate(lines)
              if isinstance((d := jl(s)), dict) and d.get('module') == module and d.get('name') == 'compile']
    assert len(starts) == 1
    start = starts[0] + 1
    stop = next(i for i in range(start, len(lines))
                if isinstance((d := jl(lines[i])), dict) and d.get('module') == module and 'status' in d)
    body = lines[start:stop]
    candidates = set()
    for trim in range(4):
        if trim and any(body[-trim:]):
            continue
        s = '\n'.join(body[:-trim] if trim else body)
        candidates.update([s.encode(), (s + '\n').encode()])
    matched = [x for x in candidates if sha(x) == expected]
    assert len(matched) == 1
    return matched[0]

def theorem_headers(s):
    return [s[m.start():s.index(':=', m.end())]
            for m in re.finditer(r'(?m)^(?:private )?theorem\s+\w+', s)]

specs = [
    ('RootEightPhaseEightReverseHead',
     '0953893f4f62c8b2782c157c3c37cb0b0c36338bfeba6d71790209aff38c7265',
     '05fa2a249ee44752143d599447f06410c64cbd7ff70a1d86744da228b3eb4a06'),
    ('RootEightClosingSixEighteenSeventhArithmetic',
     '1eae27170e1185ba71d6e70adec8bf12d17a1b834d7617a70e5bb80357768bc2',
     '9a1a0de2a6fed68efcc496e9f3b02dfe9e67aa273066e750a103d986505eec9d'),
]
bindings = []
for name, old_sha, new_sha in specs:
    module = 'P196.UniformCapLeftTailDynamics.' + name
    folder = AUTHOR / name
    old = (folder / 'source.before.lean.txt').read_bytes()
    new = (folder / (name + '.lean')).read_bytes()
    assert sha(old) == old_sha and sha(new) == new_sha
    assert old == (FROZEN / (name + '.lean.txt')).read_bytes()
    e = next(e for e in entries if e['data'].get('module') == module)
    original_receipt = e['raw'].encode()
    assert sha(original_receipt) == e['sha256']
    assert original_receipt == (folder / 'original_receipt.json').read_bytes()
    receipt = json.loads(original_receipt)
    assert receipt['source_sha256'] == old_sha and receipt['passed'] is False
    assert len(receipt['steps']) == 1 and receipt['steps'][0]['name'] == 'compile'
    assert receipt['steps'][0]['exit_code'] == 1
    log = original_log(module, receipt['steps'][0]['log_sha256'])
    assert log == (folder / 'original_compile.log').read_bytes()
    before, after = old.decode(), new.decode()
    assert theorem_headers(before) == theorem_headers(after)
    for pattern in [r'(?m)^import .*$', r'(?m)^set_option .*$', r'(?m)^#print axioms .*$']:
        assert re.findall(pattern, before) == re.findall(pattern, after)
    if name == 'RootEightPhaseEightReverseHead':
        previous = '        exit_bound (9::A).reverse 0 (by decide) (by simpa [bounded] using hW)'
        current = '        exit_bound (9::A).reverse 0 (by decide) (by\n          intro x hx\n          exact hW x (by simpa only [List.mem_reverse] using hx))'
        assert before.count(previous) == after.count(current) == 1
        assert after.replace(current, previous, 1) == before
        assert ':50:52: error: type mismatch' in log.decode()
    else:
        a = before.index('  unfold PhaseFiveSixteenPredecessor EarlierSixEighteenSeventhPorts\n')
        b = before.index('\ntheorem earlier_six_eighteen_seventh_numeric', a)
        c = after.index('  intro j p a b c e k\n')
        d = after.index('\ntheorem earlier_six_eighteen_seventh_numeric', c)
        assert before[:a] == after[:c] and before[b:] == after[d:]
        for variable, size in [('j', 19), ('p', 2), ('a', 2), ('b', 2), ('c', 2), ('e', 2), ('k', 2)]:
            match = re.search(rf'  have h{variable}Cases : ([^\n]+) := by\n    have hh := {variable}\.isLt\n    omega', after)
            assert match
            assert [int(x) for x in re.findall(rf'{variable}\.val=(\d+)', match.group(1))] == list(range(size))
            branches = re.search(rf'  rcases h{variable}Cases with ([^\n]+) <;>', after)
            assert branches and len(branches.group(1).split('|')) == size
        assert 'simp_all [PhaseFiveSixteenPredecessor,EarlierSixEighteenSeventhPorts]' in after
        assert ':30:2: error: failed to synthesize' in log.decode()
    saved = OUT / 'evidence' / name
    saved.mkdir(parents=True, exist_ok=True)
    for filename in ['source.before.lean.txt', name + '.lean', 'original_receipt.json', 'original_compile.log', 'proof_only.diff', 'repair.json']:
        shutil.copyfile(folder / filename, saved / filename)
    bindings.append({
        'module': module, 'old_source_sha256': old_sha, 'new_source_sha256': new_sha,
        'old_source_bytes': len(old), 'new_source_bytes': len(new),
        'original_receipt_sha256': e['sha256'], 'original_compile_log_sha256': sha(log),
        'original_compile_log_bytes': len(log), 'all_theorem_headers_count': len(theorem_headers(after)),
        'exact_inverse_delta': True, 'public_headers': 'UNCHANGED',
        'imports_options_audits_unchanged': True,
    })

template_name = 'RootEightClosingSixEighteenPhaseFivePredecessor'
template_module = 'P196.UniformCapLeftTailDynamics.' + template_name
template = (FROZEN / (template_name + '.lean.txt')).read_bytes()
template_receipt = next(e for e in entries if e['data'].get('module') == template_module)
template_target = next(t for t in gate['data']['targets'] if t['module'] == template_module)
assert sha(template) == '28aaf1b0387d22676b4376db1784739af779bfc5d3e7f725cb5cc4204d14eb3c'
assert template_receipt['data']['source_sha256'] == sha(template)
assert template_receipt['data']['passed'] is True and template_target['status'] == 'PASSED'
assert all(s['exit_code'] == 0 for s in template_receipt['data']['steps'])
assert 'simp_all [PhaseEightFourthDomain,PhaseFiveSixteenPredecessor]' in template.decode()
(OUT / 'accepted_finite_template.lean.txt').write_bytes(template)
(OUT / 'accepted_finite_template_receipt.json').write_text(template_receipt['raw'])

result = {
    'schema': 'p196-completion25-tail-delta-independent-validation/v1',
    'status': 'PASS_SOURCE_AND_ORIGINAL_EVIDENCE_METADATA_ONLY',
    'script_sha256': sha(Path(__file__).read_bytes()),
    'author_manifest_sha256': sha((AUTHOR / 'manifest.json').read_bytes()),
    'original_run_id': 51714347724, 'original_job_id': 159865672109,
    'original_gate_sha256': gate['sha256'],
    'original_job_stdout_sha256': sha(stdout_bytes),
    'original_full_receipts_sha256': sha((ORIGINAL / 'receipts.json').read_bytes()),
    'sources': bindings,
    'accepted_template': {
        'module': template_module, 'source_sha256': sha(template),
        'original_receipt_sha256': template_receipt['sha256'],
        'original_gate_target': template_target,
        'object_bytes_read_or_reexecuted': False,
    },
    'finite_case_source_coverage': {'j': 19, 'p': 2, 'a': 2, 'b': 2, 'c': 2, 'e': 2, 'k': 2},
    'finite_statement_evaluated': False,
    'compiler_calls': 0, 'checker_calls': 0, 'numeric_queries': 0,
    'artifact_downloads': 0, 'source_edits': 0,
}
(OUT / 'validation.json').write_text(jdump(result))
print(jdump({'status': result['status'], 'validation_sha256': sha((OUT / 'validation.json').read_bytes()),
             'script_sha256': result['script_sha256'], 'sources': bindings}))
