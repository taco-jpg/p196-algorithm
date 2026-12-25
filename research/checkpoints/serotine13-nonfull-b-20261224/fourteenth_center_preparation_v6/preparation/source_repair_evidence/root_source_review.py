from pathlib import Path
import hashlib, json, re, zipfile

p = Path(__file__).resolve().parent
sha = lambda b: hashlib.sha256(b).hexdigest()
original = (p / 'BThirteenthComplementaryCenterSpec.failed_2f34.lean.txt').read_bytes()
candidate = (p / 'BThirteenthComplementaryCenterSpec.lean.txt').read_bytes()
audit = (p / 'BThirteenthComplementaryCenterSpec.ImportedAudit.lean.txt').read_bytes()
receipt = json.loads((p / 'repair_receipt.json').read_text())
assert sha(original) == receipt['original_source_sha256'] == '2f34cdf10b71a78acd0f44eb94452ea321b9a012e7bc52f012df95b903bad3c3'
assert sha(candidate) == receipt['candidate_source_sha256'] == '1568bb328b16f9c2707f59d1cc841cc2af8cef2b2763f35218a233fa4d8c9656'
assert sha(audit) == receipt['unchanged_audit_sha256'] == 'c05b712cd61c9f5d18a913b7cda4dfef77631c7443faeb9e4c7259e24a823b11'
old = b'change decide (s.node.grammar = 6 \xe2\x88\xa7 s.depthCap = 14) &&\n    canCloseOddResidue12 (normalize s.node) s.residue = true'
new = b'change (decide (s.node.grammar = 6 \xe2\x88\xa7 s.depthCap = 14) &&\n    canCloseOddResidue12 (normalize s.node) s.residue) = true'
assert original.count(old) == 1 and original.replace(old, new) == candidate
with zipfile.ZipFile(p.parent / 'nonfull_b_fourteenth_remaining_run51700223923/artifact17814282946.zip') as z:
    pins = json.loads(z.read('pins.json'))
    raw = json.loads(z.read('receipt.json'))
    pin = pins['modules'][3]
    assert pin['module'] == 'P196Research13.BThirteenthComplementaryCenterSpec'
    assert z.read('frozen_packet/' + pin['source_file']) == original
    assert z.read('frozen_packet/' + pin['audit_file']) == audit
    log = z.read('logs/' + raw['steps'][-1]['label'] + '.log')
    assert log == (p / 'original_compile.log').read_bytes()
    assert sha(log) == 'd2f0da13bdd02733f10f9e4db415f7fe0f5aa17460ad0d12b0f892f684e2d3a1'
headers = lambda s: re.findall(r'^theorem\s+(\w+)\s*([\s\S]*?)\s*:=', s, re.M)
before, after = headers(original.decode()), headers(candidate.decode())
assert before == after and len(after) == 3
examples = re.findall(r'^example\b\s*([\s\S]*?)\s*:=', audit.decode(), re.M)
norm = lambda s: re.sub(r'\s+', '', s)
assert len(examples) == 3 and all(norm(t) == norm(u) for (_,t),u in zip(after,examples))
assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b', candidate.decode())
out = {
    'status': 'SOURCE_REPAIR_REVIEW_PASSED_NATIVE_PENDING',
    'original_run': 51700223923,
    'original_source_commit': 'de0d6c209a2d0682ab293bf6ca00e8ac6af96a93',
    'candidate_source_sha256': sha(candidate),
    'audit_sha256': sha(audit),
    'original_failure_log_sha256': sha(log),
    'change': 'Exactly two parentheses in one change tactic; complete Boolean conjunction is compared with true.',
    'all_other_source_bytes_identical': True,
    'unchanged_full_public_types': [n for n,_ in after],
    'full_audit_types_match': True,
    'definitions_unchanged': True,
    'original_native_failure_retained': True,
    'new_native_processes': 0,
    'mathematical_acceptance_claimed': False,
    'P196_verdict': 'UNRESOLVED'
}
f = p / 'root_source_review.json'
f.write_text(json.dumps(out, indent=2) + '\n')
print(json.dumps({'status': out['status'], 'sha256': sha(f.read_bytes())}))
