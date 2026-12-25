"""Freeze the reviewed adapter and unexecuted controls; run no construction."""
from pathlib import Path
from datetime import datetime, timezone
import ast, hashlib, json

R = Path('/workspace/scratch/41adaf5a294f')
P = R / 'reverse_profile_collectors'

def sha(b):
    return hashlib.sha256(b).hexdigest()

def enc(x):
    return (json.dumps(x, indent=2) + '\n').encode()

def main():
    sources = {
        'reverse_profile_collector_adapter.py': '5587a92235dea54683086df0dfad1d9a1e6a832888bca68393a13baff113f50b',
        'run_reverse_collector_controls.py': '112094a30b3c927d9788d920ed8fa997af68dd174b09734a6563b7d5a20e7c40',
    }
    for name, wanted in sources.items():
        b = (P / name).read_bytes()
        assert sha(b) == wanted
        ast.parse(b, filename=name)
    old = P / 'source_syntax_and_shape.json'
    saved = P / 'source_history/attempt_0001/source_syntax_and_shape.json'
    prior = json.loads(old.read_bytes())
    assert old.read_bytes() == saved.read_bytes()
    assert prior['source_sha256'] == '185d5ee9549261277ec78d63c1bded8b4136f80fb8213c61297532ae38f7c0b9'
    b = (P / 'reverse_profile_collector_adapter.py').read_bytes()
    prior.update(source_bytes=len(b), source_sha256=sha(b),
                 source_git_blob=hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(),
                 preserved_initial_report='source_history/attempt_0001/source_syntax_and_shape.json',
                 corrected_source_only=True, new_controls_executed=0)
    old.write_bytes(enc(prior))
    review_sources = {
        'adapter_independent_review.json': (R / 'post_v13_defect_delta/peer_reviews/reverse_profile_collector_adapter_review.json', '79fa0dc8e37ba51c0e660ca8e2f881cd402e40d15b12526ccc72e9d0737f59df'),
        'control_source_independent_review.json': (R / 'post_v13_environment_delta/reverse_collector_controls_review/independent_review.json', '2a926cff510138ee1410383d1b0eb03da0fffb919226ba5cabe92239e389b4ff'),
    }
    for name, (src, wanted) in review_sources.items():
        b = src.read_bytes()
        assert sha(b) == wanted
        (P / name).write_bytes(b)
    (P / 'README.md').write_text('''# Reverse profile collectors: reviewed source

P196 remains unresolved. The accepted original-DFA lower bound is 21; the complete saved Native22 refutation remains unproved.

The corrected numeric adapter appends reverse implications for the existing nonsingleton source-group and incoming-route collectors. It reuses every existing variable ID, preserves singleton aliases, and covers all ordered state pairs, including diagonal and inactive pairs. The frozen table gives 70 clauses and 405 literals per ordered pair: 90,720 clauses and 524,880 literals at 36 states, with no new variables.

The corresponding Lean module is `P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCollectorReverse`, source SHA256 `1b820d4a810bfbe939b41f72a18b2f6efc5713ce88b243731efc14070a0fd06c`. Its four endpoints extend the accepted canonical profile witness. Source publication: `c14a9bd56cf644725d5e1111128a1954805b9fd9`; successful strict compilation evidence: `0ec25d25388989ee2da5048acf2c02b13d8f793a`. The first attempt remains UNKNOWN after executor loss. The recovered second attempt compiled the unchanged source; official same-object replay and exact imported-axiom audits are still pending at this source snapshot.

The new control program is source-reviewed but unexecuted. Its final plan must bind the genuine accepted Reverse1/4 primary before the first execution. It reuses saved synthetic fixture construction without rerunning old controls, old finite step/finish enumeration, a native solver, or Lean proofs. It checks exact appended clauses, aliases, existing IDs, canonical valuations, and strict rejection of malformed keys. The initial unexecuted adapter's bool/int and float/int key-equality defect and exact correction are preserved under `source_history` and `typed_key_correction.diff`.

These files do not establish a P196 invariant, full numeric-CNF equivalence, or a full Native22 refutation. No native query was generated or dispatched by this source preparation. The previous distinct36_profile query completed UNKNOWN and must not be repeated.
''')
    rows = []
    for p in sorted(P.rglob('*')):
        if not p.is_file() or p.is_symlink() or '__pycache__' in p.parts or p.name in ('source_publication_inventory.json', 'source_publication_readback.json'):
            continue
        b = p.read_bytes()
        rows.append({'path': p.relative_to(P).as_posix(), 'local_path': str(p), 'bytes': len(b), 'sha256': sha(b), 'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()})
    report = {'schema': 'p196-reverse-collector-source-publication-v1', 'recorded_utc': datetime.now(timezone.utc).isoformat(),
              'status': 'REVIEWED_SOURCE_ONLY_CONTROLS_AND_FINAL_PROOF_PENDING', 'rows': rows,
              'adapter_sha256': sources['reverse_profile_collector_adapter.py'], 'control_script_sha256': sources['run_reverse_collector_controls.py'],
              'source_preparation_executes_reviewed_programs': False, 'native_queries': 0, 'old_control_repetitions': 0, 'proof_calls': 0}
    (P / 'source_publication_inventory.json').write_bytes(enc(report))
    print(json.dumps({'files': len(rows), 'bytes': sum(x['bytes'] for x in rows), 'status': report['status']}))

if __name__ == '__main__':
    main()
