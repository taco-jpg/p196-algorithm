"""Bounded source/API delta review. Does not invoke Lean or any proof checker."""
from pathlib import Path
import difflib
import hashlib
import json
import re

BASE = Path(__file__).resolve().parent
INTAKE = BASE / 'intake'
OLD = Path('/tmp/p196_r77_dfs16/gate_draft/source/DFS.lean.txt')
ACCEPTED = Path('/tmp/p196_r77_dfs16/accepted/51677622413/raw/controls/source/DFS.lean.txt')
DFS_RECEIPT = Path('/tmp/p196_r77_dfs16/accepted/51677622413/independent_acceptance_intake.json')
WORD_HORIZON = Path('/tmp/p196_r77_word40_review/sources/P196/K1WindowRetention/WordHorizon.lean.txt')
WORD_RECEIPT = Path('/tmp/p196_r77_word40_review/final_acceptance_intake/consumer_acceptance_addendum.json')


def ident(path):
    raw = path.read_bytes()
    return {'path': str(path), 'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}


def declarations(text):
    starts = list(re.finditer(r'^(?:private )?(def|theorem) (\w+)\b', text, re.M))
    out = {}
    for i, m in enumerate(starts):
        end = starts[i + 1].start() if i + 1 < len(starts) else len(text)
        block = text[m.start():end]
        # Trim following documentation/queries; declarations here contain no nested comments.
        block = re.split(r'\n\s*/--|\n#print axioms|\nend ', block)[0].rstrip()
        boundaries = [pos for marker in [':=', '\n  |'] if (pos := block.find(marker)) >= 0]
        assert boundaries, m.group(2)
        header = block[:min(boundaries)].rstrip()
        out[m.group(2)] = {'kind': m.group(1), 'header': header, 'block': block}
    return out


def main():
    old = OLD.read_text()
    accepted = ACCEPTED.read_text()
    before, after = declarations(old), declarations(accepted)
    assert ident(OLD)['sha256'] == '282ec74ed9a1e1bd4efe424c9cfe66f3de107a788f4cf6265b87f5f1591c4e5e'
    assert ident(ACCEPTED)['sha256'] == '257dc991750bd04db067085e4c3039b94b02c8a8a3339d34e2255a884f1b9b21'
    assert before.keys() == after.keys()
    binding = json.loads((INTAKE / 'SOURCE_BINDING.json').read_text())
    assert ident(INTAKE / 'WordDFS.lean.txt')['sha256'] == binding['source_sha256']
    assert ident(INTAKE / 'ImportedAudit.lean.txt')['sha256'] == binding['audit_sha256']
    assert ident(WORD_HORIZON)['sha256'] == 'df712b5036ed549ac571aaf9f36a7ef43e8ed576744a32d15cac834b33e0708e'
    relevant_defs = ['putDigit', 'choiceAllowed', 'sumBelow64', 'dfsLeaves64', 'searchLeaves64', 'searchLeaves']
    relevant_thms = ['searchLeaves64_toNat', 'searchLeaves64_zero_iff_of_bound', 'searchLeaves64_ne_zero_of_concrete']
    for name in relevant_defs:
        assert before[name]['block'] == after[name]['block']
    for name in relevant_thms:
        assert before[name]['header'] == after[name]['header']
    all_headers_equal = all(before[name]['header'] == after[name]['header'] for name in before)
    assert all_headers_equal
    changed = [name for name in before if before[name]['block'] != after[name]['block']]
    assert changed == ['prefixFits_put', 'dfsLeaves64_eq', 'searchLeaves64_eq']
    source = (INTAKE / 'WordDFS.lean.txt').read_text()
    current_imports = re.findall(r'^import (\S+)', source, re.M)
    assert current_imports == ['P196.K1WindowRetention.WordHorizon', 'P196.K1WindowRetention.DFS']
    nonzero_header = after['searchLeaves64_ne_zero_of_concrete']['header']
    for premise in ['(hH : 1 ≤ H)', '(hfit : PrefixFits E assigned digits (X 0))',
                    '(hlegal : ∀ k, k < H → FrameLegal (frame E k))',
                    '(hstep : ∀ k, k < H → ConcreteStep (frame E k) (X k) (X (k + 1)))',
                    '(hbound : searchLeaves E H assigned digits < UInt64.size)']:
        assert premise in nonzero_header
    dfs_acceptance = json.loads(DFS_RECEIPT.read_text())
    report = {
        'schema': 'p196-r77-worddfs7-accepted-dfs-interface-addendum-v1',
        'status': 'SOURCE_API_DELTA_REVIEW_ONLY',
        'native_acceptance_for_worddfs': False,
        'scope': 'Bounded interface comparison with newly accepted DFS repair. Supplements existing owner88 independent source review 270a997f; does not repeat the seven-theorem proof review or create a gate.',
        'owner': 88,
        'owner_native_claim_event': 4420,
        'original_worddfs_checkpoint': 'ddc6c77fcec175b8dc3ca8c49c32a204e5c61c8c',
        'intake_files': {p.name: ident(p) for p in [INTAKE / 'WordDFS.lean.txt', INTAKE / 'ImportedAudit.lean.txt', INTAKE / 'SOURCE_BINDING.json', INTAKE / 'ARGUMENT.md']},
        'exact_author_source_and_audit_binding': True,
        'original_dfs_dependency': ident(OLD),
        'accepted_dfs_dependency': ident(ACCEPTED),
        'accepted_dfs_intake': ident(DFS_RECEIPT),
        'accepted_dfs_source_object': {'source': dfs_acceptance['source'], 'object': dfs_acceptance['object']},
        'accepted_dfs_run': 51677622413,
        'word_horizon_dependency': ident(WORD_HORIZON),
        'word40_final_intake': ident(WORD_RECEIPT),
        'word40_final_run': 51675599017,
        'interface_checks': {
            'direct_imports': current_imports,
            'all_dfs_declaration_names_unchanged': True,
            'all_dfs_complete_declaration_headers_unchanged': all_headers_equal,
            'consumer_definition_bodies_byte_identical': relevant_defs,
            'consumer_theorem_headers_byte_identical': {name: after[name]['header'] for name in relevant_thms},
            'proof_bodies_changed_only': changed,
            'actual_repair_delta': ''.join(difflib.unified_diff(old.splitlines(True), accepted.splitlines(True), fromfile='original_DFS_282ec74e', tofile='accepted_DFS_257dc991')),
            'word_horizon_feasible64_eq_dependency_unchanged': True,
            'fixed_bound_matches_hfixed_by_definition': True,
            'horizon_positive_concrete_same_X_and_no_wrap_premises_preserved': True,
        },
        'binding_status_qualification': 'The historical SOURCE_BINDING.json and ARGUMENT.md still refer to source-only DFS 282ec74e and pending combined Word40 audit. These are historical dependency status statements; the actual accepted DFS replacement is 257dc991 and Word40 final audit is accepted. No original binding bytes were edited.',
        'new_interface_discrepancies': [],
        'specific_lean_residual_identified_by_this_delta_review': None,
        'verification_boundary': 'This source comparison cannot establish WordDFS compilation, warnings, official replay or imported-audit success. Those remain with owner88 actual native verification.',
        'reviewer_actions': {'native_invocations': 0, 'source_or_audit_edits': False, 'github_mutations': False, 'new_claim': False, 'new_gate': False},
    }
    target = BASE / 'accepted_dfs_interface_addendum.json'
    target.write_text(json.dumps(report, indent=2, ensure_ascii=False) + '\n')
    print(json.dumps({'file': str(target), **ident(target), 'status': report['status']}, sort_keys=True))


if __name__ == '__main__':
    main()
