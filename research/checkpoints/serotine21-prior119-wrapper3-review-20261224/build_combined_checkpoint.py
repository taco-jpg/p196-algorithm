#!/usr/bin/env python3
"""Package completed source reviews; do not execute reviews or native tools."""
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parent
OWNER_COMMIT = '6a917a6c490a4d2b7d25eab24fd90975665f0124'
CANONICAL_PIN = '4e56e112554fb9c4988e7d6c6e72c577cfaadd348a05b2e08f40e3a3f1b93454'
FIRSTHIT_PIN = '99069ca3f4d612521e5b5515fbe6ef64d8f455e7179b2bb179c243d2cbbf40cc'

def ident(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}

def load(rel, pin=None):
    b = (ROOT / rel).read_bytes()
    if pin:
        assert ident(b)['sha256'] == pin
    return json.loads(b), {'path': rel, **ident(b)}

def write_json(rel, value):
    b = (json.dumps(value, ensure_ascii=False, indent=2) + '\n').encode()
    (ROOT / rel).write_bytes(b)
    return {'path': rel, **ident(b)}

def main():
    can, can_id = load('canonical_review/canonical_review.json', CANONICAL_PIN)
    hit, hit_id = load('firsthit_review/firsthit_review.json', FIRSTHIT_PIN)
    core, core_id = load('source_inputs/review/ROOT_CORE_SOURCE_REVIEW.json')
    inputs, inputs_id = load('source_inputs/intake_manifest.json')
    assert can['source_commit'] == hit['reviewed_commit'] == inputs['commit'] == OWNER_COMMIT
    assert can['status'] == 'PASS_STATIC_SOURCE_API_REVIEW_NATIVE_PENDING'
    assert hit['status'] == 'PASS_SOURCE_API_REVIEW_ONLY_NATIVE_PENDING'
    assert core['status'] == 'SOURCE_API_PASS_NATIVE_PENDING'
    assert len(can['endpoint_names']) == 2
    assert hit['exported_field_count'] == len(hit['fields']) == 13
    assert hit['unchanged_supplied_premises_retained'] == 12
    assert hit['added_refinement_fields'] == 1
    assert [c['clock'] for c in can['clock_cases']] == ['000', '010', '100']
    assert [c['clock'] for c in hit['clock_cases']] == ['000', '010', '100']
    for row in inputs['files']:
        b = (ROOT / 'source_inputs' / row['relative_path']).read_bytes()
        actual = ident(b)
        assert all(actual[k] == row[k] for k in ['bytes', 'sha256', 'git_blob_sha1'])
    summary = {
      'schema': 'p196-r21-prior119-wrapper3-combined-source-review-v1',
      'status': 'PASS_COMBINED_SOURCE_API_REVIEW_NATIVE_PENDING',
      'mathematical_owner': 'researcher95',
      'owner_source_commit': OWNER_COMMIT,
      'scope': {'canonical_wrapper_endpoints': 2, 'first_hit_wrapper_endpoints': 1,
                'newly_reviewed_public_endpoints': 3, 'reused_core_endpoints': 2,
                'new_theorem_acceptance': 0,
                'source_or_API_gaps_reported': []},
      'endpoint_names': can['endpoint_names'] + [hit['endpoint']],
      'canonical2': {'module': 'P196.Actual196NongrowthAdjacency.OuterElevenNinePriorCanonical',
                     'report': can_id, 'status': can['status'],
                     'source': can['exact_inputs']['sources/OuterElevenNinePriorCanonical.lean.txt'],
                     'imported_audit_source': can['exact_inputs']['sources/CanonicalImportedAudit.lean.txt'],
                     'whole_types': {'path': 'canonical_review/exported_types.json', **ident((ROOT/'canonical_review/exported_types.json').read_bytes())},
                     'review_script': {'path': 'canonical_review/check_full_types.py', **ident((ROOT/'canonical_review/check_full_types.py').read_bytes())},
                     'imported_api_evidence': {'path': 'canonical_review/imported_api.json', **ident((ROOT/'canonical_review/imported_api.json').read_bytes())}},
      'firsthit1': {'module': 'P196.Direct196Nongrowth.OuterElevenNinePriorFirstHit',
                    'report': hit_id, 'status': hit['status'], 'source': hit['source'],
                    'imported_audit_source': hit['audit'],
                    'whole_type_location': 'firsthit_review/firsthit_review.json#full_exact_theorem_type',
                    'whole_result_location': 'firsthit_review/firsthit_review.json#full_exact_result_structure',
                    'whole_expanded_audit_type_location': 'firsthit_review/firsthit_review.json#full_exact_expanded_audit_type',
                    'exported_result_fields': 13,
                    'unchanged_original_result_premises': 12,
                    'new_conditional_result_fields': 1,
                    'exact_original_field_mapping': hit['fields']},
      'core2': {'source_review': core_id, 'source_sha256': core['source_sha256'],
                'audit_sha256': core['audit_sha256'],
                'status': 'REUSED_SOURCE_API_PASS_NATIVE_PENDING',
                're_reviewed': False, 'lean_accepted_dependency_claimed': False,
                'note': 'The pre-existing core2 source review is reused. It is not promoted to native or Lean acceptance.'},
      'history_bindings': {'actual_row_times': can['actual_row_times'],
                          'same_digits_widths_and_original_rows': True,
                          'complete_first_hit_history': hit['same_history'],
                          'preserved_original_deep_fields': hit['preserved_deep_fields']},
      'necessary_prior_clock_cases': can['clock_cases'],
      'common_width_bounds': hit['clock_common_bounds'],
      'conditional_field': 'k = 3 → columnSum g W 0 = 11 → columnSum g W 1 = 9 → Earlier119Clock t W g',
      'directional_scope': {'necessary_restriction_only': True, 'sufficiency': False,
                            'realization': False, 'equivalence': False,
                            'global_branch_deletion': False, 'P196_verdict': None},
      'immutable_source_intake': inputs_id,
      'original_reports_preserved_byte_exact': True,
      'historical_status_files': 'Original STATUS.json and WRAPPER_STATUS.json are preserved as owner-authored historical source metadata. Their pre-review wording is not rewritten; the completed source-review status is recorded here. Native status remains pending.',
      'native_status': {'wrapper3': 'PENDING', 'core2': 'PENDING',
                        'actual_compilation_claimed': False, 'same_object_replay_claimed': False,
                        'actual_imported_audit_claimed': False,
                        'later_actual_native_results': 'Separate owner-managed evidence; no later result is inferred or merged into this source-only checkpoint.'},
      'publication_scope': {'parent_commit': '4b09e5f2bb9f975a78e18688d2993a213c8e932d',
                             'base_tree': 'c9d4dadc75136637d8f072555ccea6240c627487',
                             'prefix': 'research/checkpoints/serotine21-prior119-wrapper3-review-20261224',
                             'additional_git_parents': [],
                             'owner_commit_role': 'Immutable documentary source locator only; no extra parent graft.'},
      'activity': {'proof_source_edits': 0, 'native_invocations': 0, 'solver_calls': 0,
                   'review_script_reexecutions': 0, 'accepted_object_operations': 0,
                   'ref_main_registry_workflow_mutations': 0},
    }
    summary_id = write_json('COMBINED_REVIEW.json', summary)
    readme = '''# Prior119 wrapper3: combined source review

**Canonical2 plus FirstHit1: all three source/API reviews PASS; native verification remains PENDING.** This checkpoint preserves the two completed independent reviews from the exact researcher95 source commit `6a917a6c490a4d2b7d25eab24fd90975665f0124`. It grants **zero new theorem acceptance**.

| Reviewed wrapper | Public endpoints | Source SHA256 | Status |
| --- | ---: | --- | --- |
| `P196.Actual196NongrowthAdjacency.OuterElevenNinePriorCanonical` | 2 | `a67d5d16175fa85c6df98d43c836094e05bbf99dfe0f5245a2ee0d5d3a313017` | Source/API PASS; native PENDING |
| `P196.Direct196Nongrowth.OuterElevenNinePriorFirstHit` | 1 | `10a2cd9b5d17fdd25b9a952be025416634390938d6ebbbe32e8e7570c15a35ec` | Source/API PASS; native PENDING |

The exact declaration namespace of the FirstHit endpoint is `Direct196Nongrowth.OuterElevenNinePriorFirstHit`; `COMBINED_REVIEW.json` preserves all three complete declaration names. The two pre-existing core endpoints are reused from their completed source review, with status **REUSED / SOURCE_API_PASS / NATIVE_PENDING**. Core2 is not asserted to be a Lean-accepted dependency.

## Preserved mathematical interface

The FirstHit result keeps **12 supplied premises unchanged** plus **one conditional field**, for **13 fields** total. The original `StrongEntryProfiledRun t L k W d e g` record is retained intact, including its nested incoming, profile, sibling, terminal, 和 width data. The additional field applies only when `k = 3`, `columnSum g W 0 = 11`, 和 `columnSum g W 1 = 9`.

The earlier rows keep the same physical digits, widths, 和 times: U is `u,A` at `t−6`; T is `v,B` at `t−5`; R is `r,C` at `t−4`; incoming Q remains `g,W` at `t−3`. The postgrowth row remains `e,L`; the final source remains `d,L` at `t`, with the first palindrome at `t+1`. The incoming Q coefficients are not replaced by postgrowth S coefficients.

The source-review conclusion retains only the following **necessary** prior-clock alternatives:

| U/T/R clock | Outer coefficients U/T/R | Width equations |
| --- | --- | --- |
| `000` | `1, 2, 5` | `B=A`, `C=A`, `W=A` |
| `010` | `7, 14, 5` | `B=A`, `C=A+1`, `W=A+1` |
| `100` | `11, 2, 5` | `B=A+1`, `C=A+1`, `W=A+1` |

Common bounds are `3 ≤ A` 和 `4 ≤ W`. These source reviews assert neither realizability nor sufficiency of a case, no branch exclusion, 和 no P196 verdict.

## Exact preserved evidence

`canonical_review/` contains the completed 2-endpoint report, full exported types, source/API mapping, 和 its comparison script. `firsthit_review/` contains the completed 1-endpoint report, full theorem/result/audit types, 和 the original 13-field mapping. `source_inputs/` preserves owner95's exact wrapper/core sources, expanded imported audits, source identities, historical status files, 和 reused core review. `api_sources/` 和 `accepted_sources/` preserve the supporting immutable source copies already inspected by the reviewers. The latter directory name records existing upstream provenance; it does not promote the pending prior119 core or wrappers to native acceptance.

No proof source was edited, no review script was rerun during packaging, 和 no native/compiler/checker/solver or accepted-object operation occurred. The source commit is a documentary locator only; the checkpoint has one parent, without grafting additional ancestry. Later owner-managed native results must remain separate from this source-only review checkpoint.
'''
    (ROOT/'README.md').write_text(readme)
    files = []
    for p in sorted(ROOT.rglob('*')):
        if not p.is_file() or p.name == 'FILE_MANIFEST.json' or '__pycache__' in p.parts:
            continue
        assert p.suffix not in {'.olean', '.ilean', '.zip', '.xz', '.gz'}
        data = p.read_bytes()
        data.decode('utf-8')
        files.append({'path': str(p.relative_to(ROOT)), **ident(data)})
    manifest_id = write_json('FILE_MANIFEST.json', {
        'schema': 'p196-r21-prior119-wrapper3-source-review-file-manifest-v1',
        'status': 'SOURCE_API_REVIEW_PASS_NATIVE_PENDING',
        'new_theorem_acceptance': 0, 'combined_summary': summary_id,
        'files': files, 'payload_files_excluding_manifest': len(files),
        'payload_bytes_excluding_manifest': sum(f['bytes'] for f in files),
    })
    print(json.dumps({'combined_summary': summary_id, 'file_manifest': manifest_id,
                      'payload_files': len(files), 'payload_bytes': sum(f['bytes'] for f in files),
                      'status': summary['status']}))

if __name__ == '__main__':
    main()
