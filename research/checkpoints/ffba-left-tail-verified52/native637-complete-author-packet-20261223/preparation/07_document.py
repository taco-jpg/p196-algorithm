from common import *
C = O / 'controls'
plan = load(C / 'target_plan.json')
scope = load(C / 'root_authority/ROOT_SCOPE.json')
validation = load(O / 'preparation/author_validation.json')
assert validation['all_pass'] and validation['check_count'] == 4591
fields = {
    'accepted_authority': 653, 'frozen_base': BASE, 'base_tree': TREE,
    'targets': 40, 'theorem_bodies': 413, 'audits': 242, 'source_bytes': 735074,
    'accepted_pairs': 319, 'original636_pairs': 318, 'separate614_pairs': 1,
    'proof_bodies': 638, 'proof_bytes': UNION_BYTES, 'runtime_bytes': RUNTIME_BYTES,
    'total_bodies': 639, 'total_bytes': UNION_BYTES + RUNTIME_BYTES,
    'artifact_id': ARTIFACT_ID, 'artifact_bytes_and_expanded_bound': ARTIFACT_BYTES,
    'artifact_sha256': ARTIFACT_SHA, 'original_accepted_ordinals': [653],
    'original_whole_batch_passed': True, 'original_proof_suffix': MAIN_ROOT,
    'original_runtime_suffix': RUNTIME_SUFFIX,
    'new_main_download': 'P196_Original636_52043100876.zip',
    'main_transport_minimum_free_bytes': 1889511590,
    'secondary_artifact_id': 17917252459, 'secondary_artifact_bytes': 906168025,
    'secondary_historical_authority': 648, 'secondary_body_opens': 2, 'secondary_bytes': 404337,
    'inherited_workflows': 69, 'prospective_workflows': 70,
    'upload_only_exclusions': scope['upload_only_exclusions']}
put('preparation/field_migration_checklist.json', {
    'schema': 'p196-native637-field-by-field-migration/v1', 'status': 'STATIC_CHECKED',
    'fields': fields, 'resources_literal': plan['resources'],
    'evidence': {name: pin(read(O / name)) for name in [
        'controls/target_plan.json', 'controls/accepted319_closure.json',
        'controls/inherited69_workflow_inventory.json', 'provider/copy636_spec.json',
        'provider/original636_acceptance.json', 'provider/retained_artifact_metadata.json',
        'provider614/copy614_spec.json', 'preparation/upload_exclusions.json']},
    'new_archive_prefixes_or_crcs_observed': False,
    'root_final_candidate_authentication_required': True})
findings = [
('Authority', 'The fixed653 catalog retains the literal652 prefix. The sole original636 success is input-only; no accepted module becomes a builder target.'),
('Scope', 'The final whole-ten endpoint reaches all40 pending modules,413 bodies and242 audits. Exact source bytes and order match Cap2491. Window and newer t9/t16 sources are excluded.'),
('Source peers', 'Each target binds its complete existing source report. Final612d/bff285 uses Tail293. No parent proof is repeated by this author validation.'),
('Original admission', 'The provider consumes the actual complete-one-success shape: previous652, current653, ordinal653, whole-batch flags true, no failed or unattempted target. Original artifact metadata is a single object.'),
('Selection318', 'All prior317 tuple and byte-size records stay literal. Added653 bytes and paths derive from the accepted original result. All318 proof suffixes use the original636 staged work root.'),
('Archive bounds', 'Exact enclosing artifact size/SHA and equal-size expanded cap are explicit. The10000-member and64MiB proof-member limits remain. Only the exact560416578-byte runtime body has the separate size exception.'),
('Archive handling', 'Canonical names, unique entries, regular/directory types and encryption checks remain. Selected bodies are streamed under exact size/hash caps to0444 files. No nested ZIP is opened by the provider.'),
('Original614', 'The complete Cap505 provider packet remains literal, selecting exactly the7137-byte source and397200-byte object. Its648 historical authority and archive limits remain explicit; it supplies no runtime.'),
('Merge consumer', 'The new614 helper handles accepted_ordinal, destination_mode and actual raw archive mode observations. It matches the tuple to current653, checks both readonly files/common canonical prefix/CRC and exact two-file inventory, and rejects overlap.'),
('Runtime', 'Only original636 supplies the saved runtime ZIP. The same installer, pinned runtime inventory, fresh tmpfs paths and no-extra-download rule remain.'),
('Preflight', 'Only the exact provider-id/cardinality assertion changes to the two fixed providers. Every real memory, cgroup, tmpfs, disk, CPU, fresh-output and prior-runtime check remains literal.'),
('Staging', 'The harness requires exact319 pairs,638 proof files and232051416 proof bytes. New40 source files are staged separately; no preexisting new object is accepted.'),
('Trusted tools', 'Builder, installer, historical downloader and action pins are byte-identical to executed636. Exact native command/result/source-snapshot/audit verification is literal.'),
('Resources', 'Existing8GiB address-space,1200s CPU/wall, one CPU/thread, -j1 and4M-heartbeat limits remain. No resource guard is lowered.'),
('Ordered execution', 'Each future new module is attempted once after every predecessor has original compile/checker success. Same-run verified objects are dependencies, not automatic accepted catalog additions.'),
('Failure retention', 'The stop-on-failure path preserves completed-prefix evidence and the active original receipt/result. Partial copy/output evidence remains. No retry or fallback artifact is added.'),
('Post binding', 'Both provider outputs/receipts,319 staged inputs,40 sources, tools and verified new predecessors are checked before/after. Both actual post-binding flags remain exposed.'),
('Console evidence', 'Full completed/active target records, original receipt/result identities, plan/core/closure/catalog hashes, tools and original_result.json SHA remain in the passive final projection.'),
('Upload', 'Root authorized exactly two new enclosing-ZIP upload exclusions. Upstream artifacts and every copied proof/runtime file, receipt, control and partial native evidence remain. No deletion/input-copy change occurs.'),
('Workflow', 'The inactive template fixes the reserved branch and attempt1, read-only permissions, pinned actions and three sparse siblings. Root alone owns actual candidate construction and activation.'),
('Ancestry', 'The69 inherited path/Git records come from Root actual653 publication evidence. No fresh agent remote-read or final prospective-candidate trigger authentication is claimed.'),
('Reversibility', 'Whole forward and inverse reconstruction is exact for provider, harness, runtime, preflight and workflow. Complete executed636 baseline texts remain retained.'),
('Author history', 'The initial author adapter assumed maxRecDepth4096; reviewed sources actually retain10000. The failed adapter and correction are preserved. No Lean or executable subject changed for it.'),
('Status', 'All current results are static source/data checks. No provider, archive, runtime, compiler, checker, original endpoint, workflow or ref action occurred. Independent current controls review remains required.')]
report = {'schema': 'p196-native637-complete-author-control-report/v1', 'date_context': '2026-12-23',
    'status': 'STATIC_AUTHOR_COMPLETE_INDEPENDENT_REVIEW_PENDING', 'author': 'environment_recovery',
    'scope': {k: fields[k] for k in ['targets','theorem_bodies','audits','source_bytes','accepted_pairs',
        'proof_bodies','proof_bytes','runtime_bytes','total_bodies','total_bytes']},
    'accepted_authority': 653, 'base_commit': BASE, 'base_tree': TREE,
    'proposed_branch': BRANCH, 'proposed_workflow': WORKFLOW,
    'findings': [{'id': i+1,'topic': title,'finding': text} for i,(title,text) in enumerate(findings)],
    'validation': {'path': 'preparation/author_validation.json', **pin(read(O / 'preparation/author_validation.json')),
        'checks': 4591, 'all_pass': True, 'method': 'Text/JSON/AST/hash/tuple/closure and complete inverse checks; no subject imports.'},
    'adopted_full_reviews': {'executed636_controls': 6402, 'original614_provider': 505, 'next40_plan': 2491},
    'current_independent_controls_peer': 'PENDING_CAP', 'execution': validation['execution'],
    'no_native_result_claim': True}
put('preparation/author_report.json', report)
put('CANDIDATE_HANDOFF.json', {'schema': 'p196-native637-inactive-candidate-handoff/v1',
    'status': 'ROOT_REVIEW_REQUIRED_NO_CANDIDATE_OR_REF_CREATED', 'base_commit': BASE, 'base_tree': TREE,
    'proposed_branch': BRANCH, 'proposed_workflow': WORKFLOW,
    'workflow_source': 'controls/workflow.template.yml.txt', 'workflow_identity': pin(read(C / 'workflow.template.yml.txt')),
    'sibling_sections': {'controls': PREFIX+CP, 'provider': PREFIX+PP, 'provider614': PREFIX+AP},
    'scope': report['scope'], 'accepted_authority': 653, 'inherited_workflows': 69, 'prospective_workflows': 70,
    'required_gates': ['Cap full current controls peer', 'Root full owner review', 'Root actual candidate/readback/trigger gate'],
    'root_sole_activation_and_original_owner': True, 'new40_object_hashes': 'UNKNOWN_UNTIL_A_FUTURE_ORIGINAL',
    'upload_only_exclusions': fields['upload_only_exclusions']})
print(json.dumps({'findings':len(findings),'migration_fields':len(fields),'status':report['status']}))
