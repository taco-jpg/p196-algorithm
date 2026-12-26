"""Record the completed independent native633 static review, without subject execution."""
from pathlib import Path
import hashlib, json
O = Path(__file__).resolve().parent
P = O.parent / 'native633'
def load(p): return json.loads(p.read_text())
def pin(p):
    b = p.read_bytes()
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(), 'computed_git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}
v = load(O / 'validation.json')
fixed = load(O / 'fixed_inputs.json')
findings = []
def finding(i, title, paths, text):
    findings.append({'id': i, 'status': 'PASS', 'title': title, 'complete_paths_read_or_exactly_adopted': paths, 'finding': text})

finding(1, 'Accepted644 authority is authenticated before transport', [
    'provider/copy_original632_selected309.py: verify_inputs', 'provider/core644.json',
    'provider/original632_acceptance.json', 'preparation/root_authority/ROOT_SCOPE.json'],
    'The provider authenticates its specification and every pinned input before download. Its current authority is exactly 644 unique accepted tuples. The complete supplied core equals the already saved Root intake file; its first 636 tuples are literal and its eight appended tuples equal the supplied acceptance. The exact original run 52023951421, job 160854501706, attempt 1 and candidate 70f83148cc11fb2fd234fdeaed9bdf8b8ebd9e27 are bound. No current path appends authority or reruns the original acceptance assessment. Only retained metadata was read; the original endpoint remained closed.')
finding(2, 'The migration admits eight successful prefix results only', [
    'provider/copy_original632_selected309.py: verify_inputs', 'provider/source_delta.json',
    'provider/original632_target_plan.json', 'provider/original632_acceptance.json'],
    'This is an eight-result migration from accepted636 to644 and selected301 to309. The current code requires ordinals 637 through 644 and successful original positions 1 through 8, with exact module, imports, source and object identities matching those original plan records. The failed ninth ca075 target is absent from accepted authority and the selected input catalog. The supplied receipt retains whole_batch_passed=False and whole_batch_acceptance=False. Unlike the prior migration, this boolean receipt shape is unchanged; the complete inverse records the changed prefix cardinality and identities. Partial original success is not represented as whole-batch success.')
finding(3, 'All309 tuples and618 proof members are exact and ordered', [
    'provider/selected309_pairs.json', 'provider/prior_selected301_pairs.json',
    'controls/accepted309_closure.json', 'controls/provider_catalog.json',
    'controls/run_new_targets.py: validate_authority'],
    'Every selected ordinal, module, complete imports list, source SHA and object SHA matches core644. All 301 prior tuples remain literal and precisely eight admitted original results are added. All 618 source/object paths, sizes, digests and readonly modes are independently checked. Each selected P196 dependency precedes its dependent and ordinals are increasing. Independent traversal from all nine current target imports yields exactly the same 309-pair accepted closure, with no surplus or missing pair. No unobserved full archive member path is asserted in the source catalog.')
finding(4, 'Original632 member roots and the historical runtime root match execution', [
    'provider/copy632_spec.json', 'provider/evidence/original_workflow.yml.txt',
    'provider/evidence/original_run_new_targets.py.txt', 'provider/evidence/original_restore_runtime36.py.txt',
    'provider/evidence/original_candidate_binding.json'],
    'Proof-member suffixes use p196_native632_two_late_zero_remaining/lean. The retained runtime suffix is p196_native632_original631_copy301/runtime/P196_Completion36_Runtime_51818078399.zip. These roots agree with the actual executed original632 workflow, harness and runtime restoration source. The full four baseline execution bodies match their path, size, mode and Git identities in the supplied Root218 actual-candidate map. The original upload used compression 0 and retained the required roots. New633 output names are not substituted into historical member suffixes. No original archive, runtime ZIP or console body was acquired or opened by this reviewer.')
finding(5, 'Artifact-specific transport bounds preserve the established mechanisms', [
    'provider/copy632_spec.json', 'provider/transport_bound_authorization.json',
    'provider/copy_original632_selected309.py: verify_inputs and copy632'],
    'The exact enclosing artifact is 17941591868, 997355313 bytes, SHA256 451deebeaccfd820386d213ec9507ba555fc16c461845d56b06007f8069c8e0c. The existing enclosing-size expanded-byte rule is instantiated at 997355313 and applies to the sum of all ZIP entries, including unselected entries. The disk minimum is 997355313 + 785503633 + 64 MiB = 1849967810 bytes. The 10000-entry cap, 64 MiB proof-member cap, exact 560416578-byte runtime exception, canonical path/type checks and rejection of encryption are unchanged. No new member prefix or CRC value is claimed before a future provider copy.')
finding(6, 'Member resolution admits only the619 fixed bodies', [
    'provider/copy_original632_selected309.py: member_name, copy_selected_member and copy632'],
    'The downloaded ZIP must first match the complete enclosing size and digest. Every central-directory entry is checked for canonical relative naming, uniqueness, permitted file or directory type and absence of encryption. Each fixed suffix must resolve uniquely, and all selected entries must share one first-observed prefix. Only 618 proof bodies and the one pinned runtime ZIP body are opened. Their expected combined size is 785503633 bytes, of which 225087055 bytes are proof source/object data. The runtime size exception cannot apply to another entry. Per-member and aggregate streaming limits, final digests, readonly mode and postwrite rehashes remain explicit.')
finding(7, 'Fresh-copy and failure paths preserve partial custody', [
    'provider/copy_original632_selected309.py: canonical_local, safe_error, copy632 and main',
    'provider/historical_inventory_downloader.py'],
    'The output root must be fresh, canonical, free of symlink ancestry and disjoint from the packet inputs. Selected destinations use exclusive creation and are not overwritten. The pinned historical downloader is unchanged and invoked through the existing single-attempt path; its incomplete-download handling is retained. A subsequent copy failure preserves the completed archive and completed selected files together with partial member metadata and the failure receipt. The existing sanitized-error behavior does not expose network exception details. Eight provider utility bodies and the entire downloader are literal to the reviewed executed baseline. This review performs no download or copy.')
finding(8, 'The harness checks provider receipts against the copied inventory', [
    'controls/run_new_targets.py: verify_providers and inspect_pairs', 'controls/target_plan.json',
    'controls/provider_inputs/original632.json', 'controls/provider_catalog.json'],
    'The harness verifies the provider script and every input pin, exact receipt fields and types, zero proof/tool counters, and the same current job identity. The ordered 309 observed member pairs must equal the catalog, and the actual 618-file readonly inventory is rehashed. First-observed archive prefix and CRC metadata are checked, including the same prefix for the runtime member. The plan requires exactly 619 opened bodies and 785503633 copied bytes, distinct from the proof-only size. Provider inputs, receipts and the saved runtime are checked again after the target loop. A receipt alone cannot replace the required file inventory.')
finding(9, 'The remaining cohort is exactly nine targets and44 audits', [
    'controls/target_plan.json', 'provider/original632_target_plan.json',
    'controls/source/', 'controls/run_new_targets.py: validate_authority'],
    'The first current target is the exact reviewed 74f5 repair of original632 target 9. Its module, complete direct imports, public audit names, body count, options and source filename match the failed original target. Every record for original632 targets 10 through 17 is retained literally and in order as current positions 2 through 9. All nine source files, direct imports and 44 audit names match the plan, totaling 89065 source bytes. None of the 309 accepted modules is scheduled for compilation or kernel replay. Later mathematical work and the runtime archive are outside this fixed source cohort.')
finding(10, 'Fresh staging contains only accepted inputs and the nine new sources', [
    'controls/run_new_targets.py: canonical, copy_new, inspect_sources, run and main'],
    'The packet, copied-provider, runtime and native-output roots are required to be canonical and disjoint. Staging is fresh. Exactly 618 accepted source/object files are copied and checked before the nine new source files are introduced. Each new source is size, digest and import checked, copied readonly and required to have no preexisting target object. Existing target receipts or objects prevent a new attempt. Accepted sources and objects serve only as verified imports; the harness never selects them as compiler or checker targets. Current source objects cannot be supplied as undeclared prebuilt results.')
finding(11, 'Each target depends on a verified same-run prefix', [
    'controls/run_new_targets.py: inspect_pairs, inspect_sources, inspect_completed, tools_unchanged and run'],
    'Before each target, the harness rehashes accepted inputs, all new sources, tools, the trusted builder and all previously completed target objects. The completed prefix length must match the current target index. A new predecessor is admitted only after its original compile, official same-object checker and exact audit verification have succeeded, then its object is retained readonly. Available memory is checked before each invocation. Post-target and final checks repeat the input, tool, source and prefix bindings; objects for unattempted targets must remain absent. This does not rebuild or replay accepted inputs.')
finding(12, 'Native success requires both original stages and every expected audit', [
    'controls/run_new_targets.py: original_receipt and verify_success',
    'controls/trusted_build.py', 'controls/target_plan.json'],
    'The unchanged trusted builder is pinned. The success path binds the original module, source, object and runtime identities, the exact compiler command including -j1, and the official kernel replay command for that same module. Both step exit codes must be integer zero. Original receipt, source snapshot and retained original log hashes are checked. Each expected axiom audit must occur exactly once with only the inherited permitted axiom set. Passing this future path still does not append accepted catalog authority automatically. No actual current compile, checker or audit outcome is claimed by this static review.')
finding(13, 'The first failed or incomplete target stops the cohort', [
    'controls/run_new_targets.py: run exception and finally paths'],
    'The active-target record and batch report are written before the single trusted-builder call. A failed or missing original receipt stops the target loop without retry. The completed prefix, active receipt when present, logs, objects and partial state remain available. Final provider and staging checks can downgrade the batch status if a bound input changed. A complete cohort requires all nine targets and 44 audits; an incomplete successful prefix remains subject to a separate Root intake. No control path automatically promotes a partial prefix or the whole batch into accepted authority.')
finding(14, 'Runtime restoration uses the same copied runtime ZIP', [
    'controls/restore_runtime36.py: restore and main', 'controls/run_new_targets.py: run',
    'controls/target_plan.json: runtime and providers'],
    'The runtime consumer downloads no second archive. It checks the same current-job provider receipt, relative runtime path, historical suffix, common archive prefix, observed CRC, readonly mode, exact size and digest. The plan binds original632 transport while retaining runtime artifact 17860608186 and original runtime run 51818078399. The provider receipt and saved runtime ZIP remain hash-bound before and after installation. The harness later checks that these exact files supplied its restoration. The historical original631_copy301 suffix is preserved; the new633 output root is used only for current copied custody.')
finding(15, 'Installation and installed-inventory checks remain exact', [
    'controls/restore_runtime36.py: restore', 'controls/install_runtime36.py',
    'controls/historical_inventory_downloader.py', 'controls/target_plan.json: runtime'],
    'The complete installer and downloader bytes are unchanged from the reviewed executed632 baseline. Restoration requires a fresh runtime root and the existing disk and tmpfs checks. Only the pinned installer is invoked through Python isolation, with tokens removed and the existing 1200-second installer timeout. Its receipt must retain the established zero proof/tool/network counters and exactly 5116 manifest entries, 5118 installed entries and 1829387837 regular-file bytes. The manifest, Lean executable and checker executable hashes remain fixed. The reviewer read and adopted this path without running the installer or opening the runtime payload.')
finding(16, 'Every native resource guard is literal to the executed predecessor', [
    'controls/target_plan.json: resources', 'provider/original632_target_plan.json: resources',
    'preparation/execution_delta.json', 'controls/trusted_build.py', 'controls/validate_static.py'],
    'The complete resource dictionary equals executed632: 8589934592-byte address-space cap, 1200-second CPU and subprocess wall limits, one CPU slot, Lean -j1 and 4000000 heartbeats. Pre-install memory, tmpfs and disk guards and the pre-build 8858370048-byte available-memory guard are unchanged. The trusted builder, static validator, installer, downloader and action-pin files are byte-identical. Only artifact-specific transport size and its derived disk requirement migrate. Neither static validity nor the source repair review supplies a measured improvement in native time, memory or success.')
finding(17, 'The inactive workflow has one reserved branch and attempt', [
    'controls/workflow.template.yml.txt', 'controls/action_pins.json'],
    'The workflow names the exact reserved push branch ci/ffba-phase40-sources-repair633-20261223 and enforces the matching repository, full ref and run_attempt==1 job guard. Checkout uses the triggering SHA with depth 1 and no persisted credentials. Action commit pins are unchanged, permissions remain contents:read and actions:read, and concurrency does not cancel an active run. This reviewer creates no workflow, commit, ref or run. Root retains the final candidate checks and any single activation; the static packet is not an authorization receipt for an execution already performed.')
finding(18, 'Workflow order and actual sparse attachments agree', [
    'controls/workflow.template.yml.txt', 'controls/controls_manifest.json',
    'preparation/sparse_checkout_attachment_readback.json', 'controls/validate_static.py'],
    'The full workflow orders static preflight, the exact original632 byte copy, saved-runtime restoration and the nine-target harness before always-run retention. Every step names the matching fixed script, plan, specification or manifest hash and current work root. Both actual sparse-checkout prefixes are present. All 58 actual sibling files have complete current readbacks matching the section map. The unchanged preflight authenticates its declared files and Python ASTs before subject execution. Workflow timeouts, pinned actions and shell pipefail handling remain literal to the executed predecessor.')
finding(19, 'One exact enclosing ZIP is omitted from the next upload', [
    'controls/workflow.template.yml.txt', 'preparation/upload_exclusion.json'],
    'The only negative upload entry is p196_native633_original632_copy309/P196_Original632_52023951421.zip beneath runner.temp. The copied 618 proof files, saved runtime ZIP, provider receipt and member manifest, restoration evidence, new original target evidence, controls and partial outputs remain included. This is an upload-selection exclusion only; it neither deletes the completed downloaded ZIP nor authorizes another acquisition. Always-run upload, compression 0, hidden-file inclusion and 90-day retention are unchanged.')
finding(20, 'Complete deltas invert to the actual executed632 bodies', [
    'provider/source_delta.json', 'preparation/execution_delta.json',
    'provider/history/copy_original631_selected301.py', 'provider/evidence/original_candidate_binding.json'],
    'Independent comparison covers all 81 provider, 42 harness, 10 runtime and 32 workflow changed lines. Every before and after span matches; whole forward application reconstructs the current bytes and whole inverse reconstructs the actual executed632 bytes. The baseline four bodies are authenticated against the complete Root218 published-candidate path map. All 12 provider functions, 17 harness functions, seven runtime functions and the entire workflow were read. Eight provider utility bodies and five unchanged execution files are exact. No subject was imported, evaluated or executed during these checks.')
finding(21, 'The actual base has65 inherited workflows and expects66 total', [
    'controls/inherited65_workflow_inventory.json',
    'preparation/root_authority/actual_base65_workflow_inventory.json',
    'preparation/root_authority/actual_base65_workflow_inventory_raw.json',
    'preparation/root_authority/executed632_candidate_binding.json'],
    'The fixed base is 1417e38ee6c77dfac50ddfdcac0d2ff0fccda7d0, tree 3b4c565cdc3153a773255e73826d8f2cb22837d4. All 65 inherited workflow path, Git, size and file-type rows match the complete Root-supplied actual-base array, preserved exactly by its wrapper. The prior 64 rows remain an exact subset; the sole added entry is the actual executed632 workflow with the correct complete-body Git hash. The base contains no native633 workflow, and the expected candidate count is 66. Previous trigger authority is adopted from the complete prior reviews plus the read632 workflow. Cap makes no fresh remote-tree or trigger-scan claim; Root owns the final live-candidate gate.')
finding(22, 'The complete source repair authority is attached without new proof credit', [
    'controls/adopted_peers/target_01_repair_cap_peer.json',
    'controls/adopted_peers/target_01_prior_env463.json',
    'preparation/adopted_source_peer/COMPLETE_PEER_MAP.json',
    'controls/source/RootEightPhaseFortyThreeSevenPhaseFortySources.lean'],
    'The complete Cap148 report and complete prior Env463 source report are attached by exact identity. The current 15035-byte repair has SHA74f5c428d81f3ba32b48ff79b03f514cc8db94384dbf1f60d8ba2f1a8109767b. Its independent repair review covers one hbrows replacement in the private scalar proof, with all nine headers, five definitions, five audits and eight other proof bodies unchanged. Accepted644 authority supplies the exact current dependencies, including the eight admitted original632 prefix results. The repair remains uncompiled. This controls review adopts its proof authority without repeating the mathematics or giving new credit to historical Cap-authored suppliers.')
finding(23, 'All frozen packet texts and executable hash references match', [
    'COMPLETE_RECOVERY_MAP.json', 'LOCAL_BINDING.json', 'provider/SECTION_MANIFEST.json',
    'controls/SECTION_MANIFEST.json', 'preparation/SECTION_MANIFEST.json'],
    'All 92 section files, totaling 5976486 bytes, were fully read and matched to their complete recovery-map texts and exact identities. The 6457736-byte map and 41163-byte binding match the frozen handoff. The provider, specification, harness, runtime, workflow, plan and controls-manifest pins agree with their embedded hash references. The complete current execution texts and exact deltas are preserved in this peer packet. No subject file changed. These are complete local byte checks and supplied actual-publication bindings; they do not assert new remote publication or native acceptance.')
finding(24, 'Independent review history and observation limits remain explicit', [
    'adopted_native632_full_review.json', 'adopted_native632_root_gate.json',
    'adopted_executed632_actual_candidate.json', 'reviewer_development_history.json', 'validation.json'],
    'The complete previous Cap2854 report and all 24 execution findings, Root1702 static gate and Root218 actual executed-candidate authority were read and adopted by exact text. Current independent validation passes 2830 checks in one completed run. One earlier reviewer run stopped at an incorrect harness function-count expectation of 9; restoring the correct count of 17 changed only the reviewer validator. This is not a subject defect or native failure. Author3978 checks remain separately identified. No provider, payload, installer, native compiler/checker, original endpoint, log or ref action occurred. Archive prefixes and CRC values remain unobserved, and this report adds no accepted source or object.')

assert v['status'] == 'PASS' and v['checks'] == 2830 and len(findings) == 24
report = {
    'schema': 'p196-native633-complete-independent-control-peer/v1',
    'date': '2026-12-23', 'author': 'environment_recovery', 'reviewer': 'left_cap_formalization',
    'status': 'PASS_COMPLETE_STATIC_SOURCE_API_EXECUTION_PATH_REVIEW_NATIVE_UNEXECUTED',
    'source_correction_required': False,
    'author_map': fixed['author_map'], 'author_binding': fixed['author_binding'],
    'fixed_execution_inputs': {n: pin(P / n) for n in [
        'provider/copy_original632_selected309.py', 'provider/copy632_spec.json',
        'controls/run_new_targets.py', 'controls/restore_runtime36.py',
        'controls/workflow.template.yml.txt', 'controls/target_plan.json', 'controls/controls_manifest.json']},
    'scope': fixed['scope'], 'authority': fixed['authority'], 'artifact': fixed['artifact'], 'candidate': fixed['candidate'],
    'complete_read_scope': load(O / 'source_read_scope.json'),
    'full_predecessor_adoption': {
        'complete_Cap2854': pin(O / 'adopted_native632_full_review.json'),
        'complete_Root1702': pin(O / 'adopted_native632_root_gate.json'),
        'complete_actual_Root218': pin(O / 'adopted_executed632_actual_candidate.json'),
        'complete_reports_read': True, 'unchanged_execution_mechanisms_adopted_by_exact_identity': True},
    'repair_review': {
        'full_current_Cap148': pin(O / 'adopted_74f5_repair_review.json'),
        'full_original_Env463': pin(O / 'adopted_original_ca075_env463.json'),
        'source_sha256': '74f5c428d81f3ba32b48ff79b03f514cc8db94384dbf1f60d8ba2f1a8109767b',
        'source_bytes': 15035, 'complete_reports_adopted': True,
        'native_status': 'UNCOMPILED_REPAIR_PENDING_NEW_ORIGINAL',
        'independence': 'Env authored the current repair and provider/control delta. Cap independently reviewed the exact changes, adopts the earlier full mathematical authorities, and gives no additional proof credit to Cap-authored historical suppliers.'},
    'independent_validation': {
        'checks': v['checks'], 'passed': v['passed'], 'failed': v['failed'], 'groups': v['groups'],
        'record': 'validation.json', 'completed_runs': 1, 'earlier_incomplete_runs': 1,
        'source_inverse_counts': v['source_inverse_counts'],
        'reviewer_adapter_history': pin(O / 'reviewer_development_history.json'),
        'author_validation_count_separate': 3978},
    'complete_execution_path_findings': findings,
    'resources': load(P / 'controls/target_plan.json')['resources'],
    'ancestry_evidence': {
        'base_commit': '1417e38ee6c77dfac50ddfdcac0d2ff0fccda7d0',
        'base_tree': '3b4c565cdc3153a773255e73826d8f2cb22837d4',
        'inherited_workflows': 65, 'expected_total_after_one_new_workflow': 66,
        'complete_root_actual_inventory': pin(O / 'actual_ancestry_evidence.json'),
        'remote_read_by_reviewer': False, 'final_candidate_gate_owner': 'Root'},
    'native_status': {
        'accepted_authority': 644, 'current633_execution': False,
        'current_repair_accepted': False, 'batch_accepted': False, 'automatic_catalog_append': False},
    'observation_limits': [
        'Archive prefix, CRC and downloaded contents remain unobserved in this review.',
        'All original consoles remain closed; only already supplied Root acceptance and candidate metadata was reused.',
        'No runtime, provider, proof source, original intake or accepted object was executed or reassessed.',
        'Actual candidate creation, final tree/ref checks, activation and original intake belong to Root.',
        'The eight-result receipt retains exact boolean False whole-batch fields and does not accept the failed ninth target.'],
    'execution': v['execution']}
(O / 'review.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'report': pin(O / 'review.json'), 'checks': v['checks'], 'findings': len(findings)}, indent=2))
