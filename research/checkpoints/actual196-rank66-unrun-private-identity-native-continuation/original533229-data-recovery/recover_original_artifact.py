"""Recover one fixed original control-failure archive as DATA; execute no archive member."""
import base64
import hashlib
import io
import json
import os
import re
import resource
import signal
import stat
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile
from decimal import Decimal
from pathlib import Path, PurePosixPath

RECOVERY_SELECTION = json.loads(r'''{"schema":"p196-original533229-control-failure-data-selection-v1","repository":"taco-jpg/p196-algorithm","repository_id":1417407400,"artifacts":[{"key":"native533229","repository":"taco-jpg/p196-algorithm","repository_id":1417407400,"run":53322950891,"job":165135702368,"head":"e9f1cfff8e6035edce8580ca0ed5d99fc7c52825","attempt":1,"conclusion":"failure","workflow_path":".github/workflows/p196-rank66-unrun-private-identities-native.yml","workflow_id":477988486,"artifact_id":18475941108,"artifact_name":"p196-rank66-unrun-private-identities-native-53322950891-1","archive_bytes":597143,"archive_sha256":"3a979fcaf729fd50573ef7dd01b83d5cb5920c82343120aa5a7652eb83a5f619","original_files":28,"maximum_original_files":28,"reported_summary_charge_ns":17718258769,"reported_remaining_ns":287751548857,"original_job_log_refetch":false}],"original_job_log_requests":0,"native_execution":0,"provider_execution":0,"source_claim_mutations":0,"outer_git_sha1":"Not supplied for this original ZIP. Exact authenticated artifact/run/head/bytes/SHA256 remain mandatory. Observed outer Git blob and all member triples are computed from original bytes only.","aggregate":{"archive_bytes":597143,"maximum_original_files":28,"maximum_zip_entries":256,"maximum_raw_bytes":16777216,"maximum_public_bytes":25165824,"maximum_wire_bytes":41943040,"maximum_api_requests":24,"maximum_archive_requests":1,"maximum_signed_deliveries":1},"binary_export":{"mode":"EXACT_ORIGINAL_BINARY_MEMBERS_AS_LOWERCASE_HEX_TEXT_DATA","native_acceptance_by_recovery":false,"execution":false,"expected_target_objects":null,"identity":"Any original binary is inventoried and exported inertly. Available original target/stage pins are checked if STATE exists; no source admission is created.","encoding":"Lower-case hexadecimal ASCII, exactly two characters per original byte and one terminal LF."},"accounting":{"fresh_scope_cap_ns":750000000000,"prior_attempt_charge_ns":444530165504,"current_reported_charge_ns":17718258769,"measured_cumulative_charge_ns":462248424273,"arithmetic_remaining_ns":287751575727,"sampled_remaining_ns":287751548857,"closed_prior_scope_measured_charge_ns":575305896158,"closed_prior_scope_unmeasured_reserve_ns":120000000000,"prior_scope_budget_transfer_ns":0,"refund":false,"reset":false,"qualification":"Existing native charges and consumed claims remain immutable. This separate DATA recovery creates no native budget, retry authority, admission or source claim."},"known_first_failed_stage":null,"second_target_status":"Observe original RESULT/STATE only. No stage, engine-entry or NOT_RUN assertion is inferred from the public null first_failed_stage.","data_selection":{"kind":"FRESH_MANUALLY_REVIEWED_ORIGINAL_CONTROL_FAILURE_CUSTODY","maximum_original_archive_acquisitions":1,"known_prior_acquisitions_for_this_artifact":0,"maximum_cumulative_original_archive_acquisitions_after_success":1,"automatic_retry":false,"native_retry":false,"original_job_log_refetch":false,"old_data_claim_reuse":false},"resource_log_policy":{"allowed_paths":"Exact runtime and two-target resource paths derived from the unchanged engine; unentered paths need not exist.","maximum_bytes_per_member":16384,"identity":"Observed bytes must match the original complete FILE_INDEX inside the exact authenticated archive.","content":"Strict UTF-8 and JSON per nonempty line, unchanged credential rejection; original bytes preserved."},"priority_export":{"before_full_guard_and_bulk":true,"maximum_bytes":524288,"contents":"Exact original RESULT including error/traceback and BOOTSTRAP, then any original STATE/engine logs and selected-target receipts. Strict original outer identity and RESULT identity/accounting first; full prepared/stage binding follows without gate adjudication.","gate_adjudication":false},"known_public_status":"FAILED_CONTROL_OR_BOUNDED_NATIVE_ATTEMPT","data_limits":{"reader_wall_seconds":125,"total_bootstrap_and_reader_seconds":145,"cpu_seconds":60,"address_space_bytes":536870912},"original_summary_authority":{"commit":"7e8ea0a25fec2556449f08e1e26665c34efd6bfe","path":"research/checkpoints/actual196-rank66-unrun-private-identity-native-continuation/bounded/actual-activation-e9f1cfff/NATIVE_STATUS.json","pin":{"bytes":19169,"sha256":"8b08c2d7f6c4e87cbf3aff84b6f9ea537df21316f84337dbc5be260bfee7b669","git_blob":"6860748548cda91e4814ba6913b85028dcd94b29"}}}''')
SELECTION = RECOVERY_SELECTION["artifacts"][0]
EXPECTED_CONTINUATION = json.loads(r'''{"schema":"p196-exact-unrun-c2-continuation-v1","module":"P196.Direct196Nongrowth.ThreeEntryElevenReturnSecondHighModel","original_run":53212731435,"original_job":164785132053,"original_head":"5e757ae009f0f5c57d323a5d7763fa7848aa67c7","original_activation_id":"root95-interior-c2-1798844217000-89cd2021","original_activation":{"commit":"5e757ae009f0f5c57d323a5d7763fa7848aa67c7","path":"research/checkpoints/actual196-manager-interior-second-high-intake/canonical-compatible-profile/activations/3ba7a131f117217c055e76b8f923754e1206c5a62c5367551016602ab898e25e.json","pin":{"bytes":27602,"sha256":"776f91bead19c12ee2b27bb7d768f95210aa3956e2d548d6150b34203189e19a","git_blob":"2d1fdbcb6f89596b828477dd35ffa96ea5962142"}},"original_source_claim":{"commit":"5e757ae009f0f5c57d323a5d7763fa7848aa67c7","path":"research/checkpoints/owner-native-verification/claims/796c8cdbd62e1dbc9882beab1083cfba245f807181e89bdb67273a37cc2725b6.json","pin":{"bytes":3891,"sha256":"288dfe78d75fc36fbbc7149d9dff86e9ca5f08fbe79b689bae34b1adc4d2d7ca","git_blob":"842c840862149c1950cd998970dfd49667a2a803"}},"original_public_receipt":{"commit":"6d6fa18635e545005e20e7d16aedd09d32b11368","path":"research/checkpoints/actual196-manager-interior-second-high-original-run-53212731435/public/LEAN_VERIFICATION.redacted.json","pin":{"bytes":766913,"sha256":"53a15241314af2aec0e8adcc13021734f12a04b31de8c6fd031ad7a39e85b2fe","git_blob":"adf3d154178627d9da489ad14e4737028e52bb21"}},"continuation_claim_path":"research/checkpoints/owner-native-verification/continuations/796c8cdbd62e1dbc9882beab1083cfba245f807181e89bdb67273a37cc2725b6.json","original_target_status":"UNRUN","original_target_stages":0,"original_target_acceptances":0,"prior_whole_charge_ns":113860630803,"prior_whole_charge_seconds":"113.860630803","cumulative_cap_ns":750000000000,"remaining_before_new_bootstrap_ns":636139369197,"original_claim_erased":false,"original_claim_reused":false,"automatic_refund":false,"maximum_continuations_for_this_source":1,"authorization":"Fresh authenticated owner authorization under standing user instruction to repair and continue; original closed claim and charges remain immutable."}''')
REPO = RECOVERY_SELECTION["repository"]
API = "https://api.github.com/repos/" + REPO
PREFIX = "research/checkpoints/actual196-rank66-unrun-private-identity-native-continuation/original533229-data-recovery"
ACTIVATION_PATH = PREFIX + "/ACTIVATE.json"
CLAIM_PATH = PREFIX + "/CLAIM.json"
WORKFLOW_PATH = ".github/workflows/p196-original533229-control-failure-data.yml"
OWNER = {"login": "sodium-qed", "id": 128518157}
ORIGINAL_RESOURCE_LOG_PATHS = json.loads(r'''{"p196-root95-evidence/runtime/checker-build.resources.jsonl":"checker-build","p196-root95-evidence/targets/NonfullBThirteenOneTenthRankBound/compile.resources.jsonl":"compile","p196-root95-evidence/targets/NonfullBThirteenOneTenthRankBound/replay.resources.jsonl":"replay","p196-root95-evidence/targets/NonfullBThirteenOneTenthRankBound/audit.resources.jsonl":"audit","p196-root95-evidence/targets/Original533072PrivateIdentities/compile.resources.jsonl":"compile","p196-root95-evidence/targets/Original533072PrivateIdentities/replay.resources.jsonl":"replay","p196-root95-evidence/targets/Original533072PrivateIdentities/audit.resources.jsonl":"audit"}''')
FIXED_MEMBER_PINS = json.loads(r'''{"native533229":{"HOSTED_RUNNER.py":{"bytes":192419,"sha256":"b59d5e8ac5582316d3804802cbd09061d41fdedf22e96842eb7cc1ddc34ea9b6","git_blob":"ad5a9a5190f400612bdda313d106ea613d7e6b1f"},"run_exact.py":{"bytes":47947,"sha256":"d97a2d4be812174783f94b51389c26cd32a789ce32384359a561e990e7243e4f","git_blob":"d29150c165db367a4a0f905b125ca6905e2d2357"},"WORKFLOW.yml":{"bytes":14802,"sha256":"f9c1a777b9b46adda1de12ee162ed900e91f193a6494783b868c62563a9d4434","git_blob":"e7ad8a48b2048b0968f6104b3a71a6191f6c2f7c"},"MANIFEST.json":{"bytes":33996,"sha256":"1f47f86c182a0caa44bd1d81bb5cc47f34e93286ad8ec34a39f975e0ddaefb09","git_blob":"7c872d40585a579dd44b3e74e3bf9e0dbb8040de"}}}''')
FIXED_MEMBER_PATHS = json.loads(r'''{"native533229":{"HOSTED_RUNNER.py":["p196-zero-four-k2-control/HOSTED_RUNNER.py"],"run_exact.py":["p196-zero-four-k2-control/run_exact.py"],"WORKFLOW.yml":["p196-zero-four-k2-control/WORKFLOW.yml"],"MANIFEST.json":["p196-zero-four-k2-control/MANIFEST.json"]}}''')
OPTIONAL_FIXED_MEMBER_PATHS = json.loads(r'''{"native533229":{"HOSTED_RUNNER.py":[],"run_exact.py":["p196-root95-evidence/run_exact.py"],"WORKFLOW.yml":[],"MANIFEST.json":["p196-root95-evidence/MANIFEST.json"]}}''')
ORIGINAL_PREPARED_INPUTS = json.loads(r'''{"run_exact.py":{"bytes":47947,"sha256":"d97a2d4be812174783f94b51389c26cd32a789ce32384359a561e990e7243e4f","git_blob":"d29150c165db367a4a0f905b125ca6905e2d2357"},"MANIFEST.json":{"bytes":33996,"sha256":"1f47f86c182a0caa44bd1d81bb5cc47f34e93286ad8ec34a39f975e0ddaefb09","git_blob":"7c872d40585a579dd44b3e74e3bf9e0dbb8040de"},"PLAN.json":{"bytes":9668,"sha256":"69f6b6832b99eba9a5c47fa3545d22872d075598d0f23a6f0c0f78c062d0c3b9","git_blob":"f3731a32664a4e8cb2379e885a8995eeebc90886"},"ACCEPTED_PROVIDER_IDENTITIES.json":{"bytes":13805,"sha256":"6855692e2f9d49597158b28ba222e2a320be91defbcece3beb5faec2c223a041","git_blob":"26207d894ac55fb6925b6dbd20d25c4abc954b28"},"SOURCE_AUDIT_REVIEW.json":{"bytes":5828,"sha256":"3b6a3aa2e1c597af6c927b82c758e07a1287b371d3799746f2686bc42319e4de","git_blob":"5876d7d8d8d5cfefcf323013c83f4b347f82cee0"},"FRESH_SCOPE.json":{"bytes":910,"sha256":"dfaecba287436895ff82ca7e5985d22c01f9de0aa889c7652baeac559daf3ecf","git_blob":"5023a479bd459371690910f1a974ad7570ffd0cd"},"CLOSED_PRIOR_SCOPE.json":{"bytes":12204,"sha256":"6ca6c51d2e1ff26969b8776b7b856d8ef2677ac2633ba8c10111116c17fd8922","git_blob":"ff22be80e72c0d19d58a49d26a59d462b1894113"},"ALL_THREE_UNRUN_CONTINUATION.json":{"bytes":7144,"sha256":"a96de92723dfaa583379568d59ce9d9c92d79fe5bf39c1e3aed6cf1290529afb","git_blob":"daf88f58cea468c4fecaf8a214b91dc7af339be8"},"RANK_REPAIR_TWO_UNRUN.json":{"bytes":40757,"sha256":"e07b10413d6bd35c46fff789cb9bae1b70c76941314c1e7cd4a778dbc763b19a","git_blob":"b8e80219205f213ed159333a2df6cdc1e783f7c1"},"TWO_RANK_REMAINING_SCOPE.json":{"bytes":11689,"sha256":"b7f9432a5ef85227485e8dfbaf1b188083a87e174a2c9b8b16a3becb3a244e5a","git_blob":"256f8e4050a6d2bf0b572276d7733cddcedd7ab1"},"PRIOR_NATIVE_ACCOUNTING.json":{"bytes":4455,"sha256":"41e573e29698012a04c7c2a0f1bf6a5b85cdc7f532ea6aa66bd5adf214a95d93","git_blob":"6059fc2352403c3fcee52c49b678481d3ea473c5"},"PREVIOUS_PURE_PAIR_SELECTION.json":{"bytes":5224,"sha256":"b823cd6414a278864c5a3a5f9186c858875cecacf9f849abc8bd1dda43818b9e","git_blob":"893fbf13e661f810f4d1b87cc902148a6237ee5a"},"PRIOR_PASSED_ACCOUNTING.json":{"bytes":2991,"sha256":"5c63ef95d7c8822f0313e359fa77e7391c03c59acecb1191ae465f2f20e18b64","git_blob":"48f60537fbbf9d736d26c3e1106d82b837078431"},"RANK66_UNRUN_CONTINUATION.json":{"bytes":5928,"sha256":"3528bf35b88211bd621801dd8ba09456610e819d5f638ec811ca859c557c3fd2","git_blob":"8983edc2e3f33f48e80d95ddf2f7f6310d400017"},"P196/Actual196NongrowthAdjacency/NonfullBThirteenOneTenthRankBound.lean":{"bytes":7408,"sha256":"f4a06ffee5a371bdad4bd06a9c672d017379c19bc6e01bdd5cefbf4285bfa014","git_blob":"75adfbe6527477c3768dc1dbbea8e4f8e2b99baf"},"Audits/NonfullBThirteenOneTenthRankBound.lean":{"bytes":1992,"sha256":"f1cc7a3eec99f76e7a87c4953d586a7dbbf1ebd547b5f3dac7098520ed8db73b","git_blob":"66d3b59ab7c22da34565011a2c63a991cd6479a8"},"P196/RuntimeEvidence/Original533072PrivateIdentities.lean":{"bytes":2798,"sha256":"f6d243b2af9260bc67cc80982e89a913067efe54444766c24e7fe4cb0dde347d","git_blob":"281c430b4c761effd55dc6199ea9656e68821b57"},"Audits/Original533072PrivateIdentities.lean":{"bytes":2413,"sha256":"f24a62cf24f8b79a99bdf00ce5ec6b900668d01f714550e2e915a37a2846491c","git_blob":"bf75cdb2d31b3b7c6bcf886d70712da03f6a33ed"}}''')
ORIGINAL_TARGETS = json.loads(r'''[{"module":"P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthRankBound","kind":"TEN_COLUMN_COMPLETE_RANK_CERTIFICATE","source":{"bytes":7408,"sha256":"f4a06ffee5a371bdad4bd06a9c672d017379c19bc6e01bdd5cefbf4285bfa014","git_blob":"75adfbe6527477c3768dc1dbbea8e4f8e2b99baf"},"audit":{"bytes":1992,"sha256":"f1cc7a3eec99f76e7a87c4953d586a7dbbf1ebd547b5f3dac7098520ed8db73b","git_blob":"66d3b59ab7c22da34565011a2c63a991cd6479a8"},"source_path":"P196/Actual196NongrowthAdjacency/NonfullBThirteenOneTenthRankBound.lean","audit_path":"Audits/NonfullBThirteenOneTenthRankBound.lean","imports":["P196.Agent104P620Witness.FastRowsBase"],"audit_imports":["P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthRankBound","Lean.PrivateName"],"endpoints":[{"name":"P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthRankBound.thirteen_one_tenth_paths_bound","raw_type":"\n    (n a b c : Nat) (q : List Nat)\n    (choice : ((a=5 ∧ b=9 ∧ (c=3 ∨ c=4)) ∨\n      ((a=5 ∨ a=14) ∧ b=18 ∧ (c=3 ∨ c=4 ∨ c=12 ∨ c=13))))\n    (path : BackPath (LongEdge 10) n [10,12,18,11,17,17,13,a,b,c] q) : n≤3","arguments":["n","a","b","c","q","choice","path"],"whole_declaration":"theorem thirteen_one_tenth_paths_bound\n    (n a b c : Nat) (q : List Nat)\n    (choice : ((a=5 ∧ b=9 ∧ (c=3 ∨ c=4)) ∨\n      ((a=5 ∨ a=14) ∧ b=18 ∧ (c=3 ∨ c=4 ∨ c=12 ∨ c=13))))\n    (path : BackPath (LongEdge 10) n [10,12,18,11,17,17,13,a,b,c] q) : n≤3 := by\n  have member : [10,12,18,11,17,17,13,a,b,c] ∈ initialWords := by\n    rcases choice with ⟨rfl,rfl,rfl | rfl⟩ |\n      ⟨rfl | rfl,rfl,rfl | rfl | rfl | rfl⟩ <;> decide\n  have selected := List.all_eq_true.mp initials\n    [10,12,18,11,17,17,13,a,b,c] member\n  exact checked_long_path_bound (checkedRows_fast_to_long all_rows_checked) path selected"}],"ordered_queries":{"compile":[["axioms","P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthRankBound.thirteen_one_tenth_paths_bound"]],"audit":[["check","NonfullBThirteenOneTenthRankBoundAudit.audited_all_rows_checked"],["axioms","NonfullBThirteenOneTenthRankBoundAudit.audited_all_rows_checked"],["check","NonfullBThirteenOneTenthRankBoundAudit.audited_initials"],["axioms","NonfullBThirteenOneTenthRankBoundAudit.audited_initials"],["check","P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthRankBound.thirteen_one_tenth_paths_bound"],["axioms","P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthRankBound.thirteen_one_tenth_paths_bound"]]},"literal_query_commands":{"compile":["#print axioms P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthRankBound.thirteen_one_tenth_paths_bound"],"audit":["#check audited_all_rows_checked","#print axioms audited_all_rows_checked","#check audited_initials","#print axioms audited_initials","#check P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthRankBound.thirteen_one_tenth_paths_bound","#print axioms P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthRankBound.thirteen_one_tenth_paths_bound"]},"source_status":"ORIGINAL_NOT_RUN_SOURCE_PUBLIC_AUDIT_ALIAS_SUCCESSOR","source_authority":{"commit":"32523819013467496aecf4b164b9ee68bdc076cc","prefix":"research/checkpoints/actual196-nonfull-b-thirteen-one-tenth-rank-and-actual/source-only"},"source_api_review":{"commit":"c14de9528b8dcb117fa82b78c9a75f4e6f8ee736","path":"research/checkpoints/actual196-nonfull-b-thirteen-one-tenth-rank-actual-focused-review/REVIEW.json","pin":{"bytes":12100,"sha256":"e974557b576e176ddf7c71e2c481601b48451364583b5784c86e54adc3109da1","git_blob":"a2e07fbc1230a404de4593554f9bd7cb71717abf"},"passed":113,"failed":0},"audit_authority":{"commit":"e4b7b7fcc9dc60c3764b58cb7b1cb9a8b09ecb5f","prefix":"research/checkpoints/actual196-rank66-unrun-private-identity-native-continuation/source-review-input","delta":"RANK66_AUDIT_DELTA.json"},"audit_delta_review":{"commit":"e2608e634519f11217e1868d58443cbd5e963cd7","path":"research/checkpoints/actual196-pure-rank16-rank66-original241-native-profile/original533072-exact-private-identity-root-review/REVIEW.json","pin":{"bytes":4666,"sha256":"45a1bf96408846c2111aee25b5a774384dfae1caae6d0fbbd29c66503386949e","git_blob":"a303cffaabc0f463b4c47ae7c1fc94a4f3f1cc34"},"passed":57,"failed":0,"scope":"One shared distinct review group for six identity types and the two rank66 audit visibility frames; original rank66 mathematics remains its separate113 peer."}},{"module":"P196.RuntimeEvidence.Original533072PrivateIdentities","kind":"LEAN419_EXACT_PRIVATE_NAME_IDENTITIES_ONLY","source":{"bytes":2798,"sha256":"f6d243b2af9260bc67cc80982e89a913067efe54444766c24e7fe4cb0dde347d","git_blob":"281c430b4c761effd55dc6199ea9656e68821b57"},"audit":{"bytes":2413,"sha256":"f24a62cf24f8b79a99bdf00ce5ec6b900668d01f714550e2e915a37a2846491c","git_blob":"bf75cdb2d31b3b7c6bcf886d70712da03f6a33ed"},"source_path":"P196/RuntimeEvidence/Original533072PrivateIdentities.lean","audit_path":"Audits/Original533072PrivateIdentities.lean","imports":["Lean.PrivateName"],"audit_imports":["P196.RuntimeEvidence.Original533072PrivateIdentities"],"endpoints":[{"name":"P196.RuntimeEvidence.Original533072PrivateIdentities.rows_exact_private_identity","raw_type":" :\n    mkPrivateNameCore auditModule rowsOwner = rowsInternal","arguments":[],"whole_declaration":"theorem rows_exact_private_identity :\n    mkPrivateNameCore auditModule rowsOwner = rowsInternal := by\n  rfl"},{"name":"P196.RuntimeEvidence.Original533072PrivateIdentities.initials_exact_private_identity","raw_type":" :\n    mkPrivateNameCore auditModule initialsOwner = initialsInternal","arguments":[],"whole_declaration":"theorem initials_exact_private_identity :\n    mkPrivateNameCore auditModule initialsOwner = initialsInternal := by\n  rfl"},{"name":"P196.RuntimeEvidence.Original533072PrivateIdentities.rows_exact_user_identity","raw_type":" :\n    privateToUserName rowsInternal = rowsOwner","arguments":[],"whole_declaration":"theorem rows_exact_user_identity :\n    privateToUserName rowsInternal = rowsOwner := by\n  rfl"},{"name":"P196.RuntimeEvidence.Original533072PrivateIdentities.initials_exact_user_identity","raw_type":" :\n    privateToUserName initialsInternal = initialsOwner","arguments":[],"whole_declaration":"theorem initials_exact_user_identity :\n    privateToUserName initialsInternal = initialsOwner := by\n  rfl"},{"name":"P196.RuntimeEvidence.Original533072PrivateIdentities.rows_exact_printed_name","raw_type":" :\n    rowsInternal.toString =\n      \"_private.AuditNonfullBThirteenFiveNineTenthRankBound.0.NonfullBThirteenFiveNineTenthRankBoundAudit.audited_all_rows_checked\"","arguments":[],"whole_declaration":"theorem rows_exact_printed_name :\n    rowsInternal.toString =\n      \"_private.AuditNonfullBThirteenFiveNineTenthRankBound.0.NonfullBThirteenFiveNineTenthRankBoundAudit.audited_all_rows_checked\" := by\n  decide"},{"name":"P196.RuntimeEvidence.Original533072PrivateIdentities.initials_exact_printed_name","raw_type":" :\n    initialsInternal.toString =\n      \"_private.AuditNonfullBThirteenFiveNineTenthRankBound.0.NonfullBThirteenFiveNineTenthRankBoundAudit.audited_initials\"","arguments":[],"whole_declaration":"theorem initials_exact_printed_name :\n    initialsInternal.toString =\n      \"_private.AuditNonfullBThirteenFiveNineTenthRankBound.0.NonfullBThirteenFiveNineTenthRankBoundAudit.audited_initials\" := by\n  decide"}],"ordered_queries":{"compile":[["axioms","P196.RuntimeEvidence.Original533072PrivateIdentities.rows_exact_private_identity"],["axioms","P196.RuntimeEvidence.Original533072PrivateIdentities.initials_exact_private_identity"],["axioms","P196.RuntimeEvidence.Original533072PrivateIdentities.rows_exact_user_identity"],["axioms","P196.RuntimeEvidence.Original533072PrivateIdentities.initials_exact_user_identity"],["axioms","P196.RuntimeEvidence.Original533072PrivateIdentities.rows_exact_printed_name"],["axioms","P196.RuntimeEvidence.Original533072PrivateIdentities.initials_exact_printed_name"]],"audit":[["check","P196.RuntimeEvidence.Original533072PrivateIdentities.rows_exact_private_identity"],["axioms","P196.RuntimeEvidence.Original533072PrivateIdentities.rows_exact_private_identity"],["check","P196.RuntimeEvidence.Original533072PrivateIdentities.initials_exact_private_identity"],["axioms","P196.RuntimeEvidence.Original533072PrivateIdentities.initials_exact_private_identity"],["check","P196.RuntimeEvidence.Original533072PrivateIdentities.rows_exact_user_identity"],["axioms","P196.RuntimeEvidence.Original533072PrivateIdentities.rows_exact_user_identity"],["check","P196.RuntimeEvidence.Original533072PrivateIdentities.initials_exact_user_identity"],["axioms","P196.RuntimeEvidence.Original533072PrivateIdentities.initials_exact_user_identity"],["check","P196.RuntimeEvidence.Original533072PrivateIdentities.rows_exact_printed_name"],["axioms","P196.RuntimeEvidence.Original533072PrivateIdentities.rows_exact_printed_name"],["check","P196.RuntimeEvidence.Original533072PrivateIdentities.initials_exact_printed_name"],["axioms","P196.RuntimeEvidence.Original533072PrivateIdentities.initials_exact_printed_name"]]},"literal_query_commands":{"compile":["#print axioms P196.RuntimeEvidence.Original533072PrivateIdentities.rows_exact_private_identity","#print axioms P196.RuntimeEvidence.Original533072PrivateIdentities.initials_exact_private_identity","#print axioms P196.RuntimeEvidence.Original533072PrivateIdentities.rows_exact_user_identity","#print axioms P196.RuntimeEvidence.Original533072PrivateIdentities.initials_exact_user_identity","#print axioms P196.RuntimeEvidence.Original533072PrivateIdentities.rows_exact_printed_name","#print axioms P196.RuntimeEvidence.Original533072PrivateIdentities.initials_exact_printed_name"],"audit":["#check P196.RuntimeEvidence.Original533072PrivateIdentities.rows_exact_private_identity","#print axioms P196.RuntimeEvidence.Original533072PrivateIdentities.rows_exact_private_identity","#check P196.RuntimeEvidence.Original533072PrivateIdentities.initials_exact_private_identity","#print axioms P196.RuntimeEvidence.Original533072PrivateIdentities.initials_exact_private_identity","#check P196.RuntimeEvidence.Original533072PrivateIdentities.rows_exact_user_identity","#print axioms P196.RuntimeEvidence.Original533072PrivateIdentities.rows_exact_user_identity","#check P196.RuntimeEvidence.Original533072PrivateIdentities.initials_exact_user_identity","#print axioms P196.RuntimeEvidence.Original533072PrivateIdentities.initials_exact_user_identity","#check P196.RuntimeEvidence.Original533072PrivateIdentities.rows_exact_printed_name","#print axioms P196.RuntimeEvidence.Original533072PrivateIdentities.rows_exact_printed_name","#check P196.RuntimeEvidence.Original533072PrivateIdentities.initials_exact_printed_name","#print axioms P196.RuntimeEvidence.Original533072PrivateIdentities.initials_exact_printed_name"]},"source_status":"SOURCE_AND_FULL_AUDIT_REVIEWED_NOT_RUN","source_authority":{"commit":"fc95266aa90a03f3cecbdc04ede6a075b64575f2","prefix":"research/checkpoints/actual196-pure-rank16-rank66-original241-native-profile/original533072-exact-private-identity-adjudication/proposed"},"source_api_review":{"commit":"e2608e634519f11217e1868d58443cbd5e963cd7","path":"research/checkpoints/actual196-pure-rank16-rank66-original241-native-profile/original533072-exact-private-identity-root-review/REVIEW.json","pin":{"bytes":4666,"sha256":"45a1bf96408846c2111aee25b5a774384dfae1caae6d0fbbd29c66503386949e","git_blob":"a303cffaabc0f463b4c47ae7c1fc94a4f3f1cc34"},"passed":57,"failed":0,"scope":"One shared distinct review group for six identity types and the two rank66 audit visibility frames; original rank66 mathematics remains its separate113 peer."}}]''')
ORIGINAL_SCOPE = json.loads(r'''{"schema":"p196-fresh-rank-three-independent-scope-v1","scope_kind":"DISTINCT_NEW_THREE_SOURCE_RESEARCH","cap_ns":750000000000,"bootstrap_included":true,"target_order":["P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound","P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry"],"fresh_source_claim_count":3,"original_stage_limits":{"cpu_seconds":300,"wall_seconds":900,"address_space_bytes":3221225472,"threads":1},"prior_scope_budget_transfer_ns":0,"prior_scope_refund_ns":0,"prior_scope_reset":false,"source_claim_reuse":false,"automatic_retry":false,"bootstrap_failure_refunds_attempt":false,"old_scope":"ZeroFour/K2 scope remains separately closed with original charges and unmeasured reserve retained."}''')
ORIGINAL_CONTROL_INPUTS = json.loads(r'''{"ACTIVATION.json":{"bytes":34044,"sha256":"2c0aeee3a0bd0a7241d3624985de99e983eca1bd0d8c516ed730ff04de42b4a0","git_blob":"79ddb4485dd6843378d99bba66615adb60ce3da7"},"CURRENT_CONTROL_REVIEW.json":{"bytes":11107,"sha256":"ca925a1d5e7e880047d917882b26b257d20f62afee2abc2b4f47265869346bdf","git_blob":"af4a37539105515d9be85f6d8dcbdc425a8a3ebc"}}''')
MAX_API = 2 * 1024 * 1024
MAX_MEMBER = 16 * 1024 * 1024
MAX_ARCHIVE_RAW = 16 * 1024 * 1024
MAX_PUBLIC_RAW = 24 * 1024 * 1024
MAX_WIRE = 40 * 1024 * 1024
MAX_REQUESTS = 24
WALL_SECONDS = 125
TOTAL_DATA_WALL_SECONDS = 145
CPU_SECONDS = 60
ADDRESS_BYTES = 512 * 1024 * 1024
FILE_BYTES = 32 * 1024 * 1024
BENIGN_AUTHORIZATION = EXPECTED_CONTINUATION["authorization"]
SECRET_KEYS = frozenset(("authorization", "proxy-authorization", "password", "passwd",
                         "secret", "token", "cookie", "access_token", "client_secret",
                         "private_key", "credentials"))
SECRET_PATTERN = re.compile(
    rb"(?i)(?:-----BEGIN [A-Z ]*PRIVATE KEY-----|github_pat_[A-Za-z0-9_]{12,}|"
    rb"gh[pousr]_[A-Za-z0-9]{20,}|AKIA[0-9A-Z]{16}|"
    rb"(?:authorization|proxy-authorization)\s*[:=]\s*(?:bearer|basic)\s+\S+|"
    rb"(?:password|passwd|client_secret|access_token|private_key)"
    rb"\s*[:=]\s*[\"']?[A-Za-z0-9_+/=-]{8,})")
URL_PATTERN = re.compile(rb"https?://[^\s\"'<>\\\x00-\x20]+", re.I)

class Rejected(Exception):
    pass

def need(condition, code):
    if not condition:
        raise Rejected(code)


def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}


def serial(value):
    return (json.dumps(value, ensure_ascii=True, sort_keys=True, indent=2, allow_nan=False)
            + "\n").encode("ascii")


def unique(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "DUPLICATE_JSON_KEY")
        result[key] = value
    return result


def forbidden_constant(_value):
    raise Rejected("NONFINITE_JSON_NUMBER")


def parse_json(raw):
    need(len(raw) <= MAX_MEMBER, "JSON_SIZE_LIMIT")
    return json.loads(raw.decode("utf-8", "strict"), object_pairs_hook=unique,
                      parse_constant=forbidden_constant)


def json_value_spans(raw):
    """Return exact string-value spans without treating object keys as URL values."""
    text = raw.decode("utf-8", "strict")
    decoder = json.JSONDecoder(parse_constant=forbidden_constant)
    spans = []
    def skip(i):
        while i < len(text) and text[i] in " \t\r\n":
            i += 1
        return i
    def value(i, path, depth):
        need(depth <= 100, "JSON_DEPTH_LIMIT")
        i = skip(i)
        need(i < len(text), "JSON_UNEXPECTED_END")
        if text[i] == "{":
            out, i = {}, skip(i + 1)
            if i < len(text) and text[i] == "}":
                return out, i + 1
            while True:
                need(i < len(text) and text[i] == '"', "JSON_OBJECT_KEY")
                key, end = decoder.raw_decode(text, i)
                need(isinstance(key, str) and key not in out, "DUPLICATE_JSON_KEY")
                i = skip(end)
                need(i < len(text) and text[i] == ":", "JSON_COLON")
                out[key], i = value(i + 1, path + (key,), depth + 1)
                i = skip(i)
                need(i < len(text) and text[i] in ",}", "JSON_OBJECT_END")
                if text[i] == "}":
                    return out, i + 1
                i = skip(i + 1)
        if text[i] == "[":
            out, i = [], skip(i + 1)
            if i < len(text) and text[i] == "]":
                return out, i + 1
            while True:
                item, i = value(i, path + (len(out),), depth + 1)
                out.append(item)
                i = skip(i)
                need(i < len(text) and text[i] in ",]", "JSON_ARRAY_END")
                if text[i] == "]":
                    return out, i + 1
                i = skip(i + 1)
        item, end = decoder.raw_decode(text, i)
        need(not isinstance(item, (dict, list)), "JSON_SCALAR")
        if isinstance(item, str):
            spans.append((path, i, end, item))
        return item, end
    result, end = value(0, (), 0)
    need(skip(end) == len(text), "JSON_TRAILING_DATA")
    need(result == parse_json(raw), "JSON_SPAN_PARSER_DISAGREES")
    return text, result, spans


def signed_url(value):
    need(len(value) <= 32768, "URL_LENGTH_LIMIT")
    parsed = urllib.parse.urlsplit(value)
    if parsed.scheme.lower() not in ("http", "https"):
        return False
    need(parsed.username is None and parsed.password is None, "URL_USERINFO_REJECTED")
    keys = [k.casefold() for k, _ in urllib.parse.parse_qsl(parsed.query, keep_blank_values=True)]
    keys += [k.casefold() for k, _ in urllib.parse.parse_qsl(parsed.fragment, keep_blank_values=True)]
    return any(k in ("sig", "signature", "token", "access_token", "jwt") or
               k.startswith(("x-amz-", "x-goog-")) for k in keys)


def reject_credentials(raw, runtime_token=b""):
    need(SECRET_PATTERN.search(raw) is None, "CREDENTIAL_PATTERN_REJECTED")
    need(not runtime_token or runtime_token not in raw, "RUNTIME_CREDENTIAL_REJECTED")
    for match in URL_PATTERN.finditer(raw):
        need(not signed_url(match.group().decode("ascii", "strict")), "SIGNED_URL_REMAINS")


def sanitize_json(raw, allow_exact_continuation=False, runtime_token=b""):
    """Only signed URL tokens change; the one receipt prose exception stays literal."""
    text, obj, spans = json_value_spans(raw)
    if allow_exact_continuation:
        need(isinstance(obj, dict) and obj.get("unrun_continuation") == EXPECTED_CONTINUATION,
             "EXACT_CONTINUATION_OBJECT_REQUIRED")
    exceptions = []
    todo = [((), obj)]
    while todo:
        path, value = todo.pop()
        if isinstance(value, dict):
            for key, item in value.items():
                key_path = path + (key,)
                if key.casefold() in SECRET_KEYS:
                    empty = item is None or item is False or item == "" or item == "[REDACTED]"
                    if not empty:
                        need(allow_exact_continuation and
                             key_path == ("unrun_continuation", "authorization") and
                             item == BENIGN_AUTHORIZATION, "SECRET_JSON_FIELD_REJECTED")
                        exceptions.append({"path": list(key_path),
                                           "literal": BENIGN_AUTHORIZATION,
                                           "qualification": "Exact already-public prose, not a credential."})
                todo.append((key_path, item))
        elif isinstance(value, list):
            todo.extend((path + (i,), item) for i, item in enumerate(value))
    need(len(exceptions) == (1 if allow_exact_continuation else 0), "AUTHORIZATION_EXCEPTION_COUNT")
    replacements, changes = [], []
    for path, start, end, value in spans:
        if re.match(r"(?i)^https?://", value) and signed_url(value):
            parsed = urllib.parse.urlsplit(value)
            public = urllib.parse.urlunsplit((parsed.scheme, parsed.netloc, parsed.path, "", ""))
            reject_credentials(public.encode("utf-8"), runtime_token)
            changes.append({"json_path": list(path), "original_json_character_span": [start, end],
                            "original_json_byte_span": [len(text[:start].encode("utf-8")),
                                                       len(text[:end].encode("utf-8"))],
                            "original_url_sha256": hashlib.sha256(value.encode("utf-8")).hexdigest(),
                            "original_url_bytes": len(value.encode("utf-8")), "public_url": public,
                            "public_url_sha256": hashlib.sha256(public.encode("utf-8")).hexdigest(),
                            "removed_components": [k for k, present in
                                                   (("query", parsed.query), ("fragment", parsed.fragment))
                                                   if present]})
            replacements.append((start, end, json.dumps(public, ensure_ascii=True)))
    public_text = text
    for start, end, replacement in reversed(replacements):
        public_text = public_text[:start] + replacement + public_text[end:]
    public_raw = public_text.encode("utf-8")
    _, public_obj, public_spans = json_value_spans(public_raw)
    for _path, _start, _end, value in public_spans:
        reject_credentials(value.encode("utf-8"), runtime_token)
    reject_credentials(public_raw, runtime_token)
    return obj, public_raw, changes, exceptions, public_obj


def safe_member_name(name):
    need(isinstance(name, str) and 1 <= len(name) <= 512 and
         re.fullmatch(r"[A-Za-z0-9_./-]+", name) is not None, "UNSAFE_ARCHIVE_NAME")
    p = PurePosixPath(name)
    need(not p.is_absolute() and all(v not in ("", ".", "..") for v in name.split("/")) and
         str(p) == name and "\\" not in name, "UNSAFE_ARCHIVE_PATH")
    return name


def inspect_zip_structure(raw):
    """Inspect bytes in memory only; archive members are never extracted or executed."""
    members, inventory, total = {}, [], 0
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        infos = archive.infolist()
        need(len(infos) <= 256, "ZIP_ENTRY_LIMIT")
        seen = set()
        for info in infos:
            is_dir = info.is_dir()
            name = info.filename[:-1] if is_dir else info.filename
            safe_member_name(name)
            need(name not in seen, "ZIP_DUPLICATE_MEMBER")
            seen.add(name)
            mode = info.external_attr >> 16
            need(not (info.flag_bits & 1), "ZIP_ENCRYPTION_REJECTED")
            need(not stat.S_ISLNK(mode), "ZIP_SYMLINK_REJECTED")
            need(stat.S_IFMT(mode) in (0, stat.S_IFREG, stat.S_IFDIR), "ZIP_SPECIAL_FILE_REJECTED")
            need(0 <= info.file_size <= MAX_MEMBER and
                 info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED), "ZIP_MEMBER_LIMIT")
            if is_dir:
                need(info.file_size == 0, "ZIP_DIRECTORY_HAS_BYTES")
                continue
            need(stat.S_IFMT(mode) != stat.S_IFDIR, "ZIP_FILE_DIRECTORY_MODE")
            total += info.file_size
            need(total <= MAX_ARCHIVE_RAW, "ZIP_TOTAL_LIMIT")
            data = archive.read(info)
            need(len(data) == info.file_size, "ZIP_MEMBER_LENGTH")
            members[name] = data
            inventory.append({"path": name, **pin(data), "compressed_bytes": info.compress_size,
                              "crc32": format(info.CRC, "08x"), "zip_mode": mode,
                              "compress_type": info.compress_type,
                              "data_executed": False})
    need(1 <= len(members) <= SELECTION["maximum_original_files"], "ORIGINAL_FILE_COUNT")
    return members, sorted(inventory, key=lambda r: r["path"]), total


def seconds(ns):
    need(type(ns) is int and ns >= 0, "INVALID_NANOSECONDS")
    return str(ns // 10**9) + "." + str(ns % 10**9).zfill(9)


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

class Transport:
    def __init__(self, token, start):
        self.token = token
        self.start = start
        self.requests = []
        self.artifact_gets = 0
        self.signed_gets = 0
        self.opener = urllib.request.build_opener(NoRedirect)
    def remaining(self):
        left = WALL_SECONDS - (time.monotonic() - self.start)
        need(left > 0, "RECOVERY_WALL_LIMIT")
        return left
    def get(self, path, maximum=MAX_API):
        need(path.startswith("/") and not path.startswith("//") and "/logs" not in path,
             "API_PATH_REJECTED")
        need(len(self.requests) < MAX_REQUESTS, "API_REQUEST_LIMIT")
        self.requests.append({"method": "GET", "repository_relative_path": path})
        req = urllib.request.Request(API + path, method="GET",
              headers={"Authorization": "Bearer " + self.token, "Accept": "application/vnd.github+json",
                       "X-GitHub-Api-Version": "2022-11-28"})
        with self.opener.open(req, timeout=min(40, self.remaining())) as response:
            raw = response.read(maximum + 1)
        need(len(raw) <= maximum, "API_RESPONSE_LIMIT")
        return raw
    def api(self, path, maximum=MAX_API):
        return parse_json(self.get(path, maximum))
    def file_at(self, path, revision, maximum=MAX_API):
        safe_member_name(path)
        need(re.fullmatch("[0-9a-f]{40}", revision) is not None, "COMMIT_ID_REQUIRED")
        row = self.api("/contents/" + urllib.parse.quote(path, safe="/") + "?ref=" + revision,
                       maximum * 2 + 8192)
        need(row.get("type") == "file" and row.get("encoding") == "base64", "CONTENTS_ENVELOPE")
        raw = base64.b64decode("".join(row["content"].split()), validate=True)
        need(len(raw) <= maximum and pin(raw)["git_blob"] == row["sha"], "CONTENTS_PIN")
        return raw
    def archive(self):
        need(self.artifact_gets == 0, "ARCHIVE_ALREADY_REQUESTED")
        self.artifact_gets = 1
        path = "/actions/artifacts/" + str(SELECTION["artifact_id"]) + "/zip"
        self.requests.append({"method": "GET", "repository_relative_path": path})
        req = urllib.request.Request(API + path, method="GET",
                  headers={"Authorization": "Bearer " + self.token, "Accept": "application/vnd.github+json",
                           "X-GitHub-Api-Version": "2022-11-28"})
        try:
            with self.opener.open(req, timeout=min(40, self.remaining())) as response:
                raw = response.read(SELECTION["archive_bytes"] + 1)
        except urllib.error.HTTPError as error:
            need(error.code in (301, 302, 303, 307, 308), "ARCHIVE_HTTP_FAILURE")
            location = error.headers.get("Location", "")
            error.close()
            parsed = urllib.parse.urlsplit(location)
            host = parsed.hostname or ""
            need(len(location) <= 32768 and parsed.scheme == "https" and
                 parsed.username is None and parsed.password is None and
                 parsed.port in (None, 443) and not parsed.fragment and
                 re.fullmatch(r"[a-z0-9.-]+", host) is not None and
                 any(host.endswith(suffix) for suffix in
                     (".blob.core.windows.net", ".actions.githubusercontent.com")),
                 "ARCHIVE_REDIRECT_ORIGIN")
            need(self.signed_gets == 0, "SIGNED_DOWNLOAD_ALREADY_REQUESTED")
            self.signed_gets = 1
            # No authorization, cookies, automatic redirects, or retry on the delivery request.
            unsigned = urllib.request.Request(location, method="GET",
                                              headers={"Accept": "application/octet-stream"})
            with self.opener.open(unsigned, timeout=min(80, self.remaining())) as response:
                raw = response.read(SELECTION["archive_bytes"] + 1)
        need(len(raw) == SELECTION["archive_bytes"] and
             hashlib.sha256(raw).hexdigest() == SELECTION["archive_sha256"], "ARCHIVE_DIGEST")
        return raw

def validate_original_metadata(run, job, artifact):
    need(run.get("id") == SELECTION["run"] and run.get("head_sha") == SELECTION["head"] and
         run.get("run_attempt") == 1 and run.get("status") == "completed" and
         run.get("conclusion") == SELECTION["conclusion"] and
         run.get("path") == SELECTION["workflow_path"] and
         run.get("workflow_id") == SELECTION["workflow_id"] and
         run.get("repository", {}).get("id") == 1417407400 and
         run.get("repository", {}).get("full_name") == REPO, "ORIGINAL_RUN_METADATA")
    need(job.get("id") == SELECTION["job"] and job.get("run_id") == SELECTION["run"] and
         job.get("status") == "completed" and job.get("conclusion") == SELECTION["conclusion"], "ORIGINAL_JOB_METADATA")
    need(artifact.get("id") == SELECTION["artifact_id"] and
         artifact.get("name") == SELECTION["artifact_name"] and
         artifact.get("size_in_bytes") == SELECTION["archive_bytes"] and
         artifact.get("digest") == "sha256:" + SELECTION["archive_sha256"] and
         artifact.get("expired") is False and
         artifact.get("workflow_run", {}).get("id") == SELECTION["run"] and
         artifact.get("workflow_run", {}).get("head_sha") == SELECTION["head"] and
         artifact.get("workflow_run", {}).get("repository_id") == 1417407400, "ORIGINAL_ARTIFACT_METADATA")


def validate_owner_guard(transport, script):
    env = os.environ
    need(env.get("GITHUB_REPOSITORY") == REPO and env.get("GITHUB_REF_NAME") == "main" and
         env.get("GITHUB_RUN_ATTEMPT") == "1" and env.get("GITHUB_EVENT_NAME") == "push" and
         env.get("GITHUB_ACTOR") == OWNER["login"] and
         env.get("GITHUB_TRIGGERING_ACTOR") == OWNER["login"], "RECOVERY_PUSH_CONTEXT")
    head = env.get("GITHUB_SHA", "")
    need(re.fullmatch("[0-9a-f]{40}", head) is not None, "RECOVERY_HEAD")
    event_raw = Path(env["GITHUB_EVENT_PATH"]).read_bytes()
    need(len(event_raw) <= MAX_API, "PUSH_EVENT_LIMIT")
    event = parse_json(event_raw)
    need(event.get("after") == head and event.get("ref") == "refs/heads/main" and
         event.get("deleted") is False and event.get("forced") is False and
         event.get("repository", {}).get("full_name") == REPO and
         event.get("repository", {}).get("id") == 1417407400 and
         event.get("sender", {}).get("login") == OWNER["login"] and
         event.get("sender", {}).get("id") == OWNER["id"], "RECOVERY_PUSH_EVENT")
    activation_raw = transport.file_at(ACTIVATION_PATH, head)
    activation = parse_json(activation_raw)
    need(activation.get("schema") == "p196-original533229-control-failure-data-activation-v1" and
         activation.get("enabled") is True and activation.get("mode") == "DATA_ONLY" and
         activation.get("selection") == RECOVERY_SELECTION and activation.get("owner") == OWNER and
         activation.get("native_invocations") == 0 and activation.get("provider_invocations") == 0 and
         activation.get("source_claim_mutations") == 0 and activation.get("original_job_log_refetches") == 0,
         "RECOVERY_ACTIVATION_SCOPE")
    need(activation.get("program_pin") == pin(script.read_bytes()), "RECOVERY_PROGRAM_PIN")
    now = int(time.time() * 1000)
    issued, expires = activation.get("issued_at_ms"), activation.get("expires_at_ms")
    need(type(issued) is int and type(expires) is int and issued <= now < expires and
         0 < expires - issued <= 3600000, "RECOVERY_ACTIVATION_DEADLINE")
    parent = activation.get("expected_parent", "")
    need(re.fullmatch("[0-9a-f]{40}", parent) is not None and event.get("before") == parent,
         "RECOVERY_EXPECTED_PARENT")
    current = transport.api("/actions/runs/" + env["GITHUB_RUN_ID"])
    need(current.get("head_sha") == head and current.get("run_attempt") == 1 and
         current.get("event") == "push" and current.get("path") == WORKFLOW_PATH and
         current.get("actor", {}).get("login") == OWNER["login"] and
         current.get("actor", {}).get("id") == OWNER["id"] and
         current.get("triggering_actor", {}).get("login") == OWNER["login"] and
         current.get("triggering_actor", {}).get("id") == OWNER["id"] and
         current.get("repository", {}).get("id") == 1417407400, "RECOVERY_AUTHENTICATED_RUN")
    commit = transport.api("/commits/" + head)
    expected_paths = sorted((WORKFLOW_PATH, ACTIVATION_PATH, CLAIM_PATH))
    need([p["sha"] for p in commit.get("parents", [])] == [parent] and
         sorted(f["filename"] for f in commit.get("files", [])) == expected_paths and
         all(f.get("status") == "added" for f in commit["files"]), "RECOVERY_EXACT_THREE_ADDITIONS")
    workflow = transport.file_at(WORKFLOW_PATH, head, 65536)
    need(activation.get("workflow_pin") == pin(workflow), "RECOVERY_WORKFLOW_PIN")
    history = transport.api("/commits?path=" + urllib.parse.quote(CLAIM_PATH, safe="") +
                            "&sha=" + parent + "&per_page=1")
    need(history == [], "RECOVERY_CLAIM_ALREADY_USED")
    claim_raw = transport.file_at(CLAIM_PATH, head, 65536)
    claim = parse_json(claim_raw)
    need(claim == {"schema": "p196-original533229-control-failure-data-claim-v1",
                   "status": "CONSUMED_FOR_ONE_DATA_RECOVERY",
                   "activation": pin(activation_raw), "selection": RECOVERY_SELECTION,
                   "program_pin": activation["program_pin"], "workflow_pin": activation["workflow_pin"],
                   "native_source_claim": False, "automatic_retry": False, "refund": False},
         "RECOVERY_EXACT_FRESH_CLAIM")
    review = activation.get("independent_review", {})
    review_raw = transport.file_at(review["commit_path"], review["commit"], 131072)
    need(pin(review_raw) == review["pin"], "RECOVERY_REVIEW_PIN")
    binding = parse_json(review_raw)
    need(binding.get("schema") == "p196-original533229-control-failure-data-control-review-v1" and
         binding.get("result") == "PASS" and binding.get("program_pin") == activation["program_pin"] and
         binding.get("workflow_pin") == activation["workflow_pin"] and binding.get("selection") == RECOVERY_SELECTION and
         binding.get("native_authorization") is False, "RECOVERY_DISTINCT_REVIEW")
    return {"head": head, "parent": parent, "activation": pin(activation_raw),
            "claim": pin(claim_raw), "workflow": pin(workflow), "review": pin(review_raw),
            "run_id": env["GITHUB_RUN_ID"], "attempt": 1, "mode": "DATA_ONLY"}


def write_public(out, files, runtime_token, usage):
    byte_count = sum(len(raw) for raw in files.values())
    need(usage["bytes"] + byte_count <= MAX_PUBLIC_RAW, "PUBLIC_TOTAL_LIMIT")
    for path, raw in files.items():
        safe_member_name(path)
        reject_credentials(raw, runtime_token)
    usage["bytes"] += byte_count
    out.mkdir(exist_ok=False)
    for path, raw in files.items():
        target = out.joinpath(*PurePosixPath(path).parts)
        target.parent.mkdir(parents=True, exist_ok=True)
        with target.open("xb") as stream:
            stream.write(raw)
        p = pin(raw)
        chunk_count = max(1, (len(raw) + 16383) // 16384)
        records = [{"event": "FILE_BEGIN", "path": path, "pin": p, "chunks": chunk_count}]
        records.extend({"event": "CHUNK", "path": path, "file_sha256": p["sha256"],
                        "index": i, "chunks": chunk_count, "offset": i * 16384,
                        "base64": base64.b64encode(raw[i*16384:(i+1)*16384]).decode("ascii")}
                       for i in range(chunk_count))
        records.append({"event": "FILE_END", "path": path, "pin": p, "chunks": chunk_count})
        for record in records:
            line = "P196_ORIGINAL533229_V1 " + json.dumps(record, separators=(",", ":"), ensure_ascii=True)
            usage["wire"] += len(line) + 1
            need(len(line) <= 30000 and usage["wire"] <= MAX_WIRE, "PUBLIC_WIRE_LIMIT")
            print(line, flush=True)


def find_original_result(members, expected_schema):
    found = []
    for path, raw in members.items():
        if PurePosixPath(path).name == "RESULT.json":
            obj = parse_json(raw)
            if isinstance(obj, dict) and obj.get("schema") == expected_schema:
                found.append((path, obj))
    need(len(found) == 1, "EXACT_ORIGINAL_RESULT_REQUIRED")
    return found[0]

def fixed_member_observations(members):
    key = SELECTION["key"]
    need(set(FIXED_MEMBER_PATHS[key]) == set(FIXED_MEMBER_PINS[key]) ==
         set(OPTIONAL_FIXED_MEMBER_PATHS[key]), "FIXED_ROLE_DEFINITION_MISMATCH")
    observations = []
    for leaf, expected in FIXED_MEMBER_PINS[key].items():
        required = FIXED_MEMBER_PATHS[key][leaf]
        optional = OPTIONAL_FIXED_MEMBER_PATHS[key][leaf]
        allowed = required + optional
        matches = sorted(path for path in members if PurePosixPath(path).name == leaf)
        observed = [{"path": path, **pin(members[path])} for path in matches]
        exact_paths = (len(allowed) == len(set(allowed)) and
                       set(required).issubset(matches) and set(matches).issubset(allowed))
        all_pins = exact_paths and all(pin(members[path]) == expected for path in matches)
        observations.append({"role": leaf, "required_paths": required,
                             "optional_engine_paths": optional, "expected_pin": expected,
                             "observed_members": observed, "exact_path_set": exact_paths,
                             "all_original_pins_match": all_pins,
                             "valid": exact_paths and all_pins})
    return observations


def build_member_diagnostic(members, inventory, archive_pin, runtime_token):
    selected = SELECTION
    need(archive_pin["bytes"] == selected["archive_bytes"] and
         archive_pin["sha256"] == selected["archive_sha256"],
         "DIAGNOSTIC_ORIGINAL_ARCHIVE_PIN")
    need(len(inventory) == len(members) == selected["original_files"] and
         {row["path"] for row in inventory} == set(members),
         "DIAGNOSTIC_EXACT_MEMBER_SET")
    for row in inventory:
        need({name: row[name] for name in ("bytes", "sha256", "git_blob")} ==
             pin(members[row["path"]]), "DIAGNOSTIC_ORIGINAL_MEMBER_PIN")
    value = {"schema": "p196-original533229-prevalidation-member-diagnostic-v1",
             "status": "AUTHENTICATED_ARCHIVE_FIXED_ROLE_VALIDATION_PENDING",
             "selection": selected, "original_archive_observed_pin": archive_pin,
             "historical_outer_git_sha1": None, "file_count": len(inventory),
             "files": inventory, "fixed_original_roles": fixed_member_observations(members),
             "member_contents_exported": False, "archive_members_executed": False,
             "new_mathematical_admissions": 0, "native_invocations": 0,
             "qualification": "Only paths and exact member identities. Fixed-role validation and original result validation have not yet succeeded."}
    raw = serial(value)
    need(len(raw) <= 131072, "PREVALIDATION_DIAGNOSTIC_LIMIT")
    _, checked, changes, exceptions, _ = sanitize_json(
        raw, allow_exact_continuation=False, runtime_token=runtime_token)
    need(checked == raw and not changes and not exceptions,
         "PREVALIDATION_DIAGNOSTIC_NOT_PUBLIC")
    return raw


def validate_original_control_result(members):
    selected = SELECTION
    path, result = find_original_result(
        members, "p196-rank66-unrun-private-identities-native-result-v1")
    need(path == "p196-zero-four-k2-control/RESULT.json" and
         result.get("head") == selected["head"] and
         str(result.get("run")) == str(selected["run"]) and str(result.get("attempt")) == "1" and
         result.get("status") == RECOVERY_SELECTION["known_public_status"] and
         type(result.get("native_engine_started")) is bool and
         result.get("accepted_modules") == [] and
         result.get("provider_compile") == 0 and result.get("provider_replay") == 0,
         "ORIGINAL_CONTROL_FAILURE_IDENTITY")
    accounting = RECOVERY_SELECTION["accounting"]
    need(result.get("current_runner_charge_ns") == accounting["current_reported_charge_ns"] and
         result.get("current_runner_charge_seconds") == seconds(accounting["current_reported_charge_ns"]) and
         result.get("prior_attempt_charge_ns") == accounting["prior_attempt_charge_ns"] and
         result.get("fresh_scope_measured_charge_ns") == accounting["measured_cumulative_charge_ns"] and
         result.get("fresh_scope_budget_usage_ns") == accounting["measured_cumulative_charge_ns"] and
         accounting["measured_cumulative_charge_ns"] ==
             accounting["prior_attempt_charge_ns"] + accounting["current_reported_charge_ns"] and
         result.get("fresh_scope_cap_ns") == accounting["fresh_scope_cap_ns"] and
         result.get("fresh_scope") == ORIGINAL_SCOPE and
         result.get("remaining_ns") == accounting["sampled_remaining_ns"] and
         accounting["arithmetic_remaining_ns"] ==
             accounting["fresh_scope_cap_ns"] - accounting["measured_cumulative_charge_ns"] and
         0 <= result["remaining_ns"] <= accounting["arithmetic_remaining_ns"],
         "ORIGINAL_FRESH_SCOPE_CHARGE")
    need(result.get("closed_prior_scope_pin") == ORIGINAL_PREPARED_INPUTS["CLOSED_PRIOR_SCOPE.json"] and
         result.get("closed_prior_scope_measured_charge_ns") ==
             accounting["closed_prior_scope_measured_charge_ns"] and
         result.get("closed_prior_scope_unmeasured_reserve_ns") ==
             accounting["closed_prior_scope_unmeasured_reserve_ns"] and
         result.get("prior_scope_budget_transfer_ns") == 0 and
         result.get("prior_scope_refund_ns") == 0 and result.get("prior_scope_reset") is False and
         result.get("refund") is False and result.get("reset") is False,
         "ORIGINAL_CLOSED_SCOPE_PRESERVED")
    need(result.get("original_unrun_evidence_pin") ==
             ORIGINAL_PREPARED_INPUTS["ALL_THREE_UNRUN_CONTINUATION.json"] and
         result.get("repair_two_unrun_evidence_pin") ==
             ORIGINAL_PREPARED_INPUTS["RANK_REPAIR_TWO_UNRUN.json"] and
         result.get("two_rank_remaining_scope_pin") ==
             ORIGINAL_PREPARED_INPUTS["TWO_RANK_REMAINING_SCOPE.json"] and
         result.get("prior_native_accounting_pin") ==
             ORIGINAL_PREPARED_INPUTS["PRIOR_NATIVE_ACCOUNTING.json"] and
         result.get("rank66_unrun_evidence_pin") ==
             ORIGINAL_PREPARED_INPUTS["RANK66_UNRUN_CONTINUATION.json"] and
         result.get("original_twelve_consumed_records_preserved") is True and
         result.get("original_source_claims_preserved") is True and
         result.get("original_joint_continuation_preserved") is True and
         result.get("new_source_claims") == 1 and
         result.get("new_rank66_unrun_continuations") == 1 and
         result.get("new_two_unrun_continuations") == 0 and
         result.get("original_rank16_selected_again") is False,
         "ORIGINAL_CONSUMED_RECORDS_PRESERVED")
    need(all(isinstance(result.get(field), str) for field in ("error_type", "error", "traceback")),
         "ORIGINAL_ERROR_FIELDS_REQUIRED")
    summary = result.get("stage_observation")
    need(summary is None or isinstance(summary, dict), "ORIGINAL_STAGE_SUMMARY_TYPE")
    need((summary or {}).get("first_failed_stage") is None,
         "ORIGINAL_PUBLIC_NULL_STAGE_MISMATCH")
    return path, result


def validate_original_failure(members):
    selected = SELECTION
    roles = fixed_member_observations(members)
    need(all(row["valid"] for row in roles), "ORIGINAL_FIXED_INPUT_PIN")
    for relative, expected in ORIGINAL_PREPARED_INPUTS.items():
        path = "p196-zero-four-k2-control/" + relative
        need(path in members and pin(members[path]) == expected,
             "ORIGINAL_ALL_PREPARED_INPUT_PINS")
    for relative, expected in ORIGINAL_CONTROL_INPUTS.items():
        path = "p196-zero-four-k2-control/" + relative
        need(path in members and pin(members[path]) == expected,
             "ORIGINAL_ACTIVATION_AND_REVIEW_PINS")
    result_path, result = validate_original_control_result(members)
    accounting = RECOVERY_SELECTION["accounting"]
    boot_path = "p196-zero-four-k2-control/BOOTSTRAP.json"
    need(boot_path in members, "ORIGINAL_BOOTSTRAP_REQUIRED")
    boot = parse_json(members[boot_path])
    need(boot.get("head") == selected["head"] and
         str(boot.get("run")) == str(selected["run"]) and str(boot.get("attempt")) == "1" and
         boot.get("status") == "BOOTSTRAP_EXACT_FILES_READY" and
         boot.get("native_started") is False and isinstance(boot.get("downloads"), list),
         "ORIGINAL_BOOTSTRAP_IDENTITY")
    manifest = parse_json(members["p196-zero-four-k2-control/MANIFEST.json"])
    need(manifest.get("targets") == ORIGINAL_TARGETS and len(manifest.get("providers", [])) == 5,
         "ORIGINAL_MANIFEST_TARGETS")
    state_path = "p196-root95-evidence/STATE.json"
    file_index_path = "p196-root95-evidence/FILE_INDEX.json"
    index_checked = False
    if file_index_path in members:
        original_index = parse_json(members[file_index_path])
        actual_index = {path[len("p196-root95-evidence/"):]: pin(data)
                        for path, data in members.items()
                        if path.startswith("p196-root95-evidence/") and path != file_index_path}
        need(original_index == actual_index, "ORIGINAL_COMPLETE_ENGINE_FILE_INDEX")
        index_checked = True
    observations, object_observations = [], []
    state = None
    if state_path in members:
        need(result["native_engine_started"] is True and index_checked,
             "ORIGINAL_STATE_REQUIRES_ENGINE_AND_INDEX")
        state = parse_json(members[state_path])
        if result.get("engine_state_pin") is not None:
            need(pin(members[state_path]) == result["engine_state_pin"], "ORIGINAL_ENGINE_STATE_PIN")
        if result.get("engine_status") is not None:
            need(state.get("status") == result["engine_status"], "ORIGINAL_ENGINE_STATUS_MATCH")
        modules = [target["module"] for target in ORIGINAL_TARGETS]
        need(state.get("schema") == "p196-root95-ci-durable-state-v1" and
             state.get("head") == selected["head"] and str(state.get("run_id")) == str(selected["run"]) and
             str(state.get("attempt")) == "1" and
             state.get("accepted_provider_builds") == 0 and state.get("accepted_provider_replays") == 0 and
             isinstance(state.get("targets"), list) and
             [target.get("module") for target in state["targets"]] == modules and
             all(type(target.get("accepted")) is bool for target in state["targets"]),
             "ORIGINAL_ENGINE_STATE_IDENTITY")
        for leaf in ("run_exact.py", "MANIFEST.json"):
            for path in OPTIONAL_FIXED_MEMBER_PATHS[selected["key"]][leaf]:
                need(path in members, "ORIGINAL_STATE_REQUIRES_COMPLETE_ENGINE_ROLES")
        for target, expected_target in zip(state["targets"], ORIGINAL_TARGETS):
            stages = target.get("stages", [])
            need(isinstance(stages, list) and len(stages) <= 3, "ORIGINAL_TARGET_STAGES_TYPE")
            short = target["module"].rsplit(".", 1)[-1]
            prefix = "p196-root95-evidence/targets/" + short + "/"
            paths = sorted(path for path in members if path.startswith(prefix))
            unrun = target == {"module": target["module"], "accepted": False, "status": "NOT_RUN"}
            if target.get("status") == "NOT_RUN":
                need(unrun and not stages and not paths, "UNRUN_TARGET_HAS_NATIVE_EVIDENCE")
            else:
                need(target.get("source") == expected_target["source"] and
                     target.get("audit") == expected_target["audit"] and
                     target.get("endpoints") == expected_target["endpoints"] and
                     target.get("accepted_provider_builds") == 0 and
                     target.get("accepted_provider_replays") == 0, "ORIGINAL_TARGET_INPUT_IDENTITY")
                for role in ("source", "audit"):
                    path = prefix + role + ".lean.txt"
                    need(path in members and pin(members[path]) == expected_target[role],
                         "ORIGINAL_TARGET_SOURCE_AUDIT_PIN")
            need([stage.get("kind") for stage in stages] == ["compile", "replay", "audit"][:len(stages)],
                 "ORIGINAL_STAGE_ORDER")
            stage_observations = []
            for stage in stages:
                kind = stage["kind"]
                stage_path = prefix + kind + ".json"
                need(stage_path in members and parse_json(members[stage_path]) == stage,
                     "ORIGINAL_COMPLETE_STAGE_RECEIPT")
                outputs = {}
                for stream in ("stdout", "stderr"):
                    path = prefix + kind + "." + stream + ".log"
                    need(path in members and pin(members[path]) == stage.get(stream),
                         "ORIGINAL_STAGE_LOG_PIN")
                    outputs[stream] = {"path": path, "pin": pin(members[path])}
                process_path = prefix + kind + ".process.json"
                need(process_path in members, "ORIGINAL_PROCESS_RECEIPT_REQUIRED")
                process_receipt = parse_json(members[process_path])
                need(isinstance(process_receipt, dict) and
                     all(stage.get(name) == value for name, value in process_receipt.items()),
                     "ORIGINAL_PROCESS_RECEIPT_STAGE_MATCH")
                query_path = prefix + kind + ".queries.json"
                query_receipt = stage.get("ordered_query_result")
                if query_path in members:
                    need(parse_json(members[query_path]) == query_receipt,
                         "ORIGINAL_ORDERED_QUERY_RECEIPT_STAGE_MATCH")
                elif query_receipt is not None:
                    need(False, "ORIGINAL_ORDERED_QUERY_RECEIPT_MISSING")
                stage_observations.append({
                    "kind": kind, "status": stage.get("status"),
                    "returncode": stage.get("returncode"), "timed_out": stage.get("timed_out"),
                    "elapsed_seconds": stage.get("elapsed_seconds"),
                    "receipt_path": stage_path, "receipt_pin": pin(members[stage_path]),
                    "process_receipt_path": process_path,
                    "process_receipt_pin": pin(members[process_path]),
                    "query_receipt_path": query_path if query_path in members else None,
                    "query_receipt_pin": pin(members[query_path]) if query_path in members else None,
                    "ordered_query_status": query_receipt.get("status") if isinstance(query_receipt, dict) else None,
                    "gate_adjudicated_by_recovery": False,
                    "outputs": outputs, "object_before": stage.get("object_before"),
                    "object_after": stage.get("object_after")})
            target_result_path = prefix + "RESULT.json"
            if target_result_path in members:
                need(parse_json(members[target_result_path]) == target,
                     "ORIGINAL_TARGET_RESULT_STATE_MATCH")
            object_path = prefix + "objects/" + target["module"].replace(".", "/") + ".olean"
            if object_path in members:
                observed_object = pin(members[object_path])
                if target.get("object") is not None:
                    need(target["object"] == observed_object, "ORIGINAL_TARGET_OBJECT_PIN")
                if stages and stages[-1].get("object_after") is not None:
                    need(stages[-1]["object_after"] == observed_object, "ORIGINAL_STAGE_OBJECT_PIN")
                object_observations.append({
                    "module": target["module"], "original_object_path": object_path,
                    "pin": observed_object, "original_target_status": target.get("status"),
                    "original_accepted": target.get("accepted"), "new_admission_by_recovery": False})
            elif target.get("object") is not None:
                need(False, "ORIGINAL_ASSERTED_OBJECT_MISSING")
            observations.append({"module": target["module"], "status": target.get("status"),
                                 "accepted": target.get("accepted"), "stage_count": len(stages),
                                 "stages": stage_observations, "exact_unrun_record": unrun,
                                 "original_member_paths": paths})
    else:
        need(not any(path.startswith("p196-root95-evidence/targets/") for path in members),
             "ORIGINAL_TARGET_EVIDENCE_WITHOUT_STATE")
        observations = [{"module": target["module"], "status": "NOT_OBSERVED_NO_ORIGINAL_STATE",
                         "accepted": None, "stage_count": None, "stages": [],
                         "exact_unrun_record": None, "original_member_paths": []}
                        for target in ORIGINAL_TARGETS]
    if result["native_engine_started"]:
        need(all("p196-zero-four-k2-control/" + name in members
                 for name in ("engine.stdout.log", "engine.stderr.log")),
             "ORIGINAL_ENTERED_ENGINE_LOGS_REQUIRED")
    plan = parse_json(members["p196-zero-four-k2-control/PLAN.json"])
    return {"result_path": result_path, "original_status": result["status"],
            "original_result": pin(members[result_path]),
            "original_engine_started": result["native_engine_started"],
            "original_engine_state": pin(members[state_path]) if state is not None else None,
            "original_engine_status": state.get("status") if state is not None else None,
            "original_engine_file_index_checked": index_checked,
            "original_reported_accepted_modules": result["accepted_modules"],
            "original_target_observations": observations,
            "original_first_failed_stage": (result.get("stage_observation") or {}).get("first_failed_stage"),
            "original_error_type": result["error_type"],
            "error_and_traceback_exported_in_complete_original_result": True,
            "all_selected_targets_unrun": all(row["exact_unrun_record"] for row in observations)
                if state is not None else None,
            "total_original_stage_records": sum(row["stage_count"] for row in observations)
                if state is not None else None,
            "fixed_original_roles": roles, "original_target_objects": object_observations,
            "original_bootstrap": pin(members[boot_path]),
            "prior_attempt_charge_ns": result["prior_attempt_charge_ns"],
            "measured_cumulative_charge_ns": result["fresh_scope_measured_charge_ns"],
            "whole_current_charge_ns": result["current_runner_charge_ns"],
            "fresh_scope_cap_ns": result["fresh_scope_cap_ns"],
            "remaining_arithmetic_ns": accounting["arithmetic_remaining_ns"],
            "original_reported_remaining_ns": result["remaining_ns"],
            "closed_prior_scope_measured_charge_ns": result["closed_prior_scope_measured_charge_ns"],
            "closed_prior_scope_unmeasured_reserve_ns": result["closed_prior_scope_unmeasured_reserve_ns"],
            "transport_plan_schema_observed": plan.get("schema"),
            "failure_cause": "Only the complete original RESULT.error/traceback and any actual STATE establish the failure; no cause is inferred by this reader.",
            "new_mathematical_admissions": 0, "execution_by_recovery": 0,
            "refund": False, "reset": False, "original_job_log_refetch": False}


def validate_original_resource_log(path, raw, members, runtime_token):
    need(path in ORIGINAL_RESOURCE_LOG_PATHS, "UNREVIEWED_ORIGINAL_RESOURCE_LOG")
    need(len(raw) <= 16384, "ORIGINAL_RESOURCE_LOG_SIZE")
    original_index = parse_json(members["p196-root95-evidence/FILE_INDEX.json"])
    relative = path[len("p196-root95-evidence/"):]
    need(original_index.get(relative) == pin(raw), "ORIGINAL_RESOURCE_LOG_PIN")
    raw.decode("utf-8", "strict")
    reject_credentials(raw, runtime_token)
    lines = raw.splitlines()
    need(len(lines) <= 34, "ORIGINAL_RESOURCE_LOG_LINE_COUNT")
    for line in lines:
        if line.strip():
            row = parse_json(line)
            need(isinstance(row, dict), "ORIGINAL_RESOURCE_LOG_JSON_OBJECT")
            if row.get("event") == "start":
                need(row.get("schema") == "p196-scoped-child-accounting-v1" and
                     row.get("stage") == ORIGINAL_RESOURCE_LOG_PATHS[path],
                     "ORIGINAL_RESOURCE_LOG_STAGE")
    return pin(raw)

def prepare_public_current(members, inventory, runtime_token):
    selected = SELECTION
    key = selected["key"]
    need(len(members) == len(inventory) == selected["original_files"] and
         {row["path"] for row in inventory} == set(members),
         "EXACT_ORIGINAL_MEMBER_INVENTORY")
    for row in inventory:
        need({name: row[name] for name in ("bytes", "sha256", "git_blob")} ==
             pin(members[row["path"]]), "ORIGINAL_MEMBER_INVENTORY_PIN")
    facts = validate_original_failure(members)
    public, transformations, binary = {}, [], []
    for path in sorted(members):
        raw = members[path]
        if PurePosixPath(path).suffix in (".olean", ".o", ".so", ".a", ".bin", ".zip", ".gz", ".xz"):
            reject_credentials(raw, runtime_token)
            carrier_path = key + "/binary-carriers/" + path + ".hex.txt"
            carrier = raw.hex().encode("ascii") + b"\n"
            need(len(carrier) == 2 * len(raw) + 1 and
                 re.fullmatch(rb"[0-9a-f]*\n", carrier) is not None and
                 bytes.fromhex(carrier[:-1].decode("ascii", "strict")) == raw,
                 "BINARY_CARRIER_ROUNDTRIP")
            reject_credentials(carrier, runtime_token)
            need(carrier_path not in public, "BINARY_CARRIER_PATH_COLLISION")
            public[carrier_path] = carrier
            binary.append({"original_path": path, "pin": pin(raw),
                           "carrier_path": carrier_path, "carrier_pin": pin(carrier),
                           "encoding": "lowercase hexadecimal with one terminal LF",
                           "exported": True, "exact_original_bytes_after_decode": True,
                           "execution": False, "admission_by_recovery": False})
            continue
        if path.endswith(".json"):
            _, filtered, redactions, exceptions, _ = sanitize_json(
                raw, allow_exact_continuation=False, runtime_token=runtime_token)
            need(exceptions == [], "NO_PROSE_OR_SECRET_EXCEPTION")
            relative = path if not redactions else path[:-5] + ".redacted.json"
        else:
            if PurePosixPath(path).suffix == ".jsonl":
                validate_original_resource_log(path, raw, members, runtime_token)
            else:
                need(PurePosixPath(path).suffix in (".log", ".txt", ".py", ".lean", ".yml", ".yaml"),
                     "UNKNOWN_ORIGINAL_TEXT_EXTENSION")
            raw.decode("utf-8", "strict")
            reject_credentials(raw, runtime_token)
            filtered, redactions, relative = raw, [], path
        out_path = key + "/files/" + relative
        need(out_path not in public, "PUBLIC_PATH_COLLISION")
        public[out_path] = filtered
        transformations.append({"original_path": path, "public_path": out_path,
                                "original": pin(raw), "public": pin(filtered),
                                "redactions": redactions, "exact_prose_exceptions": []})
    public[key + "/ORIGINAL_MEMBER_INDEX.json"] = serial({
        "selection": selected, "file_count": len(inventory), "files": inventory,
        "archive_contents_executed": False, "raw_archive_published": False,
        "binary_objects_exported": len(binary), "binary_objects_executed": 0,
        "binary_inventory": binary})
    public[key + "/ORIGINAL_BINARY_CARRIERS.json"] = serial({
        "schema": "p196-original533229-hex-binary-carriers-v1", "selection": selected,
        "objects": binary, "original_target_objects": facts["original_target_objects"],
        "native_acceptance_by_recovery": False, "original_engine_file_index_checked": facts["original_engine_file_index_checked"]})
    public[key + "/REDACTION_BINDING.json"] = serial({
        "schema": "p196-original533229-hex-public-transform-v1", "selection": selected,
        "transformations": transformations, "binary_inventory": binary,
        "only_redactions": "Exact complete signed URL string query/fragment spans in JSON",
        "other_exported_original_bytes_literal": True, "credentials_fail_closed": True,
        "legacy_continuation_exception_active": False})
    return public, facts

def compact_original_failure_public(members, facts, runtime_token):
    # This original RESULT is exported before full prepared/stage validation.
    # It is still bound to the exact authenticated archive and strict result/accounting identity.
    validate_original_control_result(members)
    key = SELECTION["key"]
    paths = ["p196-zero-four-k2-control/RESULT.json",
             "p196-zero-four-k2-control/BOOTSTRAP.json",
             "p196-root95-evidence/STATE.json",
             "p196-zero-four-k2-control/engine.stdout.log",
             "p196-zero-four-k2-control/engine.stderr.log"]
    for target in ORIGINAL_TARGETS:
        prefix = "p196-root95-evidence/targets/" + target["module"].rsplit(".", 1)[-1] + "/"
        paths.extend(prefix + kind + suffix for kind in ("compile", "replay", "audit")
                     for suffix in (".json", ".process.json", ".queries.json", ".stdout.log", ".stderr.log"))
    public = {}
    for path in paths:
        if path not in members:
            continue
        original = members[path]
        if path.endswith(".json"):
            _, filtered, redactions, exceptions, _ = sanitize_json(
                original, allow_exact_continuation=False, runtime_token=runtime_token)
            need(exceptions == [], "NO_PROSE_OR_SECRET_EXCEPTION")
            relative = path if not redactions else path[:-5] + ".redacted.json"
        else:
            original.decode("utf-8", "strict")
            reject_credentials(original, runtime_token)
            filtered, relative = original, path
        public[key + "/files/" + relative] = filtered
    need(sum(len(raw) for raw in public.values()) <= 524288, "PRIORITY_PUBLIC_BYTES_LIMIT")
    return public

def main():
    global SELECTION
    started = time.monotonic()
    bootstrap_started_ns = int(os.environ["P196_DATA_BOOTSTRAP_MONOTONIC_NS"])
    now_ns = time.monotonic_ns()
    need(0 < bootstrap_started_ns <= now_ns and
         now_ns - bootstrap_started_ns < TOTAL_DATA_WALL_SECONDS * 10**9,
         "RECOVERY_BOOTSTRAP_ORIGIN")
    total_remaining_seconds = (bootstrap_started_ns + TOTAL_DATA_WALL_SECONDS * 10**9 - now_ns) / 10**9
    resource.setrlimit(resource.RLIMIT_AS, (ADDRESS_BYTES, ADDRESS_BYTES))
    resource.setrlimit(resource.RLIMIT_CPU, (CPU_SECONDS, CPU_SECONDS))
    resource.setrlimit(resource.RLIMIT_FSIZE, (FILE_BYTES, FILE_BYTES))
    signal.signal(signal.SIGALRM, lambda _s, _f: (_ for _ in ()).throw(Rejected("RECOVERY_WALL_LIMIT")))
    signal.setitimer(signal.ITIMER_REAL, min(WALL_SECONDS, total_remaining_seconds))
    token = os.environ.get("GITHUB_TOKEN", "")
    need(bool(token), "MISSING_ACTIONS_READ_TOKEN")
    first = Transport(token, started)
    authority = validate_owner_guard(first, Path(__file__))
    public, observations, transports = {}, [], []
    raw_total = 0
    public_usage = {"bytes": 0, "wire": 0}
    out = Path(os.environ["RUNNER_TEMP"]) / "p196-original533229-control-failure-evidence-public"
    out.mkdir(exist_ok=False)
    for number, selected in enumerate(RECOVERY_SELECTION["artifacts"]):
        SELECTION = selected
        transport = first if number == 0 else Transport(token, started)
        if number:
            transport.requests = first.requests
        run = transport.api("/actions/runs/" + str(selected["run"]))
        job = transport.api("/actions/jobs/" + str(selected["job"]))
        artifact = transport.api("/actions/artifacts/" + str(selected["artifact_id"]))
        validate_original_metadata(run, job, artifact)
        archive = transport.archive()
        members, inventory, size = inspect_zip_structure(archive)
        need(len(inventory) == selected["original_files"], "EXACT_ORIGINAL_FILE_COUNT")
        raw_total += size
        need(raw_total <= MAX_ARCHIVE_RAW, "COMBINED_ORIGINAL_RAW_BOUND")
        diagnostic = build_member_diagnostic(members, inventory, pin(archive), token.encode("utf-8"))
        write_public(out / ("diagnostic-" + selected["key"]),
                     {selected["key"] + "/PREVALIDATION_MEMBER_DIAGNOSTIC.json": diagnostic},
                     token.encode("utf-8"), public_usage)
        priority = compact_original_failure_public(members, None, token.encode("utf-8"))
        write_public(out / ("priority-" + selected["key"]), priority,
                     token.encode("utf-8"), public_usage)
        facts = validate_original_failure(members)
        outputs, full_facts = prepare_public_current(members, inventory, token.encode("utf-8"))
        need(full_facts == facts and all(outputs.get(path) == raw for path, raw in priority.items()),
             "PRIORITY_FULL_EXPORT_BYTE_IDENTITY")
        for name, value in (("ORIGINAL_RUN.json", run), ("ORIGINAL_JOB.json", job),
                            ("ORIGINAL_ARTIFACT.json", artifact)):
            raw = serial(value)
            _, filtered, changes, exceptions, _ = sanitize_json(
                raw, allow_exact_continuation=False, runtime_token=token.encode("utf-8"))
            need(not changes and not exceptions, "PUBLIC_METADATA_TRANSFORM_UNEXPECTED")
            outputs[selected["key"] + "/" + name] = filtered
        need(not (set(public) & set(outputs)), "TWO_ARTIFACT_OUTPUT_COLLISION")
        public.update(outputs)
        observations.append({"selection": selected, "facts": facts,
                             "archive": {"bytes": len(archive),
                                "sha256": hashlib.sha256(archive).hexdigest(),
                                "observed_git_blob": pin(archive)["git_blob"],
                                "historical_git_blob": None,
                                "regular_files": len(inventory), "uncompressed_bytes": size}})
        transports.append(transport)
        del archive, members
    need(len(first.requests) <= MAX_REQUESTS and
         sum(t.artifact_gets for t in transports) == 1 and
         sum(t.signed_gets for t in transports) <= 1, "EXACT_ONE_DOWNLOAD_BOUNDS")
    result = {"schema": "p196-original533229-control-failure-evidence-recovery-result-v1",
              "status": "PASS_ORIGINAL_DATA_RECOVERY_NOT_NATIVE_ACCEPTANCE",
              "selection": RECOVERY_SELECTION, "authority": authority,
              "originals": observations, "request_audit": first.requests,
              "archive_api_requests": 1,
              "prior_original_archive_acquisitions": 0,
              "cumulative_original_archive_acquisitions": 1,
              "signed_delivery_requests": sum(t.signed_gets for t in transports),
              "automatic_retries": 0, "original_job_log_requests": 0,
              "native_invocations": 0, "provider_invocations": 0,
              "source_claim_mutations": 0, "repository_mutations": 0,
              "original_archive_written": False, "original_signed_receipt_written": False,
              "recovery_elapsed_ns_before_export": int((time.monotonic()-started)*10**9),
              "recovery_cost_scope": "Separate DATA operation; no native charge reset, refund or claim reuse.",
              "public_files": [{"path": p, **pin(raw)} for p, raw in sorted(public.items())]}
    public["RECOVERY_RESULT.json"] = serial(result)
    remaining = {"RECOVERY_RESULT.json": public["RECOVERY_RESULT.json"]}
    remaining.update({path: raw for path, raw in public.items()
                      if path not in priority and path != "RECOVERY_RESULT.json"})
    write_public(out / "complete", remaining, token.encode("utf-8"), public_usage)
    print("P196_ORIGINAL533229_SUCCESS " + json.dumps(
        {"status": result["status"], "public_files": len(public),
         "result": pin(public["RECOVERY_RESULT.json"]), "native_invocations": 0},
        separators=(",", ":")), flush=True)

if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        code = str(error) if isinstance(error, Rejected) and re.fullmatch("[A-Z0-9_]+", str(error)) else "RECOVERY_REJECTED"
        print("P196_ORIGINAL533229_FAILURE " + json.dumps(
            {"code": code, "native_invocations": 0, "provider_invocations": 0,
             "original_job_log_requests": 0, "acceptance_claim": False},
            separators=(",", ":")), flush=True)
        sys.exit(1)
