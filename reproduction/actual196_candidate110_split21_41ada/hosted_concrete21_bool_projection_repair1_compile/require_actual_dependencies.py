#!/usr/bin/env python3
"""Bind the exact accepted nineteen-import subset and genuine Concrete21 source/API record."""
import hashlib
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
ROOT = Path("/workspace/scratch/41adaf5a294f")
MODULE = json.loads("\"P196.FoldedDFAMonitor.NativeRefinements.Candidate110Concrete21Checkpoint\"")
SOURCE_PIN = json.loads("{\"bytes\":21143,\"sha256\":\"21b29be560b0dd0cb5d7b6dc22bbe01edd00ea46869211d7da7e8b2a4d4d81b4\",\"git_blob\":\"7f37dd9cce3b5a0a070fbac4827fafc393c49efc\"}")
SOURCE_COMMIT = json.loads("\"6b66eba0e5cbe0c5f3a3fc095f18b17da6f11844\"")
SOURCE_PATH = json.loads("\"compile_source/Candidate110Concrete21Checkpoint.lean.txt\"")
SOURCE_API = json.loads("{\"path\":\"compile_source/independent_source_API_review.json\",\"bytes\":8055,\"sha256\":\"5d819295296f41a852163542693377b16112ab57de4efd69f50d77abd560a689\",\"git_blob\":\"7ca2d1c73f9e61e4eac4e5ed4bd6257f4ee60c25\"}")
ROOT_API = json.loads("{\"path\":\"reference/current_source_Root_API_adoption.json\",\"bytes\":2269,\"sha256\":\"75a6c4c5a29bfac17a1a58c685775ea0ac10a1ed4fdf9af3d1c400606c6f22b0\",\"git_blob\":\"d423f1c1daaa1b89691f62c4f8c8a2f619f65341\"}")
SOURCE_API_COMMIT = json.loads("\"109792239f9e96d8bab5ce00f3bfec7cf94acd71\"")
SOURCE_API_EXPECTED = json.loads("{\"schema\":\"p196.independent.concrete21.boolean_projection_repair_source_API.v1\",\"status\":\"PASS_CANDIDATE110_CONCRETE21_BOOL_PROJECTION_REPAIR_SOURCE_API\",\"source_sha256\":\"21b29be560b0dd0cb5d7b6dc22bbe01edd00ea46869211d7da7e8b2a4d4d81b4\",\"source_bytes\":21143,\"source_git_blob\":\"7f37dd9cce3b5a0a070fbac4827fafc393c49efc\",\"exact_one_identifier_change\":true,\"imports_unchanged\":true,\"public_statements_unchanged\":true,\"physical_checks_unchanged\":true,\"accepted_dependencies\":19,\"complete_target_closure\":20,\"endpoint_count\":5,\"compiled\":false,\"object\":null,\"old_physical_evaluations\":0,\"old_validator_replays\":0,\"full_kernel_acceptance\":false,\"P196\":\"UNRESOLVED\",\"reviewed_commit\":\"6b66eba0e5cbe0c5f3a3fc095f18b17da6f11844\",\"reviewed_tree\":\"1918feefe578dfab0dc997c6b7df7f63409e5cae\",\"reviewed_prefix\":\"reproduction/actual196_candidate110_split21_41ada/bool_projection_repair_0001/source_preparation\",\"module\":\"P196.FoldedDFAMonitor.NativeRefinements.Candidate110Concrete21Checkpoint\",\"namespace\":\"Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint\",\"endpoints\":[\"Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint.safe\",\"Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint.finite_sample_check\",\"Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint.new_physical_edges_checked\",\"Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint.accepts_actual196_seed\",\"Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint.not_closed\"],\"direct_imports\":[\"P196.FoldedDFAMonitor.FinitePrefixCertificate.Core\",\"P196.FoldedDFAMonitor.SafetyRows\"],\"source\":{\"bytes\":21143,\"sha256\":\"21b29be560b0dd0cb5d7b6dc22bbe01edd00ea46869211d7da7e8b2a4d4d81b4\",\"git_blob\":\"7f37dd9cce3b5a0a070fbac4827fafc393c49efc\"},\"previous_source\":{\"bytes\":21139,\"sha256\":\"648858228ce4aec9353ba9310aa1efb1abe4605022df2134a2198ed6ccf1def0\",\"git_blob\":\"9b8edf9e593e4c2adcce0c947472d915d2380f87\"},\"exact_repair\":{\"bytes\":1728,\"sha256\":\"3074e862977bcefc779f91fecd35e6035e92a558ef8d27f48ba7b1e7a6945299\",\"git_blob\":\"182520a4412aa58f4240e588333fac0a31db9df3\"},\"source_request\":{\"bytes\":2454,\"sha256\":\"af8e192123aa2b38fa1fac70e3cd1d3eeb452c6572e7fd6fbda58f051384a9dc\",\"git_blob\":\"d34843428445a08fea14e425a61d9901d18be2c7\"},\"source_state\":\"UNCOMPILED_REPAIRED_SOURCE\",\"new_comparisons\":82,\"new_comparisons_passed\":82,\"unresolved_findings\":0,\"proof_delta\":{\"before\":\"Bool.and_eq_true.mp\",\"after\":\"Bool.and_eq_true_iff.mp\",\"occurrences\":1,\"changed_line\":544,\"bytes_added\":4,\"forward_exact\":true,\"inverse_exact\":true,\"all_other_source_bytes_unchanged\":true,\"helper_statement_unchanged\":true,\"public_definitions_unchanged\":true,\"physical_decide_commands_unchanged\":true,\"options_unchanged\":true,\"new_assumptions\":false,\"new_axioms\":false,\"new_imports\":false},\"API_application\":{\"library_repository\":\"leanprover/lean4\",\"library_ref\":\"v4.19.0\",\"library_path\":\"src/Init/Data/Bool.lean\",\"library_source\":{\"bytes\":26364,\"sha256\":\"05438efb621bf0baea2d1979a187bfc7135d9850b573d85ab1f977ab11405799\",\"git_blob\":\"fc4bb39bfdfb239eda9eba0aaba3c31820882e3b\"},\"declaration\":\"Bool.and_eq_true_iff\",\"line\":173,\"statement\":\"(x && y) = true ↔ x = true ∧ y = true\",\"analysis\":\"The existing List.all_eq_true projection supplies h : (decide (Ready closureInput) && decide (stepWord closureInput = closureOutput)) = true. Applying the Iff forward direction yields both Boolean equalities to true. The unchanged two of_decide_eq_true applications establish exactly the existing Ready and stepWord conjunction. No additional premise or physical evaluation is introduced.\",\"availability\":\"Pinned Lean 4.19.0 core source; no new import or compiler invocation.\"},\"retained_failure\":{\"verification_commit\":\"daf02a9370334adfc65c7f6cc89db8d89980863b\",\"verification\":{\"bytes\":2334,\"sha256\":\"f641902b66e0fb27b1f8cdea87ca9202c6c8f5cbdfe7d3b8618e41d3cc57578b\",\"git_blob\":\"b2cc053b94f1b2dd9874b34a19ffc2a9148c1b8c\"},\"complete_custody_commit\":\"75f2786bc8a1675d8ec47033e79898fd75f713f6\",\"actual\":{\"source_commit\":\"eca7bcbceb6a9150f177f327cee4bff5cf06f487\",\"source_tree\":\"aea37452fea8d398371848c1d0bdeae09db2a838\",\"parent\":\"7c0d148f81f2560e17868604480aeb7548f904fd\",\"run_id\":52081296329,\"job_id\":161038429407,\"run_attempt\":1,\"event\":\"push\",\"branch\":\"research/41ada-candidate110-concrete21-first-compile\",\"workflow_path\":\".github/workflows/research-41ada-candidate110-concrete21-first-compile.yml\",\"provider_conclusion\":\"failure\"},\"receipt\":{\"bytes\":23498,\"sha256\":\"10b4d093b8145bdf199d1940aae079af39894796110db93d69da2f744fbdc996\",\"git_blob\":\"724db0a025a12ae2c1a5eeaa2b01c95fc5e51f79\"},\"log\":{\"bytes\":1277,\"sha256\":\"4ccae3cba4f933534ab9ce8062095e97b47fc791953905e74dac9464d270654d\",\"git_blob\":\"80b804b52692cf3730d2f50b7a89a0411a757b2f\"},\"compiler_status\":\"COMPILER_ERROR\",\"returncode\":1,\"seconds\":7.298105115000006,\"reported_protected_inputs\":52,\"reported_protected_inputs_unchanged\":true,\"Root_failure_checks_retained\":33,\"Root_failure_checks_replayed\":0,\"error\":\"unknown constant 'Bool.and_eq_true.mp' at 544:13\",\"error_generated_sorryAx_rejected\":true,\"accepted_mathematical_endpoints\":0,\"object\":null,\"original_requests\":1,\"decoder_invocations\":1,\"archive_requests\":0,\"all_original_scopes_permanently_closed\":true},\"retained_prior_source_API\":{\"Root_commit\":\"fd0b9af8830053d82ff46a671b7589bdb62cb3a1\",\"record\":{\"bytes\":5613,\"sha256\":\"d63f4ddf923616c99c1a8970b06600aab4a33dd99d26b3ba12fa10785e10b033\",\"git_blob\":\"b9bbe613e867768361543f038d74c77dea8c254f\"},\"status\":\"ACCEPTED_SOURCE_API_UNCOMPILED\",\"source_identity_exact\":true,\"prior_review_reexecuted\":false,\"recovery_disclosure\":\"The genuine prior Root API retains completed review counts but discloses lost unpublished per-check/verifier bodies. Those missing historical bodies are not reconstructed here.\"},\"retained_dependency_inventory\":{\"record\":{\"bytes\":15690,\"sha256\":\"8537ab2ba8199af335fb9fa24521ceb311b2a2eef9f1dfcdba72e0452578fd5a\",\"git_blob\":\"39b674152cc11d026ca86e2fa66410c84ea70028\"},\"accepted_modules\":19,\"target_closure\":20,\"all_dependency_rows_adopted_without_replay\":true,\"source_and_object_locators_in_exact_inventory\":true},\"retained_operations_review\":{\"commit\":\"af86cd4f28026fd4669525056c7dbeaaef8aede8\",\"checks\":908,\"reexecuted\":false,\"current_operations_repair_required\":true},\"reviewer_history\":{\"initial_field_order_assumption_preserved\":true,\"correction\":\"validation/source_identity_key_order_correction.json\",\"prior_passes_replayed\":0,\"source_changes\":0},\"limitations\":[\"This is source/API acceptance only. The corrected target has no successful compilation or object yet.\",\"The prior failed job yielded no accepted mathematical endpoints; its error-generated sorryAx output is rejected.\",\"The candidate remains a concrete safety/finite-sample checkpoint with a nonclosure witness, not a global invariant, state upper bound, or P196 resolution.\"],\"compiler_calls\":0,\"kernel_calls\":0,\"decoder_calls\":0,\"producer_calls\":0,\"source_parser_calls\":0,\"fixture_calls\":0,\"original_requests\":0,\"artifact_reads\":0,\"ref_mutations\":0,\"execution_authorized\":false}")
DIRECT = json.loads("[\"P196.FoldedDFAMonitor.FinitePrefixCertificate.Core\",\"P196.FoldedDFAMonitor.SafetyRows\"]")
ENDPOINTS = json.loads("[\"Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint.safe\",\"Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint.finite_sample_check\",\"Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint.new_physical_edges_checked\",\"Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint.accepts_actual196_seed\",\"Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint.not_closed\"]")
DONOR_FULL = json.loads("{\"path\":\"reference/accepted_Mixed/Root_FULL.json\",\"bytes\":11228,\"sha256\":\"4bc71270fbdbbea2d87030ded9c87923c032996664158f6c283e0afe18d5cfb5\",\"git_blob\":\"8227f3d704b40fda77874bba1f6966f84ae6d89d\"}")
DONOR_FULL_STATUS = json.loads("\"FULL_ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_KERNEL_FRESH_THREE_ENDPOINT_AXIOMS\"")
DONOR_INVENTORY = json.loads("{\"path\":\"reference/accepted_Mixed/import_inventory.json\",\"bytes\":50694,\"sha256\":\"c1fbb5f871546af400a015b59aec03bf94c38d117a8c518c868748945169447c\",\"git_blob\":\"347ac7e3ac10775c7e3311299e93d2af99e1de08\"}")
DONOR_REQUIREMENTS = json.loads("{\"path\":\"reference/accepted_Mixed/requirements.json\",\"bytes\":120833,\"sha256\":\"aa796e1e44bda17b22134fd26e8c4ad17813fb4bf4cab70db47507d19138b7cc\",\"git_blob\":\"11b5f32c30e68b43979367bd4573999cc7976350\"}")
DONOR_COMPILE = json.loads("{\"path\":\"reference/accepted_Mixed/compile_receipt.json\",\"bytes\":59511,\"sha256\":\"cb5a2098e377d859d01e9358956754980140c6e33857534522127a696778e571\",\"git_blob\":\"d98e2de1b723548aa942aa256ba70da00eb428fd\"}")
DONOR_REPORT = json.loads("{\"path\":\"reference/accepted_Mixed/compiled_only_report.json\",\"bytes\":12706,\"sha256\":\"ae01c1255918ec092d107e03abae30406ef82dc0886e32b6b1df81ee5b86cdb9\",\"git_blob\":\"4a15d60d38e59bb6ceed77e05508f18da0f2ae39\"}")
RUNTIME_DESTINATIONS = json.loads("[{\"bytes\":8880,\"content_key\":\"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023\",\"path\":\"/workspace/scratch/41adaf5a294f/anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean\",\"sha256\":\"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023\"},{\"bytes\":154840392,\"content_key\":\"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9\",\"path\":\"/workspace/scratch/41adaf5a294f/anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker\",\"sha256\":\"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9\"}]")
RESTORATION_EVIDENCE = json.loads("[{\"package_path\":\"history/accepted_parent_packet/accepted_imports.json\",\"destination\":\"candidate110_concrete21_checkpoint/first_compile/accepted_imports.json\",\"bytes\":10968,\"sha256\":\"07d950577b457cbfe4fc02960dd923bd545fbda74150d4315c76ea6124f273ff\",\"git_blob\":\"b5d06c154573b930f43b4da5e39717f0c485bc20\"},{\"package_path\":\"history/accepted_parent_packet/compile_source/independent_source_API_review.json\",\"destination\":\"candidate110_concrete21_checkpoint/first_compile/source_api_review.json\",\"bytes\":5613,\"sha256\":\"d63f4ddf923616c99c1a8970b06600aab4a33dd99d26b3ba12fa10785e10b033\",\"git_blob\":\"b9bbe613e867768361543f038d74c77dea8c254f\"},{\"package_path\":\"history/accepted_parent_packet/compile_source/Candidate110Concrete21Checkpoint.lean.txt\",\"destination\":\"candidate110_concrete21_checkpoint/first_compile/reviewed_input/Candidate110Concrete21Checkpoint.lean.txt\",\"bytes\":21139,\"sha256\":\"648858228ce4aec9353ba9310aa1efb1abe4605022df2134a2198ed6ccf1def0\",\"git_blob\":\"9b8edf9e593e4c2adcce0c947472d915d2380f87\"},{\"package_path\":\"history/accepted_parent_packet/compile_source/harness/import_inventory.json\",\"destination\":\"candidate110_concrete21_checkpoint/first_compile/accepted_dependencies/import_inventory.json\",\"bytes\":15690,\"sha256\":\"8537ab2ba8199af335fb9fa24521ceb311b2a2eef9f1dfcdba72e0452578fd5a\",\"git_blob\":\"39b674152cc11d026ca86e2fa66410c84ea70028\"},{\"package_path\":\"history/accepted_parent_packet/accepted_dependency_projection.json\",\"destination\":\"candidate110_concrete21_checkpoint/first_compile/accepted_dependencies/projection.json\",\"bytes\":55379,\"sha256\":\"aab0e412f4a5524467bf4da936181a0ceb702306db09e83986500b3419902738\",\"git_blob\":\"079e7d5c126762e429c72ba85a787d5b9bcce51e\"},{\"package_path\":\"history/accepted_parent_packet/reference/accepted_Mixed/import_inventory.json\",\"destination\":\"candidate110_concrete21_checkpoint/first_compile/accepted_dependencies/accepted_Mixed_inventory.json\",\"bytes\":50694,\"sha256\":\"c1fbb5f871546af400a015b59aec03bf94c38d117a8c518c868748945169447c\",\"git_blob\":\"347ac7e3ac10775c7e3311299e93d2af99e1de08\"},{\"package_path\":\"history/accepted_parent_packet/reference/accepted_Mixed/requirements.json\",\"destination\":\"candidate110_concrete21_checkpoint/first_compile/accepted_dependencies/accepted_Mixed_requirements.json\",\"bytes\":120833,\"sha256\":\"aa796e1e44bda17b22134fd26e8c4ad17813fb4bf4cab70db47507d19138b7cc\",\"git_blob\":\"11b5f32c30e68b43979367bd4573999cc7976350\"},{\"package_path\":\"history/accepted_parent_packet/reference/accepted_Mixed/Root_FULL.json\",\"destination\":\"candidate110_concrete21_checkpoint/first_compile/accepted_dependencies/accepted_Mixed_Root_FULL.json\",\"bytes\":11228,\"sha256\":\"4bc71270fbdbbea2d87030ded9c87923c032996664158f6c283e0afe18d5cfb5\",\"git_blob\":\"8227f3d704b40fda77874bba1f6966f84ae6d89d\"},{\"package_path\":\"history/accepted_parent_packet/reference/accepted_Mixed/compile_receipt.json\",\"destination\":\"candidate110_concrete21_checkpoint/first_compile/accepted_dependencies/accepted_Mixed_compile_receipt.json\",\"bytes\":59511,\"sha256\":\"cb5a2098e377d859d01e9358956754980140c6e33857534522127a696778e571\",\"git_blob\":\"d98e2de1b723548aa942aa256ba70da00eb428fd\"},{\"package_path\":\"history/accepted_parent_packet/reference/accepted_Mixed/compiled_only_report.json\",\"destination\":\"candidate110_concrete21_checkpoint/first_compile/accepted_dependencies/accepted_Mixed_compiled_report.json\",\"bytes\":12706,\"sha256\":\"ae01c1255918ec092d107e03abae30406ef82dc0886e32b6b1df81ee5b86cdb9\",\"git_blob\":\"4a15d60d38e59bb6ceed77e05508f18da0f2ae39\"},{\"package_path\":\"history/accepted_parent_packet/compile_source/harness/endpoint_plan.json\",\"destination\":\"candidate110_concrete21_checkpoint/first_compile/accepted_dependencies/endpoint_plan.json\",\"bytes\":1848,\"sha256\":\"2d368a2a840f2fbc10026c5c48174d217e1d547b0bb6a9d3feb176b1bfc2c20a\",\"git_blob\":\"11f8ffa5631a52f3835c83d43eedc4a2935df0f3\"},{\"package_path\":\"accepted_imports.json\",\"destination\":\"candidate110_concrete21_checkpoint/bool_projection_repair1_compile/accepted_imports.json\",\"bytes\":10968,\"sha256\":\"07d950577b457cbfe4fc02960dd923bd545fbda74150d4315c76ea6124f273ff\",\"git_blob\":\"b5d06c154573b930f43b4da5e39717f0c485bc20\"},{\"package_path\":\"compile_source/independent_source_API_review.json\",\"destination\":\"candidate110_concrete21_checkpoint/bool_projection_repair1_compile/source_api_review.json\",\"bytes\":8055,\"sha256\":\"5d819295296f41a852163542693377b16112ab57de4efd69f50d77abd560a689\",\"git_blob\":\"7ca2d1c73f9e61e4eac4e5ed4bd6257f4ee60c25\"},{\"package_path\":\"compile_source/Candidate110Concrete21Checkpoint.lean.txt\",\"destination\":\"candidate110_concrete21_checkpoint/bool_projection_repair1_compile/reviewed_input/Candidate110Concrete21Checkpoint.lean.txt\",\"bytes\":21143,\"sha256\":\"21b29be560b0dd0cb5d7b6dc22bbe01edd00ea46869211d7da7e8b2a4d4d81b4\",\"git_blob\":\"7f37dd9cce3b5a0a070fbac4827fafc393c49efc\"},{\"package_path\":\"compile_source/harness/import_inventory.json\",\"destination\":\"candidate110_concrete21_checkpoint/bool_projection_repair1_compile/accepted_dependencies/import_inventory.json\",\"bytes\":15690,\"sha256\":\"8537ab2ba8199af335fb9fa24521ceb311b2a2eef9f1dfcdba72e0452578fd5a\",\"git_blob\":\"39b674152cc11d026ca86e2fa66410c84ea70028\"},{\"package_path\":\"accepted_dependency_projection.json\",\"destination\":\"candidate110_concrete21_checkpoint/bool_projection_repair1_compile/accepted_dependencies/projection.json\",\"bytes\":55379,\"sha256\":\"577910ecaf819e7206723a409d22dadc7d96d6e58d949a37aa07b69cf9b35bb1\",\"git_blob\":\"19ef9de7b2002672c58854770a2297f31b0b0354\"},{\"package_path\":\"reference/accepted_Mixed/import_inventory.json\",\"destination\":\"candidate110_concrete21_checkpoint/bool_projection_repair1_compile/accepted_dependencies/accepted_Mixed_inventory.json\",\"bytes\":50694,\"sha256\":\"c1fbb5f871546af400a015b59aec03bf94c38d117a8c518c868748945169447c\",\"git_blob\":\"347ac7e3ac10775c7e3311299e93d2af99e1de08\"},{\"package_path\":\"reference/accepted_Mixed/requirements.json\",\"destination\":\"candidate110_concrete21_checkpoint/bool_projection_repair1_compile/accepted_dependencies/accepted_Mixed_requirements.json\",\"bytes\":120833,\"sha256\":\"aa796e1e44bda17b22134fd26e8c4ad17813fb4bf4cab70db47507d19138b7cc\",\"git_blob\":\"11b5f32c30e68b43979367bd4573999cc7976350\"},{\"package_path\":\"reference/accepted_Mixed/Root_FULL.json\",\"destination\":\"candidate110_concrete21_checkpoint/bool_projection_repair1_compile/accepted_dependencies/accepted_Mixed_Root_FULL.json\",\"bytes\":11228,\"sha256\":\"4bc71270fbdbbea2d87030ded9c87923c032996664158f6c283e0afe18d5cfb5\",\"git_blob\":\"8227f3d704b40fda77874bba1f6966f84ae6d89d\"},{\"package_path\":\"reference/accepted_Mixed/compile_receipt.json\",\"destination\":\"candidate110_concrete21_checkpoint/bool_projection_repair1_compile/accepted_dependencies/accepted_Mixed_compile_receipt.json\",\"bytes\":59511,\"sha256\":\"cb5a2098e377d859d01e9358956754980140c6e33857534522127a696778e571\",\"git_blob\":\"d98e2de1b723548aa942aa256ba70da00eb428fd\"},{\"package_path\":\"reference/accepted_Mixed/compiled_only_report.json\",\"destination\":\"candidate110_concrete21_checkpoint/bool_projection_repair1_compile/accepted_dependencies/accepted_Mixed_compiled_report.json\",\"bytes\":12706,\"sha256\":\"ae01c1255918ec092d107e03abae30406ef82dc0886e32b6b1df81ee5b86cdb9\",\"git_blob\":\"4a15d60d38e59bb6ceed77e05508f18da0f2ae39\"},{\"package_path\":\"compile_source/harness/endpoint_plan.json\",\"destination\":\"candidate110_concrete21_checkpoint/bool_projection_repair1_compile/accepted_dependencies/endpoint_plan.json\",\"bytes\":1848,\"sha256\":\"f9084907ab07a1885fdb85755732cac45355f1e9b830a15bcd56c8cb1b8ae5c3\",\"git_blob\":\"12c6c8ca24768fc76a9fe4d60b63859b5e6e8282\"},{\"package_path\":\"reference/current_source_Root_API_adoption.json\",\"destination\":\"candidate110_concrete21_checkpoint/bool_projection_repair1_compile/source_Root_API_review.json\",\"bytes\":2269,\"sha256\":\"75a6c4c5a29bfac17a1a58c685775ea0ac10a1ed4fdf9af3d1c400606c6f22b0\",\"git_blob\":\"d423f1c1daaa1b89691f62c4f8c8a2f619f65341\"},{\"package_path\":\"reference/prior_failed_compile/verification.json\",\"destination\":\"candidate110_concrete21_checkpoint/bool_projection_repair1_compile/prior_failure/verification.json\",\"bytes\":2334,\"sha256\":\"f641902b66e0fb27b1f8cdea87ca9202c6c8f5cbdfe7d3b8618e41d3cc57578b\",\"git_blob\":\"b2cc053b94f1b2dd9874b34a19ffc2a9148c1b8c\"},{\"package_path\":\"reference/prior_failed_compile/receipt.json\",\"destination\":\"candidate110_concrete21_checkpoint/bool_projection_repair1_compile/prior_failure/receipt.json\",\"bytes\":23498,\"sha256\":\"10b4d093b8145bdf199d1940aae079af39894796110db93d69da2f744fbdc996\",\"git_blob\":\"724db0a025a12ae2c1a5eeaa2b01c95fc5e51f79\"},{\"package_path\":\"reference/prior_failed_compile/compiler.log\",\"destination\":\"candidate110_concrete21_checkpoint/bool_projection_repair1_compile/prior_failure/compiler.log\",\"bytes\":1277,\"sha256\":\"4ccae3cba4f933534ab9ce8062095e97b47fc791953905e74dac9464d270654d\",\"git_blob\":\"80b804b52692cf3730d2f50b7a89a0411a757b2f\"},{\"package_path\":\"reference/material_source_repair.json\",\"destination\":\"candidate110_concrete21_checkpoint/bool_projection_repair1_compile/material_source_repair.json\",\"bytes\":1728,\"sha256\":\"3074e862977bcefc779f91fecd35e6035e92a558ef8d27f48ba7b1e7a6945299\",\"git_blob\":\"182520a4412aa58f4240e588333fac0a31db9df3\"}]")
RUNTIME_DIRECTORY = json.loads("\"candidate110_concrete21_checkpoint/bool_projection_repair1_compile\"")
COUNTS = json.loads("{\"imports\":19,\"closure\":20,\"protected_paths\":67,\"distinct_payloads\":60,\"compile_protections\":68,\"official_protections\":90,\"checkout_payloads\":39,\"checkout_bytes\":921388,\"checkout_maximum\":218799}")

ROOT_API_COMMIT = json.loads("\"bc5951770b508e67ee1d638eb8a960b68782d993\"")
ROOT_API_EXPECTED = json.loads("{\"schema\":\"p196.root.concrete21.bool_projection_repair.source_API_adoption.v1\",\"status\":\"ACCEPTED_SOURCE_API_UNCOMPILED\",\"module\":\"P196.FoldedDFAMonitor.NativeRefinements.Candidate110Concrete21Checkpoint\",\"namespace\":\"Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint\",\"source\":{\"bytes\":21143,\"sha256\":\"21b29be560b0dd0cb5d7b6dc22bbe01edd00ea46869211d7da7e8b2a4d4d81b4\",\"git_blob\":\"7f37dd9cce3b5a0a070fbac4827fafc393c49efc\"},\"source_commit\":\"6b66eba0e5cbe0c5f3a3fc095f18b17da6f11844\",\"source_tree\":\"1918feefe578dfab0dc997c6b7df7f63409e5cae\",\"endpoints\":[\"Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint.safe\",\"Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint.finite_sample_check\",\"Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint.new_physical_edges_checked\",\"Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint.accepts_actual196_seed\",\"Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint.not_closed\"],\"direct_imports\":[\"P196.FoldedDFAMonitor.FinitePrefixCertificate.Core\",\"P196.FoldedDFAMonitor.SafetyRows\"],\"accepted_dependencies\":19,\"complete_target_closure\":20,\"endpoint_count\":5,\"exact_one_identifier_change\":true,\"imports_unchanged\":true,\"public_statements_unchanged\":true,\"physical_checks_unchanged\":true,\"independent\":{\"commit\":\"109792239f9e96d8bab5ce00f3bfec7cf94acd71\",\"record\":{\"bytes\":8055,\"sha256\":\"5d819295296f41a852163542693377b16112ab57de4efd69f50d77abd560a689\",\"git_blob\":\"7ca2d1c73f9e61e4eac4e5ed4bd6257f4ee60c25\"},\"new_checks\":82,\"exact_paths\":20},\"Root_consumer_checks\":32,\"genuine_failed_compile\":\"daf02a9370334adfc65c7f6cc89db8d89980863b\",\"prior_Root_API\":\"fd0b9af8830053d82ff46a671b7589bdb62cb3a1\",\"prior_recovery_disclosure_retained\":true,\"old_original_and_decoder_scopes_closed\":true,\"old_source_compiler_status\":\"COMPILER_ERROR\",\"compiled\":false,\"object\":null,\"compiler_calls\":0,\"old_physical_evaluations\":0,\"old_validator_replays\":0,\"full_kernel_acceptance\":false,\"P196\":\"UNRESOLVED\"}")
PRIOR_FAILURE = json.loads("{\"path\":\"reference/prior_failed_compile/verification.json\",\"bytes\":2334,\"sha256\":\"f641902b66e0fb27b1f8cdea87ca9202c6c8f5cbdfe7d3b8618e41d3cc57578b\",\"git_blob\":\"b2cc053b94f1b2dd9874b34a19ffc2a9148c1b8c\"}")
PRIOR_RECEIPT = json.loads("{\"path\":\"reference/prior_failed_compile/receipt.json\",\"bytes\":23498,\"sha256\":\"10b4d093b8145bdf199d1940aae079af39894796110db93d69da2f744fbdc996\",\"git_blob\":\"724db0a025a12ae2c1a5eeaa2b01c95fc5e51f79\"}")
PRIOR_LOG = json.loads("{\"path\":\"reference/prior_failed_compile/compiler.log\",\"bytes\":1277,\"sha256\":\"4ccae3cba4f933534ab9ce8062095e97b47fc791953905e74dac9464d270654d\",\"git_blob\":\"80b804b52692cf3730d2f50b7a89a0411a757b2f\"}")
PRIOR_SOURCE = json.loads("{\"path\":\"reference/prior_failed_compile/source.lean\",\"bytes\":21139,\"sha256\":\"648858228ce4aec9353ba9310aa1efb1abe4605022df2134a2198ed6ccf1def0\",\"git_blob\":\"9b8edf9e593e4c2adcce0c947472d915d2380f87\"}")
PRIOR_REQUIREMENTS = json.loads("{\"path\":\"history/accepted_parent_packet/requirements.json\",\"bytes\":47725,\"sha256\":\"c53a9685b67b24d1daa802ce48357c7f16e1b1061dec22111b78aa986e4ab6fa\",\"git_blob\":\"f9c9adb28e0b9da2b30270fe94a9921175425636\"}")
MATERIAL_REPAIR = json.loads("{\"path\":\"reference/material_source_repair.json\",\"bytes\":1728,\"sha256\":\"3074e862977bcefc779f91fecd35e6035e92a558ef8d27f48ba7b1e7a6945299\",\"git_blob\":\"182520a4412aa58f4240e588333fac0a31db9df3\"}")
PRIOR_FAILURE_EXPECTED = json.loads("{\"schema\":\"p196.root.concrete21.first_compile_failure_verification.v1\",\"status\":\"VERIFIED_COMPILER_ERROR_WRONG_BOOL_AND_PROJECTION\",\"actual\":{\"source_commit\":\"eca7bcbceb6a9150f177f327cee4bff5cf06f487\",\"source_tree\":\"aea37452fea8d398371848c1d0bdeae09db2a838\",\"parent\":\"7c0d148f81f2560e17868604480aeb7548f904fd\",\"run_id\":52081296329,\"job_id\":161038429407,\"run_attempt\":1,\"event\":\"push\",\"branch\":\"research/41ada-candidate110-concrete21-first-compile\",\"workflow_path\":\".github/workflows/research-41ada-candidate110-concrete21-first-compile.yml\",\"provider_conclusion\":\"failure\"},\"original\":{\"bytes\":308147,\"sha256\":\"1fe1f2f3b7df7ce026dfcdc3348a2e54b48a90c77a2652e3cc3294977fbad73d\",\"git_blob\":\"cba5e8bfeed574815c2c378c44a54e7d348d8a31\"},\"complete_raw_custody_commit\":\"75f2786bc8a1675d8ec47033e79898fd75f713f6\",\"source\":{\"bytes\":21139,\"sha256\":\"648858228ce4aec9353ba9310aa1efb1abe4605022df2134a2198ed6ccf1def0\",\"git_blob\":\"9b8edf9e593e4c2adcce0c947472d915d2380f87\"},\"compiler_receipt\":{\"bytes\":23498,\"sha256\":\"10b4d093b8145bdf199d1940aae079af39894796110db93d69da2f744fbdc996\",\"git_blob\":\"724db0a025a12ae2c1a5eeaa2b01c95fc5e51f79\"},\"compiler_log\":{\"bytes\":1277,\"sha256\":\"4ccae3cba4f933534ab9ce8062095e97b47fc791953905e74dac9464d270654d\",\"git_blob\":\"80b804b52692cf3730d2f50b7a89a0411a757b2f\"},\"compiler_status\":\"COMPILER_ERROR\",\"returncode\":1,\"seconds\":7.298105115000006,\"max_rss_kib\":1265780,\"protected_inputs\":52,\"protected_inputs_unchanged\":true,\"failure\":{\"line\":544,\"column\":13,\"kind\":\"unknown constant\",\"literal\":\"Bool.and_eq_true.mp\",\"affected_helper\":\"closure_edge_checked\",\"affected_endpoint\":\"Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint.not_closed\",\"sorryAx_reported\":true,\"mathematical_source_not_accepted\":true},\"object\":null,\"accepted_mathematical_endpoints\":0,\"old_import_compiles\":0,\"target_compile_calls\":1,\"original_requests\":1,\"decoder_invocations\":1,\"archive_requests\":0,\"original_and_decoder_scopes_permanently_closed\":true,\"root_checks\":33,\"full_kernel_acceptance\":false,\"P196\":\"UNRESOLVED\"}")

def need(value, message):
    if not value:
        raise RuntimeError(message)

def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def relative(name):
    path = Path(name)
    need(type(name) is str and path.parts and not path.is_absolute() and
         '..' not in path.parts and '\\' not in name and path.as_posix() == name,
         'Canonical owned source evidence path')
    return path

def read(package, name, pin, size=None):
    path = package / relative(name)
    need(path.is_file() and not path.is_symlink(), 'Regular source evidence')
    need(size is None or path.stat().st_size == size, 'Exact evidence size')
    need(sha(path) == pin, 'Exact source evidence digest')
    return json.loads(path.read_bytes())

def pinned(package, descriptor):
    return read(package, descriptor['path'], descriptor['sha256'], descriptor['bytes'])

def field(record, names):
    for name in names:
        need(type(record) is dict and name in record, 'Required accepted record field')
        record = record[name]
    return record

def require_failed_source_history(package, plan, requirements):
    prior = pinned(package, PRIOR_FAILURE)
    receipt = pinned(package, PRIOR_RECEIPT)
    old_requirements = pinned(package, PRIOR_REQUIREMENTS)
    repair = pinned(package, MATERIAL_REPAIR)
    need(prior == PRIOR_FAILURE_EXPECTED and
         prior['status'] == 'VERIFIED_COMPILER_ERROR_WRONG_BOOL_AND_PROJECTION' and
         prior['compiler_status'] == 'COMPILER_ERROR' and type(prior['returncode']) is int and
         prior['returncode'] == 1 and prior['object'] is None and
         prior['accepted_mathematical_endpoints'] == 0 and prior['full_kernel_acceptance'] is False and
         prior['original_requests'] == prior['decoder_invocations'] == 1 and
         prior['archive_requests'] == 0 and prior['original_and_decoder_scopes_permanently_closed'] is True,
         'Original failed compile remains exact and permanently closed')
    need(receipt['status'] == 'COMPILER_ERROR' and receipt['returncode'] == 1 and
         receipt['module'] == MODULE and receipt['source_sha256'] == PRIOR_SOURCE['sha256'] and
         receipt['compiler_log_sha256'] == PRIOR_LOG['sha256'] and
         receipt['timeout_seconds'] == 60 and receipt['virtual_memory_limit_bytes'] == 8589934592 and
         receipt['old_import_build'] is False and receipt['official_replay'] is False and
         receipt['protected_inputs_unchanged'] is True and
         receipt['protected_inputs_before'] == receipt['protected_inputs_after'] and
         len(receipt['protected_inputs_before']) == 52 and
         'object_sha256' not in receipt and 'object_bytes' not in receipt,
         'Exact prior unsuccessful compiler receipt and resource boundary')
    need(len(old_requirements['destinations']) == len(old_requirements['contents']) == 51 and
         requirements['destinations'][:51] == old_requirements['destinations'] and
         all(requirements['contents'].get(key) == row for key, row in old_requirements['contents'].items()) and
         all(receipt['protected_inputs_before'].get(row['path']) == row['sha256']
             for row in old_requirements['destinations']),
         'Every original destination and complete payload locator is preserved additively')
    def exact_text(descriptor):
        p = package / relative(descriptor['path'])
        need(p.is_file() and not p.is_symlink() and p.stat().st_size == descriptor['bytes'] and
             sha(p) == descriptor['sha256'], 'Exact retained source or diagnostic body')
        return p.read_text(encoding='utf-8')
    old_source = exact_text(PRIOR_SOURCE)
    exact_text(PRIOR_LOG)
    new_source = exact_text(dict(SOURCE_PIN, path=SOURCE_PATH))
    need(repair['previous_source'] == {key: PRIOR_SOURCE[key] for key in ('bytes', 'sha256', 'git_blob')} and
         repair['current_source'] == SOURCE_PIN and
         repair['before'] == 'Bool.and_eq_true.mp' and repair['after'] == 'Bool.and_eq_true_iff.mp' and
         repair['occurrences'] == 1 and repair['exact_inverse'] is True and
         old_source.count(repair['before']) == 1 and new_source.count(repair['after']) == 1 and
         old_source.replace(repair['before'], repair['after']) == new_source and
         new_source.replace(repair['after'], repair['before']) == old_source,
         'One genuine material proof identifier change; no retry of failed source')
    need(plan['prior_failed_scope']['actual'] == prior['actual'] and
         plan['prior_failed_scope']['original_requests'] == plan['prior_failed_scope']['decoder_invocations'] == 1 and
         plan['prior_failed_scope']['archive_requests'] == 0 and plan['prior_failed_scope']['closed'] is True and
         plan['prior_failure_verification_sha256'] == PRIOR_FAILURE['sha256'] and
         plan['material_source_repair_sha256'] == MATERIAL_REPAIR['sha256'] and
         plan['original_protected_paths_preserved'] == plan['original_payload_locators_preserved'] == 51 and
         plan['new_current_evidence_paths'] == 16,
         'Current plan names only the closed old failure and additive new-source evidence')
    return {'closed': True, 'run_id': prior['actual']['run_id'], 'original_paths_preserved': 51}

def require_dependencies(package, plan):
    need(type(package) is Path or isinstance(package, Path), 'Owned package path')
    need(plan['module'] == MODULE and plan['source_sha256'] == SOURCE_PIN['sha256'] and
         plan['source_bytes'] == SOURCE_PIN['bytes'] and plan['source_git_blob'] == SOURCE_PIN['git_blob'] and
         plan['compile_preparation_commit'] == SOURCE_COMMIT and
         plan['source_api_review_pending'] is False and plan['direct_full_acceptance_pending'] is False and
         plan['accepted_dependencies'] == plan['required_dependencies'] == 19 and
         plan['pending_full_dependencies'] == 0 and plan['target_closure'] == 20,
         'Exact reviewed Concrete21 source and accepted nineteen-module closure')
    source_api = pinned(package, SOURCE_API)
    root_api = pinned(package, ROOT_API)
    need(source_api == SOURCE_API_EXPECTED and root_api == ROOT_API_EXPECTED and
         plan['source_api_review_commit'] == SOURCE_API_COMMIT and
         plan['source_Root_API_commit'] == ROOT_API_COMMIT and
         plan['source_api_review_sha256'] == SOURCE_API['sha256'] and
         plan['source_Root_API_adoption_sha256'] == ROOT_API['sha256'] and
         plan['source_API_roles_alias_one_exact_Root_record'] is False,
         'Distinct genuine current independent source/API review and Root adoption')
    target = package / relative(SOURCE_PATH)
    need(target.is_file() and not target.is_symlink() and target.stat().st_size == SOURCE_PIN['bytes'] and
         sha(target) == SOURCE_PIN['sha256'], 'Exact unchanged mathematical source')
    direct = []
    for line in target.read_text().splitlines():
        if line.startswith('import '):
            direct.extend(x for x in line.split('--', 1)[0].split()[1:] if x.startswith('P196.'))
    need(direct == DIRECT, 'Only Core and SafetyRows are direct target imports')
    need(source_api['status'] == 'PASS_CANDIDATE110_CONCRETE21_BOOL_PROJECTION_REPAIR_SOURCE_API' and
         root_api['status'] == 'ACCEPTED_SOURCE_API_UNCOMPILED' and
         source_api['module'] == root_api['module'] == MODULE and
         source_api['reviewed_commit'] == root_api['source_commit'] == SOURCE_COMMIT and
         source_api['source'] == root_api['source'] == SOURCE_PIN and
         source_api['accepted_dependencies'] == root_api['accepted_dependencies'] == 19 and
         source_api['complete_target_closure'] == root_api['complete_target_closure'] == 20 and
         source_api['endpoints'] == root_api['endpoints'] == ENDPOINTS and
         source_api['compiler_calls'] == root_api['compiler_calls'] == 0 and
         source_api['compiled'] is False and root_api['compiled'] is False and
         source_api['full_kernel_acceptance'] is False and root_api['full_kernel_acceptance'] is False and
         source_api['execution_authorized'] is False and
         root_api['independent']['commit'] == SOURCE_API_COMMIT and
         root_api['independent']['record']['sha256'] == SOURCE_API['sha256'],
         'Actual repaired-source API schemas remain distinct from target compilation')
    need(plan['accepted_donor_FULL_sha256'] == DONOR_FULL['sha256'] and
         plan['accepted_donor_inventory_sha256'] == DONOR_INVENTORY['sha256'] and
         plan['accepted_donor_requirements_sha256'] == DONOR_REQUIREMENTS['sha256'],
         'All named accepted-donor dispatch pins match exact immutable evidence')
    full = pinned(package, DONOR_FULL)
    old_inventory = pinned(package, DONOR_INVENTORY)
    old_requirements = pinned(package, DONOR_REQUIREMENTS)
    old_compile = pinned(package, DONOR_COMPILE)
    old_report = pinned(package, DONOR_REPORT)
    need(full['status'] == DONOR_FULL_STATUS and full['root_full_acceptance'] is True and
         full['full_kernel_acceptance'] is True and full['accepted_imports_unchanged'] is True and
         full['protected_inputs_unchanged'] is True and full['accepted_dependencies'] == 42 and
         full['complete_target_closure'] == 43 and
         full['compile']['receipt_sha256'] == DONOR_COMPILE['sha256'] and
         full['compile']['report_sha256'] == DONOR_REPORT['sha256'],
         'Exact genuine accepted donor FULL and original strict receipt/report identities')
    need(old_compile['status'] == 'COMPILER_SUCCESS' and type(old_compile['returncode']) is int and
         old_compile['returncode'] == 0 and old_compile['protected_inputs_unchanged'] is True and
         old_compile['protected_inputs_before'] == old_compile['protected_inputs_after'] and
         old_report['compile_receipt_sha256'] == DONOR_COMPILE['sha256'] and
         old_report['source_sha256'] == full['source_sha256'] and
         old_report['object_sha256'] == full['object_sha256'],
         'Accepted historical source/object evidence is data only; never recompiled here')
    inventory = read(package, 'compile_source/harness/import_inventory.json', plan['inventory_sha256'])
    projection = read(package, 'accepted_dependency_projection.json', plan['dependency_projection_sha256'])
    rows = inventory['modules']
    by_name = {row['module']: row for row in rows}
    old_by_name = {row['module']: row for row in old_inventory['modules']}
    need(inventory['status'] == 'ALL_19_P196_IMPORTS_FULL_ACCEPTED_NEW_TARGET_UNCOMPILED' and
         inventory['module'] == MODULE and inventory['direct_p196_imports'] == DIRECT and
         inventory['accepted_dependency_modules'] == inventory['required_dependency_modules'] == 19 and
         inventory['pending_full_dependency_modules'] == 0 and
         inventory['prospective_total_module_closure'] == 20 and
         len(rows) == len(by_name) == 19 and len(old_by_name) == 42 and
         projection['modules'] == rows and projection['module'] == MODULE and
         projection['accepted_modules'] == 19 and projection['total_closure'] == 20,
         'Exact current nineteen-row inventory and accepted subset projection')
    reached, todo = set(), list(DIRECT)
    while todo:
        name = todo.pop()
        if name in reached:
            continue
        need(name in by_name, 'No missing transitive accepted dependency')
        reached.add(name)
        todo.extend(by_name[name]['direct_p196_imports'])
    need(reached == set(by_name) and MODULE not in reached, 'Minimal actual transitive closure')
    imports, destinations, contents, pins = [], [], {}, {}
    old_destinations = {row['path']: row for row in old_requirements['destinations']}
    for row in rows:
        name = row['module']
        need(old_by_name.get(name) == row, 'Every complete accepted module row remains unchanged')
        pins[name] = {'source': row['source_sha256'], 'object': row['object_sha256']}
        need(old_report['complete_closure'].get(name) == pins[name],
             'Every selected source/object pair belongs to the accepted original closure')
        for role in ('source', 'object'):
            path = str(ROOT / relative(row[role]))
            pin, size = row[role + '_sha256'], row[role + '_bytes']
            need(old_compile['protected_inputs_before'].get(path) == pin and
                 old_compile['protected_inputs_after'].get(path) == pin,
                 'Every selected pair was protected by the original accepted compilation')
            old = old_destinations.get(path)
            need(type(old) is dict and old['sha256'] == old['content_key'] == pin and
                 old['bytes'] == size, 'Exact existing physical import destination')
            locator = old_requirements['contents'][pin]
            need(locator['sha256'] == pin and locator['bytes'] == size and
                 locator['kind'] in ('git_blob', 'artifact_member'),
                 'Existing immutable source or artifact-member object locator')
            if role == 'source':
                need(locator['kind'] == 'git_blob' and locator['blob'] == row['source_git_blob'],
                     'Exact existing source Git identity')
            else:
                need(locator['kind'] == 'artifact_member',
                     'Preserve existing artifact-member object custody; no fabricated Git object')
            imports.append({'path': path, 'sha256': pin, 'bytes': size})
            destinations.append(old)
            need(pin not in contents, 'Distinct physical import payload')
            contents[pin] = locator
    need(len(imports) == 38, 'Exactly thirty-eight physical accepted import paths')
    accepted = read(package, 'accepted_imports.json', plan['accepted_import_receipt_sha256'])
    need(accepted['status'] == 'FROZEN_19_FULL_ACCEPTED_SOURCE_OBJECT_IMPORTS' and
         accepted['accepted_dependency_modules'] == accepted['required_dependency_modules'] == 19 and
         accepted['pending_full_dependency_modules'] == 0 and accepted['target_closure_modules'] == 20 and
         accepted['protected_files'] == imports, 'Exact accepted-import compile protection receipt')
    for old in RUNTIME_DESTINATIONS:
        need(old_destinations.get(old['path']) == old and
             old_requirements['contents'][old['content_key']]['kind'] == 'runtime_manifest_field',
             'Exact accepted compiler/checker restoration locator')
        destinations.append(old)
        contents[old['content_key']] = old_requirements['contents'][old['content_key']]
    for row in RESTORATION_EVIDENCE:
        evidence = package / relative(row['package_path'])
        need(evidence.is_file() and not evidence.is_symlink() and
             evidence.stat().st_size == row['bytes'] and sha(evidence) == row['sha256'],
             'Exact current protected source/API/FULL evidence')
        path = str(ROOT / relative(row['destination']))
        pin = row['sha256']
        destinations.append({'path': path, 'sha256': pin, 'bytes': row['bytes'], 'content_key': pin})
        value = {'destination': row['destination'], 'bytes': row['bytes'], 'sha256': pin,
                 'kind': 'git_blob', 'blob': row['git_blob'], 'repository': 'taco-jpg/p196-algorithm',
                 'origin': 'EXACT_CURRENT_CHECKOUT_METADATA'}
        if pin not in contents:
            contents[pin] = value
        else:
            need(contents[pin]['bytes'] == row['bytes'] and contents[pin]['sha256'] == pin,
                 'Consistent protected evidence alias')
    requirements = read(package, 'requirements.json', plan['requirements_sha256'])
    prior_failure = require_failed_source_history(package, plan, requirements)
    need(requirements['status'] == 'BOUND_EXACT_ACCEPTED_IMPORTS' and
         requirements['workspace_root'] == str(ROOT) and
         requirements['accepted_dependencies'] == requirements['required_dependencies'] == 19 and
         requirements['pending_full_dependencies'] == 0 and requirements['target_closure'] == 20 and
         requirements['source_api_review_pending'] is False and
         requirements['destinations'] == destinations and requirements['contents'] == contents and
         requirements['artifacts'] == old_requirements['artifacts'] and
         requirements['runtime'] == old_requirements['runtime'] and
         requirements['new_runtime_destination'] == str(ROOT / RUNTIME_DIRECTORY / 'hosted_runtime') and
         requirements['new_target_object_in_inputs'] is False and
         requirements['compiler_calls'] == requirements['checker_calls'] == 0,
         'All and only selected imports, existing runtime, and explicit current protected evidence')
    need(len(destinations) == len({row['path'] for row in destinations}) ==
         requirements['required_paths'] == plan['protected_paths'] == COUNTS['protected_paths'] and
         len(contents) == requirements['distinct_payloads'] == plan['distinct_payloads'] == COUNTS['distinct_payloads'] and
         requirements['required_bytes'] == sum(row['bytes'] for row in destinations) and
         requirements['unique_bytes'] == sum(row['bytes'] for row in contents.values()),
         'Actual distinct destinations, payload counts and byte totals')
    inputs = read(package, 'compile_source/harness/execution_inputs.json', plan['execution_inputs_sha256'])
    files = [{'path': row['path'], 'sha256': row['sha256'], 'bytes': row['bytes']} for row in destinations]
    need(inputs['module'] == MODULE and inputs['source_sha256'] == SOURCE_PIN['sha256'] and
         inputs['source_bytes'] == SOURCE_PIN['bytes'] and inputs['dependency_count'] == 19 and
         inputs['complete_closure_count'] == 20 and inputs['protected_files'] == files and
         inputs['requirements_sha256'] == plan['requirements_sha256'],
         'Exact future original compile protection map')
    endpoint = read(package, 'compile_source/harness/endpoint_plan.json', plan['endpoint_plan_sha256'])
    need(endpoint['module'] == MODULE and endpoint['endpoint_count'] == len(ENDPOINTS) == 5 and
         [row['qualified_name'] for row in endpoint['endpoints']] == ENDPOINTS == plan['endpoints'] and
         endpoint['source'] == SOURCE_PIN, 'Five exact ordered unmodified target endpoints')
    index = read(package, 'checkout_payload_index.json', plan['checkout_payload_index_sha256'])
    entries = {row['sha256']: row for row in index['entries']}
    wanted = {row['sha256']: {'bytes': row['bytes'], 'git_blob': row['blob'], 'sha256': row['sha256']}
              for row in contents.values() if row['kind'] == 'git_blob'}
    need(entries == wanted and len(entries) == len(index['entries']) == index['entry_count'] ==
         plan['checkout_payload_count'] == COUNTS['checkout_payloads'] and
         index['git_tree'] == plan['checkout_payload_tree'] and
         index['origin_requirements']['sha256'] == plan['requirements_sha256'] and
         index['total_payload_bytes'] == sum(row['bytes'] for row in entries.values()) ==
         plan['checkout_payload_bytes'] == COUNTS['checkout_bytes'] and
         index['maximum_payload_bytes'] == max(row['bytes'] for row in entries.values()) ==
         plan['checkout_maximum_payload_bytes'] == COUNTS['checkout_maximum'],
         'Exact immutable checkout count, total, maximum and requirements origin')
    need(plan['prospective_compile_protection_entries'] == COUNTS['protected_paths'] + 1 and
         plan['prospective_official_protection_entries'] == COUNTS['protected_paths'] + 23,
         'Whole source/import protection plus exact accepted official-stage additions')
    return {'schema': 'p196-candidate110-concrete21-checkpoint-actual-dependency-readback-v1',
            'status': 'PASS_EXACT_ACCEPTED_19_IMPORT_CONCRETE21_SOURCE_BINDING',
            'accepted_dependency_modules': 19, 'complete_target_closure': 20,
            'protected_paths': COUNTS['protected_paths'], 'distinct_payloads': COUNTS['distinct_payloads'],
            'accepted_module_pins': pins, 'source_api_review_sha256': SOURCE_API['sha256'],
            'source_Root_API_adoption_sha256': ROOT_API['sha256'],
            'accepted_donor_FULL_sha256': DONOR_FULL['sha256'],
            'dependency_projection_sha256': plan['dependency_projection_sha256'],
            'prior_failed_scope_closed': prior_failure['closed'],
            'prior_failed_run_id': prior_failure['run_id'],
            'original_paths_preserved': prior_failure['original_paths_preserved'],
            'old_import_compiles': 0, 'old_proof_replays': 0, 'old_validator_invocations': 0,
            'compiler_calls': 0, 'checker_calls': 0, 'restoration_calls': 0, 'native_enablement': False}
