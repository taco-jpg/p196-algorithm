#!/usr/bin/env python3
"""Test b_finite3 admission, exact new credit, retained controls and complete source graphs.

The graph cases use explicit synthetic text-only fixtures. They are not original
proof objects or acceptance records. No test acquires an archive or invokes Lean.
"""
import contextlib, copy, hashlib, importlib.util, json, os, re, sys
import tempfile, types, unittest
from pathlib import Path
from unittest import mock
sys.dont_write_bytecode = True
CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/b_finite3_stage1"
RETAINED_CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1"
WORKFLOW = ".github/workflows/research-direct196-b-finite3-native.yml"
OLD_FIXTURES = json.loads(r'''[{"path":"calculation/direct196_odd_overflow_5c8c/isolated/nine_runs/test_inputs.py","sha256":"0ffddcb37f42d63669278fbd2932dd91013e2d53bab3ddd4d3b7185e1ee283a0","test_count":144},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post17/test_inputs.py","sha256":"17fc1f3a965570c1d0da06bc2fcab3e3972b0b0ff6b13e0192d510f7354e9c5d","test_count":125},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post17/test_resume_thirty_three.py","sha256":"08950b6655e6c44d5ed450f6191c9f0c8c59e44cb3eef5e8ae648edd15fde31d","test_count":280},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_inputs.py","sha256":"df44ccc77d78df5695c91a22232932d289bea962a85ebe7f1f313888f51275e6","test_count":149},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_full_high_original.py","sha256":"060601b0fdbcb8ce36c57ee00e3c40d766df07abdb98294f1734034ed4910d34","test_count":18},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_four.py","sha256":"effa48c78a48064702cc91db8f64d43d039eb5fbdee90265227ae52061c1cfd7","test_count":161},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_nine_run_partial.py","sha256":"bdb4bff75bde0808d916911565f5288af1c24cfd4b2f6a468c1d7f84bb2cd942","test_count":130},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_five.py","sha256":"7c298213a4ab6d7f0f7d8fcd8a53d4d5239caf64e2d6d633de386f2cdf2745ef","test_count":112},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_six.py","sha256":"5f5b9842b888413425b6080f0a82d7abdd385ffc1471eb2b389befaa3a8e566a","test_count":159},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_seven.py","sha256":"c9c57065cf56a49f4c51a03d74e8f2e9e651ad1c69ff1e2889c040f10bde2756","test_count":166},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_eight.py","sha256":"a49b56e51c1aa95e552fd1848915992e2774aa5bffc8e3593f756e6faa684c5f","test_count":173},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_nine.py","sha256":"c0de6f5a542cd217d57f2cc78ece91608061eef2ccae3df1995e824dd47eb8f9","test_count":180},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_eleven.py","sha256":"1835bd4223081e22f4df0094af6de5f1d8919d1e812f7283c513c833d6005670","test_count":276},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_twelve.py","sha256":"da642f10f6aefb67d49435abe9030d7068fecae1d95c1d572a91e1f1cdd4dafc","test_count":201},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_thirteen.py","sha256":"db00f37fb8915e5b05d6e4bc6cce65ccc5d4b1818ced1af2de5fdf53aca5c889","test_count":208},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_fifteen.py","sha256":"833a240775fc76ac5297b79d8f3c90de0dbc19c749f2fca035d49784d2f3a759","test_count":302},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_sixteen.py","sha256":"8ae6fc6c4324d42203394d0b8c6a8e38e5abe2f72a4c98b2c00b3e4ef763eaf6","test_count":222},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_seventeen.py","sha256":"4d4eabec9c7199bfcb8b10b19b461728d49f9a408b9b44c5d93efb41addeb700","test_count":228},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_eighteen.py","sha256":"07e3d092357e60b1db9e1d419bc98d1687e31b31839daf738c44af2186e0f93c","test_count":236},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_nineteen.py","sha256":"5894c74f3249083cc967ee07d4cf997d3855845846234e2d7abb0333ccb575ff","test_count":242},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_twenty_one.py","sha256":"26c8a22c10b2172064698ac97dc0027a245cae630ae554f16b4388feeb98ae54","test_count":335},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_resume_twenty_two.py","sha256":"b52eaa8f3016ad4569b5cfa9c647e275a4ae9b5efe4057659d1b23b18b2ab734","test_count":260},{"path":"calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/test_temporary_ci.py","sha256":"13ac173a6b4f42410462af361fc10f9d5ec8468ab57496e4fc0eef7065875dfa","test_count":25}]''')
MUTATIONS = json.loads(r'''[{"label":"target_order","path":["target_order"],"before":["P196.Direct196Overflow.BFiveMinimalGapParity","P196.Direct196Overflow.BGrowingWMinimalGap","P196.Direct196Overflow.BGrowingYEightObstruction"],"value":["P196.Direct196Overflow.BGrowingYEightObstruction","P196.Direct196Overflow.BGrowingWMinimalGap","P196.Direct196Overflow.BFiveMinimalGapParity"]},{"label":"scope_accepted_inputs","path":["scope","accepted_inputs"],"before":331,"value":332},{"label":"scope_original323_inputs","path":["scope","original323_inputs"],"before":323,"value":324},{"label":"scope_original_finite8_inputs","path":["scope","original_finite8_inputs"],"before":8,"value":9},{"label":"scope_target_modules","path":["scope","target_modules"],"before":3,"value":4},{"label":"scope_closure_modules","path":["scope","closure_modules"],"before":334,"value":335},{"label":"scope_new_mathematical_modules","path":["scope","new_mathematical_modules"],"before":3,"value":4},{"label":"scope_new_mathematical_endpoints","path":["scope","new_mathematical_endpoints"],"before":15,"value":16},{"label":"scope_new_definition_support_modules","path":["scope","new_definition_support_modules"],"before":0,"value":1},{"label":"scope_definition_api_checks","path":["scope","definition_api_checks"],"before":0,"value":1},{"label":"scope_context_revalidation_modules","path":["scope","context_revalidation_modules"],"before":0,"value":1},{"label":"scope_context_revalidation_endpoints","path":["scope","context_revalidation_endpoints"],"before":0,"value":1},{"label":"scope_expected_full_type_audits","path":["scope","expected_full_type_audits"],"before":3,"value":4},{"label":"scope_expected_nonempty_full_type_audits","path":["scope","expected_nonempty_full_type_audits"],"before":3,"value":4},{"label":"scope_zero_endpoint_support_import_audits","path":["scope","zero_endpoint_support_import_audits"],"before":0,"value":1},{"label":"limit_threads","path":["limits","threads"],"before":1,"value":2},{"label":"limit_cpu_affinity_count","path":["limits","cpu_affinity_count"],"before":1,"value":2},{"label":"limit_address_space_bytes","path":["limits","address_space_bytes"],"before":8589934592,"value":8589934593},{"label":"limit_proof_action_cpu_seconds","path":["limits","proof_action_cpu_seconds"],"before":1200,"value":1201},{"label":"limit_proof_action_wall_seconds","path":["limits","proof_action_wall_seconds"],"before":1200,"value":1201},{"label":"limit_workflow_timeout_minutes","path":["limits","workflow_timeout_minutes"],"before":40,"value":41},{"label":"boolean_threads","path":["limits","threads"],"before":1,"value":true},{"label":"fresh_definitions","path":["new_definition_support_modules"],"before":[],"value":["P196.Direct196Overflow.BFiveMinimalGapParity"]},{"label":"retained_credit","path":["context_revalidation_modules"],"before":[],"value":["P196.Direct196Overflow.BFiveMinimalGapParity"]},{"label":"cumulative_credit","path":["cumulative_successor_modules"],"before":[],"value":["P196.Direct196Overflow.BFiveMinimalGapParity"]},{"label":"missing_mathematical_module","path":["new_mathematical_modules"],"before":["P196.Direct196Overflow.BFiveMinimalGapParity","P196.Direct196Overflow.BGrowingWMinimalGap","P196.Direct196Overflow.BGrowingYEightObstruction"],"value":["P196.Direct196Overflow.BGrowingWMinimalGap","P196.Direct196Overflow.BGrowingYEightObstruction"]},{"label":"reuse_schema","path":["reuse_eight","schema"],"before":"p196.b-finite3.reuse-original-eight.v1","value":"p196.b-finite3.reuse-original-eight.v1-changed"},{"label":"reuse_descriptor_file","path":["reuse_eight","descriptor_file"],"before":"calculation/direct196_odd_overflow_5c8c/isolated/b_finite3_stage1/original_eight.json","value":"calculation/direct196_odd_overflow_5c8c/isolated/b_finite3_stage1/original_eight.json-changed"},{"label":"reuse_descriptor_sha256","path":["reuse_eight","descriptor_sha256"],"before":"644a10ba7b239a1fbd24c2e20c17011e301f62b4aad454c4a1c5bdda8a8f5973","value":"644a10ba7b239a1fbd24c2e20c17011e301f62b4aad454c4a1c5bdda8a8f5973-changed"},{"label":"reuse_transport_source_commit","path":["reuse_eight","transport_source_commit"],"before":"252b1b30e01c74f101be599790e3ea878589a51e","value":"252b1b30e01c74f101be599790e3ea878589a51e-changed"},{"label":"reuse_transport_run_id","path":["reuse_eight","transport_run_id"],"before":52025439464,"value":52025439465},{"label":"reuse_transport_job_id","path":["reuse_eight","transport_job_id"],"before":160859230102,"value":160859230103},{"label":"reuse_artifact_id","path":["reuse_eight","artifact_id"],"before":17941059328,"value":17941059329},{"label":"reuse_artifact_name","path":["reuse_eight","artifact_name"],"before":"finite8-completed-eight-original-outputs-52025439464","value":"finite8-completed-eight-original-outputs-52025439464-changed"},{"label":"reuse_artifact_bytes","path":["reuse_eight","artifact_bytes"],"before":758911,"value":758912},{"label":"reuse_artifact_sha256","path":["reuse_eight","artifact_sha256"],"before":"b103599c466e1df09c3695cd408298051c6f2d5bbaf92fcb0f86aaf01e286555","value":"b103599c466e1df09c3695cd408298051c6f2d5bbaf92fcb0f86aaf01e286555-changed"},{"label":"reuse_original_source_commit","path":["reuse_eight","original_source_commit"],"before":"782af1fa279ba440c4602e16261689fde9067378","value":"782af1fa279ba440c4602e16261689fde9067378-changed"},{"label":"reuse_original_run_id","path":["reuse_eight","original_run_id"],"before":52022688019,"value":52022688020},{"label":"reuse_original_job_id","path":["reuse_eight","original_job_id"],"before":160850461140,"value":160850461141},{"label":"reuse_original_actions","path":["reuse_eight","original_actions"],"before":32,"value":33},{"label":"reuse_original_mathematical_assertions","path":["reuse_eight","original_mathematical_assertions"],"before":19,"value":20},{"label":"reuse_original_definition_signatures","path":["reuse_eight","original_definition_signatures"],"before":2,"value":3},{"label":"reuse_original_definition_theorem_credit","path":["reuse_eight","original_definition_theorem_credit"],"before":0,"value":1},{"label":"reuse_accepted_original_context","path":["reuse_eight","accepted_original_context"],"before":331,"value":332},{"label":"reuse_fresh_actions","path":["reuse_eight","fresh_actions"],"before":12,"value":13},{"label":"reuse_fresh_mathematical_assertions","path":["reuse_eight","fresh_mathematical_assertions"],"before":15,"value":16},{"label":"reuse_completed_modules","path":["reuse_eight","completed_modules"],"before":["P196.Direct196Overflow.AZeroFoldedPredecessorExperiment","P196.Direct196Overflow.AZeroMinimalWidthExperiment","P196.Direct196Overflow.AZeroMinimalPrefixCarryProduct","P196.Direct196Overflow.AZeroTenRowCentreCounterpath","P196.Direct196Overflow.AZeroProductChoiceCompleteness","P196.Direct196Overflow.AZeroOlderRPrefixObstruction","P196.Direct196Overflow.AZeroOlderCentreCounterpath","P196.Direct196Overflow.AZeroOlderSPrefixStates"],"value":["P196.Direct196Overflow.AZeroMinimalWidthExperiment","P196.Direct196Overflow.AZeroMinimalPrefixCarryProduct","P196.Direct196Overflow.AZeroTenRowCentreCounterpath","P196.Direct196Overflow.AZeroProductChoiceCompleteness","P196.Direct196Overflow.AZeroOlderRPrefixObstruction","P196.Direct196Overflow.AZeroOlderCentreCounterpath","P196.Direct196Overflow.AZeroOlderSPrefixStates"]},{"label":"reuse_fresh_modules","path":["reuse_eight","fresh_modules"],"before":["P196.Direct196Overflow.BFiveMinimalGapParity","P196.Direct196Overflow.BGrowingWMinimalGap","P196.Direct196Overflow.BGrowingYEightObstruction"],"value":["P196.Direct196Overflow.BGrowingWMinimalGap","P196.Direct196Overflow.BGrowingYEightObstruction"]},{"label":"stage1_native_status","path":["retained_stage1","native_status"],"before":"FAILED_INCOMPLETE","value":"ISOLATED_ACCEPTANCE"},{"label":"stage1_objects_restored_for_finite_gate","path":["retained_stage1","objects_restored_for_finite_gate"],"before":0,"value":23},{"label":"stage1_original_actions_repeated","path":["retained_stage1","original_actions_repeated"],"before":0,"value":1},{"label":"finite8_native_status","path":["retained_finite8","native_status"],"before":"ISOLATED_ACCEPTANCE","value":"FAILED_INCOMPLETE"},{"label":"finite8_historical_prerequisite_tests","path":["retained_finite8","historical_prerequisite_tests"],"before":4716,"value":4717},{"label":"finite8_historical_prerequisites_repeated","path":["retained_finite8","historical_prerequisites_repeated"],"before":false,"value":true},{"label":"finite8_original_actions_repeated","path":["retained_finite8","original_actions_repeated"],"before":0,"value":1},{"label":"finite8_definition_theorem_credit","path":["retained_finite8","definition_theorem_credit"],"before":0,"value":2},{"label":"wrong_finite8_inputs","path":["input_modules","finite8"],"before":["P196.Direct196Overflow.AZeroFoldedPredecessorExperiment","P196.Direct196Overflow.AZeroMinimalWidthExperiment","P196.Direct196Overflow.AZeroMinimalPrefixCarryProduct","P196.Direct196Overflow.AZeroTenRowCentreCounterpath","P196.Direct196Overflow.AZeroProductChoiceCompleteness","P196.Direct196Overflow.AZeroOlderRPrefixObstruction","P196.Direct196Overflow.AZeroOlderCentreCounterpath","P196.Direct196Overflow.AZeroOlderSPrefixStates"],"value":["P196.Direct196Overflow.AZeroMinimalWidthExperiment","P196.Direct196Overflow.AZeroMinimalPrefixCarryProduct","P196.Direct196Overflow.AZeroTenRowCentreCounterpath","P196.Direct196Overflow.AZeroProductChoiceCompleteness","P196.Direct196Overflow.AZeroOlderRPrefixObstruction","P196.Direct196Overflow.AZeroOlderCentreCounterpath","P196.Direct196Overflow.AZeroOlderSPrefixStates"]},{"label":"target_0_source_sha256","path":["targets","P196.Direct196Overflow.BFiveMinimalGapParity","source_sha256"],"before":"f07a63e7087de7abfbe03373fbc62d0da30275770a6ef098d83c1a925d428bc0","value":"0000000000000000000000000000000000000000000000000000000000000000"},{"label":"target_0_audit_sha256","path":["targets","P196.Direct196Overflow.BFiveMinimalGapParity","audit_sha256"],"before":"6056737e9ee78ecd13c5d588e74c17a8eb259c54dd0d7516b5403e624cdbdc68","value":"0000000000000000000000000000000000000000000000000000000000000000"},{"label":"target_0_source_file","path":["targets","P196.Direct196Overflow.BFiveMinimalGapParity","source_file"],"before":"calculation/direct196_odd_overflow_5c8c/isolated/b_finite3_stage1/sources/BFiveMinimalGapParity.lean.txt","value":"unselected/source_file"},{"label":"target_0_audit_file","path":["targets","P196.Direct196Overflow.BFiveMinimalGapParity","audit_file"],"before":"calculation/direct196_odd_overflow_5c8c/isolated/b_finite3_stage1/audits/BFiveMinimalGapParity.lean.txt","value":"unselected/audit_file"},{"label":"target_0_source","path":["targets","P196.Direct196Overflow.BFiveMinimalGapParity","source"],"before":"sources/P196/Direct196Overflow/BFiveMinimalGapParity.lean","value":"unselected/source"},{"label":"target_0_object","path":["targets","P196.Direct196Overflow.BFiveMinimalGapParity","object"],"before":"lib/P196/Direct196Overflow/BFiveMinimalGapParity.olean","value":"unselected/object"},{"label":"target_0_imports","path":["targets","P196.Direct196Overflow.BFiveMinimalGapParity","imports"],"before":["P196.Direct196Overflow.AZeroProductChoiceCompleteness"],"value":["P196.Direct196Overflow.AZeroProductChoiceCompleteness","P196.UnselectedProof"]},{"label":"target_0_endpoints","path":["targets","P196.Direct196Overflow.BFiveMinimalGapParity","endpoints"],"before":["Direct196Overflow.BFiveMinimalGapParity.finite_start_included","Direct196Overflow.BFiveMinimalGapParity.finite_zero_parity_closed","Direct196Overflow.BFiveMinimalGapParity.finite_boundary_checks","Direct196Overflow.BFiveMinimalGapParity.zero_reach_parity","Direct196Overflow.BFiveMinimalGapParity.smallest_odd_centre_requires_even","Direct196Overflow.BFiveMinimalGapParity.smallest_even_centre_impossible"],"value":["Direct196Overflow.BFiveMinimalGapParity.finite_zero_parity_closed","Direct196Overflow.BFiveMinimalGapParity.finite_boundary_checks","Direct196Overflow.BFiveMinimalGapParity.zero_reach_parity","Direct196Overflow.BFiveMinimalGapParity.smallest_odd_centre_requires_even","Direct196Overflow.BFiveMinimalGapParity.smallest_even_centre_impossible"]},{"label":"target_0_new_endpoints","path":["targets","P196.Direct196Overflow.BFiveMinimalGapParity","new_endpoints"],"before":["Direct196Overflow.BFiveMinimalGapParity.finite_start_included","Direct196Overflow.BFiveMinimalGapParity.finite_zero_parity_closed","Direct196Overflow.BFiveMinimalGapParity.finite_boundary_checks","Direct196Overflow.BFiveMinimalGapParity.zero_reach_parity","Direct196Overflow.BFiveMinimalGapParity.smallest_odd_centre_requires_even","Direct196Overflow.BFiveMinimalGapParity.smallest_even_centre_impossible"],"value":[]},{"label":"target_0_definition_credit","path":["targets","P196.Direct196Overflow.BFiveMinimalGapParity","definition_endpoints"],"before":[],"value":["Direct196Overflow.BFiveMinimalGapParity.finite_start_included"]},{"label":"target_0_retained_credit","path":["targets","P196.Direct196Overflow.BFiveMinimalGapParity","retained_endpoints"],"before":[],"value":["Direct196Overflow.BFiveMinimalGapParity.finite_start_included"]},{"label":"target_0_role","path":["targets","P196.Direct196Overflow.BFiveMinimalGapParity","verification_role"],"before":"new_mathematical_target","value":"new_definition_support"},{"label":"target_1_source_sha256","path":["targets","P196.Direct196Overflow.BGrowingWMinimalGap","source_sha256"],"before":"f027ffc006abeab3081bc5bc6b27112b204a3a424e023f0d112d2564f7a7677b","value":"0000000000000000000000000000000000000000000000000000000000000000"},{"label":"target_1_audit_sha256","path":["targets","P196.Direct196Overflow.BGrowingWMinimalGap","audit_sha256"],"before":"93682ce999d4419afba5ed5544899fb96b16d3766437f29a5134bade3cb6d225","value":"0000000000000000000000000000000000000000000000000000000000000000"},{"label":"target_1_source_file","path":["targets","P196.Direct196Overflow.BGrowingWMinimalGap","source_file"],"before":"calculation/direct196_odd_overflow_5c8c/isolated/b_finite3_stage1/sources/BGrowingWMinimalGap.lean.txt","value":"unselected/source_file"},{"label":"target_1_audit_file","path":["targets","P196.Direct196Overflow.BGrowingWMinimalGap","audit_file"],"before":"calculation/direct196_odd_overflow_5c8c/isolated/b_finite3_stage1/audits/BGrowingWMinimalGap.lean.txt","value":"unselected/audit_file"},{"label":"target_1_source","path":["targets","P196.Direct196Overflow.BGrowingWMinimalGap","source"],"before":"sources/P196/Direct196Overflow/BGrowingWMinimalGap.lean","value":"unselected/source"},{"label":"target_1_object","path":["targets","P196.Direct196Overflow.BGrowingWMinimalGap","object"],"before":"lib/P196/Direct196Overflow/BGrowingWMinimalGap.olean","value":"unselected/object"},{"label":"target_1_imports","path":["targets","P196.Direct196Overflow.BGrowingWMinimalGap","imports"],"before":["P196.Direct196Overflow.BFiveMinimalGapParity"],"value":["P196.Direct196Overflow.BFiveMinimalGapParity","P196.UnselectedProof"]},{"label":"target_1_endpoints","path":["targets","P196.Direct196Overflow.BGrowingWMinimalGap","endpoints"],"before":["Direct196Overflow.BGrowingWMinimalGap.finite_centre_classification","Direct196Overflow.BGrowingWMinimalGap.growing_state_member","Direct196Overflow.BGrowingWMinimalGap.adjacent_growth_avoids_dangerous","Direct196Overflow.BGrowingWMinimalGap.smallest_odd_growing_impossible"],"value":["Direct196Overflow.BGrowingWMinimalGap.growing_state_member","Direct196Overflow.BGrowingWMinimalGap.adjacent_growth_avoids_dangerous","Direct196Overflow.BGrowingWMinimalGap.smallest_odd_growing_impossible"]},{"label":"target_1_new_endpoints","path":["targets","P196.Direct196Overflow.BGrowingWMinimalGap","new_endpoints"],"before":["Direct196Overflow.BGrowingWMinimalGap.finite_centre_classification","Direct196Overflow.BGrowingWMinimalGap.growing_state_member","Direct196Overflow.BGrowingWMinimalGap.adjacent_growth_avoids_dangerous","Direct196Overflow.BGrowingWMinimalGap.smallest_odd_growing_impossible"],"value":[]},{"label":"target_1_definition_credit","path":["targets","P196.Direct196Overflow.BGrowingWMinimalGap","definition_endpoints"],"before":[],"value":["Direct196Overflow.BGrowingWMinimalGap.finite_centre_classification"]},{"label":"target_1_retained_credit","path":["targets","P196.Direct196Overflow.BGrowingWMinimalGap","retained_endpoints"],"before":[],"value":["Direct196Overflow.BGrowingWMinimalGap.finite_centre_classification"]},{"label":"target_1_role","path":["targets","P196.Direct196Overflow.BGrowingWMinimalGap","verification_role"],"before":"new_mathematical_target","value":"new_definition_support"},{"label":"target_2_source_sha256","path":["targets","P196.Direct196Overflow.BGrowingYEightObstruction","source_sha256"],"before":"679eeb16dee50f466ea124fb776a5a37c02595fd3420c7d70c72bb2c39ba28a4","value":"0000000000000000000000000000000000000000000000000000000000000000"},{"label":"target_2_audit_sha256","path":["targets","P196.Direct196Overflow.BGrowingYEightObstruction","audit_sha256"],"before":"30bd7bb405eb1d139ae0703c653dd97e70422291709ce788476751f5c8f6760e","value":"0000000000000000000000000000000000000000000000000000000000000000"},{"label":"target_2_source_file","path":["targets","P196.Direct196Overflow.BGrowingYEightObstruction","source_file"],"before":"calculation/direct196_odd_overflow_5c8c/isolated/b_finite3_stage1/sources/BGrowingYEightObstruction.lean.txt","value":"unselected/source_file"},{"label":"target_2_audit_file","path":["targets","P196.Direct196Overflow.BGrowingYEightObstruction","audit_file"],"before":"calculation/direct196_odd_overflow_5c8c/isolated/b_finite3_stage1/audits/BGrowingYEightObstruction.lean.txt","value":"unselected/audit_file"},{"label":"target_2_source","path":["targets","P196.Direct196Overflow.BGrowingYEightObstruction","source"],"before":"sources/P196/Direct196Overflow/BGrowingYEightObstruction.lean","value":"unselected/source"},{"label":"target_2_object","path":["targets","P196.Direct196Overflow.BGrowingYEightObstruction","object"],"before":"lib/P196/Direct196Overflow/BGrowingYEightObstruction.olean","value":"unselected/object"},{"label":"target_2_imports","path":["targets","P196.Direct196Overflow.BGrowingYEightObstruction","imports"],"before":["P196.Direct196Overflow.BFiveMinimalGapParity"],"value":["P196.Direct196Overflow.BFiveMinimalGapParity","P196.UnselectedProof"]},{"label":"target_2_endpoints","path":["targets","P196.Direct196Overflow.BGrowingYEightObstruction","endpoints"],"before":["Direct196Overflow.BGrowingYEightObstruction.ten_column_prefix_empty","Direct196Overflow.BGrowingYEightObstruction.short_minimal_centres_rejected","Direct196Overflow.BGrowingYEightObstruction.literal_product_prefix_member","Direct196Overflow.BGrowingYEightObstruction.long_zero_prefix_empty","Direct196Overflow.BGrowingYEightObstruction.minimal_gap_growing_y_impossible"],"value":["Direct196Overflow.BGrowingYEightObstruction.short_minimal_centres_rejected","Direct196Overflow.BGrowingYEightObstruction.literal_product_prefix_member","Direct196Overflow.BGrowingYEightObstruction.long_zero_prefix_empty","Direct196Overflow.BGrowingYEightObstruction.minimal_gap_growing_y_impossible"]},{"label":"target_2_new_endpoints","path":["targets","P196.Direct196Overflow.BGrowingYEightObstruction","new_endpoints"],"before":["Direct196Overflow.BGrowingYEightObstruction.ten_column_prefix_empty","Direct196Overflow.BGrowingYEightObstruction.short_minimal_centres_rejected","Direct196Overflow.BGrowingYEightObstruction.literal_product_prefix_member","Direct196Overflow.BGrowingYEightObstruction.long_zero_prefix_empty","Direct196Overflow.BGrowingYEightObstruction.minimal_gap_growing_y_impossible"],"value":[]},{"label":"target_2_definition_credit","path":["targets","P196.Direct196Overflow.BGrowingYEightObstruction","definition_endpoints"],"before":[],"value":["Direct196Overflow.BGrowingYEightObstruction.ten_column_prefix_empty"]},{"label":"target_2_retained_credit","path":["targets","P196.Direct196Overflow.BGrowingYEightObstruction","retained_endpoints"],"before":[],"value":["Direct196Overflow.BGrowingYEightObstruction.ten_column_prefix_empty"]},{"label":"target_2_role","path":["targets","P196.Direct196Overflow.BGrowingYEightObstruction","verification_role"],"before":"new_mathematical_target","value":"new_definition_support"}]''')
ADMISSION_CASES = json.loads(r'''[{"label":"retired_branch","env":{"GITHUB_REF_NAME":"research/direct196-a-suffix-outputs5-5c8c105226cc"}},{"label":"unrelated_branch","env":{"GITHUB_REF_NAME":"ci/unrelated"}},{"label":"second_attempt","env":{"GITHUB_RUN_ATTEMPT":"2"}},{"label":"wrong_repository","env":{"GITHUB_REPOSITORY":"other/repository"}},{"label":"wrong_policy","env":{"PINS_SHA256":"0000000000000000000000000000000000000000000000000000000000000000"}},{"label":"wrong_checkout","env":{"GITHUB_SHA":"0000000000000000000000000000000000000000"}},{"label":"prior_finite8_branch","env":{"GITHUB_REF_NAME":"ci/direct196-finite8-resume4-ddb6bfdc-5c8c105226cc"}}]''')
ENTRY_CASES = json.loads(r'''[{"label":"retired_branch","env":{"GITHUB_REF_NAME":"research/direct196-a-suffix-outputs5-5c8c105226cc"}},{"label":"second_attempt","env":{"GITHUB_RUN_ATTEMPT":"2"}},{"label":"wrong_policy","env":{"CURRENT_PINS_SHA256":"0000000000000000000000000000000000000000000000000000000000000000"}},{"label":"wrong_checkout","env":{"GITHUB_SHA":"0000000000000000000000000000000000000000"}},{"label":"prior_finite8_branch","env":{"GITHUB_REF_NAME":"ci/direct196-finite8-resume4-ddb6bfdc-5c8c105226cc"}}]''')

class IntakeBoundaryReached(Exception):
    pass

class BFiniteThreeControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root = Path.cwd().resolve()
        cls.policy_path = cls.root / CONTROL / "policy.json"
        cls.raw = cls.policy_path.read_bytes()
        cls.policy_sha = hashlib.sha256(cls.raw).hexdigest()
        if cls.policy_sha != os.environ["PINS_SHA256"]:
            raise AssertionError("actual finite policy hash")
        cls.policy = json.loads(cls.raw)
        def load(path,label):
            if hashlib.sha256((cls.root/path).read_bytes()).hexdigest() != cls.policy["program_sha256"][path]:
                raise AssertionError("pinned test import: "+path)
            spec = importlib.util.spec_from_file_location(label,cls.root/path)
            module = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(module)
            return module
        cls.common = load(CONTROL+"/common.py","finite8_common_test")
        cls.prepare = load(CONTROL+"/prepare.py","finite8_prepare_test")
        cls.entry = load(CONTROL+"/prepare_original314.py","finite8_original_entry_test")
        cls.utility = load(cls.policy["utility_path"],"finite8_unchanged_action_utility")
        cls.original_policy = cls.common.old_policy(cls.root)
        cls.original_raw = (cls.root/cls.common.OLD_POLICY).read_bytes()

    def verified(self,policy=None,env=None):
        with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as directory:
            with mock.patch.dict(os.environ,env or {},clear=False):
                return self.common.verify(self.root,Path(directory),self.policy_path,
                                          self.policy if policy is None else policy)

    def original_entry_boundary(self,env=None,accepted=True):
        values={"PINS_SHA256":self.common.OLD_POLICY_SHA,
                "CURRENT_PINS_SHA256":self.policy_sha}
        values.update(env or {})
        with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as directory:
            with mock.patch.dict(os.environ,values,clear=False):
                with mock.patch.object(self.entry,"inspect_inputs",
                                       side_effect=IntakeBoundaryReached) as boundary:
                    expected = IntakeBoundaryReached if accepted else ValueError
                    with self.assertRaises(expected):
                        self.entry.prepare(self.root,Path(directory),
                                           self.original_policy,self.original_raw)
                    self.assertEqual(boundary.call_count,1 if accepted else 0)

    @contextlib.contextmanager
    def graph_fixture(self):
        with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as directory:
            root=Path(directory)
            out=root/"isolated"
            (out/"payload/sources").mkdir(parents=True)
            policy=copy.deepcopy(self.policy)
            imported=json.loads((self.root/policy["imports_file"]).read_bytes())
            names=[n for group in policy["input_modules"].values() for n in group]
            bindings={n:{"source":"sources/"+n.replace(".","/")+".lean",
                         "imports":list(imported[n])} for n in names}
            expected=copy.deepcopy(imported)
            policy["imports_file"]="fixture-imports.json"
            def write_source(name,deps):
                binding=policy["targets"].get(name,bindings.get(name))
                binding["imports"]=list(deps)
                raw=("-- Explicit synthetic graph fixture; no Lean execution.\n"+
                     "".join("import "+d+"\n" for d in deps)).encode()
                path=out/"payload"/binding["source"]
                path.parent.mkdir(parents=True,exist_ok=True)
                path.write_bytes(raw)
                binding["source_sha256"]=hashlib.sha256(raw).hexdigest()
                expected[name]=list(deps)
            def write_expected():
                raw=(json.dumps(expected,sort_keys=True)+"\n").encode()
                (root/policy["imports_file"]).write_bytes(raw)
                policy["imports_sha256"]=hashlib.sha256(raw).hexdigest()
            for name in list(bindings)+policy["target_order"]:
                write_source(name,imported[name])
            write_expected()
            def real_parser(ignored,path,wanted,label):
                self.assertEqual(path,"tools/lean_source.py")
                return self.common.load(self.root,path,wanted,label)
            common=types.SimpleNamespace(load=real_parser,jread=self.common.jread,
                                         pinned=self.common.pinned)
            yield types.SimpleNamespace(root=root,out=out,policy=policy,bindings=bindings,
                expected=expected,write_source=write_source,write_expected=write_expected,
                common=common)

    def graph(self,g):
        return self.prepare.parse_closure(g.root,g.out,g.policy,g.bindings,g.common)

    def test_real_checkout_and_reserved_admission(self):
        self.assertEqual(self.verified(),self.original_policy)

    def test_original314_actual_admission_stops_at_mocked_intake(self):
        self.original_entry_boundary()

    def test_retained_program_pin_cannot_change(self):
        p=copy.deepcopy(self.policy)
        name=RETAINED_CONTROL+"/prepare_original314_resume22.py"
        self.assertIn(name,p["program_sha256"])
        p["program_sha256"][name]="0"*64
        with self.assertRaises(ValueError):
            self.common.retained_controls(self.root,p)

    def test_retained_source_pin_map_cannot_change(self):
        p=copy.deepcopy(self.policy)
        name=self.common.RETAINED_STAGE1["policy_file"]
        self.assertIn(name,p["preserved_file_sha256"])
        p["preserved_file_sha256"][name]="0"*64
        with self.assertRaises(ValueError):
            self.common.retained_controls(self.root,p)

    def test_accepted_selection_order_cannot_change(self):
        p=copy.deepcopy(self.policy)
        group=p["input_modules"]["original314"]
        group[0],group[1]=group[1],group[0]
        self.common.scope(p)
        with self.assertRaises(ValueError):
            self.common.retained_controls(self.root,p)

    def test_all_retained_fixture_pins_and_counts(self):
        self.assertEqual(len(OLD_FIXTURES),23)
        self.assertEqual(sum(x["test_count"] for x in OLD_FIXTURES),4332)
        for item in OLD_FIXTURES:
            self.assertEqual(self.policy["program_sha256"][item["path"]],item["sha256"])
            self.assertEqual(self.common.digest(self.root/item["path"]),item["sha256"])

    def test_retained_workflows_are_genuine_fixture_context(self):
        r=self.common.RETAINED_STAGE1
        text=(self.root/r["native_workflow_file"]).read_text()
        self.assertEqual(self.common.digest(self.root/r["native_workflow_file"]),r["native_workflow_sha256"])
        for token in ("CURRENT_PINS_SHA256","prepare_original314_resume22.py",
                      "prepare_resume22.py","resume_twenty_two.py","test_temporary_ci.py"):
            self.assertIn(token,text)
        self.assertIn("branches: [ci/direct196-resume22-3f9d98b3-5c8c105226cc]",text)
        self.assertNotIn(self.policy["branch"],text)
        output=(self.root/r["output_workflow_file"]).read_text()
        self.assertEqual(self.common.digest(self.root/r["output_workflow_file"]),r["output_workflow_sha256"])
        self.assertIn("workflow_dispatch",output)
        self.assertNotIn("  push:",output)

    def test_finite_workflow_runs_all_real_retained_commands(self):
        text=(self.root/WORKFLOW).read_text()
        pattern=r"^\s+PINS_SHA256=([0-9a-f]{64}) CONTROL=(\S+) python3 -B (\S+)$"
        found=re.findall(pattern,text,re.M)
        self.assertEqual([x[2] for x in found],[x["path"] for x in OLD_FIXTURES])
        self.assertTrue(all(x[0]==self.common.RETAINED_STAGE1["policy_sha256"] and
                            x[1]==RETAINED_CONTROL for x in found))
        self.assertEqual(text.count('python3 -B "$CONTROL/test_b_finite3.py"'),1)
        self.assertIn("branches: ["+self.policy["branch"]+"]",text)
        self.assertEqual(re.findall(r"^\s+group:\s*(.+)$",text,re.M),
                         ["direct196-a-post17-isolated1-5c8c105226cc"])
        self.assertIn("  cancel-in-progress: false",text)

    def test_all_selected_sources_and_complete_audits_are_exact(self):
        total=0
        for name in self.policy["target_order"]:
            binding=self.policy["targets"][name]
            source=(self.root/binding["source_file"]).read_bytes()
            audit=(self.root/binding["audit_file"]).read_bytes()
            self.assertEqual(hashlib.sha256(source).hexdigest(),binding["source_sha256"])
            self.assertEqual(hashlib.sha256(audit).hexdigest(),binding["audit_sha256"])
            endpoints=re.findall(r"^#print axioms\s+([A-Za-z0-9_.]+)\s*$",audit.decode(),re.M)
            namespace=name.removeprefix("P196.")
            if name=="P196.Direct196Overflow.BFiveMinimalGapParity":
                self.assertIn("\nnamespace "+namespace+"\n",audit.decode())
                self.assertIn("\nend "+namespace+"\n",audit.decode())
                self.assertTrue(all("." not in endpoint for endpoint in endpoints))
                endpoints=[namespace+"."+endpoint for endpoint in endpoints]
            elif name=="P196.Direct196Overflow.BGrowingWMinimalGap":
                self.assertIn("\nopen "+namespace+"\n",audit.decode())
                self.assertTrue(all("." not in endpoint for endpoint in endpoints))
                endpoints=[namespace+"."+endpoint for endpoint in endpoints]
            else:
                self.assertEqual(name,"P196.Direct196Overflow.BGrowingYEightObstruction")
                self.assertTrue(all(endpoint.startswith(namespace+".") for endpoint in endpoints))
            self.assertEqual(endpoints,binding["endpoints"])
            self.assertEqual(binding["new_endpoints"],endpoints)
            self.assertEqual(binding["definition_endpoints"],[])
            self.assertEqual(binding["retained_endpoints"],[])
            self.assertIn("import "+name,audit.decode())
            total+=len(endpoints)
        self.assertEqual(total,15)
        last=self.policy["targets"][self.policy["target_order"][-1]]
        for path in (last["source_file"],last["audit_file"]):
            text=(self.root/path).read_text()
            self.assertIn("set_option maxHeartbeats 10000000",text)
            self.assertIn("set_option maxRecDepth 100000",text)

    def test_unchanged_axiom_auditor_accepts_exact_selected_endpoint_names(self):
        endpoints=[e for n in self.policy["target_order"] for e in self.policy["targets"][n]["endpoints"]]
        text="\n".join("'"+e+"' does not depend on any axioms" for e in endpoints)
        self.assertEqual(self.utility.audit_axioms(text,endpoints),{e:[] for e in endpoints})

    def test_missing_expected_audit_name_rejected(self):
        endpoints=self.policy["targets"][self.policy["target_order"][0]]["endpoints"]
        text="\n".join("'"+e+"' does not depend on any axioms" for e in endpoints[:-1])
        with self.assertRaises(AssertionError):
            self.utility.audit_axioms(text,endpoints)

    def test_custom_audit_axiom_rejected(self):
        endpoints=self.policy["targets"][self.policy["target_order"][0]]["endpoints"]
        text="\n".join("'"+e+"' depends on axioms: [unapproved]" for e in endpoints)
        with self.assertRaises(AssertionError):
            self.utility.audit_axioms(text,endpoints)

    def test_prior_finite8_context_is_retained_as_history(self):
        finite=self.common.RETAINED_FINITE8
        self.assertEqual(self.common.digest(self.root/finite["policy_file"]),finite["policy_sha256"])
        self.assertEqual(self.common.digest(self.root/finite["native_workflow_file"]),
                         finite["native_workflow_sha256"])
        prior=(self.root/finite["native_workflow_file"]).read_text()
        self.assertIn("workflow_dispatch",prior)
        self.assertNotIn("  push:",prior)
        self.assertEqual(finite["historical_prerequisite_tests"],4716)
        self.assertIs(finite["historical_prerequisites_repeated"],False)
        current=(self.root/WORKFLOW).read_text()
        self.assertNotIn('python3 -B "$CONTROL/test_finite8.py"',current)
        self.assertNotIn('python3 -B "$CONTROL/test_resume_four.py"',current)
        self.assertEqual(current.count('python3 -B "$CONTROL/test_original_eight.py"'),1)

    def test_complete334_graph_including_all_original_context(self):
        with self.graph_fixture() as g:
            parsed=self.graph(g)
            self.assertEqual(parsed,g.expected)
            self.assertEqual(len(parsed),334)
            self.assertEqual(len(g.bindings),331)

    def test_original_context_cannot_depend_on_new_target(self):
        with self.graph_fixture() as g:
            name=next(iter(g.bindings))
            g.write_source(name,[g.policy["target_order"][0]])
            g.write_expected()
            with self.assertRaisesRegex(ValueError,"original331 context is import-closed"):
                self.graph(g)

    def test_source_graph_cycle_rejected(self):
        with self.graph_fixture() as g:
            name=next(iter(g.bindings))
            g.write_source(name,[name])
            g.write_expected()
            with self.assertRaisesRegex(ValueError,"acyclic"):
                self.graph(g)

    def test_forward_new_dependency_rejected(self):
        with self.graph_fixture() as g:
            order=g.policy["target_order"]
            g.write_source(order[1],g.policy["targets"][order[1]]["imports"]+[order[2]])
            g.write_expected()
            with self.assertRaisesRegex(ValueError,"strict dependency order"):
                self.graph(g)

    def test_source_graph_hash_mismatch_rejected(self):
        with self.graph_fixture() as g:
            b=g.policy["targets"][g.policy["target_order"][0]]
            b["source_sha256"]="0"*64
            with self.assertRaisesRegex(ValueError,"source-matched"):
                self.graph(g)

    def test_source_import_record_mismatch_rejected(self):
        with self.graph_fixture() as g:
            b=g.policy["targets"][g.policy["target_order"][-1]]
            b["imports"]=[]
            with self.assertRaisesRegex(ValueError,"exact declared direct imports"):
                self.graph(g)

    def test_preserved_import_map_mismatch_rejected(self):
        with self.graph_fixture() as g:
            g.expected[g.policy["target_order"][-1]]=[]
            g.write_expected()
            with self.assertRaisesRegex(ValueError,"complete import map"):
                self.graph(g)

    def test_graph_cardinality_rejects_extra_context(self):
        with self.graph_fixture() as g:
            name="P196.SyntheticExtraContext"
            g.bindings[name]={"source":"sources/P196/SyntheticExtraContext.lean","imports":[]}
            g.write_source(name,[])
            g.write_expected()
            with self.assertRaisesRegex(ValueError,"complete331"):
                self.graph(g)

def install_mutation(case):
    def test(self):
        p=copy.deepcopy(self.policy)
        target=p
        for key in case["path"][:-1]:
            self.assertIn(key,target)
            target=target[key]
        leaf=case["path"][-1]
        self.assertIn(leaf,target)
        self.assertNotEqual(json.dumps(target[leaf],sort_keys=True),
                            json.dumps(case["value"],sort_keys=True))
        target[leaf]=copy.deepcopy(case["value"])
        with self.assertRaises(ValueError):
            self.common.scope(p)
    return test

def install_admission(case):
    def test(self):
        with self.assertRaises(ValueError):
            self.verified(env=case["env"])
    return test

def install_entry(case):
    def test(self):
        self.original_entry_boundary(case["env"],False)
    return test

for case in MUTATIONS:
    setattr(BFiniteThreeControls,"test_scope_rejects_"+case["label"],install_mutation(case))
for case in ADMISSION_CASES:
    setattr(BFiniteThreeControls,"test_admission_rejects_"+case["label"],install_admission(case))
for case in ENTRY_CASES:
    setattr(BFiniteThreeControls,"test_original_entry_rejects_"+case["label"],install_entry(case))

if __name__ == "__main__":
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(BFiniteThreeControls)
    if suite.countTestCases() != 126:
        raise AssertionError("complete b_finite3 prerequisite declaration count")
    result=unittest.TextTestRunner(verbosity=1).run(suite)
    raise SystemExit(0 if result.wasSuccessful() else 1)
