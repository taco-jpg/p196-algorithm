#!/usr/bin/env python3
"""A finite read-only ledger batch: established owner, literal A block, owner tail.

The input is the actual successful current1281 append. This program never calls
registration or the original four-M composer, fetches a network object, changes
the checkout, creates a Git object, publishes a ref, or executes native proofs.
A separate reviewed wrapper supplies fully hydrated immutable Git objects and
genuine Root DATA. All future DATA, owner tables, and final input selection are
mandatory; a source template with null slots cannot execute.
"""
from pathlib import Path
import argparse
import copy
import hashlib
import importlib.util
import json
import os
import signal
import stat
import sys
import types

SCHEMA = "p196.remaining-ledger-batch.v1"
LANGUAGE = "docs/audit/documentation_language_exceptions.json"
MANIFEST = "docs/history/physical_migration.json"
PRESERVED = "accepted_post14d_integration"
OLD_METADATA_KEY = "accepted_exact_metadata_owner_composition"
FILE_CAP = 201326592
TOTAL_CAP = 805306368
PUBLICATION_BLOB_CAP = 100663296
PROVENANCE_CONTEXT_CAP = 131072
INPUT_MANIFEST_BOUND = 93941799
ROW_CAP = 131072
INVENTORY_CAP = 100000
LIMITS = {"address_space_bytes":4294967296,"cpu_seconds":600,"wall_seconds":900,
          "file_bytes":201326592,"total_output_bytes":805306368,"output_files":9,
          "git_seconds":45,"git_tree_bytes":33554432}
ALIAS_KEYS = ("retained_predecessor_aliases","within_attachment_aliases",
              "inline_originals","opaque_content_aliases")
COLLECTIONS = ("moves","edits","new_files")
OUTPUTS = {"input.manifest.json","batched.manifest.json","batch.patches.json",
           "row-accounting.json","tree-proof.json","source-pairs.jsonl",
           "candidate-plan.json","batch-report.json","terminal.json"}
OBSERVATIONS = {"execution.json","Root-controls.json","candidate.json","candidate-commit.raw",
                "append-phase.json","append-stdout.txt","append-stderr.txt"}
for _suite in ("append","wrapper"):
    OBSERVATIONS.update({_suite+"-cases.json",_suite+"-cases-phase.json",
                         _suite+"-cases-stdout.txt",_suite+"-cases-stderr.txt"})
STATE = {"stage":"start","outputs":{},"genuine_input_authenticated":False}
CONFIG = json.loads("{\"libraries\":{\"append_accepted_ledger.py\":{\"bytes\":43045,\"sha256\":\"efa9d82b65312c437a71c06a4b3d932d0a9183074c3457965530c01b7e2ac321\",\"git_blob\":\"6e3fdb3f2a1ee1879db56a8ef9f1a1394b6b6949\"},\"compose_metadata_owners.py\":{\"bytes\":50953,\"sha256\":\"b24c32febc7c6a0e9287e2f858c160db2ed940d9bc1af747dc728b8f7205abd4\",\"git_blob\":\"a8321bd112a7336c59ccef10ee405f2daf864141\"},\"append_metadata_input.py\":{\"bytes\":117180,\"sha256\":\"73205a898e04bc88a7a9c83e7be2e35c35f899c55262153a85f7e8001f2c387a\",\"git_blob\":\"0ab675d1866a86b8438aa09bb9fd3612eaeb0ff7\"},\"restore_metadata_custody.py\":{\"bytes\":14042,\"sha256\":\"dd7450f381e576b922ceb25d964edf0f09ab213d83c26fece491b38d7ff3e393\",\"git_blob\":\"bb10cdf3d0faea563ec49a5043917fa13a1c4d28\"},\"integrate_post14d.py\":{\"bytes\":39434,\"sha256\":\"7b4cb9238f281c644059b891e69ab4d8409a0a71631d6868f989d61ee5f21590\",\"git_blob\":\"361213ef7e94d79133d5d69d871386477c1135b8\"},\"repair_physical_ledger.py\":{\"bytes\":41370,\"sha256\":\"f028dd1f555cd2f43bc8ecc9f333cdaf7491823b61e000125f3761edb50fe4bc\",\"git_blob\":\"0418c21fcee6b6d5909ae4c807c8e2c9819ea919\"},\"physical_migration.py\":{\"bytes\":18001,\"sha256\":\"a154415cb5a9f024c39d5958f7a5fc900eabafb36416daa16e8874cb49a68ece\",\"git_blob\":\"a4087535605e2566318d0efec5c68f14705d8e4e\"}},\"producer\":{\"SOURCE\":{\"bytes\":1681684,\"sha256\":\"719647cb4e7849b6a6155d6e1ad8060753c954250c450fc77ba4fdfa03841ad3\",\"git_blob\":\"538bb9a91d2849e790436aa272475716e0658691\"},\"Root_SOURCE\":{\"bytes\":3975,\"sha256\":\"41b2ddb493b4fc09474adb62882edaf201d24e5d23129844602db9e0f1b7c522\",\"git_blob\":\"df126b5918b3e3e516f039933e5b600b10f17e23\"},\"Root_INPUT\":{\"bytes\":4856,\"sha256\":\"8032c02fe0c37c4cfca7f1e402dbca96e9974e6089f2bad562bded269e01c70c\",\"git_blob\":\"941ac7b04203c027a7e903a797964b5d8dc22f1f\"},\"program\":{\"bytes\":117180,\"sha256\":\"73205a898e04bc88a7a9c83e7be2e35c35f899c55262153a85f7e8001f2c387a\",\"git_blob\":\"0ab675d1866a86b8438aa09bb9fd3612eaeb0ff7\"},\"table\":{\"bytes\":4196640,\"sha256\":\"fd75d3846b4b6bb44d0a7a9fe430357d31d26256601fdbdc99d3fd9df0e79bf4\",\"git_blob\":\"7e6ed2bbc71dac6b5bcae0ac5a1209dc047bc9bd\"},\"profile\":{\"bytes\":12400,\"sha256\":\"a78877f50c4c3b7369c2036a47b96715debdb8cdaa898ccd43c57683399f1d93\",\"git_blob\":\"08546cb59312b062e38b895c1c4a44d583790098\"},\"source_target\":{\"commit\":\"899eaf6c62d7d6707dcbf5a02cdbfd716d279025\",\"tree\":\"8c9c9076431cf141d327e462e9dbe15c3ccb6d9a\"},\"required_actual_cases\":{\"append\":52,\"wrapper\":30,\"guard\":12,\"total\":94},\"current_spec\":{\"bytes\":42196,\"sha256\":\"c5fdb2cc763c5355805c96739a554a36c3b84720d1a24d78c948681f944cdc0f\",\"git_blob\":\"864024dc12c3a7b1f014597ce006236f1d106805\"},\"current_controller\":{\"bytes\":109345,\"sha256\":\"3f1480d844c6555590c56ecb241a56632ec78e421395edff7ecb729ebc888f0a\",\"git_blob\":\"ecc99e320569fe75668388bec1a070d64d2db16d\"},\"bundle_files\":{\"append_metadata_input.py\":{\"bytes\":117180,\"sha256\":\"73205a898e04bc88a7a9c83e7be2e35c35f899c55262153a85f7e8001f2c387a\",\"git_blob\":\"0ab675d1866a86b8438aa09bb9fd3612eaeb0ff7\"},\"restore_metadata_custody.py\":{\"bytes\":14042,\"sha256\":\"dd7450f381e576b922ceb25d964edf0f09ab213d83c26fece491b38d7ff3e393\",\"git_blob\":\"bb10cdf3d0faea563ec49a5043917fa13a1c4d28\"},\"test_metadata_input.py\":{\"bytes\":27317,\"sha256\":\"7150dfcde3ec9de49f846e6bf3747d06034b6a7fcd364785dbb5906ee0cfbb55\",\"git_blob\":\"4ebabc86bec8e85ffc74764c54ada1da3cd7aca5\"},\"append_accepted_ledger.py\":{\"bytes\":43045,\"sha256\":\"efa9d82b65312c437a71c06a4b3d932d0a9183074c3457965530c01b7e2ac321\",\"git_blob\":\"6e3fdb3f2a1ee1879db56a8ef9f1a1394b6b6949\"},\"test_append_accepted_ledger.py\":{\"bytes\":25248,\"sha256\":\"7d7d9728624c2396e27cc46227dc914222093a840ad2d7ee130639ffa6bc101c\",\"git_blob\":\"233ea6fb64e9d11225edb062300f967bedbee13e\"},\"compose_metadata_owners.py\":{\"bytes\":50953,\"sha256\":\"b24c32febc7c6a0e9287e2f858c160db2ed940d9bc1af747dc728b8f7205abd4\",\"git_blob\":\"a8321bd112a7336c59ccef10ee405f2daf864141\"},\"test_compose_metadata_owners.py\":{\"bytes\":27356,\"sha256\":\"79d0c6ac2361691444a17f671b1091c25e930076bfe364d65c09c75b59793ee8\",\"git_blob\":\"33418364c01e29d45d0d341cfed7df280cd88fb0\"},\"register_exact_metadata.py\":{\"bytes\":16076,\"sha256\":\"3a9524bede7dad027d96bafdb22bcf5d423d7238ff5590a96e2d3183eb5933c3\",\"git_blob\":\"81d7018d7811329fd62575ad1340130c914a3e8a\"},\"inspect_metadata_owner.py\":{\"bytes\":20507,\"sha256\":\"8dad3e701f32d0e661baf120aba7ab97093938f6c01d97441767cecd75b9af78\",\"git_blob\":\"3bfed4a4433744b0d3c1932b5896feab02e07e3d\"},\"integrate_post14d.py\":{\"bytes\":39434,\"sha256\":\"7b4cb9238f281c644059b891e69ab4d8409a0a71631d6868f989d61ee5f21590\",\"git_blob\":\"361213ef7e94d79133d5d69d871386477c1135b8\"},\"repair_physical_ledger.py\":{\"bytes\":41370,\"sha256\":\"f028dd1f555cd2f43bc8ecc9f333cdaf7491823b61e000125f3761edb50fe4bc\",\"git_blob\":\"0418c21fcee6b6d5909ae4c807c8e2c9819ea919\"},\"physical_migration.py\":{\"bytes\":18001,\"sha256\":\"a154415cb5a9f024c39d5958f7a5fc900eabafb36416daa16e8874cb49a68ece\",\"git_blob\":\"a4087535605e2566318d0efec5c68f14705d8e4e\"},\"source-contract.json\":{\"bytes\":11861,\"sha256\":\"afc81c8522eeb1f0c95df91d24c5e07de9ce91b64809c8c237f3b6556c6d4094\",\"git_blob\":\"9a60b923c34cd98346699fb60f8e477204342143\"},\"metadata-input-contract.json\":{\"bytes\":8782,\"sha256\":\"03b56f84ece9649e5be13d3f6aa5f364fa4d79e45bb65e9aedb82df31c4c0104\",\"git_blob\":\"5d7e49d556844ca819b4e77229f316631e60648c\"},\"metadata-current95-fixtures.json\":{\"bytes\":1756080,\"sha256\":\"ed9cb2441d595ce88dca7a5af09df2320e781d6dd5234642e2541fc1649d0506\",\"git_blob\":\"2bde4a48f7094156a3785ca1de3b96459f789e4d\"},\"profiles/metadata-input-1281.json\":{\"bytes\":12400,\"sha256\":\"a78877f50c4c3b7369c2036a47b96715debdb8cdaa898ccd43c57683399f1d93\",\"git_blob\":\"08546cb59312b062e38b895c1c4a44d583790098\"},\"tables/metadata-input-1281.json\":{\"bytes\":4196640,\"sha256\":\"fd75d3846b4b6bb44d0a7a9fe430357d31d26256601fdbdc99d3fd9df0e79bf4\",\"git_blob\":\"7e6ed2bbc71dac6b5bcae0ac5a1209dc047bc9bd\"},\"metadata-selection.json\":{\"bytes\":1191351,\"sha256\":\"88239804926c5ae3dae790dfbddca578fca54095b946b39d0e26196f76479a0e\",\"git_blob\":\"a376794c138376aed05964c0175782254aef689c\"},\"metadata-input/selection.json\":{\"bytes\":1191351,\"sha256\":\"88239804926c5ae3dae790dfbddca578fca54095b946b39d0e26196f76479a0e\",\"git_blob\":\"a376794c138376aed05964c0175782254aef689c\"},\"metadata-input/Root-source-adoption.json\":{\"bytes\":12026,\"sha256\":\"14b1bdd324843f1222d83fea30d04b1bfde993c8506f3133d37bb127255258fd\",\"git_blob\":\"ba1c1fe548d02f55fb5adb310b3c7f243e1d41c0\"},\"metadata-input/current95-SOURCE.json\":{\"bytes\":1410324,\"sha256\":\"738dc064758982a1c734dfdc1037b1adefb2b48e900fae9899b92bbcadb55c6f\",\"git_blob\":\"42f1d83c00793d3a44f92c7f55a99131901bf822\"},\"metadata-input/Root-current95-SOURCE.json\":{\"bytes\":5333,\"sha256\":\"b4634156e8520ce5489b5e9399f781112d24d73b4de39fe9ae8dafc361efe68c\",\"git_blob\":\"daeed082b3230e198be780ba2d5e20ad239bad57\"},\"metadata-input/original-DATA.json\":{\"bytes\":8329,\"sha256\":\"aae18198702014563c4ccae686384f5229dc45118b54cbecf61a3ce9de5be352\",\"git_blob\":\"5842688cdf279514f3e40929baadfb396b16adce\"},\"metadata-input/Root-current95-DATA.json\":{\"bytes\":44714,\"sha256\":\"03570de66b981561cdb1a6df1bd0cf7a28f5f5850a3ec14a9bf59ace236a6abc\",\"git_blob\":\"f0ba7889a37ec6b4ccc9089da20985ad355e73fc\"},\"adoptions/first-hit170-terminal59-reconciliation.json\":{\"bytes\":7412,\"sha256\":\"8f094d6e0066b1bfd6801e0120a12fa25398e24472d410b9a1c1ab6409a487b1\",\"git_blob\":\"cc0705f85beaaefd010ac0ea82ac7510e7dd6a37\"},\"post14d-spec.json\":{\"bytes\":9245,\"sha256\":\"23a1a059a04f1194b470ac78becd3ed3242fdd03f9eff5422d641554304008de\",\"git_blob\":\"aaeae6a24c8d48a358fdf425ced23ec28569f884\"},\"preservation_changes.json\":{\"bytes\":419209,\"sha256\":\"bef322ddddc675c5d1d2f85be7c2830277e00b8b510d9512f9454cddba2b033f\",\"git_blob\":\"56a962810b4db7ed6c6a64365341741a304d6e25\"},\"adoptions/accepted-main-intake-1451.json\":{\"bytes\":1653,\"sha256\":\"e1c24341f7016d49d740da23841deef8e7730a8f8fdc111d824866bbc176ad64\",\"git_blob\":\"dd8cd45196e975de191cfabc35a86624f82aa9af\"},\"adoptions/accepted-main-intake-2620.json\":{\"bytes\":2074,\"sha256\":\"b7a2725a5ad416e4a98f63a631232ec7ae8750b79d4e73ce5182fb5619eb6660\",\"git_blob\":\"a094c7ffbee37f197c001dca51e8624279972619\"},\"adoptions/detached-cp268-preservation.json\":{\"bytes\":2573,\"sha256\":\"5dfb6e8532bbc28018db6fbfbf6aa90660399f1e9ebfe184679e187e47f3e936\",\"git_blob\":\"e09e3793db2ebd887b65c7726d2454e0c3934782\"},\"adoptions/first-hit153-terminal56-preservation.json\":{\"bytes\":2999,\"sha256\":\"becea3d90a81171d219fe66800e15f1a17917a6a0b0af61768fca25913bb4b30\",\"git_blob\":\"0376cfea3fdf9b633ad5ce64fdd586a8bcfc96ff\"},\"adoptions/production-input-producer.json\":{\"bytes\":2038,\"sha256\":\"2f95d7420c3c5caf37fdfb39aba9eb316834ac4d51edfd3307cd50e837fee5b9\",\"git_blob\":\"d6c21b2e226aea438e192c7da2bb5a3e3c58ccd9\"},\"profiles/4073.json\":{\"bytes\":7318,\"sha256\":\"56c13d1db5551c6871cbbc3afc78eff3034147779bab598a417a5c23723aed20\",\"git_blob\":\"47ea3063c3d8489274b2ee762835acc00a7be524\"},\"profiles/cp268625.json\":{\"bytes\":4800,\"sha256\":\"2b6807b1d9f9f506de39213240ddbd122e874681e921b5f9d060715ffa61adda\",\"git_blob\":\"b6d8dd9355a90e23e91bf863cc6774c7334eb4dc\"},\"profiles/intake1755.json\":{\"bytes\":4977,\"sha256\":\"4c266f4b920b5fbb7641f0e618d1fc4749e240a969b4dc5e7e040f40f984b06d\",\"git_blob\":\"1d52c22dedec6267a7dda6eadc69d0a96452418e\"},\"tables/cp268625.json\":{\"bytes\":328813,\"sha256\":\"29f1b4c8b9db1e49c8f40e492be65a4d96184d3c2b1dfb588e13167b5cd0e2e7\",\"git_blob\":\"92817f9aa14bf95a92e99cef140fe5c8be3d0ca1\"},\"tables/intake1755.json\":{\"bytes\":2092921,\"sha256\":\"78fdfe86cadb31c9fd6173aa964551ee5ad37bc9694d371adaf8bfd1116edf05\",\"git_blob\":\"7d1c1e541dfc4d9494727b69771eebbcc92e33e9\"},\"tables/4073.json\":{\"bytes\":2457730,\"sha256\":\"139795fc7f798cf1074d9c9d157a608ad7750b3dc0bb4a5850e6a9b2c57b1b69\",\"git_blob\":\"8c6336c184e3d5b3f1863fd51e547e3d480353a6\"},\"generation_runner.py\":{\"bytes\":39997,\"sha256\":\"9ed81e236f74261ddb934bfdac2ee152fffeb0b5859f3178b8aefbe3fe7a3da3\",\"git_blob\":\"ac3fd6311a084c049cef0809f43d7c03a2eec355\"},\"outercatalog_driver.py\":{\"bytes\":51755,\"sha256\":\"e8c62a91f2fbb27c6c932895de57dee43a21797e79523d173dbca0323ada2a28\",\"git_blob\":\"cce6969b18d8f4926751d9afee9deb9bb56573f1\"},\"original_recovery_reader.py\":{\"bytes\":67514,\"sha256\":\"a077346309deb24ed0ab8723da04d251a80e5f9b7546b67351fbabf850766c6b\",\"git_blob\":\"d3c50eb7bd07233659655c95393070f5ccb80fe4\"},\"runtime-spec.json\":{\"bytes\":42196,\"sha256\":\"c5fdb2cc763c5355805c96739a554a36c3b84720d1a24d78c948681f944cdc0f\",\"git_blob\":\"864024dc12c3a7b1f014597ce006236f1d106805\"},\"integration_controller.py\":{\"bytes\":109345,\"sha256\":\"3f1480d844c6555590c56ecb241a56632ec78e421395edff7ecb729ebc888f0a\",\"git_blob\":\"ecc99e320569fe75668388bec1a070d64d2db16d\"},\"test_integration_controller.py\":{\"bytes\":70894,\"sha256\":\"3fda7a671b9605ca9bf2da09b2699cc9c566bd533d8f7c1bdcaedda3d666d23d\",\"git_blob\":\"607563afbee237a65128f0e90f3e8d70626c6faf\"}},\"case_names\":{\"append\":[\"test01_exact_current95_source_is_distinct_from_old88\",\"test02_old88_grant_cannot_be_selected_as_current95\",\"test03_complete_source_and_grant_bytes_are_mandatory\",\"test04_owned_typed_DATA_requires_current95_and_all_eight\",\"test05_old_counts_old_grant_wrong_kind_and_missing_DATA_refuse\",\"test06_complete_actual_catalog_rehashes_every_typed_leaf\",\"test07_duplicate_omitted_or_extra_catalog_rows_refuse\",\"test08_catalog_foreign_source_DATA_or_candidate_refuses\",\"test09_catalog_exact_offsets_paths_and_inverse_flags\",\"test10_actual_typed_tree_model_matches_catalog_root\",\"test11_wrong_mode_size_missing_or_extra_typed_leaf_refuses\",\"test12_actual_small_gzip_complete_CRC_and_original_hash\",\"test13_actual_eight_MiB_part_boundary_owned_gzip\",\"test14_matching_part_hash_does_not_bypass_gzip_CRC\",\"test15_truncated_gzip_never_gets_complete_credit\",\"test16_second_member_or_trailing_bytes_refuse\",\"test17_uncompressed_overflow_refuses_during_streaming\",\"test18_whole_compressed_hash_and_existing_destination_refuse\",\"test19_reader_refuses_fetch_and_disables_lazy_network\",\"test20_owned_native_Git_reads_binary_and_refuses_missing_blob\",\"test21_complete_actual_current95_observations_join\",\"test22_case_count_or_wrong_current_source_cannot_pass\",\"test23_same_job_phase_stream_and_candidate_joins_refuse_changes\",\"test24_complete_six_owner_stages_replay_exact_whole_inverse\",\"test25_missing_or_reordered_metadata_stages_refuse\",\"test26_unrecorded_owner_change_cannot_hide_in_inverse\",\"test27_established_owners_continue_without_registration\",\"test28_duplicate_or_stale_established_owner_refuses\",\"test29_next_A_append_preserves_the_established_owners_and_old_bytes\",\"test30_selected_next_table_is_A_only_and_filesystem_refusals_remain\",\"test_01_whole_UTF8_append_and_inverse\",\"test_02_all_existing_whitespace_and_metadata_survive\",\"test_03_undeclared_extra_addition_rejects\",\"test_04_any_existing_payload_change_rejects\",\"test_05_deletion_rejects\",\"test_06_wrong_added_mode_blob_or_size_rejects\",\"test_07_duplicate_addition_path_rejects\",\"test_08_unsafe_paths_and_nonregular_modes_reject\",\"test_09_stage_chain_and_row_order_reject\",\"test_10_repeated_continuation_cannot_append_twice\",\"test_11_baseline_source_owner_collision_rejects\",\"test_12_stage_alias_and_inline_identity_domains\",\"test_13_wrong_alias_or_inline_payload_rejects\",\"test_14_exact_three_selected_real_tables_remain_inert\",\"test_15_missing_genuine_input_is_a_hard_refusal\",\"test_16_owned_complete_input_and_failed_terminal\",\"test_17_owned_inverse_corruption_and_missing_output_reject\",\"test_18_second_append_preserves_the_first_whole_continuation\",\"test_19_output_and_input_filesystem_guards\",\"test_20_literal_libraries_and_complete227_receipt\",\"test_21_genuine_physical_adoptions_and_wrong_stage_reject\",\"test_22_duplicate_JSON_and_incomplete_pin_reject\"],\"wrapper\":[\"test01_inert_or_wrong_input_control_refuses\",\"test02_complete_combined_table_and_all_nine_stages\",\"test03_catalog_only_exact_eight_files\",\"test04_catalog_part_offsets_and_tree_identity\",\"test05_missing_or_false_successful_DATA_refuses\",\"test06_whole_gzip_inverse_and_original_identity\",\"test07_failed_append_has_specific_custody\",\"test08_single_final_map_and227_approvals\",\"test09_expired_or_second_attempt_authority_refuses\",\"test10_only_fresh_measured_custody_publication\",\"test11_complete_phase_streams_and_nonzero_gate\",\"test12_limits_and_future_fields_stay_finite\",\"test13_isolated_clone_receives_exact_baseline_before_gates\",\"test14_isolated_baseline_wrong_object_or_missing_blob_refuses\",\"test15_metadata_blob_above_prior_cap_retains_whole_identity\",\"test16_metadata_and_response_overflow_refuse_before_publication\",\"test17_final_metadata_ledger_bound_refuses_before_Git\",\"test18_A_only_plan_cannot_be_the_final_metadata_candidate\",\"test19_genuine_scope_must_select_exact_metadata_target_and_owner\",\"test20_isolated_metadata_hydration_and_complete_object_refusals\",\"test21_filtered_stage_hydration_retains_complete_blob_domain\",\"test22_exact130_phase_boundary_stops_before_the_next_command\",\"test23_exact_bootstrap47_requests_and_48th_refusal\",\"test24_present_commits_are_rehydrated_before_blob_custody\",\"test25_missing_or_malformed_complete_batches_still_refuse\",\"test26_real_git_inherited_filter_on_new_baseline_is_overridden\",\"test27_real_git_present_partial_commit_is_fully_refetched\",\"test28_isolated_baseline_and_metadata_fetches_force_rehydration\",\"test29_full_fifteen_commit_domain_uses_sixty_three_phases\",\"test30_actual_restore_data_refetches_full_custody_before_reads\"]},\"previous_DATA\":{\"bytes\":44714,\"sha256\":\"03570de66b981561cdb1a6df1bd0cf7a28f5f5850a3ec14a9bf59ace236a6abc\",\"git_blob\":\"f0ba7889a37ec6b4ccc9089da20985ad355e73fc\"},\"previous_manifest\":{\"bytes\":91517753,\"git_blob\":\"c5b0f1c7e3ad0d36620ada2ca1b334bc5c72fc1d\",\"sha256\":\"4bad2975ca94aa18253fda823ea443c9a44230b0e54bb440713ae735be3d28cb\"}},\"language_steps\":[{\"name\":\"M225-226\",\"counts\":{\"before\":225,\"added\":1,\"after\":226},\"before\":{\"bytes\":121570,\"sha256\":\"d5ac5119483ef6d999d4ffa3ba6efcc40db48eeffe3aac17fc3e6fbda66067af\",\"git_blob\":\"6725e75e1de20221c84fb0c81490b5bc4c6613be\"},\"after\":{\"bytes\":122161,\"sha256\":\"4551520a840d811af6b1258e4101c75ad11e1a5fbb5fe449f4258f9197d5a2a0\",\"git_blob\":\"d46e62d8fee0227c53393e31361d4fab334a9be6\"},\"plan\":{\"file\":\"plans/M225-226.json\",\"identity\":{\"bytes\":259043,\"sha256\":\"f0d16c2981f55a639b901e9f4fea290161f4fa4ef308266b8ce37f8d24e29f14\",\"git_blob\":\"ebb75dfc28fc138b6faacd79a2925f960ac5ccd5\"}},\"patch\":{\"offset\":111971,\"old\":\"\",\"new\":\",\\n    {\\n      \\\"path\\\": \\\"research/boundaries/terminal-carry/terminal-65-through-73/phase-seventy-two/nine/seventh-exclusion/source-history/whole-original-caller/HANDOFF.md\\\",\\n      \\\"sha256\\\": \\\"41c758fabf1c563301ff4822bb20d65520105a17836a7857ca6f325ff478c9a3\\\",\\n      \\\"english_companion\\\": \\\"research/boundaries/terminal-carry/terminal-65-through-73/phase-seventy-two/nine/seventh-exclusion/source-history/whole-original-caller/HANDOFF.en.md\\\",\\n      \\\"reason\\\": \\\"Exact preserved source snapshot bound to original verification/source manifests; complete English reading copy supplied separately.\\\"\\n    }\"},\"exact_exception_additions\":[{\"path\":\"research/boundaries/terminal-carry/terminal-65-through-73/phase-seventy-two/nine/seventh-exclusion/source-history/whole-original-caller/HANDOFF.md\",\"sha256\":\"41c758fabf1c563301ff4822bb20d65520105a17836a7857ca6f325ff478c9a3\",\"english_companion\":\"research/boundaries/terminal-carry/terminal-65-through-73/phase-seventy-two/nine/seventh-exclusion/source-history/whole-original-caller/HANDOFF.en.md\",\"reason\":\"Exact preserved source snapshot bound to original verification/source manifests; complete English reading copy supplied separately.\"}],\"originals\":[{\"original_path\":\"research/checkpoints/494839-seventh72-nine-excluded/HANDOFF.md\",\"path\":\"research/boundaries/terminal-carry/terminal-65-through-73/phase-seventy-two/nine/seventh-exclusion/source-history/whole-original-caller/HANDOFF.md\",\"identity\":{\"bytes\":3211,\"sha256\":\"41c758fabf1c563301ff4822bb20d65520105a17836a7857ca6f325ff478c9a3\",\"git_blob\":\"17983660ab13677deadf568e97cf491f1a879aa4\"},\"original_snapshot\":\"1120232008ddb863b0d3d71ef9725ffcbda1b635\"}],\"companions\":[{\"path\":\"research/boundaries/terminal-carry/terminal-65-through-73/phase-seventy-two/nine/seventh-exclusion/source-history/whole-original-caller/HANDOFF.en.md\",\"identity\":{\"bytes\":3686,\"sha256\":\"d583cd5d442eac17eaf94e2268ec881b7ec8a33ff9a50771d6f9b6579381e523\",\"git_blob\":\"f8c23f97a028f736e402b7fc38c832d025367a42\"}}]},{\"name\":\"M226-230\",\"counts\":{\"before\":226,\"added\":4,\"after\":230},\"before\":{\"bytes\":122161,\"sha256\":\"4551520a840d811af6b1258e4101c75ad11e1a5fbb5fe449f4258f9197d5a2a0\",\"git_blob\":\"d46e62d8fee0227c53393e31361d4fab334a9be6\"},\"after\":{\"bytes\":124237,\"sha256\":\"0b887a97cbd1adadf5b749d81fd3487b8427b2d2b64ae0149c831598ea14eb82\",\"git_blob\":\"873196b890a1e8003f5a6845e292af9bfc222e55\"},\"plan\":{\"file\":\"plans/M226-230.json\",\"identity\":{\"bytes\":267277,\"sha256\":\"526412dad88687ab97a5964b29109a6f8f8e7dc4ac9bdc229b8794ea040f2f9b\",\"git_blob\":\"db6a9e04f38f56dbdaf6bd3e82eef9182f7f04b9\"}},\"patch\":{\"offset\":112562,\"old\":\"\",\"new\":\",\\n    {\\n      \\\"path\\\": \\\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation171/CP171Report.md\\\",\\n      \\\"sha256\\\": \\\"d617b37bd1cb83d630640b4df2d9949dfb7ea84b5d74a53ac5c4cbf37a4c907d\\\",\\n      \\\"english_companion\\\": \\\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation171/CP171Report.en.md\\\",\\n      \\\"reason\\\": \\\"Exact preserved source snapshot bound to original verification/source manifests; complete English reading copy supplied separately.\\\"\\n    },\\n    {\\n      \\\"path\\\": \\\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation172/CP172Report.md\\\",\\n      \\\"sha256\\\": \\\"777daac25d0577d61401f4677ab2a2d79658379a89ae257e87a6cbc9f23f9eae\\\",\\n      \\\"english_companion\\\": \\\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation172/CP172Report.en.md\\\",\\n      \\\"reason\\\": \\\"Exact preserved source snapshot bound to original verification/source manifests; complete English reading copy supplied separately.\\\"\\n    },\\n    {\\n      \\\"path\\\": \\\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation173/live-comment.md\\\",\\n      \\\"sha256\\\": \\\"8c3ac3450889b1b0e69bbc85dfffaf07e8ec68732b230fa6c3d04c958a9794e2\\\",\\n      \\\"english_companion\\\": \\\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation173/live-comment.en.md\\\",\\n      \\\"reason\\\": \\\"Exact preserved source snapshot bound to original verification/source manifests; complete English reading copy supplied separately.\\\"\\n    },\\n    {\\n      \\\"path\\\": \\\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation173/README.md\\\",\\n      \\\"sha256\\\": \\\"e644a1a97ac2ac828149f25ff50aca32de7b985f2797ac1e0fbf4ae3aacf43e6\\\",\\n      \\\"english_companion\\\": \\\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation173/README.en.md\\\",\\n      \\\"reason\\\": \\\"Exact preserved source snapshot bound to original verification/source manifests; complete English reading copy supplied separately.\\\"\\n    }\"},\"exact_exception_additions\":[{\"path\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation171/CP171Report.md\",\"sha256\":\"d617b37bd1cb83d630640b4df2d9949dfb7ea84b5d74a53ac5c4cbf37a4c907d\",\"english_companion\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation171/CP171Report.en.md\",\"reason\":\"Exact preserved source snapshot bound to original verification/source manifests; complete English reading copy supplied separately.\"},{\"path\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation172/CP172Report.md\",\"sha256\":\"777daac25d0577d61401f4677ab2a2d79658379a89ae257e87a6cbc9f23f9eae\",\"english_companion\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation172/CP172Report.en.md\",\"reason\":\"Exact preserved source snapshot bound to original verification/source manifests; complete English reading copy supplied separately.\"},{\"path\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation173/live-comment.md\",\"sha256\":\"8c3ac3450889b1b0e69bbc85dfffaf07e8ec68732b230fa6c3d04c958a9794e2\",\"english_companion\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation173/live-comment.en.md\",\"reason\":\"Exact preserved source snapshot bound to original verification/source manifests; complete English reading copy supplied separately.\"},{\"path\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation173/README.md\",\"sha256\":\"e644a1a97ac2ac828149f25ff50aca32de7b985f2797ac1e0fbf4ae3aacf43e6\",\"english_companion\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation173/README.en.md\",\"reason\":\"Exact preserved source snapshot bound to original verification/source manifests; complete English reading copy supplied separately.\"}],\"originals\":[{\"path\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation171/CP171Report.md\",\"identity\":{\"git_blob\":\"8e267e16a1752d936bb8ab0388f6aa44db09e4b1\",\"bytes\":2023,\"sha256\":\"d617b37bd1cb83d630640b4df2d9949dfb7ea84b5d74a53ac5c4cbf37a4c907d\"},\"original_path\":\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp171/artifacts/CP171Report.md\"},{\"path\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation172/CP172Report.md\",\"identity\":{\"git_blob\":\"8ac0da7a0d46f0e13c59bbae40d2d90790f0f5c9\",\"bytes\":1571,\"sha256\":\"777daac25d0577d61401f4677ab2a2d79658379a89ae257e87a6cbc9f23f9eae\"},\"original_path\":\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp172/CP172Report.md\"},{\"path\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation173/live-comment.md\",\"identity\":{\"git_blob\":\"ea2bca68cdf84851354b0beaad4e9e076cd7d543\",\"bytes\":2173,\"sha256\":\"8c3ac3450889b1b0e69bbc85dfffaf07e8ec68732b230fa6c3d04c958a9794e2\"},\"original_path\":\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp173/live-comment.md\"},{\"path\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation173/README.md\",\"identity\":{\"git_blob\":\"fbb0f1e4797ec3ab4010826b9f1f0c7fe1f9b31f\",\"bytes\":3304,\"sha256\":\"e644a1a97ac2ac828149f25ff50aca32de7b985f2797ac1e0fbf4ae3aacf43e6\"},\"original_path\":\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp173/README.md\"}],\"companions\":[{\"path\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation171/CP171Report.en.md\",\"identity\":{\"bytes\":2930,\"sha256\":\"7995f13e2ab18cdcbe2ab7575990e3bc1dd1cfbb1f26946706c5247bb4721565\",\"git_blob\":\"4387da9e28827ce1259d16d1c39bc5fa8b9d42e1\"}},{\"path\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation172/CP172Report.en.md\",\"identity\":{\"bytes\":2468,\"sha256\":\"36e8f72533059c20ab980ef7268b9a57958a00d0f46b68639351a7c5d0a56b42\",\"git_blob\":\"16f564c7621535e9dc213b17acdeb90a9cf70ce1\"}},{\"path\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation173/live-comment.en.md\",\"identity\":{\"bytes\":3073,\"sha256\":\"c68560170a1d45ffdcfd5c6bebae36e0499b8e472db84419cb43a3c8202dfda8\",\"git_blob\":\"3db2172d02a5c75346d3657f0727a2a0894bd014\"}},{\"path\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation173/README.en.md\",\"identity\":{\"bytes\":4186,\"sha256\":\"24d5e3fa108ddf096b5a5338857d339bd4a86c2b4c8a2bb71b71ccbfe8d21b04\",\"git_blob\":\"d31673f78ea880457e0329b4766f8d541c6023c7\"}}]},{\"name\":\"M230-235\",\"counts\":{\"before\":230,\"added\":5,\"after\":235},\"before\":{\"bytes\":124237,\"sha256\":\"0b887a97cbd1adadf5b749d81fd3487b8427b2d2b64ae0149c831598ea14eb82\",\"git_blob\":\"873196b890a1e8003f5a6845e292af9bfc222e55\"},\"after\":{\"bytes\":126930,\"sha256\":\"917cca5bc807dc2acb27e2493763c4b609c9a59734953ba772efeeea42262b81\",\"git_blob\":\"7945476933d8369ee792d384858e37bc10687f77\"},\"plan\":{\"file\":\"plans/M230-235.json\",\"identity\":{\"bytes\":11731,\"sha256\":\"01db4ef65808edfd9a615d6d459e9118c4920f217c477b2bfb8a052568dcc107\",\"git_blob\":\"949d13563bac2fefaeeb066fa44eaeeda8e1d44a\"}},\"patch\":{\"offset\":114638,\"old\":\"\",\"new\":\",\\n    {\\n      \\\"path\\\": \\\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation178/RESEARCH_STATUS.md\\\",\\n      \\\"sha256\\\": \\\"ad428fcc1387e0778dce264084b7577833a816366e9c87dc458b1fbaf3af94f0\\\",\\n      \\\"english_companion\\\": \\\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation178/RESEARCH_STATUS.en.md\\\",\\n      \\\"reason\\\": \\\"Exact preserved source snapshot bound to original verification/source manifests; complete English reading copy supplied separately.\\\"\\n    },\\n    {\\n      \\\"path\\\": \\\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation179/RESEARCH_STATUS.md\\\",\\n      \\\"sha256\\\": \\\"c7d905d665d031af71311c85c417ff76da66fced716df7075ac9c0bce675421c\\\",\\n      \\\"english_companion\\\": \\\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation179/RESEARCH_STATUS.en.md\\\",\\n      \\\"reason\\\": \\\"Exact preserved source snapshot bound to original verification/source manifests; complete English reading copy supplied separately.\\\"\\n    },\\n    {\\n      \\\"path\\\": \\\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation180/RESEARCH_STATUS.md\\\",\\n      \\\"sha256\\\": \\\"e13234b85f980ccef6c58bed9e641d4265d469bf641d9b96a789207e9716bb33\\\",\\n      \\\"english_companion\\\": \\\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation180/RESEARCH_STATUS.en.md\\\",\\n      \\\"reason\\\": \\\"Exact preserved source snapshot bound to original verification/source manifests; complete English reading copy supplied separately.\\\"\\n    },\\n    {\\n      \\\"path\\\": \\\"docs/history/infrastructure/verification/terminal-carry/research-accounting/continuation506/through-db340974/PREVIOUS_STATUS.md\\\",\\n      \\\"sha256\\\": \\\"0338a2612f8522ec9c2a553eae0dc15ad51a9185b09239d7a8cf979376d8a468\\\",\\n      \\\"english_companion\\\": \\\"docs/history/infrastructure/verification/terminal-carry/research-accounting/continuation506/through-db340974/PREVIOUS_STATUS.en.md\\\",\\n      \\\"reason\\\": \\\"Exact preserved source snapshot bound to original verification/source manifests; complete English reading copy supplied separately.\\\"\\n    },\\n    {\\n      \\\"path\\\": \\\"docs/history/infrastructure/verification/terminal-carry/research-accounting/continuation507/through-db340974/PREVIOUS_STATUS.md\\\",\\n      \\\"sha256\\\": \\\"07ea0f8c7794d9b9f8679e8a210fee40857bc7eba259da1563d01cbbe4bcb7ad\\\",\\n      \\\"english_companion\\\": \\\"docs/history/infrastructure/verification/terminal-carry/research-accounting/continuation507/through-db340974/PREVIOUS_STATUS.en.md\\\",\\n      \\\"reason\\\": \\\"Exact preserved source snapshot bound to original verification/source manifests; complete English reading copy supplied separately.\\\"\\n    }\"},\"exact_exception_additions\":[{\"path\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation178/RESEARCH_STATUS.md\",\"sha256\":\"ad428fcc1387e0778dce264084b7577833a816366e9c87dc458b1fbaf3af94f0\",\"english_companion\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation178/RESEARCH_STATUS.en.md\",\"reason\":\"Exact preserved source snapshot bound to original verification/source manifests; complete English reading copy supplied separately.\"},{\"path\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation179/RESEARCH_STATUS.md\",\"sha256\":\"c7d905d665d031af71311c85c417ff76da66fced716df7075ac9c0bce675421c\",\"english_companion\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation179/RESEARCH_STATUS.en.md\",\"reason\":\"Exact preserved source snapshot bound to original verification/source manifests; complete English reading copy supplied separately.\"},{\"path\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation180/RESEARCH_STATUS.md\",\"sha256\":\"e13234b85f980ccef6c58bed9e641d4265d469bf641d9b96a789207e9716bb33\",\"english_companion\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation180/RESEARCH_STATUS.en.md\",\"reason\":\"Exact preserved source snapshot bound to original verification/source manifests; complete English reading copy supplied separately.\"},{\"path\":\"docs/history/infrastructure/verification/terminal-carry/research-accounting/continuation506/through-db340974/PREVIOUS_STATUS.md\",\"sha256\":\"0338a2612f8522ec9c2a553eae0dc15ad51a9185b09239d7a8cf979376d8a468\",\"english_companion\":\"docs/history/infrastructure/verification/terminal-carry/research-accounting/continuation506/through-db340974/PREVIOUS_STATUS.en.md\",\"reason\":\"Exact preserved source snapshot bound to original verification/source manifests; complete English reading copy supplied separately.\"},{\"path\":\"docs/history/infrastructure/verification/terminal-carry/research-accounting/continuation507/through-db340974/PREVIOUS_STATUS.md\",\"sha256\":\"07ea0f8c7794d9b9f8679e8a210fee40857bc7eba259da1563d01cbbe4bcb7ad\",\"english_companion\":\"docs/history/infrastructure/verification/terminal-carry/research-accounting/continuation507/through-db340974/PREVIOUS_STATUS.en.md\",\"reason\":\"Exact preserved source snapshot bound to original verification/source manifests; complete English reading copy supplied separately.\"}],\"originals\":[{\"path\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation178/RESEARCH_STATUS.md\",\"identity\":{\"git_blob\":\"6108472de6624cedb42ea5e05cdeb3559f745f2d\",\"bytes\":2687,\"sha256\":\"ad428fcc1387e0778dce264084b7577833a816366e9c87dc458b1fbaf3af94f0\"},\"original_path\":\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp178/report.md\"},{\"path\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation179/RESEARCH_STATUS.md\",\"identity\":{\"git_blob\":\"0861f08b504325a2d25046d456aa11504aec94c5\",\"bytes\":1531,\"sha256\":\"c7d905d665d031af71311c85c417ff76da66fced716df7075ac9c0bce675421c\"},\"original_path\":\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp179/report.md\"},{\"path\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation180/RESEARCH_STATUS.md\",\"identity\":{\"git_blob\":\"e7fc8aa7e968160f244d78aa5e6e2a63cc703796\",\"bytes\":1580,\"sha256\":\"e13234b85f980ccef6c58bed9e641d4265d469bf641d9b96a789207e9716bb33\"},\"original_path\":\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp180/report.md\"},{\"path\":\"docs/history/infrastructure/verification/terminal-carry/research-accounting/continuation506/through-db340974/PREVIOUS_STATUS.md\",\"identity\":{\"git_blob\":\"811a7f37492a7708b78761e4f27ad005b0fd3dfa\",\"bytes\":4086,\"sha256\":\"0338a2612f8522ec9c2a553eae0dc15ad51a9185b09239d7a8cf979376d8a468\"},\"original_path\":\"research/checkpoints/494839-checkpoint506/PREVIOUS_ROOT_COMMENT.md\"},{\"path\":\"docs/history/infrastructure/verification/terminal-carry/research-accounting/continuation507/through-db340974/PREVIOUS_STATUS.md\",\"identity\":{\"git_blob\":\"37ac35cd0396168983dfb64e64966620535bd85a\",\"bytes\":5342,\"sha256\":\"07ea0f8c7794d9b9f8679e8a210fee40857bc7eba259da1563d01cbbe4bcb7ad\"},\"original_path\":\"research/checkpoints/494839-checkpoint507/PREVIOUS_ROOT_COMMENT.md\"}],\"companions\":[{\"path\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation178/RESEARCH_STATUS.en.md\",\"identity\":{\"bytes\":2687,\"sha256\":\"516c112af17b10e6f274957161a65cd9922fccac2009e831ec3b1468d0b11ab0\",\"git_blob\":\"4a6511fadbecb2837f09a203bfeafd54b717116e\"}},{\"path\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation179/RESEARCH_STATUS.en.md\",\"identity\":{\"bytes\":1531,\"sha256\":\"89746aea5949117cdefccb78f64ff09613b7f56278bd50f70b503073bc9bffe9\",\"git_blob\":\"16f39877653b4111968dccf7b826764df3c04773\"}},{\"path\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation180/RESEARCH_STATUS.en.md\",\"identity\":{\"bytes\":1580,\"sha256\":\"404998ba0de13eb3609da586d8d4f22a1b66d6a11de0e4f641d0d5daa50a62db\",\"git_blob\":\"d96976ef208b5786b6f0f9b0d7244db6e7ea8d13\"}},{\"path\":\"docs/history/infrastructure/verification/terminal-carry/research-accounting/continuation506/through-db340974/PREVIOUS_STATUS.en.md\",\"identity\":{\"bytes\":4086,\"sha256\":\"2d985d7203223dba8f72b2dc99d55ee32ae29c27bd5fc3aefda9344a16c1db65\",\"git_blob\":\"6d28b15555a8355525a98f32a1fe58931407b46f\"}},{\"path\":\"docs/history/infrastructure/verification/terminal-carry/research-accounting/continuation507/through-db340974/PREVIOUS_STATUS.en.md\",\"identity\":{\"bytes\":5342,\"sha256\":\"cba32d2156947ef0b72fab1a865107017d662338d953daf5c46b94e241439bcf\",\"git_blob\":\"622de27d707f44a91c02c1b7548567e978b7df2d\"}}]},{\"name\":\"M235-240\",\"counts\":{\"before\":235,\"added\":5,\"after\":240},\"before\":{\"bytes\":126930,\"sha256\":\"917cca5bc807dc2acb27e2493763c4b609c9a59734953ba772efeeea42262b81\",\"git_blob\":\"7945476933d8369ee792d384858e37bc10687f77\"},\"after\":{\"bytes\":129655,\"sha256\":\"10a6458fc20f1eba07e244adf54c10e8d00bb3f7dacffa70f0a7fb8c58467df6\",\"git_blob\":\"4fa7286c7fbe48003e7c064f14c67a158e057585\"},\"plan\":{\"file\":\"plans/M235-240.json\",\"identity\":{\"bytes\":12806,\"sha256\":\"8e2f503524fe17ac192d33532eb85882bf8dd2bd815fd53f23154a8074d419e2\",\"git_blob\":\"3e5e7a0b6a8939de8ca7cca4ed72ac9d2357089d\"}},\"patch\":{\"offset\":117331,\"old\":\"\",\"new\":\",\\n    {\\n      \\\"path\\\": \\\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation181/RESEARCH_STATUS.md\\\",\\n      \\\"sha256\\\": \\\"4fb77ea17901497076321123a2d407257262f277bb25e61315379c9d7977c5cd\\\",\\n      \\\"english_companion\\\": \\\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation181/RESEARCH_STATUS.en.md\\\",\\n      \\\"reason\\\": \\\"Exact preserved source snapshot bound to original verification/source manifests; complete English reading copy supplied separately.\\\"\\n    },\\n    {\\n      \\\"path\\\": \\\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation182/RESEARCH_STATUS.md\\\",\\n      \\\"sha256\\\": \\\"58e2012bd9978124a1c53b9401adc34dbb61d5f34391f11de6a2a5b466909c9d\\\",\\n      \\\"english_companion\\\": \\\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation182/RESEARCH_STATUS.en.md\\\",\\n      \\\"reason\\\": \\\"Exact preserved source snapshot bound to original verification/source manifests; complete English reading copy supplied separately.\\\"\\n    },\\n    {\\n      \\\"path\\\": \\\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation183/RESEARCH_STATUS.md\\\",\\n      \\\"sha256\\\": \\\"043da113bf403ef86b73144c34e6c86c1c5a82d2ff5d1309c9f6eb72f20a7faa\\\",\\n      \\\"english_companion\\\": \\\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation183/RESEARCH_STATUS.en.md\\\",\\n      \\\"reason\\\": \\\"Exact preserved source snapshot bound to original verification/source manifests; complete English reading copy supplied separately.\\\"\\n    },\\n    {\\n      \\\"path\\\": \\\"docs/history/infrastructure/verification/terminal-carry/research-accounting/continuation509/through-fb59654a/PREVIOUS_STATUS.md\\\",\\n      \\\"sha256\\\": \\\"a3756a3a67b01b875eebb19b77956ea2004cbebd8b8d386e373e38285dfc531a\\\",\\n      \\\"english_companion\\\": \\\"docs/history/infrastructure/verification/terminal-carry/research-accounting/continuation509/through-fb59654a/PREVIOUS_STATUS.en.md\\\",\\n      \\\"reason\\\": \\\"Exact preserved source snapshot bound to original verification/source manifests; complete English reading copy supplied separately.\\\"\\n    },\\n    {\\n      \\\"path\\\": \\\"docs/history/infrastructure/verification/terminal-carry/research-accounting/continuation510/through-fb59654a/ROOT_COMMENT_BEFORE_PUBLICATION.md\\\",\\n      \\\"sha256\\\": \\\"7b256dd2b6c8917b795b89ff83ab9073dc0a17b1b7f8a9686712c9bc1d98f0ed\\\",\\n      \\\"english_companion\\\": \\\"docs/history/infrastructure/verification/terminal-carry/research-accounting/continuation510/through-fb59654a/ROOT_COMMENT_BEFORE_PUBLICATION.en.md\\\",\\n      \\\"reason\\\": \\\"Exact preserved source snapshot bound to original verification/source manifests; complete English reading copy supplied separately.\\\"\\n    }\"},\"exact_exception_additions\":[{\"path\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation181/RESEARCH_STATUS.md\",\"sha256\":\"4fb77ea17901497076321123a2d407257262f277bb25e61315379c9d7977c5cd\",\"english_companion\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation181/RESEARCH_STATUS.en.md\",\"reason\":\"Exact preserved source snapshot bound to original verification/source manifests; complete English reading copy supplied separately.\"},{\"path\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation182/RESEARCH_STATUS.md\",\"sha256\":\"58e2012bd9978124a1c53b9401adc34dbb61d5f34391f11de6a2a5b466909c9d\",\"english_companion\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation182/RESEARCH_STATUS.en.md\",\"reason\":\"Exact preserved source snapshot bound to original verification/source manifests; complete English reading copy supplied separately.\"},{\"path\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation183/RESEARCH_STATUS.md\",\"sha256\":\"043da113bf403ef86b73144c34e6c86c1c5a82d2ff5d1309c9f6eb72f20a7faa\",\"english_companion\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation183/RESEARCH_STATUS.en.md\",\"reason\":\"Exact preserved source snapshot bound to original verification/source manifests; complete English reading copy supplied separately.\"},{\"path\":\"docs/history/infrastructure/verification/terminal-carry/research-accounting/continuation509/through-fb59654a/PREVIOUS_STATUS.md\",\"sha256\":\"a3756a3a67b01b875eebb19b77956ea2004cbebd8b8d386e373e38285dfc531a\",\"english_companion\":\"docs/history/infrastructure/verification/terminal-carry/research-accounting/continuation509/through-fb59654a/PREVIOUS_STATUS.en.md\",\"reason\":\"Exact preserved source snapshot bound to original verification/source manifests; complete English reading copy supplied separately.\"},{\"path\":\"docs/history/infrastructure/verification/terminal-carry/research-accounting/continuation510/through-fb59654a/ROOT_COMMENT_BEFORE_PUBLICATION.md\",\"sha256\":\"7b256dd2b6c8917b795b89ff83ab9073dc0a17b1b7f8a9686712c9bc1d98f0ed\",\"english_companion\":\"docs/history/infrastructure/verification/terminal-carry/research-accounting/continuation510/through-fb59654a/ROOT_COMMENT_BEFORE_PUBLICATION.en.md\",\"reason\":\"Exact preserved source snapshot bound to original verification/source manifests; complete English reading copy supplied separately.\"}],\"originals\":[{\"path\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation181/RESEARCH_STATUS.md\",\"identity\":{\"git_blob\":\"f128df15db1c8245fadb942ca9ffbd9be7ec517b\",\"bytes\":2175,\"sha256\":\"4fb77ea17901497076321123a2d407257262f277bb25e61315379c9d7977c5cd\"},\"original_path\":\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp181/report.md\"},{\"path\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation182/RESEARCH_STATUS.md\",\"identity\":{\"git_blob\":\"62488f5bdf578eca2a5c1f156b7f3f51e07ddb61\",\"bytes\":3331,\"sha256\":\"58e2012bd9978124a1c53b9401adc34dbb61d5f34391f11de6a2a5b466909c9d\"},\"original_path\":\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp182/report.md\"},{\"path\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation183/RESEARCH_STATUS.md\",\"identity\":{\"git_blob\":\"ca22e26459880f226bb53320738183776619d77a\",\"bytes\":3224,\"sha256\":\"043da113bf403ef86b73144c34e6c86c1c5a82d2ff5d1309c9f6eb72f20a7faa\"},\"original_path\":\"research/checkpoints/2fda-native-symbolic/checkpoint162_cp183/report.md\"},{\"path\":\"docs/history/infrastructure/verification/terminal-carry/research-accounting/continuation509/through-fb59654a/PREVIOUS_STATUS.md\",\"identity\":{\"git_blob\":\"2387d39875bff20a0e4c90ca0c82e457b9145e30\",\"bytes\":6010,\"sha256\":\"a3756a3a67b01b875eebb19b77956ea2004cbebd8b8d386e373e38285dfc531a\"},\"original_path\":\"research/checkpoints/494839-checkpoint509/PREVIOUS_ROOT_COMMENT.md\"},{\"path\":\"docs/history/infrastructure/verification/terminal-carry/research-accounting/continuation510/through-fb59654a/ROOT_COMMENT_BEFORE_PUBLICATION.md\",\"identity\":{\"git_blob\":\"92d4569801910e63716141fa4f49485228fff4a5\",\"bytes\":9014,\"sha256\":\"7b256dd2b6c8917b795b89ff83ab9073dc0a17b1b7f8a9686712c9bc1d98f0ed\"},\"original_path\":\"research/checkpoints/494839-checkpoint510/ROOT_COMMENT_BEFORE_PUBLICATION.md\"}],\"companions\":[{\"path\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation181/RESEARCH_STATUS.en.md\",\"identity\":{\"bytes\":2175,\"sha256\":\"a8127a28ea2370731fb8e6585dec23169b8bd3220b534f895df5150ce6d5df0d\",\"git_blob\":\"e830b905009a335673ce019777c041b8fb2057a0\"}},{\"path\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation182/RESEARCH_STATUS.en.md\",\"identity\":{\"bytes\":3331,\"sha256\":\"49b9acd9a876dfa253dbb66a7701eb73dcf9ed44781f822c5a682316aaac8dcb\",\"git_blob\":\"0a3a1e55a1276ff11c0eda4da6566ffb52344f96\"}},{\"path\":\"docs/history/infrastructure/verification/first-hit-seventeen/research-accounting/continuation183/RESEARCH_STATUS.en.md\",\"identity\":{\"bytes\":3224,\"sha256\":\"da1a4007ca227b5227862740392c7ee8a9760967bf18cf733e75a6d18b5ee2a2\",\"git_blob\":\"9507d5f604cead4849ef69909507b8b717d57777\"}},{\"path\":\"docs/history/infrastructure/verification/terminal-carry/research-accounting/continuation509/through-fb59654a/PREVIOUS_STATUS.en.md\",\"identity\":{\"bytes\":6010,\"sha256\":\"5704bed56e8c3d087e56588c01e2d3677dd8341e28eae404451b091ee6d35ddb\",\"git_blob\":\"d31357fec066df4b570efecd73480f939c44caab\"}},{\"path\":\"docs/history/infrastructure/verification/terminal-carry/research-accounting/continuation510/through-fb59654a/ROOT_COMMENT_BEFORE_PUBLICATION.en.md\",\"identity\":{\"bytes\":9014,\"sha256\":\"01a8e4436939435e116230dec36a36d45718062aa98c84d2d9a2e1352ad9b96d\",\"git_blob\":\"e666fc1c108214dc3dde4b25881e547f10ddd80d\"}}]}],\"source_base\":{\"commit\":\"899eaf6c62d7d6707dcbf5a02cdbfd716d279025\",\"tree\":\"8c9c9076431cf141d327e462e9dbe15c3ccb6d9a\"},\"M5_target\":{\"commit\":\"83627bd66053713f5e51f7d1ea4b6df10478268d\",\"tree\":\"d0ef3859bdb7ea3657be3f7512569d15b9b9de37\"},\"A_targets\":[\"fd630a21d16bb2783424aece9c4d3aae6b3fb400\",\"cb6593347832e79e2e062ee1944202c02d92f8ae\",\"7d09009526c09ef6fc046d859976ca043cc94d5d\",\"cbf69a101ec825fe3e94cb321a9f0fb635390bac\"],\"A_trees\":[\"c50df44ff01a8ac0469f5abcf2fd368237b70cd3\",\"638fb832ef593d526581e7f5c8f21b7145006b5d\",\"7fba5c30640d0bd4771bf11c14b076094006c21a\",\"e5a04f8473a726bd7f39c943e1c5bb73dfad5fd8\"],\"A_counts\":[1538,749,618,1220],\"first_files\":77420,\"final_files\":81545}")
LIBRARIES = CONFIG["libraries"]
PRODUCER = CONFIG["producer"]

class Refusal(ValueError):
    pass

def need(value,label):
    if not value:
        raise Refusal(label)

def encoded(value):
    return (json.dumps(value,ensure_ascii=False,indent=2,allow_nan=False)+"\n").encode("utf-8")

def identity(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode("ascii")+b"\0"+raw).hexdigest()}

def read_file(path, cap=FILE_CAP):
    path = Path(path)
    need(not path.is_symlink(), "SYMLINK_INPUT")
    fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW)
    try:
        before = os.fstat(fd)
        need(stat.S_ISREG(before.st_mode) and before.st_nlink == 1
             and 0 <= before.st_size <= cap, "REGULAR_INPUT_BOUND")
        blocks, size = [], 0
        while True:
            block = os.read(fd, min(1048576, cap + 1 - size))
            if not block:
                break
            blocks.append(block)
            size += len(block)
            need(size <= cap, "READ_BOUND")
        after = os.fstat(fd)
        need(size == before.st_size and
             (before.st_dev,before.st_ino,before.st_size,before.st_mtime_ns) ==
             (after.st_dev,after.st_ino,after.st_size,after.st_mtime_ns), "INPUT_CHANGED")
        return b"".join(blocks)
    finally:
        os.close(fd)

def load_libraries(root):
    modules={}
    for number,(name,expected) in enumerate(LIBRARIES.items()):
        path=root/name
        raw=read_file(path,expected["bytes"]+1)
        need(identity(raw)==expected,"WHOLE_LITERAL_LIBRARY:"+name)
        module=types.ModuleType("_p196_tail_batch_literal_"+str(number))
        module.__file__=str(path);sys.modules[module.__name__]=module
        exec(compile(raw,str(path),"exec"),module.__dict__)
        modules[name]=module
    return (modules[name] for name in ("append_accepted_ledger.py","integrate_post14d.py",
        "repair_physical_ledger.py","physical_migration.py","compose_metadata_owners.py",
        "append_metadata_input.py","restore_metadata_custody.py"))

def selected_raw(A,root,item,cap=FILE_CAP):
    need(isinstance(item,dict) and set(item)=={"file","identity"},"EXACT_SELECTED_INPUT")
    A.safe_path(item["file"]);A.pin(item["identity"])
    raw=A.read_file(root/item["file"],min(cap,item["identity"]["bytes"]+1))
    A.authenticate(raw,item["identity"],item["file"])
    return raw

def same_source(A,left,right,label):
    need(A.source_tuple(left)==A.source_tuple(right),label)

def source_profile(A,combined,table_pin,source_contract,stage_proofs):
    return {"schema":"p196.ledger-append.profile.v1",
        "baseline":{"commit":A.BASELINE,"tree":A.BASELINE_TREE},
        "limits":copy.deepcopy(A.LIMITS),"maximum_tree_rows":A.ROW_CAP,
        "input_kind":"ledger-append","input_producer":None,
        "predecessor_table":PRODUCER["table"],"table":table_pin,"table_schema":combined["schema"],
        "continuation_key":"accepted_intake_append_"+table_pin["git_blob"],
        "allowed_roots":["docs","research","calculation","reports","results"],
        "source_base":combined["source_base"],"source_target":combined["source_target"],
        "stages":combined["stages"],"counts":combined["counts"],
        "stage_proofs":stage_proofs,"source_contract":source_contract,
        "current_successful_input":None,"Root_DATA_admission":None,"execution_authority":None,
        "native_acceptance":None,"canonical_gate_result":None}

def combine_tables(A,I,components):
    """Retain every selected row and alias array; admit no M through the A helper."""
    need(isinstance(components,list) and 1<=len(components)<=16,"FINITE_A_COMPONENTS")
    out={"schema":"p196.declared-post09c8-new-files.v1",
         "source_base":components[0]["table"]["source_base"],
         "source_target":components[-1]["table"]["source_target"],
         "stages":[],"new_files":[],**{name:[] for name in ALIAS_KEYS},
         "component_provenance":{"schema":SCHEMA+".A-components","components":[]}}
    previous=out["source_base"];seen=set();total=0
    for component in components:
        table=component["table"]
        need(table["source_base"]==previous and len(table["stages"])==1,
             "EXACT_COMPONENT_A_CHAIN")
        need(table["counts"]["modified"]==table["counts"]["deleted"]==0,
             "COMPONENT_A_ONLY")
        stage=table["stages"][0]
        need(stage["name"] not in seen,"UNIQUE_COMPONENT_STAGE");seen.add(stage["name"])
        need(table["counts"]["added"]==stage["added"]==len(table["new_files"]),
             "COMPONENT_EXACT_ADDITION_COUNT")
        out["stages"].append(copy.deepcopy(stage))
        out["new_files"].extend(copy.deepcopy(table["new_files"]))
        for key in ALIAS_KEYS:
            values=table.get(key,[])
            need(all(row.get("stage",stage["name"])==stage["name"] for row in values),
                 "COMPONENT_ALIAS_STAGE")
            # Every current table supplies its exact stage; no attribution is rewritten.
            need(all("stage" in row for row in values),"EXPLICIT_ALIAS_STAGE_REQUIRED")
            out[key].extend(copy.deepcopy(values))
        out["component_provenance"]["components"].append({
            "stage":stage["name"],"table":component["table_pin"],
            "manifest":table["origin_manifest"],"historical_versions":table["historical_version_provenance"],
            "source":table["physical_proof"]["source"],"actual":table["physical_proof"]["actual"],
            "original_counts":table["counts"]})
        previous=table["source_target"];total+=stage["added"]
    out["counts"]={"added":total,"modified":0,"deleted":0,
        "base_files":components[0]["table"]["counts"]["base_files"],
        "target_files":components[-1]["table"]["counts"]["target_files"]}
    need(out["counts"]["target_files"]==out["counts"]["base_files"]+total,
         "COMBINED_A_COUNTS")
    need(len({row["path"] for row in out["new_files"]})==total,"COMBINED_NEW_PATH_UNIQUENESS")
    return out

def original_key(row):
    return (row["original_path"],row["original_mode"],row["original_identity"]["git_blob"],
            row["original_identity"]["bytes"])

def without_predecessor_annotation(row):
    return {key:value for key,value in row.items() if key!="retained_predecessor_occurrences"}


def historical_selectors(table,row):
    expected=[];kind=row["preservation"]
    if kind=="physical_new_content":
        expected.append({"kind":"new_files","path":row["canonical_path"]})
    else:
        kinds=("opaque_content_aliases","retained_predecessor_aliases") if kind=="existing_exact_alias" else ("within_attachment_aliases",)
        for name in kinds:
            if any(r["original_path"]==row["original_path"]
                   and r["canonical_path"]==row["canonical_path"]
                   and r["identity"]["git_blob"]==row["original_identity"]["git_blob"]
                   and r["identity"]["bytes"]==row["original_identity"]["bytes"]
                   for r in table.get(name,[])):
                expected.append({"kind":name,"original_path":row["original_path"]})
        if kind=="within_intake_exact_alias" and not expected:
            expected.append({"kind":"new_files","path":row["canonical_path"]})
    need(expected,"EXPLICIT_HISTORICAL_RUNTIME_SELECTOR")
    return expected

def equal_selectors(left,right):
    need(isinstance(left,list) and isinstance(right,list),"HISTORICAL_SELECTOR_LIST")
    def keys(rows):
        result=[]
        for row in rows:
            need(isinstance(row,dict) and set(row) in
                 ({"kind","path"},{"kind","original_path"}),"EXACT_HISTORICAL_SELECTOR_SHAPE")
            result.append(tuple(sorted(row.items())))
        need(len(result)==len(set(result)),"UNIQUE_HISTORICAL_SELECTOR")
        return set(result)
    need(keys(left)==keys(right),"EXACT_HISTORICAL_RUNTIME_SELECTORS")

def historical_rows(A,I,table,manifest,sidecar,base,target,read_blob):
    """All exact historical versions, including aliases omitted from the legacy arrays."""
    rows=manifest.get("rows");prior=manifest.get("retained_predecessor_versions")
    need(isinstance(rows,list) and isinstance(prior,list)
         and len(rows)==table["counts"]["original_path_versions"]
         and len(prior)==table["counts"]["preserved_predecessor_versions"],
         "COMPLETE_HISTORICAL_ROW_DOMAIN")
    indexed={};new={row["path"]:row for row in table["new_files"]}
    classification={"physical_new_content":0,"within_intake_exact_alias":0,"existing_exact_alias":0}
    predecessors=[]
    for row in rows:
        key=original_key(row)
        need(key not in indexed,"UNIQUE_ORIGINAL_PATH_VERSION");indexed[key]=row
        A.safe_path(row["original_path"]);path=A.safe_path(row["canonical_path"])
        need(row["original_mode"] in {"100644","100755"} and row["original_type"]=="blob"
             and A.digest(row["source_snapshot"],40)
             and isinstance(row["occurrences"],list) and row["occurrences"],
             "HISTORICAL_TYPED_ORIGIN")
        ident=row["original_identity"]
        need(A.digest(ident["git_blob"],40) and type(ident["bytes"]) is int
             and 0<=ident["bytes"]<=A.FILE_CAP,"HISTORICAL_TYPED_IDENTITY")
        expected={"mode":row["original_mode"],"git_blob":ident["git_blob"],"bytes":ident["bytes"]}
        need(target.get(path)==expected,"EVERY_HISTORICAL_TARGET_TUPLE")
        kind=row["preservation"];need(kind in classification,"KNOWN_HISTORICAL_PRESERVATION")
        classification[kind]+=1
        if kind=="existing_exact_alias":
            need(base.get(path)==expected,"HISTORICAL_EXISTING_ALIAS_IN_BASE")
        else:
            added=new.get(path)
            need(path not in base and added is not None
                 and (added["mode"],added["blob"],added["bytes"])==
                     (expected["mode"],expected["git_blob"],expected["bytes"]),
                 "HISTORICAL_NEW_OR_WITHIN_ALIAS_IN_A")
        if ident.get("sha256") is not None:
            A.authenticate(read_blob(ident["git_blob"],ident["bytes"]),
                           {k:ident[k] for k in ("bytes","sha256","git_blob")},
                           "whole qualified historical original")
        for occurrence in row["occurrences"]:
            need(occurrence["version"] in {"before","after"}
                 and occurrence["kind"] in {"A","M","D"}
                 and A.digest(occurrence["snapshot"],40),"HISTORICAL_OCCURRENCE")
        if any(x["version"]=="before" for x in row["occurrences"]):
            predecessors.append(row)
    need(len(predecessors)==len(prior),"ALL_BEFORE_VERSIONS_COUNT")
    prior_index={}
    for row in prior:
        key=original_key(row)
        need(key not in prior_index and indexed.get(key)==without_predecessor_annotation(row),
             "EXACT_PREDECESSOR_BODY_AND_STATUS")
        prior_index[key]=row
        expected=[x for x in row["occurrences"] if x["version"]=="before"]
        need(row.get("retained_predecessor_occurrences")==expected and expected,
             "COMPLETE_PREDECESSOR_OCCURRENCES")
    need(set(prior_index)=={original_key(row) for row in predecessors},
         "EXACT_PREDECESSOR_DOMAIN")
    need(sidecar["all_versions_count"]==len(rows) and sidecar["all_before_image_count"]==len(prior),
         "HISTORICAL_SIDECAR_COUNTS")
    old_rows=(sidecar.get("all_before_images") or sidecar.get("all_predecessor_versions")
              or [x["complete_manifest_row"] for x in sidecar.get("complete_before_versions",[])])
    need(isinstance(old_rows,list) and len(old_rows)==len(prior)
         and len({original_key(x) for x in old_rows})==len(prior)
         and all(indexed.get(original_key(x))==x for x in old_rows),
         "COMPLETE_SIDECAR_PREDECESSORS")
    omitted=sidecar.get("omitted_runtime_aliases",[])
    need(isinstance(omitted,list),"OMITTED_ALIAS_DOMAIN")
    expected_omitted=set()
    for row in rows:
        kind={"existing_exact_alias":"opaque_content_aliases",
              "within_intake_exact_alias":"within_attachment_aliases"}.get(row["preservation"])
        if kind and not any(r["original_path"]==row["original_path"]
                            and r["identity"]["git_blob"]==row["original_identity"]["git_blob"]
                            and r["identity"]["bytes"]==row["original_identity"]["bytes"]
                            for r in table.get(kind,[])):
            expected_omitted.add((kind,original_key(row)))
    omitted_keys=set()
    for entry in omitted:
        if "complete_manifest_row" in entry:
            row=entry["complete_manifest_row"];key=original_key(row)
            kind=("within_attachment_aliases" if row["preservation"]=="within_intake_exact_alias"
                  else "opaque_content_aliases")
            later=entry.get("selected_later_manifest_row",entry.get("selected_later_row"))
            need(isinstance(later,dict) and indexed.get(original_key(later))==later,
                 "COMPLETE_SELECTED_LATER_VERSION")
            if "physical_new_file_operation" in entry:
                operation=entry["physical_new_file_operation"]
                ident=row["original_identity"]
                need(operation["path"]==row["canonical_path"] and operation["status"]=="A"
                     and operation["before"] is None
                     and operation["after"]=={"mode":row["original_mode"],"type":"blob",
                                              "sha":ident["git_blob"],"size":ident["bytes"]},
                     "OMITTED_WITHIN_EXACT_DECLARED_A")
        else:
            kind=entry["kind"]
            key=(entry["original_path"],entry["mode"],entry["identity"]["git_blob"],entry["identity"]["bytes"])
            need(key in indexed,"NORMALIZED_OMITTED_VERSION_EXISTS");row=indexed[key]
            need(kind=="opaque_content_aliases" and row["preservation"]=="existing_exact_alias"
                 and entry["canonical_path"]==row["canonical_path"]
                 and entry["source_snapshot"]==row["source_snapshot"]
                 and entry["occurrences"]==row["occurrences"]
                 and entry["identity"]==row["original_identity"]
                 and entry["git_blob"]==entry["identity"]["git_blob"]
                 and entry["bytes"]==entry["identity"]["bytes"],"EXACT_NORMALIZED_OMITTED_VERSION")
            later_pin=entry["selected_same_kind_version"]["identity"]
            later_key=(row["original_path"],row["original_mode"],later_pin["git_blob"],later_pin["bytes"])
            need(later_key in indexed,"SELECTED_NORMALIZED_LATER_VERSION")
            later=indexed[later_key]
            need(later["original_identity"]==later_pin
                 and later["canonical_path"]==entry["selected_same_kind_version"]["canonical_path"]
                 and later["source_snapshot"]==entry["selected_same_kind_version"]["source_snapshot"],
                 "EXACT_NORMALIZED_LATER_FIELDS")
        selector=(kind,key)
        need(selector not in omitted_keys and indexed.get(key)==row,"EXACT_OMITTED_HISTORICAL_ROW")
        omitted_keys.add(selector)
        need(later["original_path"]==row["original_path"] and original_key(later)!=key,
             "OMITTED_AND_SELECTED_DISTINCT_VERSIONS")
        need(any(a["original_path"]==later["original_path"]
                 and a["identity"]["git_blob"]==later["original_identity"]["git_blob"]
                 for a in table.get(kind,[])),"SELECTED_LATER_ALIAS_REMAINS_EXACT")
        if kind=="opaque_content_aliases":
            need(any(a["original_path"]==row["original_path"]
                     and a["identity"]["git_blob"]==row["original_identity"]["git_blob"]
                     and a["canonical_path"]==row["canonical_path"]
                     for a in table.get("retained_predecessor_aliases",[])),
                 "OMITTED_OPAQUE_HAS_EXACT_RETAINED_SELECTOR")
    need(omitted_keys==expected_omitted,"COMPLETE_OMITTED_ALIAS_VERSION_DOMAIN")
    # Selected-version sidecar projections are not a substitute for the full rows above.
    for field,key in (("selected_opaque_alias_versions","opaque_content_aliases"),
                      ("selected_within_alias_versions","within_attachment_aliases"),
                      ("selected_retained_existing_versions","retained_predecessor_aliases")):
        if field not in sidecar:continue
        projected={(x["original_path"],x.get("git_blob",x.get("identity",{}).get("git_blob")))
                   for x in sidecar[field]}
        expected={(x["original_path"],x["identity"]["git_blob"]) for x in table.get(key,[])}
        need(len(projected)==len(sidecar[field]) and projected==expected,"EXACT_SIDECAR_SELECTOR:"+field)
    if "complete_obligation_coverage" in sidecar:
        coverage=sidecar["complete_obligation_coverage"]
        need(len(coverage)==len(rows),"SIDECAR_COMPLETE_OBLIGATION_COUNT")
        observed=set()
        for covered in coverage:
            key=(covered["original_path"],covered["mode"],covered["identity"]["git_blob"],
                 covered["identity"]["bytes"])
            need(key not in observed and key in indexed,"SIDECAR_UNIQUE_OBLIGATION");observed.add(key)
            original=indexed[key]
            for left,right in (("source_snapshot","source_snapshot"),("occurrences","occurrences"),
                               ("canonical_path","canonical_path"),("preservation","preservation")):
                need(covered[left]==original[right],"SIDECAR_OBLIGATION_LITERAL:"+left)
            need(covered["identity"]==original["original_identity"],"SIDECAR_WHOLE_IDENTITY_QUALIFICATION")
            equal_selectors(covered["runtime_selectors"],historical_selectors(table,original))
    for entry in sidecar.get("complete_before_versions",[]):
        row=entry["complete_manifest_row"]
        need(entry["before_occurrences"]==[x for x in row["occurrences"] if x["version"]=="before"],
             "SIDECAR_ALL_BEFORE_OCCURRENCES")
        equal_selectors(entry["runtime_selectors"],historical_selectors(table,row))
    if "complete_original_version_inverse" in sidecar:
        inverse=sidecar["complete_original_version_inverse"]
        need(isinstance(inverse,list) and len(inverse)==len(rows),"COMPLETE_ORIGINAL_VERSION_INVERSE_DOMAIN")
        seen_inverse=set()
        for entry in inverse:
            value=entry["tuple"]
            need(isinstance(value,list) and len(value)==4 and value[1]=="blob","ORIGINAL_VERSION_TYPED_TUPLE")
            key=(entry["path"],value[0],value[2],value[3])
            need(key in indexed and key not in seen_inverse
                 and entry["occurrences"]==indexed[key]["occurrences"],"EXACT_ORIGINAL_VERSION_OCCURRENCE_INVERSE")
            seen_inverse.add(key)
        need(seen_inverse==set(indexed),"WHOLE_ORIGINAL_VERSION_INVERSE")
    return {"stage":table["stages"][0]["name"],"versions":len(rows),"predecessors":len(prior),
            "classification":classification,"omitted_legacy_aliases":len(omitted),
            "all_exact_target_memberships":True,"complete_sidecar_read":True,
            "historical_status_and_occurrences_retained":True,"legacy_alias_credit_added":False,
            "native_acceptance":None}

def language_inverse(A,I,E,L,C,table,before,after,selected):
    operation=C.table_operation(table)
    need(operation["path"]==LANGUAGE,"TAIL_LANGUAGE_PATH_ONLY")
    A.authenticate(before,selected["before"],"selected language before")
    A.authenticate(after,selected["after"],"selected language after")
    need(operation["before_identity"]==selected["before"]
         and operation["after_identity"]==selected["after"],"EXACT_SELECTED_LANGUAGE_BODIES")
    counts=selected["counts"]
    need((counts["before"],counts["added"],counts["after"]) in
         {(225,1,226),(226,14,240)},"FINITE_PHYSICAL_LANGUAGE_STEP")
    old,new=I.parsed(before),I.parsed(after)
    need(len(old["exceptions"])==counts["before"] and len(new["exceptions"])==counts["after"]
         and len(selected["exact_exception_additions"])==counts["added"]
         and counts["before"]+counts["added"]==counts["after"],"EXACT_LANGUAGE_COUNTS")
    need(new["exceptions"]==old["exceptions"]+selected["exact_exception_additions"]
         and table["exact_exception_additions"]==selected["exact_exception_additions"],
         "EXACT_SELECTED_LANGUAGE_ROWS")
    need(table["exception_counts"]["before"]==counts["before"]
         and table["exception_counts"]["after"]==counts["after"]
         and table["exception_counts"].get("added",counts["added"])==counts["added"],
         "ORIGINAL_COUNT_SHAPE_PRESERVED")
    need({k:v for k,v in old.items() if k!="exceptions"}==
         {k:v for k,v in new.items() if k!="exceptions"},"ALL_OTHER_LANGUAGE_EVIDENCE_LITERAL")
    patch=selected["patch"];h=table["whole_byte_inverse"]
    need(patch["old"]=="" and patch["offset"]==h["utf8_offset"]
         and patch["new"]==h["insert_utf8"],"EXACT_ORIGINAL_INSERTION")
    A.authenticate(patch["new"].encode("utf-8"),h["insert_identity"],"whole language insertion")
    need(E.forward(before,[patch])==after and L.restore_edits(after,[patch])==before,
         "WHOLE_LANGUAGE_FORWARD_INVERSE")
    return copy.deepcopy(patch)

def companion_membership(A,selected,before_tree,after_tree,read_blob):
    originals=selected["originals"];companions=selected["companions"]
    rows=selected["exact_exception_additions"]
    need(len(originals)==len(companions)==len(rows),"EXACT_LANGUAGE_COMPANION_DOMAIN")
    records=[]
    for row,original,english in zip(rows,originals,companions):
        need(row["path"]==original["path"] and row["english_companion"]==english["path"]
             and row["sha256"]==original["identity"]["sha256"],"LANGUAGE_READING_ROW_JOIN")
        for value in (original,english):
            A.safe_path(value["path"]);A.pin(value["identity"])
            pin=value["identity"]
            expected={"mode":"100644","git_blob":pin["git_blob"],"bytes":pin["bytes"]}
            need(before_tree.get(value["path"])==after_tree.get(value["path"])==expected,
                 "WHOLE_ORIGINAL_AND_ENGLISH_IN_BOTH_TREES")
            A.authenticate(read_blob(pin["git_blob"],pin["bytes"]),pin,"whole language source or English companion")
        records.append({"original":original,"English":english,"whole_typed_memberships":True})
    return records

def derive_established_owner(A,I,E,L,C,repo,initial,report,baseline):
    context=report["input_custody"]
    need(context["input_kind"]=="metadata-owner-composition"
         and context["Root_DATA_adoption"]==PRODUCER["previous_DATA"]
         and context["input_whole_inverse"] is True,"EXACT_PRIOR_METADATA_CUSTODY")
    established=context["metadata_custody"]["established_owner_continuation"]
    need(established["schema"]=="p196.metadata-established-owner-continuation.v1"
         and established["status"]=="DERIVED_FROM_VERIFIED_CURRENT_METADATA_OUTPUT"
         and established["original_owner_category"]=="undeclared"
         and established["original_owner_established"] is False
         and established["new_registration_performed"] is False
         and established["native_acceptance"] is None,"PRIOR_OWNER_STATUS_RETAINED")
    text,doc,locations,_,_=E.parse_manifest(initial)
    migration=L.PhysicalMigration(repo,doc)
    need(OLD_METADATA_KEY in doc and migration.original_path(LANGUAGE)==LANGUAGE
         and LANGUAGE not in baseline,"ESTABLISHED_NEW_OWNER_NOT_BASELINE")
    known=established["owners"][LANGUAGE]
    need(known["owner_category"]=="new_files" and known["owner_established"] is True
         and known["original_path"]==LANGUAGE,"EXACT_ESTABLISHED_LANGUAGE_OWNER")
    rows=C.selected_rows(doc,locations,text,migration,LANGUAGE)
    need(not rows["moves"] and not rows["edits"] and len(rows["new_files"])==1,
         "ONE_CONTINUING_NEW_FILES_OWNER")
    current=rows["new_files"][0]
    need(current["pointer"]==known["pointer"] and current["row"]==known["row"]
         and A.identity(current["raw"])==known["raw_row_identity"],
         "ESTABLISHED_OWNER_WHOLE_RAW_ROW")
    body=CONFIG["language_steps"][0]["before"]
    need(current["row"]["path"]==LANGUAGE and current["row"]["mode"]=="100644"
         and current["row"]["blob"]==body["git_blob"]
         and current["row"].get("bytes")==body["bytes"]
         and current["row"].get("sha256")==body["sha256"],"ESTABLISHED_225_OWNER_BODY")
    return {"owner_category":"new_files","owner_established":True,"original_path":LANGUAGE,
        "current_subject":body,"source":PRODUCER["source_target"],"input_ledger":A.identity(initial),
        "owners":{k:[{"pointer":r["pointer"],"row":r["row"],
                      "raw_row_identity":A.identity(r["raw"])} for r in values]
                  for k,values in rows.items()},
        "prior_established_owner":copy.deepcopy(known),
        "original_owner_category":"undeclared","original_owner_established":False,
        "new_registration_performed":False}

def modify_language(A,I,E,L,C,repo,current,baseline,before_tree,after_tree,table,bodies,selected,owner):
    before,after=bodies;op=C.table_operation(table)
    physical=C.exact_one_modified(A,I,before_tree,after_tree,op)
    patch=language_inverse(A,I,E,L,C,table,before,after,selected)
    need(len(before_tree)==table["counts"]["base_files"]
         and len(after_tree)==table["counts"]["target_files"],"EXACT_LANGUAGE_PHYSICAL_COUNTS")
    text,doc,locations,arrays,_=E.parse_manifest(current)
    E.logical_current_check(L.PhysicalMigration(repo,doc),A.logical_tree(baseline),A.logical_tree(before_tree))
    need(owner["owner_category"]=="new_files" and owner["current_subject"]==op["before_identity"],
         "ONLY_ESTABLISHED_NEW_OWNER_CONTINUES")
    replacements,additions,rows=C.owner_replacements(A,I,E,L,repo,doc,text,locations,baseline,
                                                    LANGUAGE,before,after,owner)
    need(not any(additions.values()) and not replacements["moves"] and not replacements["edits"]
         and len(replacements["new_files"])==len(rows)==1,"ONE_EXISTING_OWNER_ROW_ONLY")
    spans=E.array_splices(text,"new_files",locations["new_files"],arrays["new_files"],
                         replacements["new_files"],set(),[])
    patches=E.byte_patches(current,text,spans)
    newer=E.forward(current,patches)
    need(len(patches)==1 and len(newer)<=FILE_CAP and L.restore_edits(newer,patches)==current,
         "ONE_WHOLE_OWNER_ROW_INVERSE")
    newdoc=I.parsed(newer)
    need(set(newdoc)==set(doc),"NO_LANGUAGE_STAGE_TOP_LEVEL_ADDITION")
    for key,value in doc.items():
        expected=([replacements["new_files"].get(i,row) for i,row in enumerate(value)]
                  if key=="new_files" else value)
        need(newdoc[key]==expected,"LITERAL_OTHER_LEDGER_DATA:"+key)
    E.logical_current_check(L.PhysicalMigration(repo,newdoc),A.logical_tree(baseline),A.logical_tree(after_tree))
    account={"stage":selected["name"],"path":LANGUAGE,"owner_rows":rows,
             "source_base":table["source_base"],"source_target":table["source_target"],
             "physical_delta":physical,"new_registration_performed":False}
    text,doc,locations,_,_=E.parse_manifest(newer)
    next_owner=C.chained_language_owner(A,L,repo,doc,text,locations,owner,account,after)
    pair={"path":LANGUAGE,"before":A.identity(before),"after":A.identity(after),
          "complete_before_utf8":before.decode("utf-8"),"complete_after_utf8":after.decode("utf-8"),
          "forward":[patch],"whole_inverse":True}
    stage={"stage":selected["name"],"kind":"M","before":A.identity(current),"after":A.identity(newer),
           "coordinate_unit":"original UTF-8 bytes","forward":patches,"whole_inverse":True}
    return newer,stage,account,pair,next_owner

def staged_inverse(A,E,L,initial,final,stages):
    current=initial
    for stage in stages:
        need(A.identity(current)==stage["before"],"ORDERED_STAGE_BEFORE")
        current=E.forward(current,stage["forward"])
        need(A.identity(current)==stage["after"],"ORDERED_STAGE_AFTER")
    need(current==final,"COMPLETE_BATCH_FORWARD")
    for stage in reversed(stages):
        need(A.identity(current)==stage["after"],"ORDERED_INVERSE_AFTER")
        current=L.restore_edits(current,stage["forward"])
        need(A.identity(current)==stage["before"],"ORDERED_INVERSE_BEFORE")
    need(current==initial,"COMPLETE_BATCH_WHOLE_INVERSE")
    return True

def bounded_provenance_context(context):
    need(len(encoded(context))<=PROVENANCE_CONTEXT_CAP,
         "CURRENT_INPUT_PROVENANCE_BOUNDED_128_KIB")
    return context


def publication_fit(raw):
    need(len(raw)<=PUBLICATION_BLOB_CAP,"FINAL_MANIFEST_MEASURED_96_MIB_LIMIT")
    return {"actual_manifest_bytes":len(raw),"publication_blob_bytes":PUBLICATION_BLOB_CAP,
            "remaining_blob_bytes":PUBLICATION_BLOB_CAP-len(raw),
            "actual_pack_bytes":None,"pack_limit_bytes":2147483648,
            "publication_new_bytes":None,"new_payload_limit_bytes":2147483648,
            "publication_authorized":False}


def raw_commit(A,raw,source,parents):
    need(isinstance(raw,bytes) and len(raw)<=1048576
         and hashlib.sha1(b"commit "+str(len(raw)).encode("ascii")+b"\0"+raw).hexdigest()==source["commit"],
         "RAW_SELECTED_COMMIT_IDENTITY")
    lines=raw.split(b"\n\n",1)[0].decode("utf-8",errors="strict").splitlines()
    need([line[5:] for line in lines if line.startswith("tree ")]==[source["tree"]]
         and [line[7:] for line in lines if line.startswith("parent ")]==parents,
         "EXACT_SELECTED_TREE_AND_ORDERED_PARENTS")
    return True

def validate_selection(A,I,selection):
    need(selection.get("schema")==SCHEMA+".selection"
         and selection.get("status")=="INERT_EXACT_REMAINING_TRANSITION_SELECTION"
         and selection.get("libraries")==LIBRARIES and selection.get("producer")==PRODUCER,
         "EXACT_SOURCE_SELECTION")
    need(selection.get("limits")==LIMITS and selection.get("publication_blob_bytes")==PUBLICATION_BLOB_CAP
         and selection.get("inventory_rows")==INVENTORY_CAP
         and selection.get("maximum_tree_rows")==ROW_CAP,"UNCHANGED_BATCH_BOUNDS")
    need(all(selection.get(key) is None for key in
         ("Root_DATA","current_successful_input","execution_authority","native_acceptance",
          "canonical_gate_result","actual_candidate","current_runtime")),"INERT_SELECTION_ONLY")
    need(selection["source_base"]==CONFIG["source_base"]
         and selection["base_files"]==CONFIG["first_files"]
         and selection["final_files"]==CONFIG["final_files"],"FIXED_BATCH_SCOPE")
    need(selection.get("language_plans")==CONFIG["language_steps"],"FOUR_LITERAL_LANGUAGE_PLANS")
    owners=selection["metadata_owners"]
    need(isinstance(owners,list) and len(owners)==2
         and [x.get("name") for x in owners]==["M225-226","M226-240"],"TWO_ACTUAL_METADATA_OWNERS")
    for number,current in enumerate(owners):
        for key in ("table","Root_adoption","source","actual"):
            need(isinstance(current.get(key),dict),"UNBOUND_METADATA_OWNER:"+str(number)+":"+key)
        A.pin(current["table"]["identity"]);A.pin(current["Root_adoption"]["identity"])
        A.pin(current["source"]);A.pin(current["actual"])
    components=selection["A_components"]
    need(isinstance(components,list) and len(components)==len(CONFIG["A_targets"])<=16,
         "FIXED_SELECTED_A_COMPONENTS")
    for number,component in enumerate(components):
        need(component["source_target"]=={"commit":CONFIG["A_targets"][number],
             "tree":CONFIG["A_trees"][number]} and component["added"]==CONFIG["A_counts"][number],
             "FIXED_SELECTED_A_STAGE:"+str(number))
        for key in ("table","Root_adoption","manifest","historical_versions"):
            need(isinstance(component.get(key),dict),"UNBOUND_A_COMPONENT:"+str(number)+":"+key)
            A.pin(component[key]["identity"])
        A.pin(component["source"]);A.pin(component["actual"])
    A.source_tuple(selection["source_target"])
    A.pin(selection["source_contract"]["identity"])
    need(isinstance(selection.get("combined_table"),dict),"UNBOUND_COMBINED_A_TABLE")
    A.pin(selection["combined_table"]["identity"])
    need(selection.get("source_pairs")==4 and selection.get("output_files")==sorted(OUTPUTS)
         and selection.get("registration_calls")==0 and selection.get("original_four_M_calls")==0,
         "EXPLICIT_BATCH_OUTPUT_AND_OWNER_SCOPE")
    return selection

def load_physical_inputs(A,I,root,selection):
    components=[];proofs=[]
    prior=CONFIG["M5_target"]
    for item in selection["A_components"]:
        raw=selected_raw(A,root,item["table"],32*1024*1024);table=I.parsed(raw)
        need(table["source_base"]==prior and table["source_target"]==item["source_target"]
             and table["counts"]["added"]==item["added"],"FIXED_PHYSICAL_A_COMPONENT")
        manifest_raw=selected_raw(A,root,item["manifest"],32*1024*1024)
        history_raw=selected_raw(A,root,item["historical_versions"],16*1024*1024)
        need(item["manifest"]["identity"]==table["origin_manifest"]
             and item["historical_versions"]["identity"]==table["historical_version_provenance"]["identity"],
             "EXACT_MANIFEST_AND_SIDECAR_PINS")
        adoption_raw=selected_raw(A,root,item["Root_adoption"],4*1024*1024)
        adoption=I.parsed(adoption_raw)
        need(adoption.get("schema")=="p196.root-physical-intake-adoption.v1"
             and adoption.get("status")=="ACCEPTED_PHYSICAL_PRESERVATION_INTAKE"
             and adoption.get("owner_agent_id")==879
             and A.source_tuple(adoption["candidate"])==table["source_target"]
             and adoption["source"]==item["source"] and adoption["actual"]==item["actual"],
             "GENUINE_EXACT_A_ADOPTION")
        ledger=adoption["declared_ledger"]
        adopted_table=ledger.get("table",ledger.get("identity",ledger))
        need(adopted_table==item["table"]["identity"],"GENUINE_ADOPTED_A_TABLE")
        components.append({"selection":item,"table":table,"table_pin":item["table"]["identity"],
            "Root_adoption":item["Root_adoption"]["identity"],"manifest":I.parsed(manifest_raw),
            "sidecar":I.parsed(history_raw)})
        proofs.append({"stage":table["stages"][0]["name"],"source":item["source"],"actual":item["actual"],
                       "Root_adoption":item["Root_adoption"]["identity"]})
        prior=table["source_target"]
    combined=combine_tables(A,I,components)
    combined_raw=selected_raw(A,root,selection["combined_table"],32*1024*1024)
    need(I.parsed(combined_raw)==combined and encoded(combined)==combined_raw,
         "COMPLETE_DETERMINISTIC_COMBINED_A_TABLE")
    contract=I.parsed(selected_raw(A,root,selection["source_contract"],1048576))
    need(contract["current_bounds"]==A.LIMITS,"LITERAL_APPEND_CONTRACT")
    stage_proofs=[{"stage":component["table"]["stages"][0]["name"],
        "adoption_file":component["selection"]["Root_adoption"]["file"],
        "adoption":component["Root_adoption"],"source":component["selection"]["source"],
        "actual":component["selection"]["actual"]} for component in components]
    profile=source_profile(A,combined,selection["combined_table"]["identity"],
                           selection["source_contract"]["identity"],stage_proofs)
    A.selected_table(I,profile,combined_raw)
    need(A.physical_adoptions(I,root,profile)==proofs,"LITERAL_A_PHYSICAL_ADOPTION_RECHECK")
    plans=selection["language_plans"]
    for plan in plans:
        selected_raw(A,root,plan["plan"],4*1024*1024)
    tail={"name":"M226-240","counts":{"before":226,"added":14,"after":240},
          "before":plans[1]["before"],"after":plans[3]["after"],
          "patch":{"offset":plans[1]["patch"]["offset"],"old":"",
                   "new":"".join(p["patch"]["new"] for p in plans[1:])},
          "exact_exception_additions":[r for p in plans[1:] for r in p["exact_exception_additions"]],
          "originals":[r for p in plans[1:] for r in p["originals"]],
          "companions":[r for p in plans[1:] for r in p["companions"]],
          "constituent_plans":[p["plan"]["identity"] for p in plans[1:]],
          "intermediate_bodies":[plans[1]["after"],plans[2]["after"]]}
    units=[plans[0],tail];language=[]
    for number,(item,unit) in enumerate(zip(selection["metadata_owners"],units)):
        table=I.parsed(selected_raw(A,root,item["table"],4*1024*1024))
        adoption=I.parsed(selected_raw(A,root,item["Root_adoption"],4*1024*1024))
        expected_base=CONFIG["source_base"] if number==0 else combined["source_target"]
        need(table["source_base"]==expected_base,"EXACT_INTERLEAVED_PHYSICAL_CHAIN")
        if number==0:
            need(table["source_target"]==CONFIG["M5_target"],"ACTUAL_M5_TARGET")
            original=table["original_metadata_plan"]
            need(original.get("identity",original)==plans[0]["plan"]["identity"],"EXACT_ORIGINAL_M5_PLAN")
            if "complete_utf8" in original:
                need(A.identity(original["complete_utf8"].encode("utf-8"))==plans[0]["plan"]["identity"],
                     "LITERAL_EMBEDDED_M5_PLAN")
        else:
            need(table["constituent_original_plans"]==dict(zip(("rows226_to230","rows230_to235","rows235_to240"),unit["constituent_plans"]))
                 and table["whole_intermediate_bodies"]==dict(zip(("rows230","rows235"),unit["intermediate_bodies"])),
                 "SINGLE_OWNER_THREE_PLANS_AND_TWO_INTERMEDIATE_BODIES")
            need(table.get("intermediate_owner_commits")==[]
                 and table["current_A_join"]=={"target":combined["source_target"],
                    "table":components[-1]["table_pin"],"Root_adoption":None}
                 and adoption.get("A_intake_adoption")==components[-1]["Root_adoption"],
                 "GENUINE_LATER_A_ADOPTION_WITH_LITERAL_AUTHOR_NULL")
            original=table["original_metadata_plan"]
            A.authenticate(original["complete_utf8"].encode("utf-8"),original["identity"],
                           "whole original composite language plan")
            composite=I.parsed(original["complete_utf8"].encode("utf-8"))
            need(original["identity"]==table["physical_proof"]["original_metadata_plan"]
                 and composite["constituent_original_plans"]==table["constituent_original_plans"]
                 and composite["whole_intermediate_bodies"]==table["whole_intermediate_bodies"]
                 and composite["whole_byte_inverse"]==table["whole_byte_inverse"]
                 and composite["before"]==unit["before"] and composite["after"]==unit["after"],
                 "COMPLETE_ORIGINAL_COMPOSITE_PLAN")
            steps=table["constituent_stage_order"]
            need(len(steps)==3 and steps==composite["constituent_stage_order"],
                 "EXACT_THREE_CONSTITUENT_PROOFS")
            for step,plan in zip(steps,plans[1:]):
                need(step["original_plan"]==plan["plan"]["identity"]
                     and step["before"]==plan["before"] and step["after"]==plan["after"]
                     and step["rows_before"]==plan["counts"]["before"]
                     and step["rows_after"]==plan["counts"]["after"]
                     and step["exact_insertion"]["utf8_offset"]==plan["patch"]["offset"]
                     and step["exact_insertion"]["complete_utf8"]==plan["patch"]["new"]
                     and step["exact_insertion"]["bytes"]==len(plan["patch"]["new"].encode("utf-8"))
                     and step.get("original_owner_commit") is None,
                     "EXACT_CONSTITUENT_WITH_NO_INTERMEDIATE_OWNER")
        need(adoption.get("schema")=="p196.root-physical-metadata-adoption.v1"
             and adoption.get("status")=="ACCEPTED_PHYSICAL_METADATA_TRANSITION"
             and adoption.get("owner_agent_id")==879
             and A.source_tuple(adoption["candidate"])==table["source_target"]
             and adoption["base"]==table["source_base"]
             and adoption["exact_transition_table"]==item["table"]["identity"]
             and adoption["source"]==item["source"] and adoption["actual"]==item["actual"]
             and adoption["before"]==unit["before"] and adoption["after"]==unit["after"]
             and adoption["physical_delta"]=={"added":0,"modified":1,"deleted":0}
             and adoption["whole_forward_inverse_verified"] is True,
             "GENUINE_EXACT_LANGUAGE_ADOPTION")
        language.append({"selection":unit,"owner_selection":item,"table":table})
    need(language[-1]["table"]["source_target"]==selection["source_target"]
         and language[-1]["table"]["counts"]["target_files"]==selection["final_files"],
         "EXACT_FINAL_LANGUAGE_TARGET")
    return components,combined,profile,proofs,language

def input_scope(A,I,selection,selection_pin,binding_raw,adoption_raw):
    binding=I.parsed(binding_raw)
    need(binding.get("schema")=="p196.ledger-append.input-binding.v1"
         and binding.get("status")=="ROOT_SELECTED_COMPLETE_SUCCESSFUL_LEDGER_INPUT"
         and binding.get("profile")==selection_pin and binding.get("input_kind")=="ledger-append"
         and binding.get("source_base")==PRODUCER["source_target"]
         and binding.get("source_target")==selection["source_target"]
         and binding.get("execution_authority") is None,"GENUINE_BATCH_INPUT_BINDING")
    A.authenticate(adoption_raw,binding["Root_DATA_adoption"],"current1281 genuine Root DATA")
    data=I.parsed(adoption_raw)
    need(data.get("schema")=="p196.Root-ledger-input-DATA.v1"
         and data.get("status")=="ACCEPTED_COMPLETE_SUCCESSFUL_LEDGER_SOURCE_EXPORT"
         and data.get("author")=="/root" and data.get("input_kind")=="ledger-append"
         and data.get("source_program")==PRODUCER["program"]
         and data.get("source_target")==PRODUCER["source_target"]
         and data.get("producer_SOURCE")==PRODUCER["SOURCE"]
         and data.get("producer_SOURCE_adoption")==PRODUCER["Root_SOURCE"]
         and type(data.get("actual_source_process_exit")) is int
         and data["actual_source_process_exit"]==0 and data.get("actual_source_process_complete") is True
         and data.get("native_acceptance") is None and data.get("execution_authority") is None,
         "CURRENT1281_TYPED_ROOT_DATA")
    files=binding.get("source_input_files")
    need(isinstance(files,dict) and set(files)==A.APPEND_FILES and data.get("source_input_files")==files
         and binding.get("current_successful_input")==data.get("current_successful_input")==
             files["appended.manifest.json"],"CURRENT1281_EIGHT_OUTPUTS")
    for value in files.values():A.pin(value)
    bridge=data.get("append_input_custody")
    need(isinstance(bridge,dict) and bridge.get("schema")==SCHEMA+".current1281-input"
         and bridge.get("consumed_source")==PRODUCER["SOURCE"]
         and bridge.get("producer_source_adoption")==PRODUCER["Root_SOURCE"]
         and bridge.get("prior_metadata_DATA")==PRODUCER["previous_DATA"]
         and bridge.get("owned_cases")==PRODUCER["required_actual_cases"]
         and bridge.get("owned_cases_complete") is True
         and bridge.get("new_registration_performed") is False
         and bridge.get("original_owner_category")=="undeclared"
         and bridge.get("original_owner_established") is False
         and bridge.get("native_acceptance") is None,"CURRENT1281_COMPLETE_TYPED_CUSTODY")
    observations=bridge.get("source_observations")
    need(isinstance(observations,dict) and set(observations)==OBSERVATIONS,
         "COMPLETE_CURRENT1281_OBSERVATION_DOMAIN")
    for value in observations.values():A.pin(value)
    need(sum(x["bytes"] for x in list(files.values())+list(observations.values()))<=TOTAL_CAP,
         "SELECTED_INPUT_TOTAL_CAP")
    job=bridge.get("same_job")
    need(isinstance(job,dict) and set(job)=={"run_id","run_attempt","job_id","activation_commit"}
         and all(type(job[k]) is int and job[k]>0 for k in ("run_id","run_attempt","job_id"))
         and A.digest(job["activation_commit"],40),"EXACT_CURRENT1281_JOB")
    guard=bridge.get("guard_observation")
    need(isinstance(guard,dict) and guard.get("same_job")==job
         and guard.get("count")==guard.get("passed")==12 and guard.get("successful") is True
         and all(type(guard.get(k)) is int for k in ("count","passed","failures","errors","skips"))
         and guard.get("failures")==guard.get("errors")==guard.get("skips")==0,
         "GENUINE_LATER_TWELVE_GUARD_CASES")
    A.pin(guard["evidence"])
    custody=bridge.get("git_custody")
    need(isinstance(custody,dict) and set(custody)>=
         {"candidate","custody","catalog","selected_files","catalog_files","catalog_parts"},
         "TYPED_CURRENT1281_GIT_CUSTODY")
    for key in ("candidate","custody"):A.source_tuple(custody[key])
    A.pin(custody["catalog"])
    expected={**files,**{"observations/"+name:pin for name,pin in observations.items()}}
    need(set(custody["selected_files"])==set(expected),"COMPLETE_SELECTED_GZIP_DOMAIN")
    paths=[]
    for name,value in custody["selected_files"].items():
        need(set(value)=={"catalog_path","identity"} and value["identity"]==expected[name],
             "EXACT_SELECTED_GZIP_IDENTITY")
        paths.append(A.safe_path(value["catalog_path"]))
    need(len(paths)==len(set(paths)),"UNIQUE_SELECTED_CATALOG_PATHS")
    need(data.get("actual_candidate")==custody["candidate"] and data.get("actual_custody")==custody["custody"],
         "GENUINE_ACTUAL_CANDIDATE_AND_CUSTODY")
    return binding,data,bridge,custody,expected

def catalog_members(A,I,M,raw,custody,expected):
    A.authenticate(raw,custody["catalog"],"whole current1281 catalog")
    catalog=I.parsed(raw)
    need(catalog.get("schema")=="p196.ledger-append.runtime.v1.Git-custody"
         and catalog.get("candidate")==custody["candidate"]
         and catalog.get("source")==PRODUCER["SOURCE"]
         and catalog.get("Root_DATA")==PRODUCER["previous_DATA"]
         and catalog.get("native_acceptance") is None and catalog.get("full_generation") is None,
         "CURRENT1281_CATALOG_SOURCE_SCOPE")
    rows=catalog.get("files")
    need(isinstance(rows,list) and 0<len(rows)<=M.METADATA_TRANSPORT_LIMITS["catalog_files"]
         and len(rows)==custody["catalog_files"],"COMPLETE_CATALOG_FILE_COUNT")
    paths=set();parts=set();total=compressed_total=0
    typed={"catalog.json":{"mode":"100644","git_blob":custody["catalog"]["git_blob"],
                          "bytes":custody["catalog"]["bytes"]}}
    selected={};wanted={r["catalog_path"]:name for name,r in custody["selected_files"].items()}
    for row in rows:
        path=A.safe_path(row["path"])
        need(path not in paths,"DUPLICATE_CATALOG_FILE");paths.add(path)
        need(row["compression"]=="gzip" and row["whole_inverse_verified"] is True,
             "CATALOG_TYPED_GZIP")
        # Catalog bodies may exceed helper FILE_CAP; only selected bodies use that lower cap.
        for key in ("identity","compressed_identity"):
            value=row[key]
            need(isinstance(value,dict) and set(value)=={"bytes","sha256","git_blob"}
                 and type(value["bytes"]) is int and 0<=value["bytes"]<=536870912
                 and A.digest(value["sha256"],64) and A.digest(value["git_blob"],40),
                 "CATALOG_WHOLE_IDENTITY")
        total+=row["identity"]["bytes"];compressed_total+=row["compressed_identity"]["bytes"]
        need(total<=3221225472 and compressed_total<=2147483648,"COMPLETE_CATALOG_TOTALS")
        offset=0
        need(isinstance(row["parts"],list) and row["parts"],"GZIP_PART_DOMAIN")
        for part in row["parts"]:
            name=A.safe_path(part["path"]);value=A.pin(part["identity"])
            need(name not in parts and name!="catalog.json" and name.startswith("files/")
                 and part["offset"]==offset and 0<value["bytes"]<=8388608,
                 "EXACT_GZIP_PART_PATH_OFFSET_AND_BOUND")
            parts.add(name);offset+=value["bytes"]
            need(len(parts)<=4095,"CATALOG_PART_COUNT_CAP")
            typed[name]={"mode":"100644","git_blob":value["git_blob"],"bytes":value["bytes"]}
        need(offset==row["compressed_identity"]["bytes"],"COMPLETE_GZIP_PART_COVERAGE")
        if path in wanted:
            name=wanted[path]
            need(row["identity"]==expected[name] and row["identity"]["bytes"]<=FILE_CAP,
                 "SELECTED_WHOLE_OUTPUT_IDENTITY")
            selected[name]=row
    need(len(parts)==custody["catalog_parts"] and set(selected)==set(expected),
         "EXACT_CATALOG_SELECTED_AND_PART_DOMAINS")
    need(sum(r["compressed_identity"]["bytes"] for r in selected.values())<=TOTAL_CAP,
         "SELECTED_COMPRESSED_TOTAL")
    need(I.hierarchy_hash(typed)==custody["custody"]["tree"],"COMPLETE_DECLARED_CUSTODY_ROOT")
    return catalog,typed,selected

def current_observations(A,I,M,bridge,custody,records):
    need(set(records)==OBSERVATIONS,"ALL_CURRENT1281_OBSERVATIONS")
    values={}
    for name,row in records.items():
        need(set(row)=={"identity","complete_utf8"}
             and row["identity"]==bridge["source_observations"][name],
             "OBSERVATION_IDENTITY_JOIN")
        raw=row["complete_utf8"].encode("utf-8")
        A.authenticate(raw,row["identity"],"whole current1281 observation/"+name)
        values[name]=raw
    execution=I.parsed(values["execution.json"]);controls=I.parsed(values["Root-controls.json"])
    candidate=I.parsed(values["candidate.json"]);job=bridge["same_job"]
    need(execution.get("schema")=="p196.ledger-append.runtime.v1.execution"
         and execution.get("controller_event",{}).get("run_id")==job["run_id"]
         and execution["controller_event"].get("attempt")==job["run_attempt"]
         and execution["controller_event"].get("controller")==job["activation_commit"]
         and execution.get("controls")==A.identity(values["Root-controls.json"])
         and execution.get("specification")==PRODUCER["current_spec"]
         and execution.get("fixed_source_target")==PRODUCER["source_target"]
         and execution.get("candidate")==candidate==custody["candidate"]
         and execution.get("native_commands")==0
         and execution.get("original_artifact_requests")==execution.get("original_log_requests")==0
         and execution.get("full_generation") is None and execution.get("final_context_acceptance") is None,
         "EXACT_CURRENT1281_EXECUTION")
    need(controls.get("controller_source")==PRODUCER["SOURCE"]
         and controls.get("root_source_review")==PRODUCER["Root_SOURCE"]
         and controls.get("specification")==PRODUCER["current_spec"]
         and controls.get("bundle_files")==PRODUCER["bundle_files"]
         and controls.get("input_DATA_adoption")==PRODUCER["previous_DATA"],
         "EXACT_CURRENT1281_CONTROLS")
    raw_commit(A,values["candidate-commit.raw"],candidate,[PRODUCER["source_target"]["commit"]])
    cases={}
    for suite,count in (("append",52),("wrapper",30)):
        result=I.parsed(values[suite+"-cases.json"]);methods=result.get("methods")
        need(result.get("schema")=="p196.ledger-append.runtime.v1.owned-cases"
             and result.get("suite")==suite and type(result.get("count")) is int and result["count"]==count
             and result.get("complete") is True and result.get("successful") is True
             and all(type(result.get(k)) is int and result[k]==0
                     for k in ("failures","errors","skips","native_commands"))
             and isinstance(methods,list) and len(methods)==len(set(methods))==count
             and sorted(x.rsplit(".",1)[-1] for x in methods)==sorted(PRODUCER["case_names"][suite]),
             "EXACT_CURRENT1281_CASE_NAMES:"+suite)
        phase=M.metadata_phase(I,values[suite+"-cases-phase.json"],values[suite+"-cases-stdout.txt"],
                               values[suite+"-cases-stderr.txt"],"-cases-"+suite)
        need(execution["phases"].count(phase["complete_record"])==1,"SAME_JOB_CASE_PHASE:"+suite)
        label=phase["complete_record"]["label"]
        for suffix,ext in (("phase","result.json"),("stdout","stdout"),("stderr","stderr")):
            name="observations/"+suite+"-cases-"+suffix+(".json" if suffix=="phase" else ".txt")
            need(custody["selected_files"][name]["catalog_path"]=="phases/"+label+"."+ext,
                 "EXACT_CURRENT1281_CASE_STREAM_LOCATION")
        cases[suite]={"count":count,"report":A.identity(values[suite+"-cases.json"]),"phase":phase["identity"]}
    phase=M.metadata_phase(I,values["append-phase.json"],values["append-stdout.txt"],
                           values["append-stderr.txt"],"-accepted-ledger-append")
    need(execution["phases"].count(phase["complete_record"])==1
         and bridge["source_phase"]==phase,"SAME_JOB_SUCCESSFUL_APPEND_PHASE")
    for suffix,ext in (("phase","result.json"),("stdout","stdout"),("stderr","stderr")):
        name="observations/append-"+suffix+(".json" if suffix=="phase" else ".txt")
        need(custody["selected_files"][name]["catalog_path"]==
             "phases/"+phase["complete_record"]["label"]+"."+ext,"EXACT_APPEND_STREAM_LOCATION")
    files={name:custody["selected_files"][name]["identity"] for name in A.APPEND_FILES}
    export=execution.get("append_export")
    need(isinstance(export,dict) and export.get("actual_append_complete") is True
         and export.get("complete_original_outputs")==files
         and export.get("terminal")==files["terminal.json"] and export.get("report")==files["append-report.json"]
         and export.get("source_process")==phase["complete_record"],"COMPLETE_CURRENT1281_EXPORT")
    gates=execution.get("canonical_gates")
    need(gates==bridge["canonical_gates"] and isinstance(gates,dict)
         and set(gates)=={"physical-migration","preservation"},"CURRENT1281_EXACT_GATE_DOMAIN")
    for gate in gates.values():
        need(type(gate.get("exit_code")) is int and gate["exit_code"]==0
             and gate.get("status")=="PASS" and gate.get("scope")==candidate,"CURRENT1281_GATES_PASS")
    need(execution.get("status")=="EXACT_MAP_AND_CURRENT_TWO_GATES_PASS",
         "CURRENT1281_SUCCESSFUL_INTEGRATION")
    return {"same_job":job,"source":PRODUCER["SOURCE"],"source_cases":cases,
        "source_case_count":82,"later_guard_cases":bridge["guard_observation"],
        "canonical_gates":gates,"native_acceptance_transferred":False}

def restore_input(A,I,M,R,repo,out,selection,selection_pin,binding_raw,adoption_raw,self_pin):
    binding,data,bridge,custody,expected=input_scope(A,I,selection,selection_pin,binding_raw,adoption_raw)
    repo=Path(repo).resolve(strict=True);out=Path(out).absolute()
    parent=out.parent.resolve(strict=True)
    need(repo.is_dir() and parent.is_dir() and not out.exists() and not out.is_symlink()
         and not parent.is_relative_to(repo),"FRESH_EXTERNAL_BATCH_INPUT")
    out=parent/out.name;out.mkdir(mode=0o700)
    evidence=out/"evidence";evidence.mkdir(mode=0o700)
    export=out/"export";export.mkdir(mode=0o700)
    commit_raw=R.git_read(repo,["cat-file","commit",custody["custody"]["commit"]],1048576)
    raw_commit(A,commit_raw,custody["custody"],[custody["candidate"]["commit"]])
    R.write_new(evidence/"custody-commit.raw",commit_raw,1048576)
    tree_raw=R.git_read(repo,["ls-tree","-r","-l","-z","--full-tree",custody["custody"]["tree"]],33554432)
    actual=R.typed_tree(M,I,tree_raw,custody["custody"]["tree"])
    R.write_new(evidence/"custody-tree.raw",tree_raw,33554432)
    need(actual.get("catalog.json")=={"mode":"100644","git_blob":custody["catalog"]["git_blob"],
                                    "bytes":custody["catalog"]["bytes"]},"ACTUAL_CATALOG_TYPED_LEAF")
    catalog_raw=R.git_read(repo,["cat-file","blob",custody["catalog"]["git_blob"]],custody["catalog"]["bytes"])
    catalog,declared,selected=catalog_members(A,I,M,catalog_raw,custody,expected)
    need(actual==declared,"EVERY_ACTUAL_CUSTODY_LEAF")
    R.write_new(export/"transport-catalog.json",catalog_raw,16777216)
    proofs={};observations={};total=0
    for name,row in sorted(selected.items()):
        total+=row["identity"]["bytes"];need(total<=TOTAL_CAP,"RESTORED_TOTAL_CAP")
        destination=export/name
        proofs[name]=R.inflate_member(A,repo,row,destination,R.git_read)
        if name.startswith("observations/"):
            raw=R.read_regular(destination,16777216)
            A.authenticate(raw,expected[name],"whole restored observation")
            observations[name[len("observations/"):]]={"identity":expected[name],
                                                       "complete_utf8":raw.decode("utf-8",errors="strict")}
    observed=current_observations(A,I,M,bridge,custody,observations)
    need(catalog["canonical_gates"]==observed["canonical_gates"],"CATALOG_CURRENT_GATES")
    receipt={"schema":SCHEMA+".input-restoration","status":"RESTORED_EXACT_CURRENT1281_APPEND",
        "reader":self_pin,"literal_gzip_reader":LIBRARIES["restore_metadata_custody.py"],
        "selection":selection_pin,"binding":A.identity(binding_raw),"Root_DATA":A.identity(adoption_raw),
        "custody":custody["custody"],"candidate":custody["candidate"],"catalog":custody["catalog"],
        "typed_tree":custody["custody"]["tree"],"selected_gzip_members":proofs,
        "complete_observations":observations,"runtime_observation":observed,
        "original_requests":0,"repository_mutated":False,"git_objects_created":False,
        "refs_changed":False,"native_commands":0}
    R.write_new(export/"transport.json",encoded(receipt),16777216)
    need({p.name for p in export.iterdir()}==A.APPEND_FILES|{"observations","transport.json","transport-catalog.json"}
         and {p.name for p in (export/"observations").iterdir()}==OBSERVATIONS,"EXACT_RESTORED_INPUT_DOMAIN")
    return receipt

def admit_input(A,I,E,L,C,M,repo,folder,selection,selection_pin,binding_raw,adoption_raw,baseline,self_pin):
    binding,data,bridge,custody,expected=input_scope(A,I,selection,selection_pin,binding_raw,adoption_raw)
    need(folder.is_dir() and not folder.is_symlink()
         and {p.name for p in folder.iterdir()}==A.APPEND_FILES|{"observations","transport.json","transport-catalog.json"},
         "RESTORED_INPUT_DOMAIN")
    view={"input_kind":"ledger-append","source_base":PRODUCER["source_target"],
          "source_target":selection["source_target"],"predecessor_table":PRODUCER["table"]}
    initial,context=A.input_custody(I,E,L,folder,view,selection_pin,binding_raw,adoption_raw,PRODUCER["program"])
    report=I.parsed(A.read_file(folder/"append-report.json",16777216))
    need(report["profile"]==PRODUCER["profile"] and report["table"]==PRODUCER["table"]
         and report["whole_old_bytes_preserved"] is True,"EXACT_CURRENT1281_APPEND_PROGRAM")
    before=A.read_file(folder/"input.manifest.json")
    A.authenticate(before,PRODUCER["previous_manifest"],"exact current95 metadata manifest")
    receipt_raw=A.read_file(folder/"transport.json",16777216);receipt=I.parsed(receipt_raw)
    need(receipt["schema"]==SCHEMA+".input-restoration"
         and receipt["status"]=="RESTORED_EXACT_CURRENT1281_APPEND"
         and receipt["reader"]==self_pin and receipt["literal_gzip_reader"]==LIBRARIES["restore_metadata_custody.py"]
         and receipt["selection"]==selection_pin and receipt["binding"]==A.identity(binding_raw)
         and receipt["Root_DATA"]==A.identity(adoption_raw)
         and receipt["custody"]==custody["custody"] and receipt["candidate"]==custody["candidate"]
         and receipt["catalog"]==custody["catalog"] and receipt["typed_tree"]==custody["custody"]["tree"]
         and receipt["original_requests"]==0 and receipt["repository_mutated"] is False
         and receipt["git_objects_created"] is False and receipt["refs_changed"] is False
         and receipt["native_commands"]==0,"EXACT_CURRENT_RESTORATION_RECEIPT")
    catalog_raw=A.read_file(folder/"transport-catalog.json",16777216)
    catalog,_,selected=catalog_members(A,I,M,catalog_raw,custody,expected)
    proofs={name:{"catalog_path":row["path"],"identity":row["identity"],
        "compressed_identity":row["compressed_identity"],"parts":row["parts"],
        "whole_gzip_inverse":True,"gzip_CRC_verified":True} for name,row in selected.items()}
    need(receipt["selected_gzip_members"]==proofs,"EVERY_SELECTED_GZIP_WHOLE_PROOF")
    need(context["input_candidate_tree"]==custody["candidate"]["tree"],"INPUT_PLAN_ACTUAL_CANDIDATE_TREE")
    records={}
    need((folder/"observations").is_dir() and not (folder/"observations").is_symlink()
         and {p.name for p in (folder/"observations").iterdir()}==OBSERVATIONS,
         "EXACT_CURRENT_OBSERVATION_DIRECTORY")
    for name,pin in bridge["source_observations"].items():
        raw=A.read_file(folder/"observations"/name,16777216);A.authenticate(raw,pin,name)
        records[name]={"identity":pin,"complete_utf8":raw.decode("utf-8",errors="strict")}
    need(records==receipt["complete_observations"],"WHOLE_RESTORED_OBSERVATIONS_LITERAL")
    observed=current_observations(A,I,M,bridge,custody,records)
    need(receipt["runtime_observation"]==observed and catalog["canonical_gates"]==observed["canonical_gates"],
         "ACTUAL_RESTORED_RUNTIME_CUSTODY")
    owner=derive_established_owner(A,I,E,L,C,repo,initial,report,baseline)
    context.update({"typed_restoration":A.identity(receipt_raw),"current1281_runtime":observed,
                    "prior_metadata_input":PRODUCER["previous_DATA"],"established_owner":owner,
                    "new_registration_performed":False,"old_four_M_reexecuted":False})
    return initial,context,owner


def constituent_language_proofs(A,I,E,L,plans,read_blob,language):
    need(plans==CONFIG["language_steps"] and len(language)==2,"FIXED_CONSTITUENT_PLAN_DOMAIN")
    pairs=[];previous=None
    for number,selected in enumerate(plans):
        before=read_blob(selected["before"]["git_blob"],selected["before"]["bytes"])
        after=read_blob(selected["after"]["git_blob"],selected["after"]["bytes"])
        A.authenticate(before,selected["before"],"whole constituent before")
        A.authenticate(after,selected["after"],"whole constituent after")
        if previous is not None:need(before==previous,"EXACT_MIDDLE_BODY_CHAIN")
        old,new=I.parsed(before),I.parsed(after);counts=selected["counts"]
        need((counts["before"],counts["added"],counts["after"])==
             ((225,1,226),(226,4,230),(230,5,235),(235,5,240))[number],
             "EXACT_CONSTITUENT_LANGUAGE_COUNTS")
        need(len(old["exceptions"])==counts["before"] and len(new["exceptions"])==counts["after"]
             and new["exceptions"]==old["exceptions"]+selected["exact_exception_additions"],
             "CONSTITUENT_EXACT_ROWS")
        need({k:v for k,v in old.items() if k!="exceptions"}==
             {k:v for k,v in new.items() if k!="exceptions"},"CONSTITUENT_OTHER_FIELDS_LITERAL")
        patch=selected["patch"]
        need(patch["old"]=="" and E.forward(before,[patch])==after
             and L.restore_edits(after,[patch])==before,"CONSTITUENT_WHOLE_INVERSE")
        physical=language[0 if number==0 else 1]["table"]
        pairs.append({"path":LANGUAGE,"plan":selected["plan"]["identity"],
            "before":selected["before"],"after":selected["after"],
            "complete_before_utf8":before.decode("utf-8"),"complete_after_utf8":after.decode("utf-8"),
            "forward":[patch],"whole_inverse":True,
            "actual_owner":{"base":physical["source_base"],"target":physical["source_target"]},
            "constituent_only":number>0,"no_intermediate_owner_commits_asserted":True})
        previous=after
    return pairs

def compose_batch(A,I,E,L,C,repo,initial,baseline,trees,selection,components,combined,
                  append_profile,physical_adoptions,language,context,owner,read_blob):
    need(len(initial)<=INPUT_MANIFEST_BOUND,"CURRENT1281_INPUT_WITHIN_DERIVED_BOUND")
    bounded_provenance_context(context)
    original_text,original_doc,_,_,_=E.parse_manifest(initial)
    need(original_doc.get("schema_version")==1 and original_doc.get("base_commit")==A.BASELINE
         and isinstance(original_doc.get(PRESERVED),dict)
         and isinstance(original_doc.get(OLD_METADATA_KEY),dict),"COMPLETE_ESTABLISHED_LEDGER_INPUT")
    key="accepted_remaining_transition_batch_"+A.identity(encoded(selection))["git_blob"]
    need(key not in original_doc and append_profile["continuation_key"] not in original_doc,
         "BATCH_NOT_PREVIOUSLY_APPLIED")
    current=initial;stages=[];accounts=[];reading_proofs=[]
    pairs=constituent_language_proofs(A,I,E,L,selection["language_plans"],read_blob,language)
    first=language[0];table=first["table"];selected=first["selection"]
    bodies=(read_blob(selected["before"]["git_blob"],selected["before"]["bytes"]),
            read_blob(selected["after"]["git_blob"],selected["after"]["bytes"]))
    current,stage,account,pair,owner=modify_language(A,I,E,L,C,repo,current,baseline,
        trees[table["source_base"]["commit"]],trees[table["source_target"]["commit"]],
        table,bodies,selected,owner)
    stages.append(stage);accounts.append(account)
    reading_proofs.append(companion_membership(A,selected,
        trees[table["source_base"]["commit"]],trees[table["source_target"]["commit"]],read_blob))
    owner["source"]=table["source_target"];owner["input_ledger"]=A.identity(current)
    intermediate={"schema":SCHEMA+".same-job-intermediate","kind":"language-owner-afterimage",
        "initial_Root_DATA":context["Root_DATA_adoption"],"initial_input":A.identity(initial),
        "stage":stage["stage"],"before":stage["before"],"after":stage["after"],
        "source_target":table["source_target"],"whole_inverse_to_initial":True,
        "new_Root_DATA_claimed":False,"native_acceptance":None}
    previous=current
    current,patches,append_account=A.append_document(I,E,L,repo,current,baseline,
        trees[combined["source_base"]["commit"]],trees[combined["source_target"]["commit"]],
        append_profile,combined,intermediate,physical_adoptions)
    stages.append({"stage":"combined-A-only","kind":"A","before":A.identity(previous),
        "after":A.identity(current),"coordinate_unit":"original UTF-8 bytes",
        "forward":patches,"whole_inverse":True})
    accounts.append({"stage":"combined-A-only","kind":"A","accounting":append_account})
    text,doc,locations,_,_=E.parse_manifest(current)
    owner=C.chained_language_owner(A,L,repo,doc,text,locations,owner,account,bodies[1])
    owner["source"]=combined["source_target"];owner["input_ledger"]=A.identity(current)
    for entry in language[1:]:
        selected=entry["selection"];table=entry["table"]
        bodies=(read_blob(selected["before"]["git_blob"],selected["before"]["bytes"]),
                read_blob(selected["after"]["git_blob"],selected["after"]["bytes"]))
        current,stage,account,pair,owner=modify_language(A,I,E,L,C,repo,current,baseline,
            trees[table["source_base"]["commit"]],trees[table["source_target"]["commit"]],
            table,bodies,selected,owner)
        stages.append(stage);accounts.append(account)
        reading_proofs.append(companion_membership(A,selected,
            trees[table["source_base"]["commit"]],trees[table["source_target"]["commit"]],read_blob))
        owner["source"]=table["source_target"];owner["input_ledger"]=A.identity(current)
    need([row["kind"] for row in stages]==["M","A","M"],"FIXED_M_A_M_ORDER")
    text,doc,_,_,close=E.parse_manifest(current)
    provenance={"schema":SCHEMA+".continuation","status":"EXACT_BATCH_SOURCE_EXPORT_CURRENT_GATES_PENDING",
        "initial_input":A.identity(initial),"selection":A.identity(encoded(selection)),
        "source_base":selection["source_base"],"source_target":selection["source_target"],
        "input_custody":context,"A_table":selection["combined_table"]["identity"],
        "A_components":[{"table":c["table_pin"],"Root_adoption":c["Root_adoption"]} for c in components],
        "language_tables":[{"name":m["selection"]["name"],"table":m["owner_selection"]["table"]["identity"],
                           "Root_adoption":m["owner_selection"]["Root_adoption"]["identity"]} for m in language],
        "ordered_manifest_stages":[{k:r[k] for k in ("stage","kind","before","after")} for r in stages],
        "one_established_owner_continues":True,"new_registration_performed":False,
        "original_four_M_reexecuted":False,"original_owner_category":"undeclared",
        "original_owner_established":False,"all_prior_227_approvals_literal":True,
        "native_acceptance":None,"canonical_gate_result":None}
    insertion=",\n  "+json.dumps(key)+": "+json.dumps(provenance,ensure_ascii=False,indent=2,
                      allow_nan=False).replace("\n","\n  ")+"\n"
    patches=E.byte_patches(current,text,[(close,close,insertion,"top-level/"+key)])
    final=E.forward(current,patches)
    need(len(patches)==1 and patches[0]["old"]=="" and L.restore_edits(final,patches)==current,
         "ONE_EXPLICIT_BATCH_PROVENANCE_INSERTION")
    stages.append({"stage":"batch-provenance","kind":"provenance","before":A.identity(current),
        "after":A.identity(final),"coordinate_unit":"original UTF-8 bytes",
        "forward":patches,"whole_inverse":True})
    staged_inverse(A,E,L,initial,final,stages)
    final_doc=I.parsed(final)
    need(set(final_doc)==set(original_doc)|{key,append_profile["continuation_key"]},
         "EXACT_FINAL_TOP_LEVEL_ADDITIONS")
    for name,value in original_doc.items():
        if name!="new_files":
            need(final_doc[name]==value,"ORIGINAL_TOP_LEVEL_LITERAL:"+name)
    expected=copy.deepcopy(original_doc["new_files"])
    pointer=owner["owners"]["new_files"][0]["pointer"]
    need(pointer[0]=="new_files" and type(pointer[1]) is int and 0<=pointer[1]<len(expected),
         "ESTABLISHED_OWNER_INDEX_RETAINED")
    expected[pointer[1]]=owner["owners"]["new_files"][0]["row"]
    need(final_doc["new_files"]==expected+combined["new_files"],"ONLY_OWNER_AND_DECLARED_A_ROWS")
    need(final_doc[PRESERVED]==original_doc[PRESERVED]
         and final_doc[OLD_METADATA_KEY]==original_doc[OLD_METADATA_KEY],
         "LITERAL_227_AND_ORIGINAL_FOUR_M_HISTORY")
    E.logical_current_check(L.PhysicalMigration(repo,final_doc),A.logical_tree(baseline),
                            A.logical_tree(trees[selection["source_target"]["commit"]]))
    owner["input_ledger"]=A.identity(final)
    fit=publication_fit(final)
    return final,stages,accounts,pairs,reading_proofs,owner,fit,key

def emit(A,out,name,raw):
    need(name in OUTPUTS|{"failure.json"} and name not in STATE["outputs"],"UNIQUE_BOUNDED_OUTPUT")
    need(len(raw)<=FILE_CAP and len(STATE["outputs"])<9
         and sum(p["bytes"] for p in STATE["outputs"].values())+len(raw)<=TOTAL_CAP,
         "FIXED_OUTPUT_COUNT_AND_BYTES")
    path=out/name;need(not path.exists() and not path.is_symlink(),"FRESH_OUTPUT_FILE")
    with path.open("xb") as stream:
        need(stream.write(raw)==len(raw),"COMPLETE_OUTPUT_WRITE")
        stream.flush();os.fsync(stream.fileno())
    pin=A.identity(raw);A.authenticate(A.read_file(path),pin,"whole output/"+name)
    STATE["outputs"][name]=pin
    return pin

def selected_producer(A,I,root,selection):
    expected={"SOURCE":PRODUCER["SOURCE"],"Root_SOURCE":PRODUCER["Root_SOURCE"],
              "Root_INPUT":PRODUCER["Root_INPUT"],"previous_DATA":PRODUCER["previous_DATA"]}
    need(set(selection["producer_inputs"])==set(expected),"COMPLETE_PRODUCER_SOURCE_DOMAIN")
    for name,pin in expected.items():
        selected=selection["producer_inputs"][name]
        need(selected["identity"]==pin,"EXACT_PRODUCER_SOURCE_PIN:"+name)
        selected_raw(A,root,selected,4*1024*1024)
    need(selection["libraries"]==LIBRARIES,"ALL_LITERAL_PROGRAMS_SELECTED")

def run(args):
    sys.dont_write_bytecode=True
    root=Path(args.inputs).resolve(strict=True)
    A,I,E,L,C,M,R=load_libraries(root)
    I.install_limits()
    need(A.LIMITS==LIMITS and A.FILE_CAP==FILE_CAP and A.TOTAL_CAP==TOTAL_CAP
         and A.ROW_CAP==ROW_CAP,"LITERAL_HELPER_RESOURCE_LIMITS")
    self_pin=A.identity(A.read_file(Path(__file__)))
    selection_raw=A.read_file(args.selection,4*1024*1024)
    binding_raw=A.read_file(args.binding,4*1024*1024)
    need(A.digest(args.selection_sha256,64) and A.identity(selection_raw)["sha256"]==args.selection_sha256,
         "SELECTED_SELECTION_WHOLE_SHA")
    need(A.digest(args.binding_sha256,64) and A.identity(binding_raw)["sha256"]==args.binding_sha256,
         "SELECTED_ROOT_INPUT_WHOLE_SHA")
    selection=validate_selection(A,I,I.parsed(selection_raw));selection_pin=A.identity(selection_raw)
    need(encoded(selection)==selection_raw,"CANONICAL_SELECTION_BYTES")
    binding=I.parsed(binding_raw)
    need(binding.get("batch_program")==self_pin,"EXACT_ROOT_SELECTED_BATCH_PROGRAM")
    adoption_raw=A.read_file(args.input_adoption,4*1024*1024)
    selected_producer(A,I,root,selection)
    repo=Path(args.repo).resolve(strict=True);out=Path(args.out).absolute()
    if args.mode=="restore":
        receipt=restore_input(A,I,M,R,repo,out,selection,selection_pin,binding_raw,adoption_raw,self_pin)
        print(json.dumps({"status":receipt["status"],"receipt":A.identity(encoded(receipt)),
                          "native_acceptance":None},sort_keys=True))
        return 0
    need(args.data is not None,"COMPLETE_RESTORED_CURRENT_INPUT_REQUIRED")
    parent=out.parent.resolve(strict=True)
    need(repo.is_dir() and parent.is_dir() and not out.exists() and not out.is_symlink()
         and not parent.is_relative_to(repo),"FRESH_EXTERNAL_BATCH_OUTPUT")
    out=parent/out.name;out.mkdir(mode=0o700);STATE["out"]=str(out)
    components,combined,profile,adoptions,language=load_physical_inputs(A,I,root,selection)
    need(E.git_read(repo,["rev-parse","--verify","HEAD"],128).strip().decode("ascii")==
         selection["source_target"]["commit"] and
         not E.git_read(repo,["status","--porcelain=v1","-z","--untracked-files=normal"]),
         "CLEAN_FIXED_BATCH_TARGET")
    baseline=A.size_tree(I,E,repo,{"commit":A.BASELINE,"tree":A.BASELINE_TREE})
    source_base=A.size_tree(I,E,repo,selection["source_base"])
    STATE["stage"]="authenticate-current1281-input"
    initial,context,owner=admit_input(A,I,E,L,C,M,repo,Path(args.data).resolve(strict=True),
        selection,selection_pin,binding_raw,adoption_raw,baseline,self_pin)
    STATE["genuine_input_authenticated"]=True
    input_future=dict(source_base)
    input_future[MANIFEST]={"mode":"100644","git_blob":A.identity(initial)["git_blob"],"bytes":len(initial)}
    need(I.hierarchy_hash(input_future)==context["input_candidate_tree"],
         "WHOLE_CURRENT1281_INPUT_CANDIDATE_TREE")
    blob_cache={};cached_bytes=0
    def read_blob(blob,length):
        nonlocal cached_bytes
        need(A.digest(blob,40) and type(length) is int and 0<=length<=FILE_CAP,"BATCH_BLOB_DOMAIN")
        if (blob,length) in blob_cache:return blob_cache[(blob,length)]
        raw=E.git_read(repo,["cat-file","blob",blob],length)
        need(len(raw)==length and A.identity(raw)["git_blob"]==blob,"WHOLE_BATCH_GIT_BLOB")
        if length<=67108864 and cached_bytes+length<=67108864:
            blob_cache[(blob,length)]=raw;cached_bytes+=length
        return raw
    trees={selection["source_base"]["commit"]:source_base}
    STATE["stage"]="complete-physical-transition-trees"
    for entry in language:
        table=entry["table"]
        for source in (table["source_base"],table["source_target"]):
            if source["commit"] not in trees:trees[source["commit"]]=A.size_tree(I,E,repo,source)
        parents=table["ordered_parents"]
        need(isinstance(parents,list) and parents and parents[0]==table["source_base"]["commit"],
             "LANGUAGE_FIRST_PARENT")
        raw_commit(A,E.git_read(repo,["cat-file","commit",table["source_target"]["commit"]],1048576),
                   table["source_target"],parents)
    base=trees[combined["source_base"]["commit"]]
    target,A_proofs,aliases=A.verify_stages(I,E,repo,profile,combined,base,read_blob)
    history=[]
    for component in components:
        table=component["table"]
        for source in (table["source_base"],table["source_target"]):
            if source["commit"] not in trees:trees[source["commit"]]=A.size_tree(I,E,repo,source)
        raw_commit(A,E.git_read(repo,["cat-file","commit",table["source_target"]["commit"]],1048576),
                   table["source_target"],table["physical_proof"]["ordered_parents"])
        history.append(historical_rows(A,I,table,component["manifest"],component["sidecar"],
            trees[table["source_base"]["commit"]],trees[table["source_target"]["commit"]],read_blob))
    need(target==trees[combined["source_target"]["commit"]] and len(source_base)==selection["base_files"]
         and len(trees[selection["source_target"]["commit"]])==selection["final_files"]<=INVENTORY_CAP,
         "EXACT_BATCH_FILE_DOMAIN")
    for path,expected in ((A.PRESERVATION,A.RECEIPT_PIN),
        ("tools/physical_migration.py",LIBRARIES["physical_migration.py"]),
        ("tools/audit_preservation.py",A.AUDIT_PIN)):
        typed={"mode":"100644","git_blob":expected["git_blob"],"bytes":expected["bytes"]}
        need(all(tree.get(path)==typed for tree in trees.values()),"ACTIVE_SUPPORT_LITERAL:"+path)
        A.authenticate(A.read_file(E.repository_file(repo,path)),expected,path)
    receipt=I.parsed(A.read_file(E.repository_file(repo,A.PRESERVATION)))
    need(len(receipt["changes"])==227,"EXACT_227_APPROVALS")
    STATE["stage"]="ordered-established-owner-and-A-batch"
    final,patches,accounts,pairs,readings,final_owner,fit,key=compose_batch(A,I,E,L,C,repo,initial,
        baseline,trees,selection,components,combined,profile,adoptions,language,context,owner,read_blob)
    emit(A,out,"input.manifest.json",initial)
    final_pin=emit(A,out,"batched.manifest.json",final)
    emit(A,out,"batch.patches.json",encoded({"schema":SCHEMA+".ordered-correspondence",
        "before":A.identity(initial),"after":final_pin,"coordinate_unit":"stage-local original UTF-8 bytes",
        "stages":patches,"whole_inverse":True,"exact_stage_order":["M","A","M","provenance"],
        "selection":selection_pin}))
    emit(A,out,"row-accounting.json",encoded({"schema":SCHEMA+".row-accounting",
        "stages":accounts,"final_established_owner":final_owner,"registration_performed":False,
        "original_four_M_reexecuted":False,"historical_approvals":227}))
    emit(A,out,"tree-proof.json",encoded({"schema":SCHEMA+".complete-tree-proof",
        "baseline":{"commit":A.BASELINE,"tree":A.BASELINE_TREE},
        "source_base":selection["source_base"],"source_target":selection["source_target"],
        "A_stages":A_proofs,"legacy_aliases":aliases,"complete_historical_versions":history,
        "language_reading_membership":readings,"all_before_after_leaf_domains_checked":True,
        "all_roots_rehashed":True,"target_files":selection["final_files"],"native_acceptance":None}))
    emit(A,out,"source-pairs.jsonl",b"".join(json.dumps(row,ensure_ascii=False,separators=(",",":"),
         allow_nan=False).encode("utf-8")+b"\n" for row in pairs))
    plan=A.candidate_plan(I,E,repo,selection["source_target"],
                          trees[selection["source_target"]["commit"]],final_pin)
    plan_pin=emit(A,out,"candidate-plan.json",encoded(plan))
    A.authenticate(A.read_file(E.repository_file(repo,A.PRESERVATION)),A.RECEIPT_PIN,"final whole227 receipt")
    need(not E.git_read(repo,["status","--porcelain=v1","-z","--untracked-files=normal"])
         and E.git_read(repo,["rev-parse","--verify","HEAD"],128).strip().decode("ascii")==
         selection["source_target"]["commit"],"CHECKOUT_UNCHANGED")
    report={"schema":SCHEMA+".report","status":"EXACT_ORDERED_BATCH_EXPORT_ONLY",
        "helper":self_pin,"selection":selection_pin,"source_base":selection["source_base"],
        "source_target":selection["source_target"],"input_custody":context,
        "before":A.identity(initial),"after":final_pin,"candidate_plan":plan_pin,
        "A_table":selection["combined_table"]["identity"],"A_stages":len(combined["stages"]),
        "A_additions":combined["counts"]["added"],"physical_language_transitions":2,
        "constituent_language_steps":4,"source_pairs":4,
        "manifest_stages":len(patches),"whole_manifest_inverse":True,
        "whole_old_bytes_preserved":False,"only_declared_owner_replacements_and_insertions":True,
        "historical_approval_records":227,"unchanged_preservation_receipt":A.RECEIPT_PIN,
        "original_metadata_history_literal":True,"new_registration_performed":False,
        "original_four_M_reexecuted":False,"final_established_owner":final_owner,
        "continuation_key":key,"measured_capacity":fit,"output_identities_before_report":dict(STATE["outputs"]),
        "repository_mutated":False,"git_objects_created":False,"refs_changed":False,"native_commands":0,
        "actual_candidate":None,"current_Python_tests":None,"physical_migration_validate":None,
        "audit_preservation":None,"canonical_generation":None,"native_acceptance":None}
    emit(A,out,"batch-report.json",encoded(report))
    STATE["stage"]="complete"
    emit(A,out,"terminal.json",encoded({"schema":SCHEMA+".terminal","status":"SUCCESS",
        "outputs":dict(STATE["outputs"]),"genuine_input_authenticated":True,
        "execution_scope":"read-only exact ordered ledger batch preparation",
        "repository_mutated":False,"git_objects_created":False,"refs_changed":False,"native_commands":0}))
    need({p.name for p in out.iterdir()}==OUTPUTS,"EXACT_NINE_BATCH_OUTPUTS")
    print(json.dumps({"status":report["status"],"manifest_after":final_pin,
                      "candidate_tree":plan["tree"],"native_acceptance":None},sort_keys=True))
    return 0

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--mode",choices=("restore","compose"),required=True)
    for name in ("repo","inputs","selection","selection-sha256","binding","binding-sha256","input-adoption","out"):
        parser.add_argument("--"+name,required=True)
    parser.add_argument("--data")
    args=parser.parse_args()
    try:
        return run(args)
    except BaseException as exc:
        signal.setitimer(signal.ITIMER_REAL,0)
        failure={"schema":SCHEMA+".failure","status":"FAILED","stage":STATE["stage"],
            "exception_type":type(exc).__name__,"message":str(exc)[:2048],
            "outputs_completed":dict(STATE["outputs"]),
            "genuine_input_authenticated":STATE["genuine_input_authenticated"],
            "repository_mutated":False,"git_objects_created":False,"refs_changed":False,
            "native_commands":0,"current_acceptance":None}
        if "out" in STATE:
            try:
                root=Path(args.inputs).resolve(strict=True)
                A=next(load_libraries(root));emit(A,Path(STATE["out"]),"failure.json",encoded(failure))
            except BaseException:
                pass
        print(json.dumps(failure,sort_keys=True))
        return 1
    finally:
        signal.setitimer(signal.ITIMER_REAL,0)

if __name__=="__main__":
    raise SystemExit(main())
