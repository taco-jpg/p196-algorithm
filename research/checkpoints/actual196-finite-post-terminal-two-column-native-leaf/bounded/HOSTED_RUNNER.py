#!/usr/bin/env python3
"""One fresh finite terminal witness within the unchanged cumulative scope; all prior claims and charges remain immutable."""
import argparse
import base64
import email.utils
import hashlib
import json
import os
import re
import signal
import stat
import subprocess
import sys
import time
import traceback
import urllib.error
import urllib.parse
import urllib.request
from decimal import Decimal
from pathlib import Path

REPOSITORY = "taco-jpg/p196-algorithm"
BRANCH = "main"
PACKET = "research/checkpoints/actual196-finite-post-terminal-two-column-native-leaf/bounded"
ACTIVATION_KEY = "finite-post-terminal-two-column-fresh-within-existing750-once"
WORKFLOW_PATH = ".github/workflows/p196-finite-post-terminal-two-column-native.yml"
TARGETS = json.loads(r'''[{"module":"P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns","source_pin":[3812,"1c345891cab368d87d0627ab0b79538fb9774b3f372d4db8e69bc2cc4e70b272"],"source_git_sha1":"cc1f19837189de5dfc6fead87703fa6cd579157e","audit_pin":[6188,"bd2ee2f131aab9ae5f39bd12cea33def80b50e78ca2d10cf21f993abe5e556ee"],"audit_git_sha1":"0e2149257e10b761fba7c995438334550690b326","source_review_blob":"7e6f77694ba5be6d877d4df4a48dd7a9bda38305"}]''')
ENGINE_PIN = json.loads(r'''{"bytes":47947,"sha256":"d97a2d4be812174783f94b51389c26cd32a789ce32384359a561e990e7243e4f","git_blob":"d29150c165db367a4a0f905b125ca6905e2d2357"}''')
PLAN_PIN = json.loads(r'''{"bytes":2905,"sha256":"823f15eda239a11b05d726cdb596164c121b4387c1591f38eea059397dab3bfd","git_blob":"a6c4ed27903c49c270372c8d0cdeaa3712869aee"}''')
MANIFEST_PIN = json.loads(r'''{"bytes":24521,"sha256":"7a517a3032dd773cf4c658774e88ccf49949dc0c4e03b384df9ae708ca417fd7","git_blob":"8598a0cedc5b1205755196091fd6b1fa900bb00a"}''')
FIXED_INPUTS = json.loads(r'''{"MANIFEST.json":{"bytes":24521,"sha256":"7a517a3032dd773cf4c658774e88ccf49949dc0c4e03b384df9ae708ca417fd7","git_blob":"8598a0cedc5b1205755196091fd6b1fa900bb00a"},"run_exact.py":{"bytes":47947,"sha256":"d97a2d4be812174783f94b51389c26cd32a789ce32384359a561e990e7243e4f","git_blob":"d29150c165db367a4a0f905b125ca6905e2d2357"},"PLAN.json":{"bytes":2905,"sha256":"823f15eda239a11b05d726cdb596164c121b4387c1591f38eea059397dab3bfd","git_blob":"a6c4ed27903c49c270372c8d0cdeaa3712869aee"},"ACCEPTED_PROVIDER_IDENTITIES.json":{"bytes":3148,"sha256":"907a90ab91f9650a2d5a649d5a6667473bc35334f75a8768de05d3a52d52458e","git_blob":"0c6e57e0ccb2fc399b7479709806d88b81f3103b"},"SOURCE_AUDIT_REVIEW.json":{"bytes":5014,"sha256":"8b9c02ebf4a61fd7d39635339c8bf5e767024354f2d868d3f7de6fc679b1229a","git_blob":"c1498d5cabc49f00e2218add9e9c60c5b76306d3"},"FRESH_SCOPE.json":{"bytes":910,"sha256":"dfaecba287436895ff82ca7e5985d22c01f9de0aa889c7652baeac559daf3ecf","git_blob":"5023a479bd459371690910f1a974ad7570ffd0cd"},"CLOSED_PRIOR_SCOPE.json":{"bytes":12204,"sha256":"6ca6c51d2e1ff26969b8776b7b856d8ef2677ac2633ba8c10111116c17fd8922","git_blob":"ff22be80e72c0d19d58a49d26a59d462b1894113"},"ALL_THREE_UNRUN_CONTINUATION.json":{"bytes":7144,"sha256":"a96de92723dfaa583379568d59ce9d9c92d79fe5bf39c1e3aed6cf1290529afb","git_blob":"daf88f58cea468c4fecaf8a214b91dc7af339be8"},"RANK_REPAIR_TWO_UNRUN.json":{"bytes":40757,"sha256":"e07b10413d6bd35c46fff789cb9bae1b70c76941314c1e7cd4a778dbc763b19a","git_blob":"b8e80219205f213ed159333a2df6cdc1e783f7c1"},"PREVIOUS_PURE_PAIR_SELECTION.json":{"bytes":5224,"sha256":"b823cd6414a278864c5a3a5f9186c858875cecacf9f849abc8bd1dda43818b9e","git_blob":"893fbf13e661f810f4d1b87cc902148a6237ee5a"},"PRIOR_PASSED_ACCOUNTING.json":{"bytes":2991,"sha256":"5c63ef95d7c8822f0313e359fa77e7391c03c59acecb1191ae465f2f20e18b64","git_blob":"48f60537fbbf9d736d26c3e1106d82b837078431"},"RANK66_UNRUN_CONTINUATION.json":{"bytes":5928,"sha256":"3528bf35b88211bd621801dd8ba09456610e819d5f638ec811ca859c557c3fd2","git_blob":"8983edc2e3f33f48e80d95ddf2f7f6310d400017"},"PREVIOUS_RANK66_SELECTION.json":{"bytes":11689,"sha256":"b7f9432a5ef85227485e8dfbaf1b188083a87e174a2c9b8b16a3becb3a244e5a","git_blob":"256f8e4050a6d2bf0b572276d7733cddcedd7ab1"},"PRIOR_RANK66_ACCOUNTING.json":{"bytes":4455,"sha256":"41e573e29698012a04c7c2a0f1bf6a5b85cdc7f532ea6aa66bd5adf214a95d93","git_blob":"6059fc2352403c3fcee52c49b678481d3ea473c5"},"ORIGINAL_FAILED_MANIFEST.json":{"bytes":33996,"sha256":"1f47f86c182a0caa44bd1d81bb5cc47f34e93286ad8ec34a39f975e0ddaefb09","git_blob":"7c872d40585a579dd44b3e74e3bf9e0dbb8040de"},"PRETARGET_SCHEMA_FAILURE.json":{"bytes":8723,"sha256":"e8096612dd8830a313f3cbc85f36654395137fc9b4ee17609d6b47c6cd835fea","git_blob":"403d74422aa1d16d33a0bd1790d3f493ef9a7888"},"FRESH_TERMINAL_SELECTION.json":{"bytes":22901,"sha256":"2e13902efb0642cc1763d149de9ac47da89c7a483008a05382e464298e3afc3f","git_blob":"55ff88cf7245117fb2829eb81dc5de2fa14ce6e0"},"IMPORT_GRAPH.json":{"bytes":788,"sha256":"c06047f6d3d7ba9e3a8113af42799869040549da9122e1801ea6482166e177c6","git_blob":"7c60af38b2c3ea2675ecc6cfdd770a3ed0aa36e0"},"PROVIDER_ROLES.json":{"bytes":1025,"sha256":"eb523334510ef2229af0e1bd26c2f5763693598471e10715ba39f493cf0d417c","git_blob":"28e24d0d2422c67222b0a32a2e99753a9549dedd"},"PREVIOUS_SCHEMA_RECOVERY_SELECTION.json":{"bytes":14744,"sha256":"e5406b406813bf9d748dd7fa5f3b8d994b7fe8b6f7396db53955c91675d55858","git_blob":"695e704599ca36bad97010f88cb68971a3f73d62"},"PRIOR_SCHEMA_ACCOUNTING.json":{"bytes":4188,"sha256":"7812cce5a9241f8dfa61f80add44742bd3bd4d859e95bd01e36544163eb8217f","git_blob":"1191ff8af78d0e406cbdb187bfea21ff8c3a8f78"},"ORIGINAL_FIVE_PROVIDER_IDENTITIES.json":{"bytes":13805,"sha256":"6855692e2f9d49597158b28ba222e2a320be91defbcece3beb5faec2c223a041","git_blob":"26207d894ac55fb6925b6dbd20d25c4abc954b28"},"PRIOR_NATIVE_ACCOUNTING.json":{"bytes":3098,"sha256":"669a44f29077fbac95704de6b08b00224e298e39ad88f921d75ada09df5f674c","git_blob":"129d20a38b3c8131c991a34c57941fb3f8c910f6"},"PREVIOUS_TERMINAL_SELECTION.json":{"bytes":17800,"sha256":"b98b590edb65e63cf341c6f8f258f9dc6bc78999a5b6497b00f0ec34da7f1226","git_blob":"3aa7a751397510a3d340889881f0b2159c94353c"},"PRIOR_TERMINAL_ACCOUNTING.json":{"bytes":2878,"sha256":"2b7321733e888852274aeaf07a54ffb75e94e9b26b33fc05c4dca785e6a4188b","git_blob":"15265e8363ccdb7753bfe6f356265b8fa1a7a0ed"},"P196/Actual196NongrowthAdjacency/FinitePostTerminalColumns.lean":{"bytes":3812,"sha256":"1c345891cab368d87d0627ab0b79538fb9774b3f372d4db8e69bc2cc4e70b272","git_blob":"cc1f19837189de5dfc6fead87703fa6cd579157e"},"Audits/FinitePostTerminalColumns.lean":{"bytes":6188,"sha256":"bd2ee2f131aab9ae5f39bd12cea33def80b50e78ca2d10cf21f993abe5e556ee","git_blob":"0e2149257e10b761fba7c995438334550690b326"}}''')
PHYSICAL_CUSTODY = (3148, "907a90ab91f9650a2d5a649d5a6667473bc35334f75a8768de05d3a52d52458e")
STANDARD_PINS = (998707, "0731067ccc520c6882651ddc8386d1dbb8b9f34634a991a0192d4a3a3ee80283")
IMPORTED_AUDIT_REVIEW_PIN = (5014, "8b9c02ebf4a61fd7d39635339c8bf5e767024354f2d868d3f7de6fc679b1229a")
LIMITS = json.loads(r'''{"cpu_seconds":300,"wall_seconds_per_stage":900,"address_space_bytes":3221225472,"threads":1,"workflow_minutes":180}''')
RUNNER_BUDGET_NS = 750000000000
CARRIED_PRIOR_CHARGE_NS = 587295194697
ORIGINAL_RANK66_CARRIED_CHARGE_NS = 444530165504
ORIGINAL_RANK66_SELECTION = json.loads(r'''{"schema":"p196-rank66-unrun-identity-one-fresh-same-scope-selection-v1","status":"BOUND_ONE_ORIGINAL_UNRUN_AND_ONE_FRESH_IDENTITY_WITHIN_REMAINING_SCOPE","native_selection_allowed":true,"original_scope_cap_ns":750000000000,"prior_measured_attempts":[{"run":53269350097,"charge_ns":4953329421},{"run":53275845404,"charge_ns":137005976602},{"run":53287628552,"charge_ns":265796417214},{"run":53307270538,"charge_ns":36774442267}],"measured_cumulative_charge_ns":444530165504,"arithmetic_remaining_ns":305469834496,"sampled_previous_remaining_ns":305469804721,"original_scope_file":"FRESH_SCOPE.json","selected_target_order":["P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthRankBound","P196.RuntimeEvidence.Original533072PrivateIdentities"],"fresh_source_claim_count":1,"source_claim_paths":["research/checkpoints/owner-native-verification/claims/f6d243b2af9260bc67cc80982e89a913067efe54444766c24e7fe4cb0dde347d.json"],"one_time_attempt":true,"automatic_retry":false,"source_claim_reuse":false,"native_provider_reexecution":false,"refund":false,"reset":false,"new_allocation_ns":0,"closed_zero_four_k2_scope_unchanged":true,"most_recent_success":{"run":53287628552,"job":165024600431,"head":"a28b58794108535708cca7c4c5cfb465a6bf09b0","workflow_path":".github/workflows/p196-rank-nine-repair-two-unrun-native.yml","workflow_id":477708614,"status":"BOUND_ORIGINAL_PUBLISHED_CHARGE_CUSTODY_NOT_PROVIDER_ADMISSION","original_records":[{"role":"activation","path":"research/checkpoints/actual196-rank-nine-six-ancestry-native-profile/rank-nine-chunk-repair-two-unrun/bounded/activations/rank-nine-chunk-repair-and-original532758-two-unrun-once.json","commit":"a28b58794108535708cca7c4c5cfb465a6bf09b0","pin":{"bytes":56049,"sha256":"a629b2f653283a3567590ba84f3b047f7c6e90d1978727d8803af042f4106252","git_blob":"9e09d4cffb379c19460425888a2f0b5df1acecd9"}},{"role":"repaired_source_claim","path":"research/checkpoints/owner-native-verification/claims/e6173cf7dfc91f97442fa4b32b402da63e2ac8fd3386060a0ee4318a88254a4e.json","commit":"a28b58794108535708cca7c4c5cfb465a6bf09b0","pin":{"bytes":49854,"sha256":"f629175fc784b783ad49e2905242cbd7b723d8df08b32d0aa4c5cfb28da5cfe7","git_blob":"48dbdd7cf549cda051b36347c7ef0ec645da2c15"}},{"role":"two_unrun_claim","path":"research/checkpoints/owner-native-verification/continuations/rank-three-53275845404-two-unrun.json","commit":"a28b58794108535708cca7c4c5cfb465a6bf09b0","pin":{"bytes":49608,"sha256":"4487d6ffd7d9f632451b55ca750c40d19651e80f3267a8ec132b289f6319e840","git_blob":"79bc104c8361e197a35a688c0600879d7403692b"}}],"original_roles":{"public_summary":{"commit":"bca96ffdde9e4f78f349e9de07ce24c7e6a3504b","path":"research/checkpoints/actual196-rank-nine-memory-repair-native-pass/original-log-custody/PUBLIC_RESULT.json","pin":{"bytes":400,"sha256":"e7e0660d963b061a2abd015207255f226e57a9b902ef452d6d354710eb9efbe5","git_blob":"550c6ef1682f204a1b40ecb2cf746d1bc1a75b73"}},"charge_authority":{"commit":"bca96ffdde9e4f78f349e9de07ce24c7e6a3504b","path":"research/checkpoints/actual196-rank-nine-memory-repair-native-pass/original-log-custody/AUTHORITY.json","pin":{"bytes":1662,"sha256":"42053c4e9b47237781acc145e75348bf59676a5d964955436ff8c22dcc6e39c9","git_blob":"28f42aac0b51afdb53a1c456f420f67a02b8a127"}}},"full_original_receipt_custody_pending":true,"original117_provider_admission":false},"older_consumed_records":9,"newly_preserved_consumed_records":3,"total_consumed_records_preserved":12,"qualification":"Inactive exact rank66 NOT_RUN continuation plus one new identity module. Original rank16 is excluded from execution; both consumed old source claims and all older records remain literal. Original750 scope and all charges persist. No original117 object enters the five-provider closure. Root alone may activate after independent controls review and matching DATA.","reused_passed_provider_modules":[],"previous_unactivated_selection":{"commit":"fc95266aa90a03f3cecbdc04ede6a075b64575f2","path":"research/checkpoints/actual196-pure-rank16-rank66-original241-native-profile/original533072-exact-private-identity-adjudication/REPORT.json","status":"READ_ONLY_ADJUDICATION_NO_ADMISSION_NO_NATIVE"},"original117_provider_admission":false,"original117_provider_count":0,"rank66_continuation_claim_count":1,"continuation_claim_path":"research/checkpoints/owner-native-verification/continuations/original533072-rank66-unrun-once.json","claim_paths":["research/checkpoints/owner-native-verification/continuations/original533072-rank66-unrun-once.json","research/checkpoints/owner-native-verification/claims/f6d243b2af9260bc67cc80982e89a913067efe54444766c24e7fe4cb0dde347d.json"],"latest_native_failure":{"schema":"p196-original533072-rank66-unrun-evidence-v1","status":"BOUND_ORIGINAL_RANK16_AUDIT_GATE_FAILURE_AND_RANK66_NOT_RUN","original_run":53307270538,"original_job":165086285423,"original_head":"7db4a033b26adbf00fd5300a0c5140472a72da6b","original_artifact":{"id":18469003147,"bytes":2183251,"sha256":"6b9df5f0a760e709a614294dde025c4618ad1410b293d6719c1adbe76ae7253b","git_blob":"0b7242393d98723bce06f2cc183c33693259b609","members":67},"original_records":[{"role":"activation","path":"research/checkpoints/actual196-pure-rank16-rank66-original241-native-profile/bounded/activations/pure-rank16-rank66-original241-remaining-scope-once.json","commit":"7db4a033b26adbf00fd5300a0c5140472a72da6b","pin":{"bytes":19730,"sha256":"9bc8a194426a9cad094bd4a8f267ead2e70c93ccc193be87ad546a6d1b246ed0","git_blob":"d78c730bb12ecf34174567f19708247bc7f9aafc"}},{"role":"rank16_source_claim","path":"research/checkpoints/owner-native-verification/claims/b50adee28369bedd5d1189aee7b521766e73357260c8427a8c7850c5bb8ddaf5.json","commit":"7db4a033b26adbf00fd5300a0c5140472a72da6b","pin":{"bytes":10188,"sha256":"21a91dd7ffa32d166095d830456e6836775f0cd087f077e0cb138014a54c3b8d","git_blob":"0ed683372b09f8653ae8a0b38cf57fdd3aa5015d"}},{"role":"rank66_source_claim","path":"research/checkpoints/owner-native-verification/claims/f4a06ffee5a371bdad4bd06a9c672d017379c19bc6e01bdd5cefbf4285bfa014.json","commit":"7db4a033b26adbf00fd5300a0c5140472a72da6b","pin":{"bytes":10183,"sha256":"d7ef5e511d96945bf9fe663cd589ddbbf587dd6d659b3e4b14e61cc6f858633e","git_blob":"bec63db11cdc9ca7e7324d4ccc10521f7a6f42d7"}}],"original_roles":{"result":{"commit":"20299b7f09d231bc5854f614a9f20f53a83334c9","path":"research/checkpoints/actual196-pure-rank16-rank66-original241-native-profile/original533072-data-recovery/actual-run53310893409/native533072/files/p196-zero-four-k2-control/RESULT.json","pin":{"bytes":5326,"sha256":"3cdfd155f36105dc19d831eabffb7f5013fcef9623daafb0fab2f1242864d455","git_blob":"26f61c02761d3f13df94a72a6eb655e4e34a8612"}},"state":{"commit":"20299b7f09d231bc5854f614a9f20f53a83334c9","path":"research/checkpoints/actual196-pure-rank16-rank66-original241-native-profile/original533072-data-recovery/actual-run53310893409/native533072/files/p196-root95-evidence/STATE.json","pin":{"bytes":11093,"sha256":"903cfe816d65e0bee6fbcf4fe6719a16a3b3e5e58c8ee03d5eb563ad88bb8663","git_blob":"e07388e94a61c77d561285715b00f5e3029b8bdb"}},"custody":{"commit":"20299b7f09d231bc5854f614a9f20f53a83334c9","path":"research/checkpoints/actual196-pure-rank16-rank66-original241-native-profile/original533072-data-recovery/actual-run53310893409/AUTHORITY.json","pin":{"bytes":3146,"sha256":"bf604a384fcb4df9f9f90bc8476ddb92f13bd456bbeea6507e6778b43fd9f52d","git_blob":"af0390efaf6884b863a4e0ce36d8132505ac3ba6"}},"member_index":{"commit":"20299b7f09d231bc5854f614a9f20f53a83334c9","path":"research/checkpoints/actual196-pure-rank16-rank66-original241-native-profile/original533072-data-recovery/actual-run53310893409/native533072/ORIGINAL_MEMBER_INDEX.json","pin":{"bytes":28900,"sha256":"fe2273930b40ce1f3662da95a851ff7a7972196181cae829541716598c629140","git_blob":"9420f5e2fd342c4d845a2f09917c71232b1ae0be"}},"audit_receipt":{"commit":"20299b7f09d231bc5854f614a9f20f53a83334c9","path":"research/checkpoints/actual196-pure-rank16-rank66-original241-native-profile/original533072-data-recovery/actual-run53310893409/native533072/files/p196-root95-evidence/targets/NonfullBThirteenFiveNineTenthRankBound/audit.json","pin":{"bytes":3024,"sha256":"c35d23406f4fd90c2a7520b66515cd6f5fc1dd0cb28b0cf49aa7cef1a790b122","git_blob":"c1fafa37be54463a6a69081b6f85635e5af5f504"}}},"first_target_status":"FAILED_AUDIT_GATE_WITH_PROCESS_ZERO","first_target_not_reexecuted":true,"second_target_status":"NOT_RUN","prior_attempt_charge_ns":407755723237,"current_attempt_charge_ns":36774442267,"cumulative_charge_ns":444530165504,"original_scope_cap_ns":750000000000,"arithmetic_remaining_ns":305469834496,"sampled_remaining_ns":305469804721,"retained_source":{"module":"P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthRankBound","source_pin":[7408,"f4a06ffee5a371bdad4bd06a9c672d017379c19bc6e01bdd5cefbf4285bfa014"],"source_git_sha1":"75adfbe6527477c3768dc1dbbea8e4f8e2b99baf","audit_pin":[2008,"821ae4c3c66d05b69ff97625b1467aa559b52f334368a925381f400f90d2c808"],"audit_git_sha1":"a4ccd2575f29d1c646fcd1ffbc1e833393cefb1d","source_review_blob":"a2e07fbc1230a404de4593554f9bd7cb71717abf"},"successor_audit":{"bytes":1992,"sha256":"f1cc7a3eec99f76e7a87c4953d586a7dbbf1ebd547b5f3dac7098520ed8db73b","git_blob":"66d3b59ab7c22da34565011a2c63a991cd6479a8"},"audit_delta":"Exactly two private modifiers removed; complete types, proofs, imported resolvers and ordered queries remain literal.","maximum_rank66_continuations":1,"continuation_claim_path":"research/checkpoints/owner-native-verification/continuations/original533072-rank66-unrun-once.json","original_claim_reuse":false,"original_claim_mutation":false,"native_refund":false,"budget_reset":false,"original117_provider_admission":false,"original117_objects_selected":0}}''')
ORIGINAL_RANK66_FIXED_INPUTS = json.loads(r'''{"run_exact.py":{"bytes":47947,"sha256":"d97a2d4be812174783f94b51389c26cd32a789ce32384359a561e990e7243e4f","git_blob":"d29150c165db367a4a0f905b125ca6905e2d2357"},"MANIFEST.json":{"bytes":33996,"sha256":"1f47f86c182a0caa44bd1d81bb5cc47f34e93286ad8ec34a39f975e0ddaefb09","git_blob":"7c872d40585a579dd44b3e74e3bf9e0dbb8040de"},"PLAN.json":{"bytes":9668,"sha256":"69f6b6832b99eba9a5c47fa3545d22872d075598d0f23a6f0c0f78c062d0c3b9","git_blob":"f3731a32664a4e8cb2379e885a8995eeebc90886"},"ACCEPTED_PROVIDER_IDENTITIES.json":{"bytes":13805,"sha256":"6855692e2f9d49597158b28ba222e2a320be91defbcece3beb5faec2c223a041","git_blob":"26207d894ac55fb6925b6dbd20d25c4abc954b28"},"SOURCE_AUDIT_REVIEW.json":{"bytes":5828,"sha256":"3b6a3aa2e1c597af6c927b82c758e07a1287b371d3799746f2686bc42319e4de","git_blob":"5876d7d8d8d5cfefcf323013c83f4b347f82cee0"},"FRESH_SCOPE.json":{"bytes":910,"sha256":"dfaecba287436895ff82ca7e5985d22c01f9de0aa889c7652baeac559daf3ecf","git_blob":"5023a479bd459371690910f1a974ad7570ffd0cd"},"CLOSED_PRIOR_SCOPE.json":{"bytes":12204,"sha256":"6ca6c51d2e1ff26969b8776b7b856d8ef2677ac2633ba8c10111116c17fd8922","git_blob":"ff22be80e72c0d19d58a49d26a59d462b1894113"},"ALL_THREE_UNRUN_CONTINUATION.json":{"bytes":7144,"sha256":"a96de92723dfaa583379568d59ce9d9c92d79fe5bf39c1e3aed6cf1290529afb","git_blob":"daf88f58cea468c4fecaf8a214b91dc7af339be8"},"RANK_REPAIR_TWO_UNRUN.json":{"bytes":40757,"sha256":"e07b10413d6bd35c46fff789cb9bae1b70c76941314c1e7cd4a778dbc763b19a","git_blob":"b8e80219205f213ed159333a2df6cdc1e783f7c1"},"TWO_RANK_REMAINING_SCOPE.json":{"bytes":11689,"sha256":"b7f9432a5ef85227485e8dfbaf1b188083a87e174a2c9b8b16a3becb3a244e5a","git_blob":"256f8e4050a6d2bf0b572276d7733cddcedd7ab1"},"PRIOR_NATIVE_ACCOUNTING.json":{"bytes":4455,"sha256":"41e573e29698012a04c7c2a0f1bf6a5b85cdc7f532ea6aa66bd5adf214a95d93","git_blob":"6059fc2352403c3fcee52c49b678481d3ea473c5"},"PREVIOUS_PURE_PAIR_SELECTION.json":{"bytes":5224,"sha256":"b823cd6414a278864c5a3a5f9186c858875cecacf9f849abc8bd1dda43818b9e","git_blob":"893fbf13e661f810f4d1b87cc902148a6237ee5a"},"PRIOR_PASSED_ACCOUNTING.json":{"bytes":2991,"sha256":"5c63ef95d7c8822f0313e359fa77e7391c03c59acecb1191ae465f2f20e18b64","git_blob":"48f60537fbbf9d736d26c3e1106d82b837078431"},"RANK66_UNRUN_CONTINUATION.json":{"bytes":5928,"sha256":"3528bf35b88211bd621801dd8ba09456610e819d5f638ec811ca859c557c3fd2","git_blob":"8983edc2e3f33f48e80d95ddf2f7f6310d400017"},"P196/Actual196NongrowthAdjacency/NonfullBThirteenOneTenthRankBound.lean":{"bytes":7408,"sha256":"f4a06ffee5a371bdad4bd06a9c672d017379c19bc6e01bdd5cefbf4285bfa014","git_blob":"75adfbe6527477c3768dc1dbbea8e4f8e2b99baf"},"Audits/NonfullBThirteenOneTenthRankBound.lean":{"bytes":1992,"sha256":"f1cc7a3eec99f76e7a87c4953d586a7dbbf1ebd547b5f3dac7098520ed8db73b","git_blob":"66d3b59ab7c22da34565011a2c63a991cd6479a8"},"P196/RuntimeEvidence/Original533072PrivateIdentities.lean":{"bytes":2798,"sha256":"f6d243b2af9260bc67cc80982e89a913067efe54444766c24e7fe4cb0dde347d","git_blob":"281c430b4c761effd55dc6199ea9656e68821b57"},"Audits/Original533072PrivateIdentities.lean":{"bytes":2413,"sha256":"f24a62cf24f8b79a99bdf00ce5ec6b900668d01f714550e2e915a37a2846491c","git_blob":"bf75cdb2d31b3b7c6bcf886d70712da03f6a33ed"}}''')
PRETARGET_FAILURE = json.loads(r'''{"schema":"p196-original533229-exact-entry-schema-failure-v1","status":"BOUND_EXACT_FIRST_MAIN_ASSERTION_FAILURE_BEFORE_TARGET_ENTRY","original_run":53322950891,"original_job":165135702368,"original_head":"e9f1cfff8e6035edce8580ca0ed5d99fc7c52825","original_workflow_path":".github/workflows/p196-rank66-unrun-private-identities-native.yml","original_workflow_id":477988486,"original_artifact":{"id":18475941108,"bytes":597143,"sha256":"3a979fcaf729fd50573ef7dd01b83d5cb5920c82343120aa5a7652eb83a5f619","observed_git_blob":"3eed025a9143d956896c2af27ab4d4f1ca90fdcc","members":28},"original_records":[{"role":"activation","commit":"e9f1cfff8e6035edce8580ca0ed5d99fc7c52825","path":"research/checkpoints/actual196-rank66-unrun-private-identity-native-continuation/bounded/activations/rank66-original533072-unrun-plus-private-identities-once.json","pin":{"bytes":34044,"sha256":"2c0aeee3a0bd0a7241d3624985de99e983eca1bd0d8c516ed730ff04de42b4a0","git_blob":"79ddb4485dd6843378d99bba66615adb60ce3da7"}},{"role":"rank66_consumed_continuation","commit":"e9f1cfff8e6035edce8580ca0ed5d99fc7c52825","path":"research/checkpoints/owner-native-verification/continuations/original533072-rank66-unrun-once.json","pin":{"bytes":24496,"sha256":"6ede6faa3769b0e28d2c088c3382ad1ad0306ac6ec80e6a993f850873ca320d6","git_blob":"24c3bf7aa21c1a2748e1ad1e1b8e7940e21708d2"}},{"role":"identity_consumed_source_claim","commit":"e9f1cfff8e6035edce8580ca0ed5d99fc7c52825","path":"research/checkpoints/owner-native-verification/claims/f6d243b2af9260bc67cc80982e89a913067efe54444766c24e7fe4cb0dde347d.json","pin":{"bytes":23724,"sha256":"6a9f7164a3d4400f611ae40450201bb0d5e643ffcbcd5b95d85af852569b1f17","git_blob":"8b0d890a62ef6b1594f5b48a43ed2eeb3990c7d6"}}],"original_roles":{"result":{"commit":"4eefae66b443f974e70fce4bb6640688495fcd94","path":"research/checkpoints/actual196-rank66-unrun-private-identity-native-continuation/original533229-data-recovery/actual-run53326535318/export/native533229/files/p196-zero-four-k2-control/RESULT.json","pin":{"bytes":4424,"sha256":"7e08273abcad5337cb0d4b4efe40ca28818b67119e3a13fe1e0b95ef2019ece5","git_blob":"e0f798dddfbaddd1fd9b9b3f73e94ca5778d27c5"}},"engine_stderr":{"commit":"4eefae66b443f974e70fce4bb6640688495fcd94","path":"research/checkpoints/actual196-rank66-unrun-private-identity-native-continuation/original533229-data-recovery/actual-run53326535318/export/native533229/files/p196-zero-four-k2-control/engine.stderr.log","pin":{"bytes":409,"sha256":"39f7ca3d3703e329aec218acec59ac90fa13a8b6ede014de1bc7acb9150b58aa","git_blob":"49a631c16b330439dc796c31ce58f59ea969d686"}},"member_index":{"commit":"4eefae66b443f974e70fce4bb6640688495fcd94","path":"research/checkpoints/actual196-rank66-unrun-private-identity-native-continuation/original533229-data-recovery/actual-run53326535318/export/native533229/ORIGINAL_MEMBER_INDEX.json","pin":{"bytes":11924,"sha256":"b11853025f1dffb9e5ddef32752be2dc2985187fd17dd763675b782bb465dc1c","git_blob":"79ff3da590e7360d46983565cd4666fb6f743717"}},"custody":{"commit":"4eefae66b443f974e70fce4bb6640688495fcd94","path":"research/checkpoints/actual196-rank66-unrun-private-identity-native-continuation/original533229-data-recovery/actual-run53326535318/AUTHORITY.json","pin":{"bytes":2805,"sha256":"116b76767707b1ced8373b3487487fb0a96cb26dfecb774de4ddf4d6dc17b9d6","git_blob":"fe1874cce8173578bdcaf9650566a69e687fc97c"}}},"original_engine":{"bytes":47947,"sha256":"d97a2d4be812174783f94b51389c26cd32a789ce32384359a561e990e7243e4f","git_blob":"d29150c165db367a4a0f905b125ca6905e2d2357"},"original_manifest":{"bytes":33996,"sha256":"1f47f86c182a0caa44bd1d81bb5cc47f34e93286ad8ec34a39f975e0ddaefb09","git_blob":"7c872d40585a579dd44b3e74e3bf9e0dbb8040de"},"original_runner":{"bytes":192419,"sha256":"b59d5e8ac5582316d3804802cbd09061d41fdedf22e96842eb7cc1ddc34ea9b6","git_blob":"ad5a9a5190f400612bdda313d106ea613d7e6b1f"},"original_workflow":{"bytes":14802,"sha256":"f9c1a777b9b46adda1de12ee162ed900e91f193a6494783b868c62563a9d4434","git_blob":"e7ad8a48b2048b0968f6104b3a71a6191f6c2f7c"},"exact_engine_stderr":"Traceback (most recent call last):\n  File \"/home/runner/work/_temp/p196-zero-four-k2-control/run_exact.py\", line 922, in <module>\n    sys.exit(main())\n             ~~~~^^\n  File \"/home/runner/work/_temp/p196-zero-four-k2-control/run_exact.py\", line 883, in main\n    assert MANIFEST[\"schema\"] == \"p196-root95-ci-native-input-v1\"\n           ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^\nAssertionError\n","engine_main_entry_prefix":"def main():\n    assert MANIFEST[\"schema\"] == \"p196-root95-ci-native-input-v1\"\n    assert MANIFEST[\"execution_kind\"] == \"GITHUB_ACTIONS_EXACT_RUNTIME\"\n    assert MANIFEST[\"branch\"] == \"main\"\n    assert os.environ.get(\"GITHUB_REF\") == \"refs/heads/\" + MANIFEST[\"branch\"]\n    assert 1 <= len(MANIFEST[\"targets\"]) <= 2\n    entry = json.loads((pathlib.Path(os.environ[\"RUNNER_TEMP\"]) / \"p196-zero-four-k2-control\" / \"ENTRY_AUTHORITY.json\").read_text())\n    assert entry[\"status\"] == \"PASS_FRESH_OWNER_AND_CUMULATIVE_BUDGET\"\n    assert entry[\"head\"] == os.environ[\"GITHUB_SHA\"] and entry[\"run\"] == os.environ[\"GITHUB_RUN_ID\"]\n    assert entry[\"parent_pid\"] == os.getppid() and time.monotonic_ns() < entry[\"engine_deadline_monotonic_ns\"]\n    assert pin(pathlib.Path(__file__)) == entry[\"engine_pin\"] and pin(MANIFEST_FILE) == entry[\"manifest_pin\"]\n    assert entry[\"target_order\"] == [t[\"module\"] for t in MANIFEST[\"targets\"]]\n","original_manifest_schema":"p196-rank66-unrun-identity-native-manifest-v1","required_manifest_schema":"p196-root95-ci-native-input-v1","native_engine_started":true,"engine_returncode":1,"exact_state_not_run_record":false,"derived_nonentry":"Exact immutable traceback fails first main assertion, before original save_state/runtime/provider restoration/target loop; complete28 inventory has no target or STATE members.","preserved_targets":[{"module":"P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthRankBound","source_pin":[7408,"f4a06ffee5a371bdad4bd06a9c672d017379c19bc6e01bdd5cefbf4285bfa014"],"source_git_sha1":"75adfbe6527477c3768dc1dbbea8e4f8e2b99baf","audit_pin":[1992,"f1cc7a3eec99f76e7a87c4953d586a7dbbf1ebd547b5f3dac7098520ed8db73b"],"audit_git_sha1":"66d3b59ab7c22da34565011a2c63a991cd6479a8","source_review_blob":"a2e07fbc1230a404de4593554f9bd7cb71717abf"},{"module":"P196.RuntimeEvidence.Original533072PrivateIdentities","source_pin":[2798,"f6d243b2af9260bc67cc80982e89a913067efe54444766c24e7fe4cb0dde347d"],"source_git_sha1":"281c430b4c761effd55dc6199ea9656e68821b57","audit_pin":[2413,"f24a62cf24f8b79a99bdf00ce5ec6b900668d01f714550e2e915a37a2846491c"],"audit_git_sha1":"bf75cdb2d31b3b7c6bcf886d70712da03f6a33ed","source_review_blob":"a303cffaabc0f463b4c47ae7c1fc94a4f3f1cc34"}],"prior_attempt_charge_ns":444530165504,"current_attempt_charge_ns":17718258769,"cumulative_charge_ns":462248424273,"original_scope_cap_ns":750000000000,"arithmetic_remaining_ns":287751575727,"sampled_remaining_ns":287751548857,"maximum_pre_target_recoveries":1,"continuation_claim_path":"research/checkpoints/owner-native-verification/continuations/original533229-schema-pretarget-recovery-once.json","fresh_source_claims":0,"old_claim_reuse":false,"old_claim_mutation":false,"automatic_retry":false,"refund":false,"reset":false,"original117_provider_admission":false,"original117_objects_selected":0,"original_rank16_selected_again":false,"qualification":"A separately reviewed recovery of the exact two source attempts that failed before target entry. Original rank66 maximum_continuations=1 remains literal; this does not recreate that claim or manufacture an exact NOT_RUN state."}''')
INITIAL_ATTEMPT_CHARGE_NS = 4953329421
FAILED_PURE_TARGETS = json.loads(r'''[{"module":"P196.Actual196NongrowthAdjacency.NonfullBThirteenFiveNineTenthRankBound","source_pin":[2634,"b50adee28369bedd5d1189aee7b521766e73357260c8427a8c7850c5bb8ddaf5"],"source_git_sha1":"e75e54822f83f94ff32e95d6f9c6e3050db2798d","audit_pin":[1578,"e4bb2e64f8e7c5dd628a145ff6df3b7f02bad65b31ad4e21ab6d9c8febaa8e09"],"audit_git_sha1":"d33e6b0f79cd71d92dba2fc46481362648537579","source_review_blob":"59b7ccc6d3d0631bb24a818bfb4eee89363ef95c"},{"module":"P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthRankBound","source_pin":[7408,"f4a06ffee5a371bdad4bd06a9c672d017379c19bc6e01bdd5cefbf4285bfa014"],"source_git_sha1":"75adfbe6527477c3768dc1dbbea8e4f8e2b99baf","audit_pin":[2008,"821ae4c3c66d05b69ff97625b1467aa559b52f334368a925381f400f90d2c808"],"audit_git_sha1":"a4ccd2575f29d1c646fcd1ffbc1e833393cefb1d","source_review_blob":"a2e07fbc1230a404de4593554f9bd7cb71717abf"}]''')
FAILED_PURE_SELECTION = json.loads(r'''{"schema":"p196-pure-rank16-rank66-two-fresh-same-scope-selection-v1","status":"BOUND_TWO_FRESH_SOURCES_WITHIN_ORIGINAL_REMAINING_SCOPE","native_selection_allowed":true,"original_scope_cap_ns":750000000000,"prior_measured_attempts":[{"run":53269350097,"charge_ns":4953329421},{"run":53275845404,"charge_ns":137005976602},{"run":53287628552,"charge_ns":265796417214}],"measured_cumulative_charge_ns":407755723237,"arithmetic_remaining_ns":342244276763,"sampled_previous_remaining_ns":342244252407,"original_scope_file":"FRESH_SCOPE.json","selected_target_order":["P196.Actual196NongrowthAdjacency.NonfullBThirteenFiveNineTenthRankBound","P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthRankBound"],"fresh_source_claim_count":2,"source_claim_paths":["research/checkpoints/owner-native-verification/claims/b50adee28369bedd5d1189aee7b521766e73357260c8427a8c7850c5bb8ddaf5.json","research/checkpoints/owner-native-verification/claims/f4a06ffee5a371bdad4bd06a9c672d017379c19bc6e01bdd5cefbf4285bfa014.json"],"one_time_attempt":true,"automatic_retry":false,"source_claim_reuse":false,"native_provider_reexecution":false,"refund":false,"reset":false,"new_allocation_ns":0,"closed_zero_four_k2_scope_unchanged":true,"most_recent_success":{"run":53287628552,"job":165024600431,"head":"a28b58794108535708cca7c4c5cfb465a6bf09b0","workflow_path":".github/workflows/p196-rank-nine-repair-two-unrun-native.yml","workflow_id":477708614,"status":"BOUND_ORIGINAL_PUBLISHED_CHARGE_CUSTODY_NOT_PROVIDER_ADMISSION","original_records":[{"role":"activation","path":"research/checkpoints/actual196-rank-nine-six-ancestry-native-profile/rank-nine-chunk-repair-two-unrun/bounded/activations/rank-nine-chunk-repair-and-original532758-two-unrun-once.json","commit":"a28b58794108535708cca7c4c5cfb465a6bf09b0","pin":{"bytes":56049,"sha256":"a629b2f653283a3567590ba84f3b047f7c6e90d1978727d8803af042f4106252","git_blob":"9e09d4cffb379c19460425888a2f0b5df1acecd9"}},{"role":"repaired_source_claim","path":"research/checkpoints/owner-native-verification/claims/e6173cf7dfc91f97442fa4b32b402da63e2ac8fd3386060a0ee4318a88254a4e.json","commit":"a28b58794108535708cca7c4c5cfb465a6bf09b0","pin":{"bytes":49854,"sha256":"f629175fc784b783ad49e2905242cbd7b723d8df08b32d0aa4c5cfb28da5cfe7","git_blob":"48dbdd7cf549cda051b36347c7ef0ec645da2c15"}},{"role":"two_unrun_claim","path":"research/checkpoints/owner-native-verification/continuations/rank-three-53275845404-two-unrun.json","commit":"a28b58794108535708cca7c4c5cfb465a6bf09b0","pin":{"bytes":49608,"sha256":"4487d6ffd7d9f632451b55ca750c40d19651e80f3267a8ec132b289f6319e840","git_blob":"79bc104c8361e197a35a688c0600879d7403692b"}}],"original_roles":{"public_summary":{"commit":"bca96ffdde9e4f78f349e9de07ce24c7e6a3504b","path":"research/checkpoints/actual196-rank-nine-memory-repair-native-pass/original-log-custody/PUBLIC_RESULT.json","pin":{"bytes":400,"sha256":"e7e0660d963b061a2abd015207255f226e57a9b902ef452d6d354710eb9efbe5","git_blob":"550c6ef1682f204a1b40ecb2cf746d1bc1a75b73"}},"charge_authority":{"commit":"bca96ffdde9e4f78f349e9de07ce24c7e6a3504b","path":"research/checkpoints/actual196-rank-nine-memory-repair-native-pass/original-log-custody/AUTHORITY.json","pin":{"bytes":1662,"sha256":"42053c4e9b47237781acc145e75348bf59676a5d964955436ff8c22dcc6e39c9","git_blob":"28f42aac0b51afdb53a1c456f420f67a02b8a127"}}},"full_original_receipt_custody_pending":true,"original117_provider_admission":false},"older_consumed_records":6,"newly_preserved_consumed_records":3,"total_consumed_records_preserved":9,"qualification":"Inactive exact two-pure-rank selection using only five original accepted241 providers. Full original117 receipt/object custody remains pending and is not an admission prerequisite for this independent closure. The prior native charge is authenticated from the exact already-published public summary and Root custody authority; all nine consumed records remain immutable. Only Root may activate after distinct review and matching DATA.","reused_passed_provider_modules":[],"previous_unactivated_selection":{"commit":"d2396a859089d8b0e231a298da8da5ded9ef329d","prefix":"research/checkpoints/actual196-nonfull-b-thirteen-five-nine-tenth-native-profile/working-controls","status":"PRESERVED_UNACTIVATED_HISTORY","replaced_target":"P196.Actual196NongrowthAdjacency.NonfullBThirteenFiveNineTenthActualAncestry"},"original117_provider_admission":false,"original117_provider_count":0}''')
FAILED_PURE_PRIOR_CHARGE_NS = 407755723237
RANK66_UNRUN = json.loads(r'''{"schema":"p196-original533072-rank66-unrun-evidence-v1","status":"BOUND_ORIGINAL_RANK16_AUDIT_GATE_FAILURE_AND_RANK66_NOT_RUN","original_run":53307270538,"original_job":165086285423,"original_head":"7db4a033b26adbf00fd5300a0c5140472a72da6b","original_artifact":{"id":18469003147,"bytes":2183251,"sha256":"6b9df5f0a760e709a614294dde025c4618ad1410b293d6719c1adbe76ae7253b","git_blob":"0b7242393d98723bce06f2cc183c33693259b609","members":67},"original_records":[{"role":"activation","path":"research/checkpoints/actual196-pure-rank16-rank66-original241-native-profile/bounded/activations/pure-rank16-rank66-original241-remaining-scope-once.json","commit":"7db4a033b26adbf00fd5300a0c5140472a72da6b","pin":{"bytes":19730,"sha256":"9bc8a194426a9cad094bd4a8f267ead2e70c93ccc193be87ad546a6d1b246ed0","git_blob":"d78c730bb12ecf34174567f19708247bc7f9aafc"}},{"role":"rank16_source_claim","path":"research/checkpoints/owner-native-verification/claims/b50adee28369bedd5d1189aee7b521766e73357260c8427a8c7850c5bb8ddaf5.json","commit":"7db4a033b26adbf00fd5300a0c5140472a72da6b","pin":{"bytes":10188,"sha256":"21a91dd7ffa32d166095d830456e6836775f0cd087f077e0cb138014a54c3b8d","git_blob":"0ed683372b09f8653ae8a0b38cf57fdd3aa5015d"}},{"role":"rank66_source_claim","path":"research/checkpoints/owner-native-verification/claims/f4a06ffee5a371bdad4bd06a9c672d017379c19bc6e01bdd5cefbf4285bfa014.json","commit":"7db4a033b26adbf00fd5300a0c5140472a72da6b","pin":{"bytes":10183,"sha256":"d7ef5e511d96945bf9fe663cd589ddbbf587dd6d659b3e4b14e61cc6f858633e","git_blob":"bec63db11cdc9ca7e7324d4ccc10521f7a6f42d7"}}],"original_roles":{"result":{"commit":"20299b7f09d231bc5854f614a9f20f53a83334c9","path":"research/checkpoints/actual196-pure-rank16-rank66-original241-native-profile/original533072-data-recovery/actual-run53310893409/native533072/files/p196-zero-four-k2-control/RESULT.json","pin":{"bytes":5326,"sha256":"3cdfd155f36105dc19d831eabffb7f5013fcef9623daafb0fab2f1242864d455","git_blob":"26f61c02761d3f13df94a72a6eb655e4e34a8612"}},"state":{"commit":"20299b7f09d231bc5854f614a9f20f53a83334c9","path":"research/checkpoints/actual196-pure-rank16-rank66-original241-native-profile/original533072-data-recovery/actual-run53310893409/native533072/files/p196-root95-evidence/STATE.json","pin":{"bytes":11093,"sha256":"903cfe816d65e0bee6fbcf4fe6719a16a3b3e5e58c8ee03d5eb563ad88bb8663","git_blob":"e07388e94a61c77d561285715b00f5e3029b8bdb"}},"custody":{"commit":"20299b7f09d231bc5854f614a9f20f53a83334c9","path":"research/checkpoints/actual196-pure-rank16-rank66-original241-native-profile/original533072-data-recovery/actual-run53310893409/AUTHORITY.json","pin":{"bytes":3146,"sha256":"bf604a384fcb4df9f9f90bc8476ddb92f13bd456bbeea6507e6778b43fd9f52d","git_blob":"af0390efaf6884b863a4e0ce36d8132505ac3ba6"}},"member_index":{"commit":"20299b7f09d231bc5854f614a9f20f53a83334c9","path":"research/checkpoints/actual196-pure-rank16-rank66-original241-native-profile/original533072-data-recovery/actual-run53310893409/native533072/ORIGINAL_MEMBER_INDEX.json","pin":{"bytes":28900,"sha256":"fe2273930b40ce1f3662da95a851ff7a7972196181cae829541716598c629140","git_blob":"9420f5e2fd342c4d845a2f09917c71232b1ae0be"}},"audit_receipt":{"commit":"20299b7f09d231bc5854f614a9f20f53a83334c9","path":"research/checkpoints/actual196-pure-rank16-rank66-original241-native-profile/original533072-data-recovery/actual-run53310893409/native533072/files/p196-root95-evidence/targets/NonfullBThirteenFiveNineTenthRankBound/audit.json","pin":{"bytes":3024,"sha256":"c35d23406f4fd90c2a7520b66515cd6f5fc1dd0cb28b0cf49aa7cef1a790b122","git_blob":"c1fafa37be54463a6a69081b6f85635e5af5f504"}}},"first_target_status":"FAILED_AUDIT_GATE_WITH_PROCESS_ZERO","first_target_not_reexecuted":true,"second_target_status":"NOT_RUN","prior_attempt_charge_ns":407755723237,"current_attempt_charge_ns":36774442267,"cumulative_charge_ns":444530165504,"original_scope_cap_ns":750000000000,"arithmetic_remaining_ns":305469834496,"sampled_remaining_ns":305469804721,"retained_source":{"module":"P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthRankBound","source_pin":[7408,"f4a06ffee5a371bdad4bd06a9c672d017379c19bc6e01bdd5cefbf4285bfa014"],"source_git_sha1":"75adfbe6527477c3768dc1dbbea8e4f8e2b99baf","audit_pin":[2008,"821ae4c3c66d05b69ff97625b1467aa559b52f334368a925381f400f90d2c808"],"audit_git_sha1":"a4ccd2575f29d1c646fcd1ffbc1e833393cefb1d","source_review_blob":"a2e07fbc1230a404de4593554f9bd7cb71717abf"},"successor_audit":{"bytes":1992,"sha256":"f1cc7a3eec99f76e7a87c4953d586a7dbbf1ebd547b5f3dac7098520ed8db73b","git_blob":"66d3b59ab7c22da34565011a2c63a991cd6479a8"},"audit_delta":"Exactly two private modifiers removed; complete types, proofs, imported resolvers and ordered queries remain literal.","maximum_rank66_continuations":1,"continuation_claim_path":"research/checkpoints/owner-native-verification/continuations/original533072-rank66-unrun-once.json","original_claim_reuse":false,"original_claim_mutation":false,"native_refund":false,"budget_reset":false,"original117_provider_admission":false,"original117_objects_selected":0}''')
PASSED_TARGETS = json.loads(r'''[{"module":"P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound","source_pin":[188067,"e6173cf7dfc91f97442fa4b32b402da63e2ac8fd3386060a0ee4318a88254a4e"],"source_git_sha1":"8a3913e9a66b20473706bf4cd6de6bba81bd65a2","audit_pin":[702,"c0aaf952b4166ecb9ed558e41f879e7f647d87fb7ea7f9c859eca10133cb7981"],"audit_git_sha1":"0ef9ef90d853c7bf6ee73b9be47ae73f09666a2d","source_review_blob":"1fa8dd59b2c38ae25a4de45c72f2eaa893214639"},{"module":"P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds","source_pin":[4054,"b8ec6143672b8e2c3bcf1858a93860628440e8888865e74c58b67752c5525975"],"source_git_sha1":"3cf60b7f7df7d90e2e4159c371e62f0ca6e57b5c","audit_pin":[1101,"15b3ef5a40c07076608a57381d418ce35d33d03d25817d4ebe540be01ee4c179"],"audit_git_sha1":"00711fa44a47ae6671d44c6ca5ac5054bbb080d7","source_review_blob":"cecd1afc13d4bb319122c841cf89b20bcf6bfe17"},{"module":"P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry","source_pin":[6531,"2d06826c1ea9bcccc5546c199f53963dc1e477b8f9b4f77ce5b83bf282f98e6b"],"source_git_sha1":"6ac819f905029877bd93741c1554e631a4533fd7","audit_pin":[9508,"9626d1646d3eac6057c3e827b68a26aea010967545fb55f5c56d3049348c3cd5"],"audit_git_sha1":"315978a6f4db485d51f04acc1400c7fe489a8b88","source_review_blob":"fd4a8dc923a833f221eb8f9a910af5ce948486b4"}]''')
PASSED_ENGINE_PIN = json.loads(r'''{"bytes":47942,"sha256":"2f08328f54a1ec54d2e41cc600fa36bcb9eaa3709415162de6ed1ad5d2782f18","git_blob":"1e581b174274a3df59f19160c189657c46e7a193"}''')
PASSED_PLAN_PIN = json.loads(r'''{"bytes":17969,"sha256":"a3d672fc2261f812b2fa10f519c9ab0d031b7c98ad32907e22a80d7ce4afed18","git_blob":"20b4463e8e5de5cd94b495cdd33b472168ed0d93"}''')
PASSED_MANIFEST_TARGETS = json.loads(r'''[{"module":"P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound","kind":"NINE_COLUMN_COMPLETE_RANK_CERTIFICATE","source":{"bytes":188067,"sha256":"e6173cf7dfc91f97442fa4b32b402da63e2ac8fd3386060a0ee4318a88254a4e","git_blob":"8a3913e9a66b20473706bf4cd6de6bba81bd65a2"},"audit":{"bytes":702,"sha256":"c0aaf952b4166ecb9ed558e41f879e7f647d87fb7ea7f9c859eca10133cb7981","git_blob":"0ef9ef90d853c7bf6ee73b9be47ae73f09666a2d"},"source_path":"P196/Actual196NongrowthAdjacency/FreshFourteenNineColumnRankBound.lean","audit_path":"Audits/FreshFourteenNineColumnRankBound.lean","imports":["P196.Agent104P620Witness.FastRowsBase"],"audit_imports":["P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound"],"endpoints":[{"name":"P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound.surviving_nine_column_paths_bound","raw_type":"\n    (n a b c d e : Nat) (q : List Nat)\n    (ha : a=9 ∨ a=18) (hb : b=5 ∨ b=14) (hc : c=2 ∨ c=11)\n    (hd : d=8 ∨ d=17) (he : e=1 ∨ e=10)\n    (path : BackPath (LongEdge 9) n [14,3,11,0,a,b,c,d,e] q) : n≤14","arguments":["n","a","b","c","d","e","q","ha","hb","hc","hd","he","path"],"whole_declaration":"theorem surviving_nine_column_paths_bound\n    (n a b c d e : Nat) (q : List Nat)\n    (ha : a=9 ∨ a=18) (hb : b=5 ∨ b=14) (hc : c=2 ∨ c=11)\n    (hd : d=8 ∨ d=17) (he : e=1 ∨ e=10)\n    (path : BackPath (LongEdge 9) n [14,3,11,0,a,b,c,d,e] q) : n≤14 := by\n  have ma : a ∈ ([9,18] : List Nat) := by simpa using ha\n  have mb : b ∈ ([5,14] : List Nat) := by simpa using hb\n  have mc : c ∈ ([2,11] : List Nat) := by simpa using hc\n  have md : d ∈ ([8,17] : List Nat) := by simpa using hd\n  have me : e ∈ ([1,10] : List Nat) := by simpa using he\n  have h1 := List.all_eq_true.mp initials_checked a ma\n  have h2 := List.all_eq_true.mp h1 b mb\n  have h3 := List.all_eq_true.mp h2 c mc\n  have h4 := List.all_eq_true.mp h3 d md\n  have selected := List.all_eq_true.mp h4 e me\n  exact checked_long_path_bound (checkedRows_fast_to_long all_rows_checked) path selected"}],"source_status":"MEMORY_FACTORIZATION_SOURCE_ONLY_NOT_RUN","native_receipt":null,"object":null,"source_api_review":{"original":{"commit":"6458f7ada26e0f2151e84f2c73cc4d92393cddba","path":"research/checkpoints/actual196-rank-nine-six-ancestry-native-intake/data-only/RANK_SOURCE_REVIEW.json","pin":{"bytes":15671,"sha256":"e222ec497c8cb48916f8afac37599e6b9d4260c33b110afdc975be683c2f44da","git_blob":"cecd1afc13d4bb319122c841cf89b20bcf6bfe17"},"passed":62,"failed":0,"scope":"Distinct complete pure-rank sources and their full imported audits; no native execution."},"focused":{"commit":"a96fd971a6cbc7760ede2fed682391afd1578e82","path":"research/checkpoints/actual196-rank-nine-memory-factorization-independent-review/REVIEW.json","pin":{"bytes":8542,"sha256":"99f8b7998760d9ac6bd1bbbc5889a1b08739d4fd18dfc6072a09cbfda510e7e6","git_blob":"1fa8dd59b2c38ae25a4de45c72f2eaa893214639"},"passed":1043,"failed":0,"scope":"Distinct source/API memory factorization review; historical 62 and author 396 remain separate; native pending."}},"source_authority":{"commit":"a6c82f48397f3966dd947826a39a8d40306cbe57","prefix":"research/checkpoints/actual196-rank-nine-memory-factorization/source-only","current_review":{"commit":"a96fd971a6cbc7760ede2fed682391afd1578e82","path":"research/checkpoints/actual196-rank-nine-memory-factorization-independent-review/REVIEW.json","pin":{"bytes":8542,"sha256":"99f8b7998760d9ac6bd1bbbc5889a1b08739d4fd18dfc6072a09cbfda510e7e6","git_blob":"1fa8dd59b2c38ae25a4de45c72f2eaa893214639"},"passed":1043,"failed":0,"scope":"Distinct source/API memory factorization review; historical 62 and author 396 remain separate; native pending."},"original_failed_source_authority":{"commit":"38097fc8ca2a7178a50235d85ace60bc0df101bc","prefix":"research/checkpoints/actual196-fresh-fourteen-nine-column-rank-bound/working","current_review":{"commit":"6458f7ada26e0f2151e84f2c73cc4d92393cddba","path":"research/checkpoints/actual196-rank-nine-six-ancestry-native-intake/data-only/RANK_SOURCE_REVIEW.json","pin":{"bytes":15671,"sha256":"e222ec497c8cb48916f8afac37599e6b9d4260c33b110afdc975be683c2f44da","git_blob":"cecd1afc13d4bb319122c841cf89b20bcf6bfe17"},"passed":62,"failed":0,"scope":"Distinct complete pure-rank sources and their full imported audits; no native execution."}},"original_failed_source":{"bytes":160507,"sha256":"cc3fe6b9b06dc0ea57b24cfa20ee58ebfb035f672e93162c05222e1fd799eab6","git_blob":"bdfd4c93caeb8f0f9d224c84f855b76f123a822f"},"original_failure_custody":{"commit":"7754c21455f6d329da5cb1630ff75e92ca84e4b4","path":"research/checkpoints/actual196-rank-nine-six-ancestry-native-profile/all-three-unrun-continuation/recovered-original-53275845404/OBSERVATION.json","pin":{"bytes":2894,"sha256":"fdebfc6bab9aff8c9b2fe24f121d66eff0a3229c92967e51e6cfd8e293865b70","git_blob":"591501667b51b4bbb330c944649edb4fdf0d32ab"}}},"ordered_queries":{"compile":[["axioms","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound.surviving_nine_column_paths_bound"]],"audit":[["check","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound.surviving_nine_column_paths_bound"],["axioms","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound.surviving_nine_column_paths_bound"]]},"literal_query_commands":{"compile":["#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound.surviving_nine_column_paths_bound"],"audit":["#check P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound.surviving_nine_column_paths_bound","#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound.surviving_nine_column_paths_bound"]}},{"module":"P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds","kind":"SIX_COLUMN_COMPLETE_RANK_CERTIFICATES","source":{"bytes":4054,"sha256":"b8ec6143672b8e2c3bcf1858a93860628440e8888865e74c58b67752c5525975","git_blob":"3cf60b7f7df7d90e2e4159c371e62f0ca6e57b5c"},"audit":{"bytes":1101,"sha256":"15b3ef5a40c07076608a57381d418ce35d33d03d25817d4ebe540be01ee4c179","git_blob":"00711fa44a47ae6671d44c6ca5ac5054bbb080d7"},"source_path":"P196/Actual196NongrowthAdjacency/NonfullBSixthInverseRankBounds.lean","audit_path":"Audits/NonfullBSixthInverseRankBounds.lean","imports":["P196.Agent104P620Witness.FastRowsBase"],"audit_imports":["P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds"],"endpoints":[{"name":"P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.two_seven_large_sixth_paths_bound","raw_type":"\n    (n a : Nat) (q : List Nat)\n    (choice : a=16 ∨ a=17 ∨ a=18)\n    (path : BackPath (LongEdge 6) n [10,12,18,2,7,a] q) : n≤2","arguments":["n","a","q","choice","path"],"whole_declaration":"theorem two_seven_large_sixth_paths_bound\n    (n a : Nat) (q : List Nat)\n    (choice : a=16 ∨ a=17 ∨ a=18)\n    (path : BackPath (LongEdge 6) n [10,12,18,2,7,a] q) : n≤2 := by\n  have member : a ∈ ([16,17,18] : List Nat) := by simpa using choice\n  have selected := List.all_eq_true.mp two_seven_initials a member\n  exact checked_long_path_bound (checkedRows_fast_to_long all_rows_checked) path selected"},{"name":"P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.eleven_sixteen_small_sixth_paths_bound","raw_type":"\n    (n a : Nat) (q : List Nat)\n    (choice : a≤8 ∨ a=10 ∨ a=11 ∨ a=12)\n    (path : BackPath (LongEdge 6) n [10,12,18,11,16,a] q) : n≤3","arguments":["n","a","q","choice","path"],"whole_declaration":"theorem eleven_sixteen_small_sixth_paths_bound\n    (n a : Nat) (q : List Nat)\n    (choice : a≤8 ∨ a=10 ∨ a=11 ∨ a=12)\n    (path : BackPath (LongEdge 6) n [10,12,18,11,16,a] q) : n≤3 := by\n  have member : a ∈ ([0,1,2,3,4,5,6,7,8,10,11,12] : List Nat) := by\n    simp only [List.mem_cons,List.mem_singleton]\n    omega\n  have selected := List.all_eq_true.mp eleven_sixteen_initials a member\n  exact checked_long_path_bound (checkedRows_fast_to_long all_rows_checked) path selected"}],"source_status":"SOURCE_ONLY_UNCOMPILED","native_receipt":null,"object":null,"source_api_review":{"commit":"6458f7ada26e0f2151e84f2c73cc4d92393cddba","path":"research/checkpoints/actual196-rank-nine-six-ancestry-native-intake/data-only/RANK_SOURCE_REVIEW.json","pin":{"bytes":15671,"sha256":"e222ec497c8cb48916f8afac37599e6b9d4260c33b110afdc975be683c2f44da","git_blob":"cecd1afc13d4bb319122c841cf89b20bcf6bfe17"},"passed":62,"failed":0,"scope":"Distinct complete pure-rank sources and their full imported audits; no native execution."},"source_authority":{"commit":"05b1230efd89b343bbe049547f730d21597c9a99","prefix":"research/checkpoints/actual196-nonfull-b-sixth-inverse-rank-bounds/working","current_review":{"commit":"6458f7ada26e0f2151e84f2c73cc4d92393cddba","path":"research/checkpoints/actual196-rank-nine-six-ancestry-native-intake/data-only/RANK_SOURCE_REVIEW.json","pin":{"bytes":15671,"sha256":"e222ec497c8cb48916f8afac37599e6b9d4260c33b110afdc975be683c2f44da","git_blob":"cecd1afc13d4bb319122c841cf89b20bcf6bfe17"},"passed":62,"failed":0,"scope":"Distinct complete pure-rank sources and their full imported audits; no native execution."}},"ordered_queries":{"compile":[["axioms","P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.two_seven_large_sixth_paths_bound"],["axioms","P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.eleven_sixteen_small_sixth_paths_bound"]],"audit":[["check","P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.two_seven_large_sixth_paths_bound"],["check","P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.eleven_sixteen_small_sixth_paths_bound"],["axioms","P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.two_seven_large_sixth_paths_bound"],["axioms","P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.eleven_sixteen_small_sixth_paths_bound"]]},"literal_query_commands":{"compile":["#print axioms P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.two_seven_large_sixth_paths_bound","#print axioms P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.eleven_sixteen_small_sixth_paths_bound"],"audit":["#check P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.two_seven_large_sixth_paths_bound","#check P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.eleven_sixteen_small_sixth_paths_bound","#print axioms P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.two_seven_large_sixth_paths_bound","#print axioms P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.eleven_sixteen_small_sixth_paths_bound"]}},{"module":"P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry","kind":"GENUINE_ACTUAL_ANCESTRY","source":{"bytes":6531,"sha256":"2d06826c1ea9bcccc5546c199f53963dc1e477b8f9b4f77ce5b83bf282f98e6b","git_blob":"6ac819f905029877bd93741c1554e631a4533fd7"},"audit":{"bytes":9508,"sha256":"9626d1646d3eac6057c3e827b68a26aea010967545fb55f5c56d3049348c3cd5","git_blob":"315978a6f4db485d51f04acc1400c7fe489a8b88"},"source_path":"P196/Actual196NongrowthAdjacency/FreshFourteenNineColumnActualAncestry.lean","audit_path":"Audits/FreshFourteenNineColumnActualAncestry.lean","imports":["P196.Agent104P620Witness.Agent124PrefixK","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound"],"audit_imports":["P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry","Lean.PrivateName"],"endpoints":[{"name":"P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_recent_prefix_predecessors","raw_type":"\n    (t L k n : Nat) (d : Nat → Nat)\n    (positive : 0<k) (past : n≤t) (wide : 4*k≤t-n+11)\n    (canonical : Canonical (orbit 196 t) d L) :\n    Canonical (orbit 196 t) d L ∧\n    ∃ q : List Nat,\n      BackPath (LongEdge k) n (wordPrefix (columnSum d L) k) q","arguments":["t","L","k","n","d","positive","past","wide","canonical"],"whole_declaration":"theorem actual_recent_prefix_predecessors\n    (t L k n : Nat) (d : Nat → Nat)\n    (positive : 0<k) (past : n≤t) (wide : 4*k≤t-n+11)\n    (canonical : Canonical (orbit 196 t) d L) :\n    Canonical (orbit 196 t) d L ∧\n    ∃ q : List Nat,\n      BackPath (LongEdge k) n (wordPrefix (columnSum d L) k) q := by\n  exact ⟨canonical,canonical_recent_prefix_path t L k n d positive past wide canonical⟩"},{"name":"P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_nine_column_fifteen_predecessors","raw_type":"\n    (t L : Nat) (d : Nat → Nat)\n    (late : 98≤t) (canonical : Canonical (orbit 196 t) d L) :\n    Canonical (orbit 196 t) d L ∧\n    ∃ q : List Nat,\n      BackPath (LongEdge 9) 15 (wordPrefix (columnSum d L) 9) q","arguments":["t","L","d","late","canonical"],"whole_declaration":"theorem actual_nine_column_fifteen_predecessors\n    (t L : Nat) (d : Nat → Nat)\n    (late : 98≤t) (canonical : Canonical (orbit 196 t) d L) :\n    Canonical (orbit 196 t) d L ∧\n    ∃ q : List Nat,\n      BackPath (LongEdge 9) 15 (wordPrefix (columnSum d L) 9) q := by\n  refine ⟨canonical,?_⟩\n  exact canonical_recent_prefix_path t L 9 15 d\n    (by decide) (by omega) (by omega) canonical"},{"name":"P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_six_column_four_predecessors","raw_type":"\n    (t L : Nat) (d : Nat → Nat)\n    (late : 98≤t) (canonical : Canonical (orbit 196 t) d L) :\n    Canonical (orbit 196 t) d L ∧\n    ∃ q : List Nat,\n      BackPath (LongEdge 6) 4 (wordPrefix (columnSum d L) 6) q","arguments":["t","L","d","late","canonical"],"whole_declaration":"theorem actual_six_column_four_predecessors\n    (t L : Nat) (d : Nat → Nat)\n    (late : 98≤t) (canonical : Canonical (orbit 196 t) d L) :\n    Canonical (orbit 196 t) d L ∧\n    ∃ q : List Nat,\n      BackPath (LongEdge 6) 4 (wordPrefix (columnSum d L) 6) q := by\n  refine ⟨canonical,?_⟩\n  exact canonical_recent_prefix_path t L 6 4 d\n    (by decide) (by omega) (by omega) canonical"},{"name":"P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_surviving_nine_column_family_impossible","raw_type":"\n    (t L a b c d e : Nat) (digits : Nat → Nat)\n    (late : 98≤t) (canonical : Canonical (orbit 196 t) digits L)\n    (ha : a=9 ∨ a=18) (hb : b=5 ∨ b=14) (hc : c=2 ∨ c=11)\n    (hd : d=8 ∨ d=17) (he : e=1 ∨ e=10)\n    (word : wordPrefix (columnSum digits L) 9=[14,3,11,0,a,b,c,d,e]) : False","arguments":["t","L","a","b","c","d","e","digits","late","canonical","ha","hb","hc","hd","he","word"],"whole_declaration":"theorem actual_surviving_nine_column_family_impossible\n    (t L a b c d e : Nat) (digits : Nat → Nat)\n    (late : 98≤t) (canonical : Canonical (orbit 196 t) digits L)\n    (ha : a=9 ∨ a=18) (hb : b=5 ∨ b=14) (hc : c=2 ∨ c=11)\n    (hd : d=8 ∨ d=17) (he : e=1 ∨ e=10)\n    (word : wordPrefix (columnSum digits L) 9=[14,3,11,0,a,b,c,d,e]) : False := by\n  obtain ⟨_held,q,path⟩ := actual_nine_column_fifteen_predecessors t L digits late canonical\n  rw [word] at path\n  have bound := surviving_nine_column_paths_bound 15 a b c d e q ha hb hc hd he path\n  omega"}],"source_status":"SOURCE_ONLY_UNCOMPILED","native_receipt":null,"object":null,"source_api_review":{"original":{"commit":"c208d3d952cc4eedc3f244da1b7453ab2be587b8","path":"research/checkpoints/actual196-fresh-fourteen-nine-column-actual-ancestry/independent-root-review/ROOT_REVIEW.json","pin":{"bytes":1434,"sha256":"927f074ed410572d3c5bb93db1a865aecb41f7226c18538fab0c90833716e0a8","git_blob":"661e9a1ab5659a259c0aa173b43dfcb7ed67c8c8"},"passed":12,"failed":0},"additive":{"commit":"24d574c362c8970d3381e859724da2e7dbaf85e5","path":"research/checkpoints/actual196-fresh-fourteen-nine-column-actual-ancestry/generic-wrapper-independent-review/ROOT_REVIEW.json","pin":{"bytes":3554,"sha256":"e9d8876ff750d4f52429c30fc0747daad9e4de4d6fcea558687f56f62b5b0c4b","git_blob":"fd4a8dc923a833f221eb8f9a910af5ce948486b4"},"passed":24,"failed":0,"prior_author115_reproduced":true}},"source_authority":{"commit":"7c548ce4a8853b22e6e4ba031766bb287968f9b1","prefix":"research/checkpoints/actual196-fresh-fourteen-nine-column-actual-ancestry/generic-wrapper-extension","source_path":"P196/Actual196NongrowthAdjacency/FreshFourteenNineColumnActualAncestry.lean","audit_path":"Audits/FreshFourteenNineColumnActualAncestry.lean"},"ordered_queries":{"compile":[["axioms","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_nine_column_fifteen_predecessors"],["axioms","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_six_column_four_predecessors"],["axioms","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_surviving_nine_column_family_impossible"],["axioms","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_recent_prefix_predecessors"]],"audit":[["check","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_nine_column_fifteen_predecessors"],["axioms","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_nine_column_fifteen_predecessors"],["check","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_surviving_nine_column_family_impossible"],["axioms","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_surviving_nine_column_family_impossible"],["check","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_six_column_four_predecessors"],["axioms","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_six_column_four_predecessors"],["check","FreshFourteenNineColumnActualAncestryAudit.literal_long_iteration_path"],["axioms","FreshFourteenNineColumnActualAncestryAudit.literal_long_iteration_path"],["check","FreshFourteenNineColumnActualAncestryAudit.literal_canonical_recent_prefix_path"],["axioms","FreshFourteenNineColumnActualAncestryAudit.literal_canonical_recent_prefix_path"],["check","OverflowCarryNormalization.iterPairs_representation"],["axioms","OverflowCarryNormalization.iterPairs_representation"],["check","CarryHistory.iterPairs_admissible"],["axioms","CarryHistory.iterPairs_admissible"],["check","NormalizationBridge.canonical_admissible"],["axioms","NormalizationBridge.canonical_admissible"],["check","DecimalWidthGrowth.numeric196_width_bounds"],["axioms","DecimalWidthGrowth.numeric196_width_bounds"],["check","DecimalQuantitativeMass.decimalLength_of_canonical"],["axioms","DecimalQuantitativeMass.decimalLength_of_canonical"],["check","DecimalDigits.value_injective"],["axioms","DecimalDigits.value_injective"],["check","LychrelCertificates.orbit_add"],["axioms","LychrelCertificates.orbit_add"],["check","SevenColumnProjection.actual_longCompatible"],["axioms","SevenColumnProjection.actual_longCompatible"],["check","SevenColumnProjection.prefix_length"],["axioms","SevenColumnProjection.prefix_length"],["check","Agent124.PrefixK.width_le_nextWidth"],["axioms","Agent124.PrefixK.width_le_nextWidth"],["check","Agent124.PrefixK.projectK_congr"],["axioms","Agent124.PrefixK.projectK_congr"],["check","Agent124.PrefixK.projectK_long"],["axioms","Agent124.PrefixK.projectK_long"],["check","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound.surviving_nine_column_paths_bound"],["axioms","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound.surviving_nine_column_paths_bound"],["check","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_recent_prefix_predecessors"],["axioms","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_recent_prefix_predecessors"]]},"literal_query_commands":{"compile":["#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_nine_column_fifteen_predecessors","#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_six_column_four_predecessors","#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_surviving_nine_column_family_impossible","#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_recent_prefix_predecessors"],"audit":["#check P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_nine_column_fifteen_predecessors","#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_nine_column_fifteen_predecessors","#check P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_surviving_nine_column_family_impossible","#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_surviving_nine_column_family_impossible","#check P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_six_column_four_predecessors","#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_six_column_four_predecessors","#check literal_long_iteration_path","#print axioms literal_long_iteration_path","#check literal_canonical_recent_prefix_path","#print axioms literal_canonical_recent_prefix_path","#check OverflowCarryNormalization.iterPairs_representation","#print axioms OverflowCarryNormalization.iterPairs_representation","#check CarryHistory.iterPairs_admissible","#print axioms CarryHistory.iterPairs_admissible","#check NormalizationBridge.canonical_admissible","#print axioms NormalizationBridge.canonical_admissible","#check DecimalWidthGrowth.numeric196_width_bounds","#print axioms DecimalWidthGrowth.numeric196_width_bounds","#check DecimalQuantitativeMass.decimalLength_of_canonical","#print axioms DecimalQuantitativeMass.decimalLength_of_canonical","#check DecimalDigits.value_injective","#print axioms DecimalDigits.value_injective","#check LychrelCertificates.orbit_add","#print axioms LychrelCertificates.orbit_add","#check SevenColumnProjection.actual_longCompatible","#print axioms SevenColumnProjection.actual_longCompatible","#check SevenColumnProjection.prefix_length","#print axioms SevenColumnProjection.prefix_length","#check Agent124.PrefixK.width_le_nextWidth","#print axioms Agent124.PrefixK.width_le_nextWidth","#check Agent124.PrefixK.projectK_congr","#print axioms Agent124.PrefixK.projectK_congr","#check Agent124.PrefixK.projectK_long","#print axioms Agent124.PrefixK.projectK_long","#check P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound.surviving_nine_column_paths_bound","#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound.surviving_nine_column_paths_bound","#check P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_recent_prefix_predecessors","#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_recent_prefix_predecessors"]}}]''')
SMALL_Q_SELECTION = json.loads(r'''{"schema":"p196-finite-post-terminal-two-column-fresh-source-remaining-scope-v1","status":"BOUND_ONE_FRESH_MATHEMATICAL_SOURCE_WITHIN_ORIGINAL_REMAINING_SCOPE","native_selection_allowed":true,"original_scope_cap_ns":750000000000,"prior_measured_attempts":[{"run":53269350097,"charge_ns":4953329421},{"run":53275845404,"charge_ns":137005976602},{"run":53287628552,"charge_ns":265796417214},{"run":53307270538,"charge_ns":36774442267},{"run":53322950891,"charge_ns":17718258769},{"run":53334727775,"charge_ns":79643833007},{"run":53349935147,"charge_ns":45402937417}],"measured_cumulative_charge_ns":587295194697,"arithmetic_remaining_ns":162704805303,"sampled_previous_remaining_ns":162704774387,"original_scope_file":"FRESH_SCOPE.json","selected_target_order":["P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns"],"fresh_source_claim_count":1,"source_claim_paths":["research/checkpoints/owner-native-verification/claims/1c345891cab368d87d0627ab0b79538fb9774b3f372d4db8e69bc2cc4e70b272.json"],"one_time_attempt":true,"automatic_retry":false,"source_claim_reuse":false,"native_provider_reexecution":false,"refund":false,"reset":false,"new_allocation_ns":0,"closed_zero_four_k2_scope_unchanged":true,"most_recent_success":{"run":53287628552,"job":165024600431,"head":"a28b58794108535708cca7c4c5cfb465a6bf09b0","workflow_path":".github/workflows/p196-rank-nine-repair-two-unrun-native.yml","workflow_id":477708614,"status":"BOUND_ORIGINAL_PUBLISHED_CHARGE_CUSTODY_NOT_PROVIDER_ADMISSION","original_records":[{"role":"activation","path":"research/checkpoints/actual196-rank-nine-six-ancestry-native-profile/rank-nine-chunk-repair-two-unrun/bounded/activations/rank-nine-chunk-repair-and-original532758-two-unrun-once.json","commit":"a28b58794108535708cca7c4c5cfb465a6bf09b0","pin":{"bytes":56049,"sha256":"a629b2f653283a3567590ba84f3b047f7c6e90d1978727d8803af042f4106252","git_blob":"9e09d4cffb379c19460425888a2f0b5df1acecd9"}},{"role":"repaired_source_claim","path":"research/checkpoints/owner-native-verification/claims/e6173cf7dfc91f97442fa4b32b402da63e2ac8fd3386060a0ee4318a88254a4e.json","commit":"a28b58794108535708cca7c4c5cfb465a6bf09b0","pin":{"bytes":49854,"sha256":"f629175fc784b783ad49e2905242cbd7b723d8df08b32d0aa4c5cfb28da5cfe7","git_blob":"48dbdd7cf549cda051b36347c7ef0ec645da2c15"}},{"role":"two_unrun_claim","path":"research/checkpoints/owner-native-verification/continuations/rank-three-53275845404-two-unrun.json","commit":"a28b58794108535708cca7c4c5cfb465a6bf09b0","pin":{"bytes":49608,"sha256":"4487d6ffd7d9f632451b55ca750c40d19651e80f3267a8ec132b289f6319e840","git_blob":"79bc104c8361e197a35a688c0600879d7403692b"}}],"original_roles":{"public_summary":{"commit":"bca96ffdde9e4f78f349e9de07ce24c7e6a3504b","path":"research/checkpoints/actual196-rank-nine-memory-repair-native-pass/original-log-custody/PUBLIC_RESULT.json","pin":{"bytes":400,"sha256":"e7e0660d963b061a2abd015207255f226e57a9b902ef452d6d354710eb9efbe5","git_blob":"550c6ef1682f204a1b40ecb2cf746d1bc1a75b73"}},"charge_authority":{"commit":"bca96ffdde9e4f78f349e9de07ce24c7e6a3504b","path":"research/checkpoints/actual196-rank-nine-memory-repair-native-pass/original-log-custody/AUTHORITY.json","pin":{"bytes":1662,"sha256":"42053c4e9b47237781acc145e75348bf59676a5d964955436ff8c22dcc6e39c9","git_blob":"28f42aac0b51afdb53a1c456f420f67a02b8a127"}}},"full_original_receipt_custody_pending":true,"original117_provider_admission":false},"older_consumed_records":17,"newly_preserved_consumed_records":2,"total_consumed_records_preserved":19,"closed_records":[{"commit":"36a28a7916de9a2d7f9683a9150979ae3d92daf6","path":"research/checkpoints/actual196-rank-nine-six-ancestry-native-profile/bounded/activations/dcd9a502a42f20c636e6a0cf82d32b24962117d7da4806531a8b09859e6b3607.json","pin":{"bytes":11697,"sha256":"8c7b2d982f46dd20d9afbfb116dba512b071b288a78980a30e941b2dd4e70375","git_blob":"9703915bf9649aad2788f23bcce4270ae852102b"}},{"module":"P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound","source_sha256":"cc3fe6b9b06dc0ea57b24cfa20ee58ebfb035f672e93162c05222e1fd799eab6","commit":"36a28a7916de9a2d7f9683a9150979ae3d92daf6","path":"research/checkpoints/owner-native-verification/claims/cc3fe6b9b06dc0ea57b24cfa20ee58ebfb035f672e93162c05222e1fd799eab6.json","pin":{"bytes":4249,"sha256":"1d60d1aaa3d84509eac5da5bf0f66b3cec43171a0af259cab5dd7ad11a477364","git_blob":"5b5e7e3e9703f8b668678ef959c899179ad430d3"}},{"module":"P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds","source_sha256":"b8ec6143672b8e2c3bcf1858a93860628440e8888865e74c58b67752c5525975","commit":"36a28a7916de9a2d7f9683a9150979ae3d92daf6","path":"research/checkpoints/owner-native-verification/claims/b8ec6143672b8e2c3bcf1858a93860628440e8888865e74c58b67752c5525975.json","pin":{"bytes":4246,"sha256":"49b403b7f49aa92b6d19b87290523ae188529acf8915a17ea8545fe35f79dd0f","git_blob":"409e4950d1c975f7b7fd5ce286fb01984a718f62"}},{"module":"P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry","source_sha256":"2d06826c1ea9bcccc5546c199f53963dc1e477b8f9b4f77ce5b83bf282f98e6b","commit":"36a28a7916de9a2d7f9683a9150979ae3d92daf6","path":"research/checkpoints/owner-native-verification/claims/2d06826c1ea9bcccc5546c199f53963dc1e477b8f9b4f77ce5b83bf282f98e6b.json","pin":{"bytes":4253,"sha256":"e421d9bc57abbd7f199ce151a0cb7619f1829dc248786908e87b7a7760e7063b","git_blob":"87728ca42d4cd583281a285bd797d8039422aff0"}},{"commit":"7c8c43dac019c9f32ea12756bf22ba3cb2d89165","path":"research/checkpoints/actual196-rank-nine-six-ancestry-native-profile/all-three-unrun-continuation/bounded/activations/rank-three-original532693-all-unrun-once.json","pin":{"bytes":19693,"sha256":"3d7d7b8912a9d577c3e5e5e2444e61ead7d42b4acde450246da638f9d0c43b19","git_blob":"66b4ad4dd51de290291c66f37e2ad03153c7e561"}},{"commit":"7c8c43dac019c9f32ea12756bf22ba3cb2d89165","path":"research/checkpoints/owner-native-verification/continuations/rank-three-53269350097.json","pin":{"bytes":13441,"sha256":"f31b53258abf8c794ddb82c4b7fea1201fd7df7a7651e508ab91b162ab4a0467","git_blob":"c03681a05b0d1e281b054f88df15a7093742fc76"}},{"role":"activation","path":"research/checkpoints/actual196-rank-nine-six-ancestry-native-profile/rank-nine-chunk-repair-two-unrun/bounded/activations/rank-nine-chunk-repair-and-original532758-two-unrun-once.json","commit":"a28b58794108535708cca7c4c5cfb465a6bf09b0","pin":{"bytes":56049,"sha256":"a629b2f653283a3567590ba84f3b047f7c6e90d1978727d8803af042f4106252","git_blob":"9e09d4cffb379c19460425888a2f0b5df1acecd9"}},{"role":"repaired_source_claim","path":"research/checkpoints/owner-native-verification/claims/e6173cf7dfc91f97442fa4b32b402da63e2ac8fd3386060a0ee4318a88254a4e.json","commit":"a28b58794108535708cca7c4c5cfb465a6bf09b0","pin":{"bytes":49854,"sha256":"f629175fc784b783ad49e2905242cbd7b723d8df08b32d0aa4c5cfb28da5cfe7","git_blob":"48dbdd7cf549cda051b36347c7ef0ec645da2c15"}},{"role":"two_unrun_claim","path":"research/checkpoints/owner-native-verification/continuations/rank-three-53275845404-two-unrun.json","commit":"a28b58794108535708cca7c4c5cfb465a6bf09b0","pin":{"bytes":49608,"sha256":"4487d6ffd7d9f632451b55ca750c40d19651e80f3267a8ec132b289f6319e840","git_blob":"79bc104c8361e197a35a688c0600879d7403692b"}},{"role":"activation","path":"research/checkpoints/actual196-pure-rank16-rank66-original241-native-profile/bounded/activations/pure-rank16-rank66-original241-remaining-scope-once.json","commit":"7db4a033b26adbf00fd5300a0c5140472a72da6b","pin":{"bytes":19730,"sha256":"9bc8a194426a9cad094bd4a8f267ead2e70c93ccc193be87ad546a6d1b246ed0","git_blob":"d78c730bb12ecf34174567f19708247bc7f9aafc"}},{"role":"rank16_source_claim","path":"research/checkpoints/owner-native-verification/claims/b50adee28369bedd5d1189aee7b521766e73357260c8427a8c7850c5bb8ddaf5.json","commit":"7db4a033b26adbf00fd5300a0c5140472a72da6b","pin":{"bytes":10188,"sha256":"21a91dd7ffa32d166095d830456e6836775f0cd087f077e0cb138014a54c3b8d","git_blob":"0ed683372b09f8653ae8a0b38cf57fdd3aa5015d"}},{"role":"rank66_source_claim","path":"research/checkpoints/owner-native-verification/claims/f4a06ffee5a371bdad4bd06a9c672d017379c19bc6e01bdd5cefbf4285bfa014.json","commit":"7db4a033b26adbf00fd5300a0c5140472a72da6b","pin":{"bytes":10183,"sha256":"d7ef5e511d96945bf9fe663cd589ddbbf587dd6d659b3e4b14e61cc6f858633e","git_blob":"bec63db11cdc9ca7e7324d4ccc10521f7a6f42d7"}},{"role":"activation","commit":"e9f1cfff8e6035edce8580ca0ed5d99fc7c52825","path":"research/checkpoints/actual196-rank66-unrun-private-identity-native-continuation/bounded/activations/rank66-original533072-unrun-plus-private-identities-once.json","pin":{"bytes":34044,"sha256":"2c0aeee3a0bd0a7241d3624985de99e983eca1bd0d8c516ed730ff04de42b4a0","git_blob":"79ddb4485dd6843378d99bba66615adb60ce3da7"}},{"role":"rank66_consumed_continuation","commit":"e9f1cfff8e6035edce8580ca0ed5d99fc7c52825","path":"research/checkpoints/owner-native-verification/continuations/original533072-rank66-unrun-once.json","pin":{"bytes":24496,"sha256":"6ede6faa3769b0e28d2c088c3382ad1ad0306ac6ec80e6a993f850873ca320d6","git_blob":"24c3bf7aa21c1a2748e1ad1e1b8e7940e21708d2"}},{"role":"identity_consumed_source_claim","commit":"e9f1cfff8e6035edce8580ca0ed5d99fc7c52825","path":"research/checkpoints/owner-native-verification/claims/f6d243b2af9260bc67cc80982e89a913067efe54444766c24e7fe4cb0dde347d.json","pin":{"bytes":23724,"sha256":"6a9f7164a3d4400f611ae40450201bb0d5e643ffcbcd5b95d85af852569b1f17","git_blob":"8b0d890a62ef6b1594f5b48a43ed2eeb3990c7d6"}},{"role":"activation","commit":"d86f277d7523fd0ffcc962f603cbcf561d795e5c","path":"research/checkpoints/actual196-rank66-private-identities-schema-recovery/bounded/activations/rank66-identities-original533229-schema-pretarget-recovery-once.json","pin":{"bytes":48036,"sha256":"0d3eda759875af3ed24a8cdc2e44af266719b05ecc4169ead68ec68adb223b96","git_blob":"ff9255f1498f8f15d43c1cfa594151deea1a452c"}},{"role":"consumed_schema_recovery","commit":"d86f277d7523fd0ffcc962f603cbcf561d795e5c","path":"research/checkpoints/owner-native-verification/continuations/original533229-schema-pretarget-recovery-once.json","pin":{"bytes":32272,"sha256":"10403291ff8e5cf78feac9f7357e34fd78ad4bdd03f0bd5b90859178cb7b1c51","git_blob":"f8eae02e726d788125dd21aad802a37164fa5cac"}},{"role":"activation","commit":"f221e4192418be4d351ab2de579b98a852e2c8ea","path":"research/checkpoints/actual196-coupled-finite-terminal-window-native-leaf/bounded/activations/coupled-finite-terminal-window-fresh-within-existing750-once.json","pin":{"bytes":36218,"sha256":"5aea756046bcccf2619b0e7c9b9a4a0d0f4a8faf9d8f218b3252a4b72903a947","git_blob":"7a2ebdd15a0d4f53ca48e0a374454373d7e3f2e8"}},{"role":"consumed_fresh_source_claim","commit":"f221e4192418be4d351ab2de579b98a852e2c8ea","path":"research/checkpoints/owner-native-verification/claims/cd8525aa252ccafe67342fe95735b9fb6d9ade58af1056480d102ebd389369f9.json","pin":{"bytes":23915,"sha256":"bd931819c3f41b51710d5d275c8bbbee542c3c5191d5bbe4bbb0ffd598cbdb5e","git_blob":"f05b274c2d3467e1f7f1040f1ba6773cd8f42c66"}}],"latest_attempt":{"run":53334727775,"job":165173201170,"head":"d86f277d7523fd0ffcc962f603cbcf561d795e5c","workflow_id":478078864,"workflow_path":".github/workflows/p196-rank66-private-identities-schema-recovery.yml","original_records":[{"role":"activation","commit":"d86f277d7523fd0ffcc962f603cbcf561d795e5c","path":"research/checkpoints/actual196-rank66-private-identities-schema-recovery/bounded/activations/rank66-identities-original533229-schema-pretarget-recovery-once.json","pin":{"bytes":48036,"sha256":"0d3eda759875af3ed24a8cdc2e44af266719b05ecc4169ead68ec68adb223b96","git_blob":"ff9255f1498f8f15d43c1cfa594151deea1a452c"}},{"role":"consumed_schema_recovery","commit":"d86f277d7523fd0ffcc962f603cbcf561d795e5c","path":"research/checkpoints/owner-native-verification/continuations/original533229-schema-pretarget-recovery-once.json","pin":{"bytes":32272,"sha256":"10403291ff8e5cf78feac9f7357e34fd78ad4bdd03f0bd5b90859178cb7b1c51","git_blob":"f8eae02e726d788125dd21aad802a37164fa5cac"}}],"original_engine":{"bytes":47947,"sha256":"d97a2d4be812174783f94b51389c26cd32a789ce32384359a561e990e7243e4f","git_blob":"d29150c165db367a4a0f905b125ca6905e2d2357"},"original_targets":[{"module":"P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthRankBound","source_pin":[7408,"f4a06ffee5a371bdad4bd06a9c672d017379c19bc6e01bdd5cefbf4285bfa014"],"source_git_sha1":"75adfbe6527477c3768dc1dbbea8e4f8e2b99baf","audit_pin":[1992,"f1cc7a3eec99f76e7a87c4953d586a7dbbf1ebd547b5f3dac7098520ed8db73b"],"audit_git_sha1":"66d3b59ab7c22da34565011a2c63a991cd6479a8","source_review_blob":"a2e07fbc1230a404de4593554f9bd7cb71717abf"},{"module":"P196.RuntimeEvidence.Original533072PrivateIdentities","source_pin":[2798,"f6d243b2af9260bc67cc80982e89a913067efe54444766c24e7fe4cb0dde347d"],"source_git_sha1":"281c430b4c761effd55dc6199ea9656e68821b57","audit_pin":[2413,"f24a62cf24f8b79a99bdf00ce5ec6b900668d01f714550e2e915a37a2846491c"],"audit_git_sha1":"bf75cdb2d31b3b7c6bcf886d70712da03f6a33ed","source_review_blob":"a303cffaabc0f463b4c47ae7c1fc94a4f3f1cc34"}],"original_runner":{"bytes":236585,"sha256":"552a54d7279824b785d5183bf1c4308ba2361cce7f47cb9a43178508b74b079a","git_blob":"67c54b649ec0a8a505c25611e24e4bb853d582f6"},"original_manifest":{"bytes":34032,"sha256":"e9b751e4c157343d38a6a4c6d6394de6cc00fbc97dc5213485b1e43e57c9c4a4","git_blob":"a4fbd0bd1ee451e009fce28ac5ed90f2a5289e39"},"original_plan":{"bytes":9668,"sha256":"69f6b6832b99eba9a5c47fa3545d22872d075598d0f23a6f0c0f78c062d0c3b9","git_blob":"f3731a32664a4e8cb2379e885a8995eeebc90886"},"prior_charge_ns":462248424273,"current_charge_ns":79643833007,"cumulative_charge_ns":541892257280,"arithmetic_remaining_ns":208107742720,"sampled_remaining_ns":208107718185,"original_roles":{"result":{"commit":"f0270b5ebf382d3b1a9bd63d077fed00a5aae495","path":"research/checkpoints/actual196-rank66-private-identities-schema-recovery/original533347-data-recovery/actual-run53339085066/recovered/native533347/files/p196-zero-four-k2-control/RESULT.json","pin":{"bytes":6031,"sha256":"6e3d698a482136644a0fc6172b2b4b532b01f34448bf00901a6b82a4c42dd483","git_blob":"b8b2f64113f967854ad85e9eb07b442e9ffe3b59"}},"state":{"commit":"f0270b5ebf382d3b1a9bd63d077fed00a5aae495","path":"research/checkpoints/actual196-rank66-private-identities-schema-recovery/original533347-data-recovery/actual-run53339085066/recovered/native533347/files/p196-root95-evidence/STATE.json","pin":{"bytes":19190,"sha256":"9f203af87fc1845152166348087631c7532a9599306c6283fc04da2301f6a7e7","git_blob":"77bb634792a9e49f60e319e379195434ee8c0be1"}}},"published_launch_authority":{"commit":"c0e0ca28c0d560abb0ef1f7f3ae063cb38fa43ac","path":"research/checkpoints/actual196-rank66-private-identities-schema-recovery/bounded/actual-run53334727775/AUTHORITY.json","pin":{"bytes":2199,"sha256":"31b21007d18fc82d0bffdf01698604dce21493065ab1f64fadec9b24439b020f","git_blob":"69da8de4194be3e9ba21563654fb702dcd28c0db"}}},"rank66_selected_again":false,"identity_selected_again":false,"original117_provider_admission":false,"original117_provider_count":0,"reused_passed_provider_modules":[],"qualification":"One never-executed finite post-terminal two-column source. Existing750 scope and all19 consumed records preserved. Accepted243/242 and the rejected identity are excluded; no original117 provider, provider rebuild/replay, refund/reset/transfer. Static size does not establish runtime fit; the remaining absolute deadline governs.","latest_accepted_leaf":{"run":53349935147,"job":165221890566,"head":"f221e4192418be4d351ab2de579b98a852e2c8ea","workflow_path":".github/workflows/p196-coupled-finite-terminal-window-native.yml","original_targets":[{"module":"P196.Actual196NongrowthAdjacency.CoupledFiniteTerminalWindow","source_pin":[3054,"cd8525aa252ccafe67342fe95735b9fb6d9ade58af1056480d102ebd389369f9"],"source_git_sha1":"89b322675bf62573e96bf5454e724275ad2415b0","audit_pin":[3205,"aa92ec8845fc4ebaf8eb90434591c93a24fcb54eaa20b1dcfef3c3a9d721a89d"],"audit_git_sha1":"9fbb9ce956f52c9a2c0d1c5a0aa0594a55af7225","source_review_blob":"f8473a4eddbe4b2b5ffef1abc7f661c19c3cae5b"}],"original_records":[{"role":"activation","commit":"f221e4192418be4d351ab2de579b98a852e2c8ea","path":"research/checkpoints/actual196-coupled-finite-terminal-window-native-leaf/bounded/activations/coupled-finite-terminal-window-fresh-within-existing750-once.json","pin":{"bytes":36218,"sha256":"5aea756046bcccf2619b0e7c9b9a4a0d0f4a8faf9d8f218b3252a4b72903a947","git_blob":"7a2ebdd15a0d4f53ca48e0a374454373d7e3f2e8"}},{"role":"consumed_fresh_source_claim","commit":"f221e4192418be4d351ab2de579b98a852e2c8ea","path":"research/checkpoints/owner-native-verification/claims/cd8525aa252ccafe67342fe95735b9fb6d9ade58af1056480d102ebd389369f9.json","pin":{"bytes":23915,"sha256":"bd931819c3f41b51710d5d275c8bbbee542c3c5191d5bbe4bbb0ffd598cbdb5e","git_blob":"f05b274c2d3467e1f7f1040f1ba6773cd8f42c66"}}],"original_runner":{"bytes":279079,"sha256":"b2358a069be97893e611f47049ffcb295c13c6f5883d7f0c32d64e7e6e4c0820","git_blob":"050eee74108a047922891bbf29ec31de6ce3600d"},"original_manifest":{"bytes":16204,"sha256":"98926298fa05a7bccabf2b9e0a92f3ddcf7088980f27fc9af654efb2efec9827","git_blob":"b7d6c50f161e66cbf49d32a1c077c9ab616e1d3a"},"original_plan":{"bytes":2905,"sha256":"823f15eda239a11b05d726cdb596164c121b4387c1591f38eea059397dab3bfd","git_blob":"a6c4ed27903c49c270372c8d0cdeaa3712869aee"},"prior_charge_ns":541892257280,"current_charge_ns":45402937417,"cumulative_charge_ns":587295194697,"arithmetic_remaining_ns":162704805303,"sampled_remaining_ns":162704774387,"original_roles":{"result":{"commit":"96e37548eeee2cffc00f6b5e7d9a32758a63c382","path":"research/checkpoints/actual196-coupled-finite-terminal-window-native-leaf/actual-native53349935147/files/control/RESULT.json","pin":{"bytes":5802,"sha256":"f021199b1f0d1132d7ee4477f7e6a2e70ba491359e422bddefb718cbb24a8b2c","git_blob":"efd85c4c2121aaffc107a03f70886c9b8c073bba"}},"state":{"commit":"96e37548eeee2cffc00f6b5e7d9a32758a63c382","path":"research/checkpoints/actual196-coupled-finite-terminal-window-native-leaf/actual-native53349935147/files/evidence/STATE.json","pin":{"bytes":15673,"sha256":"77eb64d5ac5447753d634d69a030f065c14dfda68b6132a77bd0ed29bc7c5565","git_blob":"32cab02ee0d5a722cf56517aab60d56fbacd22d8"}},"acceptance":{"commit":"96e37548eeee2cffc00f6b5e7d9a32758a63c382","path":"research/checkpoints/actual196-coupled-finite-terminal-window-native-leaf/actual-native53349935147/ACCEPTANCE.json","pin":{"bytes":4561,"sha256":"77fdfca589ef4ced59217b96a690fa5482c38dd7533cc9c8319ee4e3388f20c6","git_blob":"4ee413375d67fbbd6245c2c2a10fadeca1c9eb79"}}},"accepted_component":243,"selected_again":false,"provider_reuse":false,"artifact_acquired":false},"accepted243_selected_again":false}''')
PASSED_ATTEMPT_PRIOR_CHARGE_NS = 141959306023
ORIGINAL_TARGETS = json.loads(r'''[{"module":"P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound","source_pin":[160507,"cc3fe6b9b06dc0ea57b24cfa20ee58ebfb035f672e93162c05222e1fd799eab6"],"source_git_sha1":"bdfd4c93caeb8f0f9d224c84f855b76f123a822f","audit_pin":[702,"c0aaf952b4166ecb9ed558e41f879e7f647d87fb7ea7f9c859eca10133cb7981"],"audit_git_sha1":"0ef9ef90d853c7bf6ee73b9be47ae73f09666a2d","source_review_blob":"cecd1afc13d4bb319122c841cf89b20bcf6bfe17"},{"module":"P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds","source_pin":[4054,"b8ec6143672b8e2c3bcf1858a93860628440e8888865e74c58b67752c5525975"],"source_git_sha1":"3cf60b7f7df7d90e2e4159c371e62f0ca6e57b5c","audit_pin":[1101,"15b3ef5a40c07076608a57381d418ce35d33d03d25817d4ebe540be01ee4c179"],"audit_git_sha1":"00711fa44a47ae6671d44c6ca5ac5054bbb080d7","source_review_blob":"cecd1afc13d4bb319122c841cf89b20bcf6bfe17"},{"module":"P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry","source_pin":[6531,"2d06826c1ea9bcccc5546c199f53963dc1e477b8f9b4f77ce5b83bf282f98e6b"],"source_git_sha1":"6ac819f905029877bd93741c1554e631a4533fd7","audit_pin":[9508,"9626d1646d3eac6057c3e827b68a26aea010967545fb55f5c56d3049348c3cd5"],"audit_git_sha1":"315978a6f4db485d51f04acc1400c7fe489a8b88","source_review_blob":"fd4a8dc923a833f221eb8f9a910af5ce948486b4"}]''')
REPAIR_TWO_UNRUN = json.loads(r'''{"schema":"p196-rank-nine-repair-two-unrun-evidence-v1","status":"BOUND_ORIGINAL_RANK_COMPILE_FAILED_TWO_UNRUN","original_run":53275845404,"original_job":164986953129,"original_head":"7c8c43dac019c9f32ea12756bf22ba3cb2d89165","original_activation":{"commit":"7c8c43dac019c9f32ea12756bf22ba3cb2d89165","path":"research/checkpoints/actual196-rank-nine-six-ancestry-native-profile/all-three-unrun-continuation/bounded/activations/rank-three-original532693-all-unrun-once.json","pin":{"bytes":19693,"sha256":"3d7d7b8912a9d577c3e5e5e2444e61ead7d42b4acde450246da638f9d0c43b19","git_blob":"66b4ad4dd51de290291c66f37e2ad03153c7e561"}},"original_continuation_claim":{"commit":"7c8c43dac019c9f32ea12756bf22ba3cb2d89165","path":"research/checkpoints/owner-native-verification/continuations/rank-three-53269350097.json","pin":{"bytes":13441,"sha256":"f31b53258abf8c794ddb82c4b7fea1201fd7df7a7651e508ab91b162ab4a0467","git_blob":"c03681a05b0d1e281b054f88df15a7093742fc76"}},"original_public_result":{"commit":"7754c21455f6d329da5cb1630ff75e92ca84e4b4","path":"research/checkpoints/actual196-rank-nine-six-ancestry-native-profile/all-three-unrun-continuation/recovered-original-53275845404/native532758/files/p196-zero-four-k2-control/RESULT.json","pin":{"bytes":3346,"sha256":"2fd77bc71139118481b452327c6cc33139a9d8228f1085c903c23a6c6273cd58","git_blob":"2cc3fd4f6015eeaa5d35195131392f61adbb5892"}},"original_state":{"commit":"7754c21455f6d329da5cb1630ff75e92ca84e4b4","path":"research/checkpoints/actual196-rank-nine-six-ancestry-native-profile/all-three-unrun-continuation/recovered-original-53275845404/native532758/files/p196-root95-evidence/STATE.json","pin":{"bytes":4983,"sha256":"79b50ee09be89d0f04ec4a1f636eceacb5f329436784ff99bf72888d7bb440ef","git_blob":"33ab27e12b43b363630872815bd91d848806ae6d"}},"recovery_result":{"commit":"7754c21455f6d329da5cb1630ff75e92ca84e4b4","path":"research/checkpoints/actual196-rank-nine-six-ancestry-native-profile/all-three-unrun-continuation/recovered-original-53275845404/RECOVERY_RESULT.json","pin":{"bytes":39972,"sha256":"1a7defe69aa5a7bf129136444250f78e5f77578a4427de1d5b51d28fd01a5fe7","git_blob":"2060c5ceb337855c43601a7761a4fbc587de05f3"}},"compile_receipt":{"commit":"7754c21455f6d329da5cb1630ff75e92ca84e4b4","path":"research/checkpoints/actual196-rank-nine-six-ancestry-native-profile/all-three-unrun-continuation/recovered-original-53275845404/native532758/files/p196-root95-evidence/targets/FreshFourteenNineColumnRankBound/compile.json","pin":{"bytes":1541,"sha256":"6f0a7883b4422b5560f0129573ae332ac90ca4858c79460c3bb6ac1550b9814f","git_blob":"89376382fac7cbb37c4efd087e4719b5c67f9b0d"}},"compile_stderr":{"commit":"7754c21455f6d329da5cb1630ff75e92ca84e4b4","path":"research/checkpoints/actual196-rank-nine-six-ancestry-native-profile/all-three-unrun-continuation/recovered-original-53275845404/native532758/files/p196-root95-evidence/targets/FreshFourteenNineColumnRankBound/compile.stderr.log","pin":{"bytes":30,"sha256":"cf6e327209e0b84b54d21e7f94dee3b0dbcb5dc178deaef11d95b6585d4c47e5","git_blob":"cb85efa92d272a43e2093a97fc1e6bcaaac62c7c"}},"original_artifact":{"id":18457351166,"name":"p196-original-three-unrun-native-53275845404-1","bytes":2259800,"sha256":"ac674904274153011542ad621e4956732eb755a6004d2cc62d45cc119a6506a3","git_blob":"3254253bd11a0974b6148d145bf2e348c6766aa4","regular_files":51},"original_profile":{"runner":{"bytes":62537,"sha256":"db3ea535df9fc77c5fe4d48cd955a7f0e951d8cc1039cb72e00bf7c0858eedd6","git_blob":"75a4a1191176b186a641f7cdfe07b3910396d3fe"},"workflow":{"bytes":14136,"sha256":"d4c92e41fd18710f35ab475c2f469c12373313688eb4850fd49d1db7f8d74d76","git_blob":"d8f6f41ef985d5f7526bd2af9be2f1d121adecae"},"engine":{"bytes":47942,"sha256":"2f08328f54a1ec54d2e41cc600fa36bcb9eaa3709415162de6ed1ad5d2782f18","git_blob":"1e581b174274a3df59f19160c189657c46e7a193"},"manifest":{"bytes":59520,"sha256":"2484538585bbce9b405b40ea3e3c376d346ee2e536ad75028e0625e09dc61723","git_blob":"21cedcfdc3a76be6b726718f69b042bf7567e03a"},"plan":{"bytes":17969,"sha256":"a3d672fc2261f812b2fa10f519c9ab0d031b7c98ad32907e22a80d7ce4afed18","git_blob":"20b4463e8e5de5cd94b495cdd33b472168ed0d93"},"fixed_inputs":{"run_exact.py":{"bytes":47942,"sha256":"2f08328f54a1ec54d2e41cc600fa36bcb9eaa3709415162de6ed1ad5d2782f18","git_blob":"1e581b174274a3df59f19160c189657c46e7a193"},"MANIFEST.json":{"bytes":59520,"sha256":"2484538585bbce9b405b40ea3e3c376d346ee2e536ad75028e0625e09dc61723","git_blob":"21cedcfdc3a76be6b726718f69b042bf7567e03a"},"PLAN.json":{"bytes":17969,"sha256":"a3d672fc2261f812b2fa10f519c9ab0d031b7c98ad32907e22a80d7ce4afed18","git_blob":"20b4463e8e5de5cd94b495cdd33b472168ed0d93"},"ACCEPTED_PROVIDER_IDENTITIES.json":{"bytes":28067,"sha256":"d57dc4e3f9d492c5c33242f486fb0d1014cadf66f3187cdf661c12d9fa13b67e","git_blob":"5f1d908c116d6e07a1988c2b1e2524091dc5b740"},"SOURCE_AUDIT_REVIEW.json":{"bytes":11032,"sha256":"2b4dbd565a52556c3fecf8b6aa0cee4088a7f40a442f259db2b4b7becf3a2bd3","git_blob":"c56fc581090839fb0376953646efa6a805932d49"},"FRESH_SCOPE.json":{"bytes":910,"sha256":"dfaecba287436895ff82ca7e5985d22c01f9de0aa889c7652baeac559daf3ecf","git_blob":"5023a479bd459371690910f1a974ad7570ffd0cd"},"CLOSED_PRIOR_SCOPE.json":{"bytes":12204,"sha256":"6ca6c51d2e1ff26969b8776b7b856d8ef2677ac2633ba8c10111116c17fd8922","git_blob":"ff22be80e72c0d19d58a49d26a59d462b1894113"},"P196/Actual196NongrowthAdjacency/FreshFourteenNineColumnRankBound.lean":{"bytes":160507,"sha256":"cc3fe6b9b06dc0ea57b24cfa20ee58ebfb035f672e93162c05222e1fd799eab6","git_blob":"bdfd4c93caeb8f0f9d224c84f855b76f123a822f"},"Audits/FreshFourteenNineColumnRankBound.lean":{"bytes":702,"sha256":"c0aaf952b4166ecb9ed558e41f879e7f647d87fb7ea7f9c859eca10133cb7981","git_blob":"0ef9ef90d853c7bf6ee73b9be47ae73f09666a2d"},"P196/Actual196NongrowthAdjacency/NonfullBSixthInverseRankBounds.lean":{"bytes":4054,"sha256":"b8ec6143672b8e2c3bcf1858a93860628440e8888865e74c58b67752c5525975","git_blob":"3cf60b7f7df7d90e2e4159c371e62f0ca6e57b5c"},"Audits/NonfullBSixthInverseRankBounds.lean":{"bytes":1101,"sha256":"15b3ef5a40c07076608a57381d418ce35d33d03d25817d4ebe540be01ee4c179","git_blob":"00711fa44a47ae6671d44c6ca5ac5054bbb080d7"},"P196/Actual196NongrowthAdjacency/FreshFourteenNineColumnActualAncestry.lean":{"bytes":6531,"sha256":"2d06826c1ea9bcccc5546c199f53963dc1e477b8f9b4f77ce5b83bf282f98e6b","git_blob":"6ac819f905029877bd93741c1554e631a4533fd7"},"Audits/FreshFourteenNineColumnActualAncestry.lean":{"bytes":9508,"sha256":"9626d1646d3eac6057c3e827b68a26aea010967545fb55f5c56d3049348c3cd5","git_blob":"315978a6f4db485d51f04acc1400c7fe489a8b88"},"ALL_THREE_UNRUN_CONTINUATION.json":{"bytes":7144,"sha256":"a96de92723dfaa583379568d59ce9d9c92d79fe5bf39c1e3aed6cf1290529afb","git_blob":"daf88f58cea468c4fecaf8a214b91dc7af339be8"}}},"original_manifest_targets":[{"module":"P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound","kind":"NINE_COLUMN_COMPLETE_RANK_CERTIFICATE","source":{"bytes":160507,"sha256":"cc3fe6b9b06dc0ea57b24cfa20ee58ebfb035f672e93162c05222e1fd799eab6","git_blob":"bdfd4c93caeb8f0f9d224c84f855b76f123a822f"},"audit":{"bytes":702,"sha256":"c0aaf952b4166ecb9ed558e41f879e7f647d87fb7ea7f9c859eca10133cb7981","git_blob":"0ef9ef90d853c7bf6ee73b9be47ae73f09666a2d"},"source_path":"P196/Actual196NongrowthAdjacency/FreshFourteenNineColumnRankBound.lean","audit_path":"Audits/FreshFourteenNineColumnRankBound.lean","imports":["P196.Agent104P620Witness.FastRowsBase"],"audit_imports":["P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound"],"endpoints":[{"name":"P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound.surviving_nine_column_paths_bound","raw_type":"\n    (n a b c d e : Nat) (q : List Nat)\n    (ha : a=9 ∨ a=18) (hb : b=5 ∨ b=14) (hc : c=2 ∨ c=11)\n    (hd : d=8 ∨ d=17) (he : e=1 ∨ e=10)\n    (path : BackPath (LongEdge 9) n [14,3,11,0,a,b,c,d,e] q) : n≤14","arguments":["n","a","b","c","d","e","q","ha","hb","hc","hd","he","path"],"whole_declaration":"theorem surviving_nine_column_paths_bound\n    (n a b c d e : Nat) (q : List Nat)\n    (ha : a=9 ∨ a=18) (hb : b=5 ∨ b=14) (hc : c=2 ∨ c=11)\n    (hd : d=8 ∨ d=17) (he : e=1 ∨ e=10)\n    (path : BackPath (LongEdge 9) n [14,3,11,0,a,b,c,d,e] q) : n≤14 := by\n  have ma : a ∈ ([9,18] : List Nat) := by simpa using ha\n  have mb : b ∈ ([5,14] : List Nat) := by simpa using hb\n  have mc : c ∈ ([2,11] : List Nat) := by simpa using hc\n  have md : d ∈ ([8,17] : List Nat) := by simpa using hd\n  have me : e ∈ ([1,10] : List Nat) := by simpa using he\n  have h1 := List.all_eq_true.mp initials_checked a ma\n  have h2 := List.all_eq_true.mp h1 b mb\n  have h3 := List.all_eq_true.mp h2 c mc\n  have h4 := List.all_eq_true.mp h3 d md\n  have selected := List.all_eq_true.mp h4 e me\n  exact checked_long_path_bound (checkedRows_fast_to_long all_rows_checked) path selected"}],"source_status":"SOURCE_ONLY_UNCOMPILED","native_receipt":null,"object":null,"source_api_review":{"commit":"6458f7ada26e0f2151e84f2c73cc4d92393cddba","path":"research/checkpoints/actual196-rank-nine-six-ancestry-native-intake/data-only/RANK_SOURCE_REVIEW.json","pin":{"bytes":15671,"sha256":"e222ec497c8cb48916f8afac37599e6b9d4260c33b110afdc975be683c2f44da","git_blob":"cecd1afc13d4bb319122c841cf89b20bcf6bfe17"},"passed":62,"failed":0,"scope":"Distinct complete pure-rank sources and their full imported audits; no native execution."},"source_authority":{"commit":"38097fc8ca2a7178a50235d85ace60bc0df101bc","prefix":"research/checkpoints/actual196-fresh-fourteen-nine-column-rank-bound/working","current_review":{"commit":"6458f7ada26e0f2151e84f2c73cc4d92393cddba","path":"research/checkpoints/actual196-rank-nine-six-ancestry-native-intake/data-only/RANK_SOURCE_REVIEW.json","pin":{"bytes":15671,"sha256":"e222ec497c8cb48916f8afac37599e6b9d4260c33b110afdc975be683c2f44da","git_blob":"cecd1afc13d4bb319122c841cf89b20bcf6bfe17"},"passed":62,"failed":0,"scope":"Distinct complete pure-rank sources and their full imported audits; no native execution."}},"ordered_queries":{"compile":[["axioms","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound.surviving_nine_column_paths_bound"]],"audit":[["check","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound.surviving_nine_column_paths_bound"],["axioms","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound.surviving_nine_column_paths_bound"]]},"literal_query_commands":{"compile":["#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound.surviving_nine_column_paths_bound"],"audit":["#check P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound.surviving_nine_column_paths_bound","#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound.surviving_nine_column_paths_bound"]}},{"module":"P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds","kind":"SIX_COLUMN_COMPLETE_RANK_CERTIFICATES","source":{"bytes":4054,"sha256":"b8ec6143672b8e2c3bcf1858a93860628440e8888865e74c58b67752c5525975","git_blob":"3cf60b7f7df7d90e2e4159c371e62f0ca6e57b5c"},"audit":{"bytes":1101,"sha256":"15b3ef5a40c07076608a57381d418ce35d33d03d25817d4ebe540be01ee4c179","git_blob":"00711fa44a47ae6671d44c6ca5ac5054bbb080d7"},"source_path":"P196/Actual196NongrowthAdjacency/NonfullBSixthInverseRankBounds.lean","audit_path":"Audits/NonfullBSixthInverseRankBounds.lean","imports":["P196.Agent104P620Witness.FastRowsBase"],"audit_imports":["P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds"],"endpoints":[{"name":"P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.two_seven_large_sixth_paths_bound","raw_type":"\n    (n a : Nat) (q : List Nat)\n    (choice : a=16 ∨ a=17 ∨ a=18)\n    (path : BackPath (LongEdge 6) n [10,12,18,2,7,a] q) : n≤2","arguments":["n","a","q","choice","path"],"whole_declaration":"theorem two_seven_large_sixth_paths_bound\n    (n a : Nat) (q : List Nat)\n    (choice : a=16 ∨ a=17 ∨ a=18)\n    (path : BackPath (LongEdge 6) n [10,12,18,2,7,a] q) : n≤2 := by\n  have member : a ∈ ([16,17,18] : List Nat) := by simpa using choice\n  have selected := List.all_eq_true.mp two_seven_initials a member\n  exact checked_long_path_bound (checkedRows_fast_to_long all_rows_checked) path selected"},{"name":"P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.eleven_sixteen_small_sixth_paths_bound","raw_type":"\n    (n a : Nat) (q : List Nat)\n    (choice : a≤8 ∨ a=10 ∨ a=11 ∨ a=12)\n    (path : BackPath (LongEdge 6) n [10,12,18,11,16,a] q) : n≤3","arguments":["n","a","q","choice","path"],"whole_declaration":"theorem eleven_sixteen_small_sixth_paths_bound\n    (n a : Nat) (q : List Nat)\n    (choice : a≤8 ∨ a=10 ∨ a=11 ∨ a=12)\n    (path : BackPath (LongEdge 6) n [10,12,18,11,16,a] q) : n≤3 := by\n  have member : a ∈ ([0,1,2,3,4,5,6,7,8,10,11,12] : List Nat) := by\n    simp only [List.mem_cons,List.mem_singleton]\n    omega\n  have selected := List.all_eq_true.mp eleven_sixteen_initials a member\n  exact checked_long_path_bound (checkedRows_fast_to_long all_rows_checked) path selected"}],"source_status":"SOURCE_ONLY_UNCOMPILED","native_receipt":null,"object":null,"source_api_review":{"commit":"6458f7ada26e0f2151e84f2c73cc4d92393cddba","path":"research/checkpoints/actual196-rank-nine-six-ancestry-native-intake/data-only/RANK_SOURCE_REVIEW.json","pin":{"bytes":15671,"sha256":"e222ec497c8cb48916f8afac37599e6b9d4260c33b110afdc975be683c2f44da","git_blob":"cecd1afc13d4bb319122c841cf89b20bcf6bfe17"},"passed":62,"failed":0,"scope":"Distinct complete pure-rank sources and their full imported audits; no native execution."},"source_authority":{"commit":"05b1230efd89b343bbe049547f730d21597c9a99","prefix":"research/checkpoints/actual196-nonfull-b-sixth-inverse-rank-bounds/working","current_review":{"commit":"6458f7ada26e0f2151e84f2c73cc4d92393cddba","path":"research/checkpoints/actual196-rank-nine-six-ancestry-native-intake/data-only/RANK_SOURCE_REVIEW.json","pin":{"bytes":15671,"sha256":"e222ec497c8cb48916f8afac37599e6b9d4260c33b110afdc975be683c2f44da","git_blob":"cecd1afc13d4bb319122c841cf89b20bcf6bfe17"},"passed":62,"failed":0,"scope":"Distinct complete pure-rank sources and their full imported audits; no native execution."}},"ordered_queries":{"compile":[["axioms","P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.two_seven_large_sixth_paths_bound"],["axioms","P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.eleven_sixteen_small_sixth_paths_bound"]],"audit":[["check","P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.two_seven_large_sixth_paths_bound"],["check","P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.eleven_sixteen_small_sixth_paths_bound"],["axioms","P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.two_seven_large_sixth_paths_bound"],["axioms","P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.eleven_sixteen_small_sixth_paths_bound"]]},"literal_query_commands":{"compile":["#print axioms P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.two_seven_large_sixth_paths_bound","#print axioms P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.eleven_sixteen_small_sixth_paths_bound"],"audit":["#check P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.two_seven_large_sixth_paths_bound","#check P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.eleven_sixteen_small_sixth_paths_bound","#print axioms P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.two_seven_large_sixth_paths_bound","#print axioms P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.eleven_sixteen_small_sixth_paths_bound"]}},{"module":"P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry","kind":"GENUINE_ACTUAL_ANCESTRY","source":{"bytes":6531,"sha256":"2d06826c1ea9bcccc5546c199f53963dc1e477b8f9b4f77ce5b83bf282f98e6b","git_blob":"6ac819f905029877bd93741c1554e631a4533fd7"},"audit":{"bytes":9508,"sha256":"9626d1646d3eac6057c3e827b68a26aea010967545fb55f5c56d3049348c3cd5","git_blob":"315978a6f4db485d51f04acc1400c7fe489a8b88"},"source_path":"P196/Actual196NongrowthAdjacency/FreshFourteenNineColumnActualAncestry.lean","audit_path":"Audits/FreshFourteenNineColumnActualAncestry.lean","imports":["P196.Agent104P620Witness.Agent124PrefixK","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound"],"audit_imports":["P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry","Lean.PrivateName"],"endpoints":[{"name":"P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_recent_prefix_predecessors","raw_type":"\n    (t L k n : Nat) (d : Nat → Nat)\n    (positive : 0<k) (past : n≤t) (wide : 4*k≤t-n+11)\n    (canonical : Canonical (orbit 196 t) d L) :\n    Canonical (orbit 196 t) d L ∧\n    ∃ q : List Nat,\n      BackPath (LongEdge k) n (wordPrefix (columnSum d L) k) q","arguments":["t","L","k","n","d","positive","past","wide","canonical"],"whole_declaration":"theorem actual_recent_prefix_predecessors\n    (t L k n : Nat) (d : Nat → Nat)\n    (positive : 0<k) (past : n≤t) (wide : 4*k≤t-n+11)\n    (canonical : Canonical (orbit 196 t) d L) :\n    Canonical (orbit 196 t) d L ∧\n    ∃ q : List Nat,\n      BackPath (LongEdge k) n (wordPrefix (columnSum d L) k) q := by\n  exact ⟨canonical,canonical_recent_prefix_path t L k n d positive past wide canonical⟩"},{"name":"P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_nine_column_fifteen_predecessors","raw_type":"\n    (t L : Nat) (d : Nat → Nat)\n    (late : 98≤t) (canonical : Canonical (orbit 196 t) d L) :\n    Canonical (orbit 196 t) d L ∧\n    ∃ q : List Nat,\n      BackPath (LongEdge 9) 15 (wordPrefix (columnSum d L) 9) q","arguments":["t","L","d","late","canonical"],"whole_declaration":"theorem actual_nine_column_fifteen_predecessors\n    (t L : Nat) (d : Nat → Nat)\n    (late : 98≤t) (canonical : Canonical (orbit 196 t) d L) :\n    Canonical (orbit 196 t) d L ∧\n    ∃ q : List Nat,\n      BackPath (LongEdge 9) 15 (wordPrefix (columnSum d L) 9) q := by\n  refine ⟨canonical,?_⟩\n  exact canonical_recent_prefix_path t L 9 15 d\n    (by decide) (by omega) (by omega) canonical"},{"name":"P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_six_column_four_predecessors","raw_type":"\n    (t L : Nat) (d : Nat → Nat)\n    (late : 98≤t) (canonical : Canonical (orbit 196 t) d L) :\n    Canonical (orbit 196 t) d L ∧\n    ∃ q : List Nat,\n      BackPath (LongEdge 6) 4 (wordPrefix (columnSum d L) 6) q","arguments":["t","L","d","late","canonical"],"whole_declaration":"theorem actual_six_column_four_predecessors\n    (t L : Nat) (d : Nat → Nat)\n    (late : 98≤t) (canonical : Canonical (orbit 196 t) d L) :\n    Canonical (orbit 196 t) d L ∧\n    ∃ q : List Nat,\n      BackPath (LongEdge 6) 4 (wordPrefix (columnSum d L) 6) q := by\n  refine ⟨canonical,?_⟩\n  exact canonical_recent_prefix_path t L 6 4 d\n    (by decide) (by omega) (by omega) canonical"},{"name":"P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_surviving_nine_column_family_impossible","raw_type":"\n    (t L a b c d e : Nat) (digits : Nat → Nat)\n    (late : 98≤t) (canonical : Canonical (orbit 196 t) digits L)\n    (ha : a=9 ∨ a=18) (hb : b=5 ∨ b=14) (hc : c=2 ∨ c=11)\n    (hd : d=8 ∨ d=17) (he : e=1 ∨ e=10)\n    (word : wordPrefix (columnSum digits L) 9=[14,3,11,0,a,b,c,d,e]) : False","arguments":["t","L","a","b","c","d","e","digits","late","canonical","ha","hb","hc","hd","he","word"],"whole_declaration":"theorem actual_surviving_nine_column_family_impossible\n    (t L a b c d e : Nat) (digits : Nat → Nat)\n    (late : 98≤t) (canonical : Canonical (orbit 196 t) digits L)\n    (ha : a=9 ∨ a=18) (hb : b=5 ∨ b=14) (hc : c=2 ∨ c=11)\n    (hd : d=8 ∨ d=17) (he : e=1 ∨ e=10)\n    (word : wordPrefix (columnSum digits L) 9=[14,3,11,0,a,b,c,d,e]) : False := by\n  obtain ⟨_held,q,path⟩ := actual_nine_column_fifteen_predecessors t L digits late canonical\n  rw [word] at path\n  have bound := surviving_nine_column_paths_bound 15 a b c d e q ha hb hc hd he path\n  omega"}],"source_status":"SOURCE_ONLY_UNCOMPILED","native_receipt":null,"object":null,"source_api_review":{"original":{"commit":"c208d3d952cc4eedc3f244da1b7453ab2be587b8","path":"research/checkpoints/actual196-fresh-fourteen-nine-column-actual-ancestry/independent-root-review/ROOT_REVIEW.json","pin":{"bytes":1434,"sha256":"927f074ed410572d3c5bb93db1a865aecb41f7226c18538fab0c90833716e0a8","git_blob":"661e9a1ab5659a259c0aa173b43dfcb7ed67c8c8"},"passed":12,"failed":0},"additive":{"commit":"24d574c362c8970d3381e859724da2e7dbaf85e5","path":"research/checkpoints/actual196-fresh-fourteen-nine-column-actual-ancestry/generic-wrapper-independent-review/ROOT_REVIEW.json","pin":{"bytes":3554,"sha256":"e9d8876ff750d4f52429c30fc0747daad9e4de4d6fcea558687f56f62b5b0c4b","git_blob":"fd4a8dc923a833f221eb8f9a910af5ce948486b4"},"passed":24,"failed":0,"prior_author115_reproduced":true}},"source_authority":{"commit":"7c548ce4a8853b22e6e4ba031766bb287968f9b1","prefix":"research/checkpoints/actual196-fresh-fourteen-nine-column-actual-ancestry/generic-wrapper-extension","source_path":"P196/Actual196NongrowthAdjacency/FreshFourteenNineColumnActualAncestry.lean","audit_path":"Audits/FreshFourteenNineColumnActualAncestry.lean"},"ordered_queries":{"compile":[["axioms","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_nine_column_fifteen_predecessors"],["axioms","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_six_column_four_predecessors"],["axioms","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_surviving_nine_column_family_impossible"],["axioms","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_recent_prefix_predecessors"]],"audit":[["check","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_nine_column_fifteen_predecessors"],["axioms","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_nine_column_fifteen_predecessors"],["check","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_surviving_nine_column_family_impossible"],["axioms","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_surviving_nine_column_family_impossible"],["check","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_six_column_four_predecessors"],["axioms","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_six_column_four_predecessors"],["check","FreshFourteenNineColumnActualAncestryAudit.literal_long_iteration_path"],["axioms","FreshFourteenNineColumnActualAncestryAudit.literal_long_iteration_path"],["check","FreshFourteenNineColumnActualAncestryAudit.literal_canonical_recent_prefix_path"],["axioms","FreshFourteenNineColumnActualAncestryAudit.literal_canonical_recent_prefix_path"],["check","OverflowCarryNormalization.iterPairs_representation"],["axioms","OverflowCarryNormalization.iterPairs_representation"],["check","CarryHistory.iterPairs_admissible"],["axioms","CarryHistory.iterPairs_admissible"],["check","NormalizationBridge.canonical_admissible"],["axioms","NormalizationBridge.canonical_admissible"],["check","DecimalWidthGrowth.numeric196_width_bounds"],["axioms","DecimalWidthGrowth.numeric196_width_bounds"],["check","DecimalQuantitativeMass.decimalLength_of_canonical"],["axioms","DecimalQuantitativeMass.decimalLength_of_canonical"],["check","DecimalDigits.value_injective"],["axioms","DecimalDigits.value_injective"],["check","LychrelCertificates.orbit_add"],["axioms","LychrelCertificates.orbit_add"],["check","SevenColumnProjection.actual_longCompatible"],["axioms","SevenColumnProjection.actual_longCompatible"],["check","SevenColumnProjection.prefix_length"],["axioms","SevenColumnProjection.prefix_length"],["check","Agent124.PrefixK.width_le_nextWidth"],["axioms","Agent124.PrefixK.width_le_nextWidth"],["check","Agent124.PrefixK.projectK_congr"],["axioms","Agent124.PrefixK.projectK_congr"],["check","Agent124.PrefixK.projectK_long"],["axioms","Agent124.PrefixK.projectK_long"],["check","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound.surviving_nine_column_paths_bound"],["axioms","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound.surviving_nine_column_paths_bound"],["check","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_recent_prefix_predecessors"],["axioms","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_recent_prefix_predecessors"]]},"literal_query_commands":{"compile":["#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_nine_column_fifteen_predecessors","#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_six_column_four_predecessors","#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_surviving_nine_column_family_impossible","#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_recent_prefix_predecessors"],"audit":["#check P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_nine_column_fifteen_predecessors","#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_nine_column_fifteen_predecessors","#check P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_surviving_nine_column_family_impossible","#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_surviving_nine_column_family_impossible","#check P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_six_column_four_predecessors","#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_six_column_four_predecessors","#check literal_long_iteration_path","#print axioms literal_long_iteration_path","#check literal_canonical_recent_prefix_path","#print axioms literal_canonical_recent_prefix_path","#check OverflowCarryNormalization.iterPairs_representation","#print axioms OverflowCarryNormalization.iterPairs_representation","#check CarryHistory.iterPairs_admissible","#print axioms CarryHistory.iterPairs_admissible","#check NormalizationBridge.canonical_admissible","#print axioms NormalizationBridge.canonical_admissible","#check DecimalWidthGrowth.numeric196_width_bounds","#print axioms DecimalWidthGrowth.numeric196_width_bounds","#check DecimalQuantitativeMass.decimalLength_of_canonical","#print axioms DecimalQuantitativeMass.decimalLength_of_canonical","#check DecimalDigits.value_injective","#print axioms DecimalDigits.value_injective","#check LychrelCertificates.orbit_add","#print axioms LychrelCertificates.orbit_add","#check SevenColumnProjection.actual_longCompatible","#print axioms SevenColumnProjection.actual_longCompatible","#check SevenColumnProjection.prefix_length","#print axioms SevenColumnProjection.prefix_length","#check Agent124.PrefixK.width_le_nextWidth","#print axioms Agent124.PrefixK.width_le_nextWidth","#check Agent124.PrefixK.projectK_congr","#print axioms Agent124.PrefixK.projectK_congr","#check Agent124.PrefixK.projectK_long","#print axioms Agent124.PrefixK.projectK_long","#check P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound.surviving_nine_column_paths_bound","#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound.surviving_nine_column_paths_bound","#check P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_recent_prefix_predecessors","#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_recent_prefix_predecessors"]}}],"original_targets":[{"module":"P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound","source_pin":[160507,"cc3fe6b9b06dc0ea57b24cfa20ee58ebfb035f672e93162c05222e1fd799eab6"],"source_git_sha1":"bdfd4c93caeb8f0f9d224c84f855b76f123a822f","audit_pin":[702,"c0aaf952b4166ecb9ed558e41f879e7f647d87fb7ea7f9c859eca10133cb7981"],"audit_git_sha1":"0ef9ef90d853c7bf6ee73b9be47ae73f09666a2d","source_review_blob":"cecd1afc13d4bb319122c841cf89b20bcf6bfe17"},{"module":"P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds","source_pin":[4054,"b8ec6143672b8e2c3bcf1858a93860628440e8888865e74c58b67752c5525975"],"source_git_sha1":"3cf60b7f7df7d90e2e4159c371e62f0ca6e57b5c","audit_pin":[1101,"15b3ef5a40c07076608a57381d418ce35d33d03d25817d4ebe540be01ee4c179"],"audit_git_sha1":"00711fa44a47ae6671d44c6ca5ac5054bbb080d7","source_review_blob":"cecd1afc13d4bb319122c841cf89b20bcf6bfe17"},{"module":"P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry","source_pin":[6531,"2d06826c1ea9bcccc5546c199f53963dc1e477b8f9b4f77ce5b83bf282f98e6b"],"source_git_sha1":"6ac819f905029877bd93741c1554e631a4533fd7","audit_pin":[9508,"9626d1646d3eac6057c3e827b68a26aea010967545fb55f5c56d3049348c3cd5"],"audit_git_sha1":"315978a6f4db485d51f04acc1400c7fe489a8b88","source_review_blob":"fd4a8dc923a833f221eb8f9a910af5ce948486b4"}],"initial_attempt_charge_ns":4953329421,"latest_attempt_charge_ns":137005976602,"measured_cumulative_charge_ns":141959306023,"original_scope_cap_ns":750000000000,"arithmetic_remaining_before_new_bootstrap_ns":608040693977,"reported_original_remaining_ns":608040670063,"maximum_two_target_continuations":1,"fresh_repaired_source_claim_path":"research/checkpoints/owner-native-verification/claims/e6173cf7dfc91f97442fa4b32b402da63e2ac8fd3386060a0ee4318a88254a4e.json","two_unrun_continuation_claim_path":"research/checkpoints/owner-native-verification/continuations/rank-three-53275845404-two-unrun.json","original_claims_erased":false,"original_claims_reused":false,"budget_reset":false,"refund":false,"scope_transfer_ns":0,"native_selection_allowed":true,"first_source_repair":{"source_authority":{"commit":"a6c82f48397f3966dd947826a39a8d40306cbe57","prefix":"research/checkpoints/actual196-rank-nine-memory-factorization/source-only"},"source":{"bytes":188067,"sha256":"e6173cf7dfc91f97442fa4b32b402da63e2ac8fd3386060a0ee4318a88254a4e","git_blob":"8a3913e9a66b20473706bf4cd6de6bba81bd65a2"},"audit":{"bytes":702,"sha256":"c0aaf952b4166ecb9ed558e41f879e7f647d87fb7ea7f9c859eca10133cb7981","git_blob":"0ef9ef90d853c7bf6ee73b9be47ae73f09666a2d"},"full_api":{"bytes":470185,"sha256":"790ccceed66d48931121545bbf140650a975f49d785a190ba552e39617df85d6","git_blob":"b660ffaafae1ae172f91cb76cfdd57476329c7e9"},"author_returned":{"bytes":88427,"sha256":"4f255f5b39be195c7582bd52f3118f6d9c3d838d1f81f6c75951663ce5c3bb65","git_blob":"be708256fb2bbf80bd06c0754364a351db2cafe4"},"focused_review":{"commit":"a96fd971a6cbc7760ede2fed682391afd1578e82","path":"research/checkpoints/actual196-rank-nine-memory-factorization-independent-review/REVIEW.json","pin":{"bytes":8542,"sha256":"99f8b7998760d9ac6bd1bbbc5889a1b08739d4fd18dfc6072a09cbfda510e7e6","git_blob":"1fa8dd59b2c38ae25a4de45c72f2eaa893214639"},"passed":1043,"failed":0,"scope":"Distinct source/API memory factorization review; historical 62 and author 396 remain separate; native pending."},"focused_returned":{"bytes":15721,"sha256":"677c6ad8a6bd220c803332a1130d6063749d828a36312d5e11b175c26598328c","git_blob":"ccf5b5a9bb290944927499d56a63d690c8062050"},"source_status":"NOT_RUN_SAME_SCOPE_NO_ADMISSION","public_types_and_audit_unchanged":true,"complete_original_tree_retained":true,"original_failed_source":{"bytes":160507,"sha256":"cc3fe6b9b06dc0ea57b24cfa20ee58ebfb035f672e93162c05222e1fd799eab6","git_blob":"bdfd4c93caeb8f0f9d224c84f855b76f123a822f"}},"qualified_history":"The original three consumed source claims and the first consumed joint continuation remain immutable. The current fresh source is only the proof-only repaired first module; the other two sources retain zero original stages. No current activation is authorized by this evidence document.","custody_authority":{"commit":"7754c21455f6d329da5cb1630ff75e92ca84e4b4","path":"research/checkpoints/actual196-rank-nine-six-ancestry-native-profile/all-three-unrun-continuation/recovered-original-53275845404/OBSERVATION.json","pin":{"bytes":2894,"sha256":"fdebfc6bab9aff8c9b2fe24f121d66eff0a3229c92967e51e6cfd8e293865b70","git_blob":"591501667b51b4bbb330c944649edb4fdf0d32ab"}}}''')
ALL_THREE_UNRUN = json.loads(r'''{"schema":"p196-original-rank-three-all-unrun-continuation-evidence-v1","status":"BOUND_ORIGINAL_ALL_THREE_UNRUN","original_run":53269350097,"original_job":164966129220,"original_head":"36a28a7916de9a2d7f9683a9150979ae3d92daf6","original_activation":{"commit":"36a28a7916de9a2d7f9683a9150979ae3d92daf6","path":"research/checkpoints/actual196-rank-nine-six-ancestry-native-profile/bounded/activations/dcd9a502a42f20c636e6a0cf82d32b24962117d7da4806531a8b09859e6b3607.json","pin":{"bytes":11697,"sha256":"8c7b2d982f46dd20d9afbfb116dba512b071b288a78980a30e941b2dd4e70375","git_blob":"9703915bf9649aad2788f23bcce4270ae852102b"}},"original_source_claims":[{"module":"P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound","source_sha256":"cc3fe6b9b06dc0ea57b24cfa20ee58ebfb035f672e93162c05222e1fd799eab6","commit":"36a28a7916de9a2d7f9683a9150979ae3d92daf6","path":"research/checkpoints/owner-native-verification/claims/cc3fe6b9b06dc0ea57b24cfa20ee58ebfb035f672e93162c05222e1fd799eab6.json","pin":{"bytes":4249,"sha256":"1d60d1aaa3d84509eac5da5bf0f66b3cec43171a0af259cab5dd7ad11a477364","git_blob":"5b5e7e3e9703f8b668678ef959c899179ad430d3"}},{"module":"P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds","source_sha256":"b8ec6143672b8e2c3bcf1858a93860628440e8888865e74c58b67752c5525975","commit":"36a28a7916de9a2d7f9683a9150979ae3d92daf6","path":"research/checkpoints/owner-native-verification/claims/b8ec6143672b8e2c3bcf1858a93860628440e8888865e74c58b67752c5525975.json","pin":{"bytes":4246,"sha256":"49b403b7f49aa92b6d19b87290523ae188529acf8915a17ea8545fe35f79dd0f","git_blob":"409e4950d1c975f7b7fd5ce286fb01984a718f62"}},{"module":"P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry","source_sha256":"2d06826c1ea9bcccc5546c199f53963dc1e477b8f9b4f77ce5b83bf282f98e6b","commit":"36a28a7916de9a2d7f9683a9150979ae3d92daf6","path":"research/checkpoints/owner-native-verification/claims/2d06826c1ea9bcccc5546c199f53963dc1e477b8f9b4f77ce5b83bf282f98e6b.json","pin":{"bytes":4253,"sha256":"e421d9bc57abbd7f199ce151a0cb7619f1829dc248786908e87b7a7760e7063b","git_blob":"87728ca42d4cd583281a285bd797d8039422aff0"}}],"original_public_result":{"commit":"76f90d8d109fb43fdb09ec55adc8f8478a8305dc","path":"research/checkpoints/actual196-rank-nine-six-ancestry-native-profile/recovered-original-53269350097/public/native532693/files/p196-zero-four-k2-control/RESULT.json","pin":{"bytes":3034,"sha256":"6074818d7b9d2d7d67be7447677ece2aed10a0ae954f1d9ae28e82d32a18a273","git_blob":"838134d1aca3755bd59aa16e504daacd3b9de49d"}},"original_state":{"commit":"76f90d8d109fb43fdb09ec55adc8f8478a8305dc","path":"research/checkpoints/actual196-rank-nine-six-ancestry-native-profile/recovered-original-53269350097/public/native532693/files/p196-root95-evidence/STATE.json","pin":{"bytes":912,"sha256":"b83ea1b84565a305badf496bd2e9ce0655e439480fa00f8cc6bc10b7dc7527d0","git_blob":"9ac4094ea4095b1fa9c98df7fdb2af882a0c4192"}},"recovery_result":{"commit":"76f90d8d109fb43fdb09ec55adc8f8478a8305dc","path":"research/checkpoints/actual196-rank-nine-six-ancestry-native-profile/recovered-original-53269350097/public/RECOVERY_RESULT.json","pin":{"bytes":21987,"sha256":"d3ae8defc38fd8cf4929e85e101472442a4a64d7b61fd7926dfa8a747361bedb","git_blob":"6d8dd84c33926e1a837efde3ebb287fea14c1423"}},"original_artifact":{"id":18454167678,"bytes":586255,"sha256":"47f28328b8342fb09fd1d3e1e740b30e20039db79a51ea2fb8802bd3cf132784"},"original_profile":{"authority":"d72dc4b51f90dd53a5ce5dbc2b7ff2f1bac972fb","prefix":"research/checkpoints/actual196-rank-nine-six-ancestry-native-profile/bounded","runner":{"bytes":43190,"sha256":"328667169db6387af6414e7b30d22205d002f445c966e40a3b31d239fedea2cc","git_blob":"c2a432c0b3fc5caa5528e2301bff84bf28a4c670"},"engine":{"bytes":47942,"sha256":"2f08328f54a1ec54d2e41cc600fa36bcb9eaa3709415162de6ed1ad5d2782f18","git_blob":"1e581b174274a3df59f19160c189657c46e7a193"},"manifest":{"bytes":59520,"sha256":"9bb085e2b46940f91ddd0602b717ba66c6cdbcda8a7259e8306125704da8120e","git_blob":"17a003f7e29ce0175275892a26f65171eb82cbcd"},"plan":{"bytes":17974,"sha256":"1f36992e3f57fc2cfc2c0a83a14160c3712f33e06d5b2ebbff3f1575887b069a","git_blob":"29b7ddc754261dc1d97e33479f1ed2295df74c19"}},"repaired_plan":{"bytes":17969,"sha256":"a3d672fc2261f812b2fa10f519c9ab0d031b7c98ad32907e22a80d7ce4afed18","git_blob":"20b4463e8e5de5cd94b495cdd33b472168ed0d93"},"repaired_manifest":{"bytes":59520,"sha256":"2484538585bbce9b405b40ea3e3c376d346ee2e536ad75028e0625e09dc61723","git_blob":"21cedcfdc3a76be6b726718f69b042bf7567e03a"},"prior_attempt_charge_ns":4953329421,"original_scope_cap_ns":750000000000,"arithmetic_remaining_before_new_bootstrap_ns":745046670579,"reported_original_remaining_ns":745046639984,"maximum_joint_continuations":1,"continuation_claim_path":"research/checkpoints/owner-native-verification/continuations/rank-three-53269350097.json","original_claims_erased":false,"original_claims_reused":false,"budget_reset":false,"refund":false,"scope_transfer_ns":0,"native_selection_allowed":true,"qualification":"Recovered original STATE and stdout establish SETUP_OR_CONTROL_FAILED with AssertionError and an empty message, all three exact NOT_RUN records, zero stages and no target member paths. LAST_FETCH identifies original PLAN29b7ddc. Its incompatible schema is independently verified against the unchanged engine; no assertion line or more precise traceback is claimed. This bound evidence enables review of one separate continuation, not activation.","root_qualification":{"commit":"76f90d8d109fb43fdb09ec55adc8f8478a8305dc","path":"research/checkpoints/actual196-rank-nine-six-ancestry-native-profile/recovered-original-53269350097/ROOT_QUALIFICATION.json","pin":{"bytes":5889,"sha256":"b437c0bbcc6de5fd94349205b0eaa8a72d36934c528088612db1aa591d0e5a0c","git_blob":"9589845fa92c30d711c44270fe6e78f69d1f824d"}},"original_last_fetch":{"commit":"76f90d8d109fb43fdb09ec55adc8f8478a8305dc","path":"research/checkpoints/actual196-rank-nine-six-ancestry-native-profile/recovered-original-53269350097/public/native532693/files/p196-root95-evidence/LAST_FETCH.json","pin":{"bytes":238,"sha256":"0a9bcf8e47c74aaf35e1bdcb333fd60b4504e69d52b1cf71a9dec352aa9db1a2","git_blob":"f33d664b348257cef38be925cd1e06dd26b1ba06"}}}''')
FRESH_SCOPE = json.loads(r'''{"schema":"p196-fresh-rank-three-independent-scope-v1","scope_kind":"DISTINCT_NEW_THREE_SOURCE_RESEARCH","cap_ns":750000000000,"bootstrap_included":true,"target_order":["P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound","P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds","P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry"],"fresh_source_claim_count":3,"original_stage_limits":{"cpu_seconds":300,"wall_seconds":900,"address_space_bytes":3221225472,"threads":1},"prior_scope_budget_transfer_ns":0,"prior_scope_refund_ns":0,"prior_scope_reset":false,"source_claim_reuse":false,"automatic_retry":false,"bootstrap_failure_refunds_attempt":false,"old_scope":"ZeroFour/K2 scope remains separately closed with original charges and unmeasured reserve retained."}''')
FINAL_RESERVE_NS = 30000000000
CHUNK = 1024 * 1024

ORIGINAL_RECOVERY_TARGETS = json.loads(r'''[{"module":"P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthRankBound","source_pin":[7408,"f4a06ffee5a371bdad4bd06a9c672d017379c19bc6e01bdd5cefbf4285bfa014"],"source_git_sha1":"75adfbe6527477c3768dc1dbbea8e4f8e2b99baf","audit_pin":[1992,"f1cc7a3eec99f76e7a87c4953d586a7dbbf1ebd547b5f3dac7098520ed8db73b"],"audit_git_sha1":"66d3b59ab7c22da34565011a2c63a991cd6479a8","source_review_blob":"a2e07fbc1230a404de4593554f9bd7cb71717abf"},{"module":"P196.RuntimeEvidence.Original533072PrivateIdentities","source_pin":[2798,"f6d243b2af9260bc67cc80982e89a913067efe54444766c24e7fe4cb0dde347d"],"source_git_sha1":"281c430b4c761effd55dc6199ea9656e68821b57","audit_pin":[2413,"f24a62cf24f8b79a99bdf00ce5ec6b900668d01f714550e2e915a37a2846491c"],"audit_git_sha1":"bf75cdb2d31b3b7c6bcf886d70712da03f6a33ed","source_review_blob":"a303cffaabc0f463b4c47ae7c1fc94a4f3f1cc34"}]''')
ORIGINAL_FIVE_PLAN_PIN = json.loads(r'''{"bytes":9668,"sha256":"69f6b6832b99eba9a5c47fa3545d22872d075598d0f23a6f0c0f78c062d0c3b9","git_blob":"f3731a32664a4e8cb2379e885a8995eeebc90886"}''')
ORIGINAL_RECOVERY_SELECTION = json.loads(r'''{"schema":"p196-original533229-two-target-preentry-recovery-selection-v1","status":"BOUND_ORIGINAL_TWO_TARGET_PREENTRY_SCHEMA_RECOVERY_WITHIN_REMAINING_SCOPE","native_selection_allowed":true,"original_scope_cap_ns":750000000000,"prior_measured_attempts":[{"run":53269350097,"charge_ns":4953329421},{"run":53275845404,"charge_ns":137005976602},{"run":53287628552,"charge_ns":265796417214},{"run":53307270538,"charge_ns":36774442267},{"run":53322950891,"charge_ns":17718258769}],"measured_cumulative_charge_ns":462248424273,"arithmetic_remaining_ns":287751575727,"sampled_previous_remaining_ns":287751548857,"original_scope_file":"FRESH_SCOPE.json","selected_target_order":["P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthRankBound","P196.RuntimeEvidence.Original533072PrivateIdentities"],"fresh_source_claim_count":0,"source_claim_paths":[],"one_time_attempt":true,"automatic_retry":false,"source_claim_reuse":false,"native_provider_reexecution":false,"refund":false,"reset":false,"new_allocation_ns":0,"closed_zero_four_k2_scope_unchanged":true,"most_recent_success":{"run":53287628552,"job":165024600431,"head":"a28b58794108535708cca7c4c5cfb465a6bf09b0","workflow_path":".github/workflows/p196-rank-nine-repair-two-unrun-native.yml","workflow_id":477708614,"status":"BOUND_ORIGINAL_PUBLISHED_CHARGE_CUSTODY_NOT_PROVIDER_ADMISSION","original_records":[{"role":"activation","path":"research/checkpoints/actual196-rank-nine-six-ancestry-native-profile/rank-nine-chunk-repair-two-unrun/bounded/activations/rank-nine-chunk-repair-and-original532758-two-unrun-once.json","commit":"a28b58794108535708cca7c4c5cfb465a6bf09b0","pin":{"bytes":56049,"sha256":"a629b2f653283a3567590ba84f3b047f7c6e90d1978727d8803af042f4106252","git_blob":"9e09d4cffb379c19460425888a2f0b5df1acecd9"}},{"role":"repaired_source_claim","path":"research/checkpoints/owner-native-verification/claims/e6173cf7dfc91f97442fa4b32b402da63e2ac8fd3386060a0ee4318a88254a4e.json","commit":"a28b58794108535708cca7c4c5cfb465a6bf09b0","pin":{"bytes":49854,"sha256":"f629175fc784b783ad49e2905242cbd7b723d8df08b32d0aa4c5cfb28da5cfe7","git_blob":"48dbdd7cf549cda051b36347c7ef0ec645da2c15"}},{"role":"two_unrun_claim","path":"research/checkpoints/owner-native-verification/continuations/rank-three-53275845404-two-unrun.json","commit":"a28b58794108535708cca7c4c5cfb465a6bf09b0","pin":{"bytes":49608,"sha256":"4487d6ffd7d9f632451b55ca750c40d19651e80f3267a8ec132b289f6319e840","git_blob":"79bc104c8361e197a35a688c0600879d7403692b"}}],"original_roles":{"public_summary":{"commit":"bca96ffdde9e4f78f349e9de07ce24c7e6a3504b","path":"research/checkpoints/actual196-rank-nine-memory-repair-native-pass/original-log-custody/PUBLIC_RESULT.json","pin":{"bytes":400,"sha256":"e7e0660d963b061a2abd015207255f226e57a9b902ef452d6d354710eb9efbe5","git_blob":"550c6ef1682f204a1b40ecb2cf746d1bc1a75b73"}},"charge_authority":{"commit":"bca96ffdde9e4f78f349e9de07ce24c7e6a3504b","path":"research/checkpoints/actual196-rank-nine-memory-repair-native-pass/original-log-custody/AUTHORITY.json","pin":{"bytes":1662,"sha256":"42053c4e9b47237781acc145e75348bf59676a5d964955436ff8c22dcc6e39c9","git_blob":"28f42aac0b51afdb53a1c456f420f67a02b8a127"}}},"full_original_receipt_custody_pending":true,"original117_provider_admission":false},"older_consumed_records":12,"newly_preserved_consumed_records":3,"total_consumed_records_preserved":15,"qualification":"Same two frozen sources/audits/engine/providers; one new single-use joint pre-target schema recovery record. All15 consumed records remain immutable, including the already-consumed original rank66 continuation and identity source claim. Exact stderr plus complete engine ordering establish no target entry; no fabricated STATE NOT_RUN record. Same original750s cap, all charges retained. No rank16, W2, redundant020b, or117-object execution.","reused_passed_provider_modules":[],"previous_unactivated_selection":{"commit":"fc95266aa90a03f3cecbdc04ede6a075b64575f2","path":"research/checkpoints/actual196-pure-rank16-rank66-original241-native-profile/original533072-exact-private-identity-adjudication/REPORT.json","status":"READ_ONLY_ADJUDICATION_NO_ADMISSION_NO_NATIVE"},"original117_provider_admission":false,"original117_provider_count":0,"rank66_continuation_claim_count":0,"continuation_claim_path":"research/checkpoints/owner-native-verification/continuations/original533229-schema-pretarget-recovery-once.json","claim_paths":["research/checkpoints/owner-native-verification/continuations/original533229-schema-pretarget-recovery-once.json"],"latest_native_failure":{"schema":"p196-original533229-exact-entry-schema-failure-v1","status":"BOUND_EXACT_FIRST_MAIN_ASSERTION_FAILURE_BEFORE_TARGET_ENTRY","original_run":53322950891,"original_job":165135702368,"original_head":"e9f1cfff8e6035edce8580ca0ed5d99fc7c52825","original_workflow_path":".github/workflows/p196-rank66-unrun-private-identities-native.yml","original_workflow_id":477988486,"original_artifact":{"id":18475941108,"bytes":597143,"sha256":"3a979fcaf729fd50573ef7dd01b83d5cb5920c82343120aa5a7652eb83a5f619","observed_git_blob":"3eed025a9143d956896c2af27ab4d4f1ca90fdcc","members":28},"original_records":[{"role":"activation","commit":"e9f1cfff8e6035edce8580ca0ed5d99fc7c52825","path":"research/checkpoints/actual196-rank66-unrun-private-identity-native-continuation/bounded/activations/rank66-original533072-unrun-plus-private-identities-once.json","pin":{"bytes":34044,"sha256":"2c0aeee3a0bd0a7241d3624985de99e983eca1bd0d8c516ed730ff04de42b4a0","git_blob":"79ddb4485dd6843378d99bba66615adb60ce3da7"}},{"role":"rank66_consumed_continuation","commit":"e9f1cfff8e6035edce8580ca0ed5d99fc7c52825","path":"research/checkpoints/owner-native-verification/continuations/original533072-rank66-unrun-once.json","pin":{"bytes":24496,"sha256":"6ede6faa3769b0e28d2c088c3382ad1ad0306ac6ec80e6a993f850873ca320d6","git_blob":"24c3bf7aa21c1a2748e1ad1e1b8e7940e21708d2"}},{"role":"identity_consumed_source_claim","commit":"e9f1cfff8e6035edce8580ca0ed5d99fc7c52825","path":"research/checkpoints/owner-native-verification/claims/f6d243b2af9260bc67cc80982e89a913067efe54444766c24e7fe4cb0dde347d.json","pin":{"bytes":23724,"sha256":"6a9f7164a3d4400f611ae40450201bb0d5e643ffcbcd5b95d85af852569b1f17","git_blob":"8b0d890a62ef6b1594f5b48a43ed2eeb3990c7d6"}}],"original_roles":{"result":{"commit":"4eefae66b443f974e70fce4bb6640688495fcd94","path":"research/checkpoints/actual196-rank66-unrun-private-identity-native-continuation/original533229-data-recovery/actual-run53326535318/export/native533229/files/p196-zero-four-k2-control/RESULT.json","pin":{"bytes":4424,"sha256":"7e08273abcad5337cb0d4b4efe40ca28818b67119e3a13fe1e0b95ef2019ece5","git_blob":"e0f798dddfbaddd1fd9b9b3f73e94ca5778d27c5"}},"engine_stderr":{"commit":"4eefae66b443f974e70fce4bb6640688495fcd94","path":"research/checkpoints/actual196-rank66-unrun-private-identity-native-continuation/original533229-data-recovery/actual-run53326535318/export/native533229/files/p196-zero-four-k2-control/engine.stderr.log","pin":{"bytes":409,"sha256":"39f7ca3d3703e329aec218acec59ac90fa13a8b6ede014de1bc7acb9150b58aa","git_blob":"49a631c16b330439dc796c31ce58f59ea969d686"}},"member_index":{"commit":"4eefae66b443f974e70fce4bb6640688495fcd94","path":"research/checkpoints/actual196-rank66-unrun-private-identity-native-continuation/original533229-data-recovery/actual-run53326535318/export/native533229/ORIGINAL_MEMBER_INDEX.json","pin":{"bytes":11924,"sha256":"b11853025f1dffb9e5ddef32752be2dc2985187fd17dd763675b782bb465dc1c","git_blob":"79ff3da590e7360d46983565cd4666fb6f743717"}},"custody":{"commit":"4eefae66b443f974e70fce4bb6640688495fcd94","path":"research/checkpoints/actual196-rank66-unrun-private-identity-native-continuation/original533229-data-recovery/actual-run53326535318/AUTHORITY.json","pin":{"bytes":2805,"sha256":"116b76767707b1ced8373b3487487fb0a96cb26dfecb774de4ddf4d6dc17b9d6","git_blob":"fe1874cce8173578bdcaf9650566a69e687fc97c"}}},"original_engine":{"bytes":47947,"sha256":"d97a2d4be812174783f94b51389c26cd32a789ce32384359a561e990e7243e4f","git_blob":"d29150c165db367a4a0f905b125ca6905e2d2357"},"original_manifest":{"bytes":33996,"sha256":"1f47f86c182a0caa44bd1d81bb5cc47f34e93286ad8ec34a39f975e0ddaefb09","git_blob":"7c872d40585a579dd44b3e74e3bf9e0dbb8040de"},"original_runner":{"bytes":192419,"sha256":"b59d5e8ac5582316d3804802cbd09061d41fdedf22e96842eb7cc1ddc34ea9b6","git_blob":"ad5a9a5190f400612bdda313d106ea613d7e6b1f"},"original_workflow":{"bytes":14802,"sha256":"f9c1a777b9b46adda1de12ee162ed900e91f193a6494783b868c62563a9d4434","git_blob":"e7ad8a48b2048b0968f6104b3a71a6191f6c2f7c"},"exact_engine_stderr":"Traceback (most recent call last):\n  File \"/home/runner/work/_temp/p196-zero-four-k2-control/run_exact.py\", line 922, in <module>\n    sys.exit(main())\n             ~~~~^^\n  File \"/home/runner/work/_temp/p196-zero-four-k2-control/run_exact.py\", line 883, in main\n    assert MANIFEST[\"schema\"] == \"p196-root95-ci-native-input-v1\"\n           ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^\nAssertionError\n","engine_main_entry_prefix":"def main():\n    assert MANIFEST[\"schema\"] == \"p196-root95-ci-native-input-v1\"\n    assert MANIFEST[\"execution_kind\"] == \"GITHUB_ACTIONS_EXACT_RUNTIME\"\n    assert MANIFEST[\"branch\"] == \"main\"\n    assert os.environ.get(\"GITHUB_REF\") == \"refs/heads/\" + MANIFEST[\"branch\"]\n    assert 1 <= len(MANIFEST[\"targets\"]) <= 2\n    entry = json.loads((pathlib.Path(os.environ[\"RUNNER_TEMP\"]) / \"p196-zero-four-k2-control\" / \"ENTRY_AUTHORITY.json\").read_text())\n    assert entry[\"status\"] == \"PASS_FRESH_OWNER_AND_CUMULATIVE_BUDGET\"\n    assert entry[\"head\"] == os.environ[\"GITHUB_SHA\"] and entry[\"run\"] == os.environ[\"GITHUB_RUN_ID\"]\n    assert entry[\"parent_pid\"] == os.getppid() and time.monotonic_ns() < entry[\"engine_deadline_monotonic_ns\"]\n    assert pin(pathlib.Path(__file__)) == entry[\"engine_pin\"] and pin(MANIFEST_FILE) == entry[\"manifest_pin\"]\n    assert entry[\"target_order\"] == [t[\"module\"] for t in MANIFEST[\"targets\"]]\n","original_manifest_schema":"p196-rank66-unrun-identity-native-manifest-v1","required_manifest_schema":"p196-root95-ci-native-input-v1","native_engine_started":true,"engine_returncode":1,"exact_state_not_run_record":false,"derived_nonentry":"Exact immutable traceback fails first main assertion, before original save_state/runtime/provider restoration/target loop; complete28 inventory has no target or STATE members.","preserved_targets":[{"module":"P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthRankBound","source_pin":[7408,"f4a06ffee5a371bdad4bd06a9c672d017379c19bc6e01bdd5cefbf4285bfa014"],"source_git_sha1":"75adfbe6527477c3768dc1dbbea8e4f8e2b99baf","audit_pin":[1992,"f1cc7a3eec99f76e7a87c4953d586a7dbbf1ebd547b5f3dac7098520ed8db73b"],"audit_git_sha1":"66d3b59ab7c22da34565011a2c63a991cd6479a8","source_review_blob":"a2e07fbc1230a404de4593554f9bd7cb71717abf"},{"module":"P196.RuntimeEvidence.Original533072PrivateIdentities","source_pin":[2798,"f6d243b2af9260bc67cc80982e89a913067efe54444766c24e7fe4cb0dde347d"],"source_git_sha1":"281c430b4c761effd55dc6199ea9656e68821b57","audit_pin":[2413,"f24a62cf24f8b79a99bdf00ce5ec6b900668d01f714550e2e915a37a2846491c"],"audit_git_sha1":"bf75cdb2d31b3b7c6bcf886d70712da03f6a33ed","source_review_blob":"a303cffaabc0f463b4c47ae7c1fc94a4f3f1cc34"}],"prior_attempt_charge_ns":444530165504,"current_attempt_charge_ns":17718258769,"cumulative_charge_ns":462248424273,"original_scope_cap_ns":750000000000,"arithmetic_remaining_ns":287751575727,"sampled_remaining_ns":287751548857,"maximum_pre_target_recoveries":1,"continuation_claim_path":"research/checkpoints/owner-native-verification/continuations/original533229-schema-pretarget-recovery-once.json","fresh_source_claims":0,"old_claim_reuse":false,"old_claim_mutation":false,"automatic_retry":false,"refund":false,"reset":false,"original117_provider_admission":false,"original117_objects_selected":0,"original_rank16_selected_again":false,"qualification":"A separately reviewed recovery of the exact two source attempts that failed before target entry. Original rank66 maximum_continuations=1 remains literal; this does not recreate that claim or manufacture an exact NOT_RUN state."},"pretarget_recovery_claim_count":1,"previous_rank66_selection_pin":{"bytes":11689,"sha256":"b7f9432a5ef85227485e8dfbaf1b188083a87e174a2c9b8b16a3becb3a244e5a","git_blob":"256f8e4050a6d2bf0b572276d7733cddcedd7ab1"},"maximum_pre_target_recoveries":1}''')
ORIGINAL_RECOVERY_FIXED_INPUTS = json.loads(r'''{"run_exact.py":{"bytes":47947,"sha256":"d97a2d4be812174783f94b51389c26cd32a789ce32384359a561e990e7243e4f","git_blob":"d29150c165db367a4a0f905b125ca6905e2d2357"},"MANIFEST.json":{"bytes":34032,"sha256":"e9b751e4c157343d38a6a4c6d6394de6cc00fbc97dc5213485b1e43e57c9c4a4","git_blob":"a4fbd0bd1ee451e009fce28ac5ed90f2a5289e39"},"PLAN.json":{"bytes":9668,"sha256":"69f6b6832b99eba9a5c47fa3545d22872d075598d0f23a6f0c0f78c062d0c3b9","git_blob":"f3731a32664a4e8cb2379e885a8995eeebc90886"},"ACCEPTED_PROVIDER_IDENTITIES.json":{"bytes":13805,"sha256":"6855692e2f9d49597158b28ba222e2a320be91defbcece3beb5faec2c223a041","git_blob":"26207d894ac55fb6925b6dbd20d25c4abc954b28"},"SOURCE_AUDIT_REVIEW.json":{"bytes":5828,"sha256":"3b6a3aa2e1c597af6c927b82c758e07a1287b371d3799746f2686bc42319e4de","git_blob":"5876d7d8d8d5cfefcf323013c83f4b347f82cee0"},"FRESH_SCOPE.json":{"bytes":910,"sha256":"dfaecba287436895ff82ca7e5985d22c01f9de0aa889c7652baeac559daf3ecf","git_blob":"5023a479bd459371690910f1a974ad7570ffd0cd"},"CLOSED_PRIOR_SCOPE.json":{"bytes":12204,"sha256":"6ca6c51d2e1ff26969b8776b7b856d8ef2677ac2633ba8c10111116c17fd8922","git_blob":"ff22be80e72c0d19d58a49d26a59d462b1894113"},"ALL_THREE_UNRUN_CONTINUATION.json":{"bytes":7144,"sha256":"a96de92723dfaa583379568d59ce9d9c92d79fe5bf39c1e3aed6cf1290529afb","git_blob":"daf88f58cea468c4fecaf8a214b91dc7af339be8"},"RANK_REPAIR_TWO_UNRUN.json":{"bytes":40757,"sha256":"e07b10413d6bd35c46fff789cb9bae1b70c76941314c1e7cd4a778dbc763b19a","git_blob":"b8e80219205f213ed159333a2df6cdc1e783f7c1"},"TWO_RANK_REMAINING_SCOPE.json":{"bytes":14744,"sha256":"e5406b406813bf9d748dd7fa5f3b8d994b7fe8b6f7396db53955c91675d55858","git_blob":"695e704599ca36bad97010f88cb68971a3f73d62"},"PRIOR_NATIVE_ACCOUNTING.json":{"bytes":4188,"sha256":"7812cce5a9241f8dfa61f80add44742bd3bd4d859e95bd01e36544163eb8217f","git_blob":"1191ff8af78d0e406cbdb187bfea21ff8c3a8f78"},"PREVIOUS_PURE_PAIR_SELECTION.json":{"bytes":5224,"sha256":"b823cd6414a278864c5a3a5f9186c858875cecacf9f849abc8bd1dda43818b9e","git_blob":"893fbf13e661f810f4d1b87cc902148a6237ee5a"},"PRIOR_PASSED_ACCOUNTING.json":{"bytes":2991,"sha256":"5c63ef95d7c8822f0313e359fa77e7391c03c59acecb1191ae465f2f20e18b64","git_blob":"48f60537fbbf9d736d26c3e1106d82b837078431"},"RANK66_UNRUN_CONTINUATION.json":{"bytes":5928,"sha256":"3528bf35b88211bd621801dd8ba09456610e819d5f638ec811ca859c557c3fd2","git_blob":"8983edc2e3f33f48e80d95ddf2f7f6310d400017"},"P196/Actual196NongrowthAdjacency/NonfullBThirteenOneTenthRankBound.lean":{"bytes":7408,"sha256":"f4a06ffee5a371bdad4bd06a9c672d017379c19bc6e01bdd5cefbf4285bfa014","git_blob":"75adfbe6527477c3768dc1dbbea8e4f8e2b99baf"},"Audits/NonfullBThirteenOneTenthRankBound.lean":{"bytes":1992,"sha256":"f1cc7a3eec99f76e7a87c4953d586a7dbbf1ebd547b5f3dac7098520ed8db73b","git_blob":"66d3b59ab7c22da34565011a2c63a991cd6479a8"},"P196/RuntimeEvidence/Original533072PrivateIdentities.lean":{"bytes":2798,"sha256":"f6d243b2af9260bc67cc80982e89a913067efe54444766c24e7fe4cb0dde347d","git_blob":"281c430b4c761effd55dc6199ea9656e68821b57"},"Audits/Original533072PrivateIdentities.lean":{"bytes":2413,"sha256":"f24a62cf24f8b79a99bdf00ce5ec6b900668d01f714550e2e915a37a2846491c","git_blob":"bf75cdb2d31b3b7c6bcf886d70712da03f6a33ed"},"PREVIOUS_RANK66_SELECTION.json":{"bytes":11689,"sha256":"b7f9432a5ef85227485e8dfbaf1b188083a87e174a2c9b8b16a3becb3a244e5a","git_blob":"256f8e4050a6d2bf0b572276d7733cddcedd7ab1"},"PRIOR_RANK66_ACCOUNTING.json":{"bytes":4455,"sha256":"41e573e29698012a04c7c2a0f1bf6a5b85cdc7f532ea6aa66bd5adf214a95d93","git_blob":"6059fc2352403c3fcee52c49b678481d3ea473c5"},"ORIGINAL_FAILED_MANIFEST.json":{"bytes":33996,"sha256":"1f47f86c182a0caa44bd1d81bb5cc47f34e93286ad8ec34a39f975e0ddaefb09","git_blob":"7c872d40585a579dd44b3e74e3bf9e0dbb8040de"},"PRETARGET_SCHEMA_FAILURE.json":{"bytes":8723,"sha256":"e8096612dd8830a313f3cbc85f36654395137fc9b4ee17609d6b47c6cd835fea","git_blob":"403d74422aa1d16d33a0bd1790d3f493ef9a7888"}}''')
ORIGINAL_RECOVERY_CHARGE_NS = 462248424273
LATEST_NATIVE = SMALL_Q_SELECTION["latest_attempt"]
ORIGINAL_TERMINAL_TARGETS = json.loads(r'''[{"module":"P196.Actual196NongrowthAdjacency.CoupledFiniteTerminalWindow","source_pin":[3054,"cd8525aa252ccafe67342fe95735b9fb6d9ade58af1056480d102ebd389369f9"],"source_git_sha1":"89b322675bf62573e96bf5454e724275ad2415b0","audit_pin":[3205,"aa92ec8845fc4ebaf8eb90434591c93a24fcb54eaa20b1dcfef3c3a9d721a89d"],"audit_git_sha1":"9fbb9ce956f52c9a2c0d1c5a0aa0594a55af7225","source_review_blob":"f8473a4eddbe4b2b5ffef1abc7f661c19c3cae5b"}]''')
ORIGINAL_TERMINAL_SELECTION = json.loads(r'''{"schema":"p196-coupled-finite-terminal-fresh-source-remaining-scope-v1","status":"BOUND_ONE_FRESH_MATHEMATICAL_SOURCE_WITHIN_ORIGINAL_REMAINING_SCOPE","native_selection_allowed":true,"original_scope_cap_ns":750000000000,"prior_measured_attempts":[{"run":53269350097,"charge_ns":4953329421},{"run":53275845404,"charge_ns":137005976602},{"run":53287628552,"charge_ns":265796417214},{"run":53307270538,"charge_ns":36774442267},{"run":53322950891,"charge_ns":17718258769},{"run":53334727775,"charge_ns":79643833007}],"measured_cumulative_charge_ns":541892257280,"arithmetic_remaining_ns":208107742720,"sampled_previous_remaining_ns":208107718185,"original_scope_file":"FRESH_SCOPE.json","selected_target_order":["P196.Actual196NongrowthAdjacency.CoupledFiniteTerminalWindow"],"fresh_source_claim_count":1,"source_claim_paths":["research/checkpoints/owner-native-verification/claims/cd8525aa252ccafe67342fe95735b9fb6d9ade58af1056480d102ebd389369f9.json"],"one_time_attempt":true,"automatic_retry":false,"source_claim_reuse":false,"native_provider_reexecution":false,"refund":false,"reset":false,"new_allocation_ns":0,"closed_zero_four_k2_scope_unchanged":true,"most_recent_success":{"run":53287628552,"job":165024600431,"head":"a28b58794108535708cca7c4c5cfb465a6bf09b0","workflow_path":".github/workflows/p196-rank-nine-repair-two-unrun-native.yml","workflow_id":477708614,"status":"BOUND_ORIGINAL_PUBLISHED_CHARGE_CUSTODY_NOT_PROVIDER_ADMISSION","original_records":[{"role":"activation","path":"research/checkpoints/actual196-rank-nine-six-ancestry-native-profile/rank-nine-chunk-repair-two-unrun/bounded/activations/rank-nine-chunk-repair-and-original532758-two-unrun-once.json","commit":"a28b58794108535708cca7c4c5cfb465a6bf09b0","pin":{"bytes":56049,"sha256":"a629b2f653283a3567590ba84f3b047f7c6e90d1978727d8803af042f4106252","git_blob":"9e09d4cffb379c19460425888a2f0b5df1acecd9"}},{"role":"repaired_source_claim","path":"research/checkpoints/owner-native-verification/claims/e6173cf7dfc91f97442fa4b32b402da63e2ac8fd3386060a0ee4318a88254a4e.json","commit":"a28b58794108535708cca7c4c5cfb465a6bf09b0","pin":{"bytes":49854,"sha256":"f629175fc784b783ad49e2905242cbd7b723d8df08b32d0aa4c5cfb28da5cfe7","git_blob":"48dbdd7cf549cda051b36347c7ef0ec645da2c15"}},{"role":"two_unrun_claim","path":"research/checkpoints/owner-native-verification/continuations/rank-three-53275845404-two-unrun.json","commit":"a28b58794108535708cca7c4c5cfb465a6bf09b0","pin":{"bytes":49608,"sha256":"4487d6ffd7d9f632451b55ca750c40d19651e80f3267a8ec132b289f6319e840","git_blob":"79bc104c8361e197a35a688c0600879d7403692b"}}],"original_roles":{"public_summary":{"commit":"bca96ffdde9e4f78f349e9de07ce24c7e6a3504b","path":"research/checkpoints/actual196-rank-nine-memory-repair-native-pass/original-log-custody/PUBLIC_RESULT.json","pin":{"bytes":400,"sha256":"e7e0660d963b061a2abd015207255f226e57a9b902ef452d6d354710eb9efbe5","git_blob":"550c6ef1682f204a1b40ecb2cf746d1bc1a75b73"}},"charge_authority":{"commit":"bca96ffdde9e4f78f349e9de07ce24c7e6a3504b","path":"research/checkpoints/actual196-rank-nine-memory-repair-native-pass/original-log-custody/AUTHORITY.json","pin":{"bytes":1662,"sha256":"42053c4e9b47237781acc145e75348bf59676a5d964955436ff8c22dcc6e39c9","git_blob":"28f42aac0b51afdb53a1c456f420f67a02b8a127"}}},"full_original_receipt_custody_pending":true,"original117_provider_admission":false},"older_consumed_records":15,"newly_preserved_consumed_records":2,"total_consumed_records_preserved":17,"closed_records":[{"commit":"36a28a7916de9a2d7f9683a9150979ae3d92daf6","path":"research/checkpoints/actual196-rank-nine-six-ancestry-native-profile/bounded/activations/dcd9a502a42f20c636e6a0cf82d32b24962117d7da4806531a8b09859e6b3607.json","pin":{"bytes":11697,"sha256":"8c7b2d982f46dd20d9afbfb116dba512b071b288a78980a30e941b2dd4e70375","git_blob":"9703915bf9649aad2788f23bcce4270ae852102b"}},{"module":"P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound","source_sha256":"cc3fe6b9b06dc0ea57b24cfa20ee58ebfb035f672e93162c05222e1fd799eab6","commit":"36a28a7916de9a2d7f9683a9150979ae3d92daf6","path":"research/checkpoints/owner-native-verification/claims/cc3fe6b9b06dc0ea57b24cfa20ee58ebfb035f672e93162c05222e1fd799eab6.json","pin":{"bytes":4249,"sha256":"1d60d1aaa3d84509eac5da5bf0f66b3cec43171a0af259cab5dd7ad11a477364","git_blob":"5b5e7e3e9703f8b668678ef959c899179ad430d3"}},{"module":"P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds","source_sha256":"b8ec6143672b8e2c3bcf1858a93860628440e8888865e74c58b67752c5525975","commit":"36a28a7916de9a2d7f9683a9150979ae3d92daf6","path":"research/checkpoints/owner-native-verification/claims/b8ec6143672b8e2c3bcf1858a93860628440e8888865e74c58b67752c5525975.json","pin":{"bytes":4246,"sha256":"49b403b7f49aa92b6d19b87290523ae188529acf8915a17ea8545fe35f79dd0f","git_blob":"409e4950d1c975f7b7fd5ce286fb01984a718f62"}},{"module":"P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry","source_sha256":"2d06826c1ea9bcccc5546c199f53963dc1e477b8f9b4f77ce5b83bf282f98e6b","commit":"36a28a7916de9a2d7f9683a9150979ae3d92daf6","path":"research/checkpoints/owner-native-verification/claims/2d06826c1ea9bcccc5546c199f53963dc1e477b8f9b4f77ce5b83bf282f98e6b.json","pin":{"bytes":4253,"sha256":"e421d9bc57abbd7f199ce151a0cb7619f1829dc248786908e87b7a7760e7063b","git_blob":"87728ca42d4cd583281a285bd797d8039422aff0"}},{"commit":"7c8c43dac019c9f32ea12756bf22ba3cb2d89165","path":"research/checkpoints/actual196-rank-nine-six-ancestry-native-profile/all-three-unrun-continuation/bounded/activations/rank-three-original532693-all-unrun-once.json","pin":{"bytes":19693,"sha256":"3d7d7b8912a9d577c3e5e5e2444e61ead7d42b4acde450246da638f9d0c43b19","git_blob":"66b4ad4dd51de290291c66f37e2ad03153c7e561"}},{"commit":"7c8c43dac019c9f32ea12756bf22ba3cb2d89165","path":"research/checkpoints/owner-native-verification/continuations/rank-three-53269350097.json","pin":{"bytes":13441,"sha256":"f31b53258abf8c794ddb82c4b7fea1201fd7df7a7651e508ab91b162ab4a0467","git_blob":"c03681a05b0d1e281b054f88df15a7093742fc76"}},{"role":"activation","path":"research/checkpoints/actual196-rank-nine-six-ancestry-native-profile/rank-nine-chunk-repair-two-unrun/bounded/activations/rank-nine-chunk-repair-and-original532758-two-unrun-once.json","commit":"a28b58794108535708cca7c4c5cfb465a6bf09b0","pin":{"bytes":56049,"sha256":"a629b2f653283a3567590ba84f3b047f7c6e90d1978727d8803af042f4106252","git_blob":"9e09d4cffb379c19460425888a2f0b5df1acecd9"}},{"role":"repaired_source_claim","path":"research/checkpoints/owner-native-verification/claims/e6173cf7dfc91f97442fa4b32b402da63e2ac8fd3386060a0ee4318a88254a4e.json","commit":"a28b58794108535708cca7c4c5cfb465a6bf09b0","pin":{"bytes":49854,"sha256":"f629175fc784b783ad49e2905242cbd7b723d8df08b32d0aa4c5cfb28da5cfe7","git_blob":"48dbdd7cf549cda051b36347c7ef0ec645da2c15"}},{"role":"two_unrun_claim","path":"research/checkpoints/owner-native-verification/continuations/rank-three-53275845404-two-unrun.json","commit":"a28b58794108535708cca7c4c5cfb465a6bf09b0","pin":{"bytes":49608,"sha256":"4487d6ffd7d9f632451b55ca750c40d19651e80f3267a8ec132b289f6319e840","git_blob":"79bc104c8361e197a35a688c0600879d7403692b"}},{"role":"activation","path":"research/checkpoints/actual196-pure-rank16-rank66-original241-native-profile/bounded/activations/pure-rank16-rank66-original241-remaining-scope-once.json","commit":"7db4a033b26adbf00fd5300a0c5140472a72da6b","pin":{"bytes":19730,"sha256":"9bc8a194426a9cad094bd4a8f267ead2e70c93ccc193be87ad546a6d1b246ed0","git_blob":"d78c730bb12ecf34174567f19708247bc7f9aafc"}},{"role":"rank16_source_claim","path":"research/checkpoints/owner-native-verification/claims/b50adee28369bedd5d1189aee7b521766e73357260c8427a8c7850c5bb8ddaf5.json","commit":"7db4a033b26adbf00fd5300a0c5140472a72da6b","pin":{"bytes":10188,"sha256":"21a91dd7ffa32d166095d830456e6836775f0cd087f077e0cb138014a54c3b8d","git_blob":"0ed683372b09f8653ae8a0b38cf57fdd3aa5015d"}},{"role":"rank66_source_claim","path":"research/checkpoints/owner-native-verification/claims/f4a06ffee5a371bdad4bd06a9c672d017379c19bc6e01bdd5cefbf4285bfa014.json","commit":"7db4a033b26adbf00fd5300a0c5140472a72da6b","pin":{"bytes":10183,"sha256":"d7ef5e511d96945bf9fe663cd589ddbbf587dd6d659b3e4b14e61cc6f858633e","git_blob":"bec63db11cdc9ca7e7324d4ccc10521f7a6f42d7"}},{"role":"activation","commit":"e9f1cfff8e6035edce8580ca0ed5d99fc7c52825","path":"research/checkpoints/actual196-rank66-unrun-private-identity-native-continuation/bounded/activations/rank66-original533072-unrun-plus-private-identities-once.json","pin":{"bytes":34044,"sha256":"2c0aeee3a0bd0a7241d3624985de99e983eca1bd0d8c516ed730ff04de42b4a0","git_blob":"79ddb4485dd6843378d99bba66615adb60ce3da7"}},{"role":"rank66_consumed_continuation","commit":"e9f1cfff8e6035edce8580ca0ed5d99fc7c52825","path":"research/checkpoints/owner-native-verification/continuations/original533072-rank66-unrun-once.json","pin":{"bytes":24496,"sha256":"6ede6faa3769b0e28d2c088c3382ad1ad0306ac6ec80e6a993f850873ca320d6","git_blob":"24c3bf7aa21c1a2748e1ad1e1b8e7940e21708d2"}},{"role":"identity_consumed_source_claim","commit":"e9f1cfff8e6035edce8580ca0ed5d99fc7c52825","path":"research/checkpoints/owner-native-verification/claims/f6d243b2af9260bc67cc80982e89a913067efe54444766c24e7fe4cb0dde347d.json","pin":{"bytes":23724,"sha256":"6a9f7164a3d4400f611ae40450201bb0d5e643ffcbcd5b95d85af852569b1f17","git_blob":"8b0d890a62ef6b1594f5b48a43ed2eeb3990c7d6"}},{"role":"activation","commit":"d86f277d7523fd0ffcc962f603cbcf561d795e5c","path":"research/checkpoints/actual196-rank66-private-identities-schema-recovery/bounded/activations/rank66-identities-original533229-schema-pretarget-recovery-once.json","pin":{"bytes":48036,"sha256":"0d3eda759875af3ed24a8cdc2e44af266719b05ecc4169ead68ec68adb223b96","git_blob":"ff9255f1498f8f15d43c1cfa594151deea1a452c"}},{"role":"consumed_schema_recovery","commit":"d86f277d7523fd0ffcc962f603cbcf561d795e5c","path":"research/checkpoints/owner-native-verification/continuations/original533229-schema-pretarget-recovery-once.json","pin":{"bytes":32272,"sha256":"10403291ff8e5cf78feac9f7357e34fd78ad4bdd03f0bd5b90859178cb7b1c51","git_blob":"f8eae02e726d788125dd21aad802a37164fa5cac"}}],"latest_attempt":{"run":53334727775,"job":165173201170,"head":"d86f277d7523fd0ffcc962f603cbcf561d795e5c","workflow_id":478078864,"workflow_path":".github/workflows/p196-rank66-private-identities-schema-recovery.yml","original_records":[{"role":"activation","commit":"d86f277d7523fd0ffcc962f603cbcf561d795e5c","path":"research/checkpoints/actual196-rank66-private-identities-schema-recovery/bounded/activations/rank66-identities-original533229-schema-pretarget-recovery-once.json","pin":{"bytes":48036,"sha256":"0d3eda759875af3ed24a8cdc2e44af266719b05ecc4169ead68ec68adb223b96","git_blob":"ff9255f1498f8f15d43c1cfa594151deea1a452c"}},{"role":"consumed_schema_recovery","commit":"d86f277d7523fd0ffcc962f603cbcf561d795e5c","path":"research/checkpoints/owner-native-verification/continuations/original533229-schema-pretarget-recovery-once.json","pin":{"bytes":32272,"sha256":"10403291ff8e5cf78feac9f7357e34fd78ad4bdd03f0bd5b90859178cb7b1c51","git_blob":"f8eae02e726d788125dd21aad802a37164fa5cac"}}],"original_engine":{"bytes":47947,"sha256":"d97a2d4be812174783f94b51389c26cd32a789ce32384359a561e990e7243e4f","git_blob":"d29150c165db367a4a0f905b125ca6905e2d2357"},"original_targets":[{"module":"P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthRankBound","source_pin":[7408,"f4a06ffee5a371bdad4bd06a9c672d017379c19bc6e01bdd5cefbf4285bfa014"],"source_git_sha1":"75adfbe6527477c3768dc1dbbea8e4f8e2b99baf","audit_pin":[1992,"f1cc7a3eec99f76e7a87c4953d586a7dbbf1ebd547b5f3dac7098520ed8db73b"],"audit_git_sha1":"66d3b59ab7c22da34565011a2c63a991cd6479a8","source_review_blob":"a2e07fbc1230a404de4593554f9bd7cb71717abf"},{"module":"P196.RuntimeEvidence.Original533072PrivateIdentities","source_pin":[2798,"f6d243b2af9260bc67cc80982e89a913067efe54444766c24e7fe4cb0dde347d"],"source_git_sha1":"281c430b4c761effd55dc6199ea9656e68821b57","audit_pin":[2413,"f24a62cf24f8b79a99bdf00ce5ec6b900668d01f714550e2e915a37a2846491c"],"audit_git_sha1":"bf75cdb2d31b3b7c6bcf886d70712da03f6a33ed","source_review_blob":"a303cffaabc0f463b4c47ae7c1fc94a4f3f1cc34"}],"original_runner":{"bytes":236585,"sha256":"552a54d7279824b785d5183bf1c4308ba2361cce7f47cb9a43178508b74b079a","git_blob":"67c54b649ec0a8a505c25611e24e4bb853d582f6"},"original_manifest":{"bytes":34032,"sha256":"e9b751e4c157343d38a6a4c6d6394de6cc00fbc97dc5213485b1e43e57c9c4a4","git_blob":"a4fbd0bd1ee451e009fce28ac5ed90f2a5289e39"},"original_plan":{"bytes":9668,"sha256":"69f6b6832b99eba9a5c47fa3545d22872d075598d0f23a6f0c0f78c062d0c3b9","git_blob":"f3731a32664a4e8cb2379e885a8995eeebc90886"},"prior_charge_ns":462248424273,"current_charge_ns":79643833007,"cumulative_charge_ns":541892257280,"arithmetic_remaining_ns":208107742720,"sampled_remaining_ns":208107718185,"original_roles":{"result":{"commit":"f0270b5ebf382d3b1a9bd63d077fed00a5aae495","path":"research/checkpoints/actual196-rank66-private-identities-schema-recovery/original533347-data-recovery/actual-run53339085066/recovered/native533347/files/p196-zero-four-k2-control/RESULT.json","pin":{"bytes":6031,"sha256":"6e3d698a482136644a0fc6172b2b4b532b01f34448bf00901a6b82a4c42dd483","git_blob":"b8b2f64113f967854ad85e9eb07b442e9ffe3b59"}},"state":{"commit":"f0270b5ebf382d3b1a9bd63d077fed00a5aae495","path":"research/checkpoints/actual196-rank66-private-identities-schema-recovery/original533347-data-recovery/actual-run53339085066/recovered/native533347/files/p196-root95-evidence/STATE.json","pin":{"bytes":19190,"sha256":"9f203af87fc1845152166348087631c7532a9599306c6283fc04da2301f6a7e7","git_blob":"77bb634792a9e49f60e319e379195434ee8c0be1"}}},"published_launch_authority":{"commit":"c0e0ca28c0d560abb0ef1f7f3ae063cb38fa43ac","path":"research/checkpoints/actual196-rank66-private-identities-schema-recovery/bounded/actual-run53334727775/AUTHORITY.json","pin":{"bytes":2199,"sha256":"31b21007d18fc82d0bffdf01698604dce21493065ab1f64fadec9b24439b020f","git_blob":"69da8de4194be3e9ba21563654fb702dcd28c0db"}}},"rank66_selected_again":false,"identity_selected_again":false,"original117_provider_admission":false,"original117_provider_count":0,"reused_passed_provider_modules":[],"qualification":"Only the never-executed finite local transducer witness is selected. All original attempts, consumed records, charges and the separate closed prior envelope remain literal. No continuation of a previously consumed source, no provider rebuild or replay, no budget refund/reset/transfer. Runtime fit is unmeasured; existing absolute remaining deadline governs."}''')
ORIGINAL_TERMINAL_FIXED_INPUTS = json.loads(r'''{"MANIFEST.json":{"bytes":16204,"sha256":"98926298fa05a7bccabf2b9e0a92f3ddcf7088980f27fc9af654efb2efec9827","git_blob":"b7d6c50f161e66cbf49d32a1c077c9ab616e1d3a"},"run_exact.py":{"bytes":47947,"sha256":"d97a2d4be812174783f94b51389c26cd32a789ce32384359a561e990e7243e4f","git_blob":"d29150c165db367a4a0f905b125ca6905e2d2357"},"PLAN.json":{"bytes":2905,"sha256":"823f15eda239a11b05d726cdb596164c121b4387c1591f38eea059397dab3bfd","git_blob":"a6c4ed27903c49c270372c8d0cdeaa3712869aee"},"ACCEPTED_PROVIDER_IDENTITIES.json":{"bytes":3148,"sha256":"907a90ab91f9650a2d5a649d5a6667473bc35334f75a8768de05d3a52d52458e","git_blob":"0c6e57e0ccb2fc399b7479709806d88b81f3103b"},"SOURCE_AUDIT_REVIEW.json":{"bytes":3084,"sha256":"1ff5b3bc71dc4adaf3a716cf753e59294e576165deb89319a6b7c2feaf988545","git_blob":"7f7952414cd159ffecea1da540565c77480efb3d"},"FRESH_SCOPE.json":{"bytes":910,"sha256":"dfaecba287436895ff82ca7e5985d22c01f9de0aa889c7652baeac559daf3ecf","git_blob":"5023a479bd459371690910f1a974ad7570ffd0cd"},"CLOSED_PRIOR_SCOPE.json":{"bytes":12204,"sha256":"6ca6c51d2e1ff26969b8776b7b856d8ef2677ac2633ba8c10111116c17fd8922","git_blob":"ff22be80e72c0d19d58a49d26a59d462b1894113"},"ALL_THREE_UNRUN_CONTINUATION.json":{"bytes":7144,"sha256":"a96de92723dfaa583379568d59ce9d9c92d79fe5bf39c1e3aed6cf1290529afb","git_blob":"daf88f58cea468c4fecaf8a214b91dc7af339be8"},"RANK_REPAIR_TWO_UNRUN.json":{"bytes":40757,"sha256":"e07b10413d6bd35c46fff789cb9bae1b70c76941314c1e7cd4a778dbc763b19a","git_blob":"b8e80219205f213ed159333a2df6cdc1e783f7c1"},"PREVIOUS_PURE_PAIR_SELECTION.json":{"bytes":5224,"sha256":"b823cd6414a278864c5a3a5f9186c858875cecacf9f849abc8bd1dda43818b9e","git_blob":"893fbf13e661f810f4d1b87cc902148a6237ee5a"},"PRIOR_PASSED_ACCOUNTING.json":{"bytes":2991,"sha256":"5c63ef95d7c8822f0313e359fa77e7391c03c59acecb1191ae465f2f20e18b64","git_blob":"48f60537fbbf9d736d26c3e1106d82b837078431"},"RANK66_UNRUN_CONTINUATION.json":{"bytes":5928,"sha256":"3528bf35b88211bd621801dd8ba09456610e819d5f638ec811ca859c557c3fd2","git_blob":"8983edc2e3f33f48e80d95ddf2f7f6310d400017"},"PREVIOUS_RANK66_SELECTION.json":{"bytes":11689,"sha256":"b7f9432a5ef85227485e8dfbaf1b188083a87e174a2c9b8b16a3becb3a244e5a","git_blob":"256f8e4050a6d2bf0b572276d7733cddcedd7ab1"},"PRIOR_RANK66_ACCOUNTING.json":{"bytes":4455,"sha256":"41e573e29698012a04c7c2a0f1bf6a5b85cdc7f532ea6aa66bd5adf214a95d93","git_blob":"6059fc2352403c3fcee52c49b678481d3ea473c5"},"ORIGINAL_FAILED_MANIFEST.json":{"bytes":33996,"sha256":"1f47f86c182a0caa44bd1d81bb5cc47f34e93286ad8ec34a39f975e0ddaefb09","git_blob":"7c872d40585a579dd44b3e74e3bf9e0dbb8040de"},"PRETARGET_SCHEMA_FAILURE.json":{"bytes":8723,"sha256":"e8096612dd8830a313f3cbc85f36654395137fc9b4ee17609d6b47c6cd835fea","git_blob":"403d74422aa1d16d33a0bd1790d3f493ef9a7888"},"FRESH_TERMINAL_SELECTION.json":{"bytes":17800,"sha256":"b98b590edb65e63cf341c6f8f258f9dc6bc78999a5b6497b00f0ec34da7f1226","git_blob":"3aa7a751397510a3d340889881f0b2159c94353c"},"P196/Actual196NongrowthAdjacency/CoupledFiniteTerminalWindow.lean":{"bytes":3054,"sha256":"cd8525aa252ccafe67342fe95735b9fb6d9ade58af1056480d102ebd389369f9","git_blob":"89b322675bf62573e96bf5454e724275ad2415b0"},"Audits/CoupledFiniteTerminalWindow.lean":{"bytes":3205,"sha256":"aa92ec8845fc4ebaf8eb90434591c93a24fcb54eaa20b1dcfef3c3a9d721a89d","git_blob":"9fbb9ce956f52c9a2c0d1c5a0aa0594a55af7225"},"IMPORT_GRAPH.json":{"bytes":656,"sha256":"79c924b27a4de877bd82b4f55cdad0e1efce450258403ad403e3714683e42a33","git_blob":"ea2610b9af544b416a182ea372a93d0d17480cdd"},"PROVIDER_ROLES.json":{"bytes":1025,"sha256":"eb523334510ef2229af0e1bd26c2f5763693598471e10715ba39f493cf0d417c","git_blob":"28e24d0d2422c67222b0a32a2e99753a9549dedd"},"PREVIOUS_SCHEMA_RECOVERY_SELECTION.json":{"bytes":14744,"sha256":"e5406b406813bf9d748dd7fa5f3b8d994b7fe8b6f7396db53955c91675d55858","git_blob":"695e704599ca36bad97010f88cb68971a3f73d62"},"PRIOR_SCHEMA_ACCOUNTING.json":{"bytes":4188,"sha256":"7812cce5a9241f8dfa61f80add44742bd3bd4d859e95bd01e36544163eb8217f","git_blob":"1191ff8af78d0e406cbdb187bfea21ff8c3a8f78"},"ORIGINAL_FIVE_PROVIDER_IDENTITIES.json":{"bytes":13805,"sha256":"6855692e2f9d49597158b28ba222e2a320be91defbcece3beb5faec2c223a041","git_blob":"26207d894ac55fb6925b6dbd20d25c4abc954b28"},"PRIOR_NATIVE_ACCOUNTING.json":{"bytes":3098,"sha256":"669a44f29077fbac95704de6b08b00224e298e39ad88f921d75ada09df5f674c","git_blob":"129d20a38b3c8131c991a34c57941fb3f8c910f6"}}''')
ORIGINAL_TERMINAL_PRIOR_CHARGE_NS = 541892257280
CLOSED_TERMINAL = SMALL_Q_SELECTION["latest_accepted_leaf"]

class VerificationError(RuntimeError):
    pass

def require(ok, message):
    if not ok:
        raise VerificationError(message)

def pin_bytes(raw):
    return {"bytes": len(raw), "sha256": sha_bytes(raw), "git_blob": git_blob_sha1(raw)}

def sha_bytes(raw):
    return hashlib.sha256(raw).hexdigest()

def git_blob_sha1(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()

def unique_json(raw):
    def hook(items):
        result = {}
        for key, value in items:
            require(key not in result, "Duplicate JSON key")
            result[key] = value
        return result
    return json.loads(raw, object_pairs_hook=hook)

def repository_contents_url(ref, path):
    require(isinstance(ref, str) and re.fullmatch(r"[0-9a-f]{40}", ref) and
            isinstance(path, str) and re.fullmatch(r"[A-Za-z0-9_./-]+", path) and
            not path.startswith("/") and all(part not in ("", ".", "..") for part in path.split("/")),
            "Invalid exact repository file identity")
    return "https://api.github.com/repos/" + REPOSITORY + "/contents/" + path + "?ref=" + ref

def validate_repository_pin(value, maximum):
    require(isinstance(value, dict) and set(value) == {"bytes", "sha256", "git_blob"} and
            type(value["bytes"]) is int and 0 < value["bytes"] <= maximum and
            isinstance(value["sha256"], str) and re.fullmatch(r"[0-9a-f]{64}", value["sha256"]) and
            isinstance(value["git_blob"], str) and re.fullmatch(r"[0-9a-f]{40}", value["git_blob"]),
            "Invalid complete repository file pin")

def decode_repository_envelope(body, maximum, expected=None, path=None):
    require(isinstance(body, bytes) and type(maximum) is int and 0 < maximum <= 2 * CHUNK and
            len(body) <= 2 * maximum + 4096, "Repository envelope exceeds its exact byte bound")
    value = unique_json(body)
    require(isinstance(value, dict) and value.get("encoding") == "base64" and
            type(value.get("size")) is int and 0 < value["size"] <= maximum and
            isinstance(value.get("sha"), str) and re.fullmatch(r"[0-9a-f]{40}", value["sha"]) and
            isinstance(value.get("content"), str), "Invalid GitHub base64 file envelope")
    if path is not None:
        require(value.get("type") == "file" and value.get("path") == path and
                value.get("name") == path.split("/")[-1], "Repository contents identity differs")
    raw = base64.b64decode("".join(value["content"].split()), validate=True)
    identity = pin_bytes(raw)
    require(identity["bytes"] == value["size"] and identity["git_blob"] == value["sha"],
            "Decoded repository size or Git blob differs")
    if expected is not None:
        validate_repository_pin(expected, maximum)
        require(identity == expected, "Decoded immutable repository pin differs")
    return raw

def fetch_repository_blob(fetch_authority, location, maximum):
    repository_contents_url(location["commit"], location["path"])
    expected = location["pin"]
    validate_repository_pin(expected, maximum)
    body = fetch_authority("https://api.github.com/repos/" + REPOSITORY +
                           "/git/blobs/" + expected["git_blob"], 2 * expected["bytes"] + 4096)
    return decode_repository_envelope(body, expected["bytes"], expected=expected)

def fetch_repository_contents(fetch_authority, ref, path, maximum, expected=None, absent=False):
    url = repository_contents_url(ref, path)
    require(type(maximum) is int and 0 < maximum <= 2 * CHUNK,
            "Invalid repository contents byte bound")
    if expected is not None:
        validate_repository_pin(expected, maximum)
        maximum = expected["bytes"]
    body = fetch_authority(url, 2 * maximum + 4096, absent=absent)
    if body is None:
        require(absent is True, "Unexpected missing repository file")
        return None
    return decode_repository_envelope(body, maximum, expected=expected, path=path)

def fingerprint(path):
    require(path.is_file() and not path.is_symlink(), "Expected regular file: " + str(path))
    before = path.stat()
    h = hashlib.sha256()
    count = 0
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(CHUNK), b""):
            h.update(chunk)
            count += len(chunk)
    after = path.stat()
    require((before.st_size, before.st_mtime_ns, before.st_ino) ==
            (after.st_size, after.st_mtime_ns, after.st_ino), "File changed during read")
    return {"bytes": count, "sha256": h.hexdigest(),
            "permissions": stat.S_IMODE(after.st_mode)}

def exact_write(path, raw, mode=0o644):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as f:
        f.write(raw)
        f.flush()
        os.fsync(f.fileno())
    os.chmod(path, mode)

def seconds(ns):
    return format(Decimal(ns) / Decimal(10**9), ".9f")

def validate_original_all_three_unrun(result_raw, state_raw, recovery_raw, activation_raw, claim_raws):
    ENGINE_PIN = PASSED_ENGINE_PIN
    evidence = ALL_THREE_UNRUN
    require(evidence["status"] == "BOUND_ORIGINAL_ALL_THREE_UNRUN" and
            evidence["native_selection_allowed"] is True and
            evidence["maximum_joint_continuations"] == 1,
            "Exact recovered all-three-UNRUN evidence is still pending")
    for role, raw in (("original_public_result", result_raw), ("original_state", state_raw),
                      ("recovery_result", recovery_raw)):
        require(pin_bytes(raw) == evidence[role]["pin"],
                "Recovered original evidence pin changed: " + role)
    require(pin_bytes(activation_raw) == evidence["original_activation"]["pin"] and
            len(claim_raws) == 3, "Original activation or source-claim count changed")
    original_activation = unique_json(activation_raw)
    original_claims = [unique_json(raw) for raw in claim_raws]
    require(original_activation["enabled"] is True and
            original_activation["status"] == "OWNER_APPROVED_FRESH_RANK_THREE_THREE_GATES" and
            original_activation["fresh_scope"] == FRESH_SCOPE and
            original_activation["target_order"] == [target["module"] for target in ORIGINAL_TARGETS],
            "Original three-source selection differs")
    activation_pin = {"bytes": len(activation_raw), "sha256": sha_bytes(activation_raw),
                      "git_blob_sha1": git_blob_sha1(activation_raw)}
    for target, record, raw, claim in zip(ORIGINAL_TARGETS, evidence["original_source_claims"], claim_raws, original_claims):
        require(pin_bytes(raw) == record["pin"] and record["commit"] == evidence["original_head"] and
                record["module"] == target["module"] and record["source_sha256"] == target["source_pin"][1] and
                record["path"] == "research/checkpoints/owner-native-verification/claims/" +
                    target["source_pin"][1] + ".json",
                "Original source claim identity differs")
        contract = claim["contract"]
        require(claim["schema"] == "p196-github-owner-consumed-source-attempt-v1" and
                claim["status"] == "CONSUMED_FOR_ONE_NATIVE_ATTEMPT" and
                claim["activation"] == activation_pin and
                claim["activation_id"] == original_activation["activation_id"] and
                claim["preparation_commit"] == original_activation["approved_preparation_commit"] and
                claim["bootstrap_failure_refunds_attempt"] is False and
                contract["module"] == target["module"] and
                contract["source_pin"] == target["source_pin"] and
                contract["source_git_sha1"] == target["source_git_sha1"] and
                contract["audit_pin"] == target["audit_pin"] and
                contract["audit_git_sha1"] == target["audit_git_sha1"] and
                contract["engine_pin"] == ENGINE_PIN and
                contract["input_transport_plan_pin"] == evidence["original_profile"]["plan"] and
                contract["fresh_scope"] == FRESH_SCOPE,
                "An original consumed source claim was changed or reinterpreted")
    result, state, recovery = (unique_json(raw) for raw in (result_raw, state_raw, recovery_raw))
    require(result["schema"] == "p196-fresh-rank-three-native-result-v1" and
            result["head"] == evidence["original_head"] and
            str(result["run"]) == str(evidence["original_run"]) and str(result["attempt"]) == "1" and
            result["status"] == "FAILED_NATIVE_ATTEMPT" and result["native_engine_started"] is True and
            type(result["engine_returncode"]) is int and result["engine_returncode"] != 0 and
            result["accepted_modules"] == [] and result["provider_compile"] == result["provider_replay"] == 0,
            "Original attempt is not the selected closed zero-admission failure")
    require(result["engine_state_pin"] == pin_bytes(state_raw) and
            result["engine_status"] == state["status"] == "SETUP_OR_CONTROL_FAILED" and
            state["schema"] == "p196-root95-ci-durable-state-v1" and
            state["head"] == evidence["original_head"] and
            str(state["run_id"]) == str(evidence["original_run"]) and str(state["attempt"]) == "1" and
            state["accepted_provider_builds"] == state["accepted_provider_replays"] == 0 and
            state["targets"] == [{"module": target["module"], "accepted": False, "status": "NOT_RUN"}
                                for target in ORIGINAL_TARGETS],
            "Complete original STATE does not prove all three targets were unentered")
    require(result["current_runner_charge_ns"] == result["fresh_scope_measured_charge_ns"] ==
            result["fresh_scope_budget_usage_ns"] == INITIAL_ATTEMPT_CHARGE_NS ==
            evidence["prior_attempt_charge_ns"] == 4953329421 and
            result["fresh_scope_cap_ns"] == evidence["original_scope_cap_ns"] == RUNNER_BUDGET_NS and
            result["fresh_scope"] == FRESH_SCOPE and
            result["remaining_ns"] == evidence["reported_original_remaining_ns"] == 745046639984 and
            evidence["arithmetic_remaining_before_new_bootstrap_ns"] ==
                RUNNER_BUDGET_NS - INITIAL_ATTEMPT_CHARGE_NS == 745046670579 and
            result["refund"] is False and result["reset"] is False,
            "The original failed attempt charge was reset or refunded")
    require(result["closed_prior_scope_pin"] == FIXED_INPUTS["CLOSED_PRIOR_SCOPE.json"] and
            result["closed_prior_scope_measured_charge_ns"] == 575305896158 and
            result["closed_prior_scope_unmeasured_reserve_ns"] == 120000000000 and
            result["prior_scope_budget_transfer_ns"] == result["prior_scope_refund_ns"] == 0 and
            result["prior_scope_reset"] is False and evidence["scope_transfer_ns"] == 0 and
            evidence["budget_reset"] is False and evidence["refund"] is False and
            evidence["original_claims_erased"] is False and evidence["original_claims_reused"] is False,
            "Historical closed-scope or original source-claim protection changed")
    require(recovery["schema"] == "p196-original532693-failure-evidence-recovery-result-v1" and
            recovery["status"] == "PASS_ORIGINAL_DATA_RECOVERY_NOT_NATIVE_ACCEPTANCE" and
            recovery["native_invocations"] == recovery["provider_invocations"] ==
                recovery["source_claim_mutations"] == recovery["original_job_log_requests"] == 0 and
            len(recovery["originals"]) == 1,
            "Exact original DATA recovery authority is missing")
    observed = recovery["originals"][0]
    selected, facts, archive = observed["selection"], observed["facts"], observed["archive"]
    require(selected["run"] == evidence["original_run"] and selected["job"] == evidence["original_job"] and
            selected["head"] == evidence["original_head"] and
            selected["artifact_id"] == evidence["original_artifact"]["id"] and
            archive["bytes"] == evidence["original_artifact"]["bytes"] and
            archive["sha256"] == evidence["original_artifact"]["sha256"] and archive["regular_files"] == 28 and
            facts["original_result"] == pin_bytes(result_raw) and facts["original_engine_state"] == pin_bytes(state_raw) and
            facts["all_selected_targets_unrun"] is True and facts["total_original_stage_records"] == 0 and
            facts["new_mathematical_admissions"] == facts["execution_by_recovery"] == 0 and
            facts["whole_current_charge_ns"] == INITIAL_ATTEMPT_CHARGE_NS and
            [row["module"] for row in facts["original_target_observations"]] ==
                [target["module"] for target in ORIGINAL_TARGETS] and
            all(row["exact_unrun_record"] is True and row["stage_count"] == 0 and
                row["original_member_paths"] == [] for row in facts["original_target_observations"]),
            "Whole original archive does not establish the exact unrun continuation")
    return {"status": "PASS_EXACT_ORIGINAL_ALL_THREE_UNRUN",
            "original_run": evidence["original_run"], "original_head": evidence["original_head"],
            "original_result": pin_bytes(result_raw), "original_state": pin_bytes(state_raw),
            "recovery_result": pin_bytes(recovery_raw), "original_activation": pin_bytes(activation_raw),
            "original_claims": [pin_bytes(raw) for raw in claim_raws],
            "prior_attempt_charge_ns": INITIAL_ATTEMPT_CHARGE_NS,
            "original_scope_cap_ns": RUNNER_BUDGET_NS,
            "original_source_claims_preserved": True, "new_source_claims": 0,
            "all_three_original_stages": 0, "budget_reset": False, "refund": False}


def expected_original_continuation_claim(activation, prep, owner, activation_raw):
    ENGINE_PIN = PASSED_ENGINE_PIN
    PLAN_PIN = PASSED_PLAN_PIN
    contract = {
        "targets": ORIGINAL_TARGETS, "original_unrun_evidence": ALL_THREE_UNRUN,
        "prior_attempt_charge_ns": INITIAL_ATTEMPT_CHARGE_NS,
        "original_scope_cap_ns": RUNNER_BUDGET_NS,
        "closed_prior_scope_pin": FIXED_INPUTS["CLOSED_PRIOR_SCOPE.json"],
        "runner_sha256": activation["approved_runner_sha256"],
        "workflow_sha256": activation["approved_workflow_sha256"],
        "current_control_review_pin": activation["current_control_review_pin"],
        "closed_manifest_pin": activation["closed_manifest_pin"],
        "imported_audit_review_pin": activation["imported_audit_review_pin"],
        "engine_pin": ENGINE_PIN, "input_transport_plan_pin": PLAN_PIN,
        "physical_custody_sha256": activation["physical_custody_sha256"],
        "standard_pins_sha256": activation["standard_pins_sha256"],
        "target_order": activation["target_order"], "maximum_new_targets": 3,
        "limits": activation["limits"], "runner_budget_seconds": 750,
        "required_leaf_actions": ["compile", "default_replay", "full_literal_audit"],
        "original_scope": FRESH_SCOPE, "maximum_joint_continuations": 1
    }
    return {
        "schema": "p196-github-owner-consumed-all-three-unrun-continuation-v1",
        "status": "CONSUMED_FOR_ONE_ORIGINAL_ALL_THREE_UNRUN_CONTINUATION",
        "activation": {"bytes": len(activation_raw), "sha256": sha_bytes(activation_raw),
                       "git_blob_sha1": git_blob_sha1(activation_raw)},
        "activation_id": activation["activation_id"], "preparation_commit": prep,
        "writer": owner["writer"], "issued_at_ms": owner["issued_at_ms"],
        "expires_at_ms": owner["expires_at_ms"], "contract": contract,
        "original_source_claims_preserved": True, "new_source_claims": 0,
        "source_claim_reuse": False, "automatic_retry": False, "refund": False,
        "bootstrap_failure_refunds_attempt": False
    }




def validate_rank_compile_failure_and_two_unrun(result_raw, state_raw, recovery_raw,
                                               compile_raw, stderr_raw,
                                               activation_raw, continuation_raw):
    ENGINE_PIN = PASSED_ENGINE_PIN
    TARGETS = PASSED_TARGETS
    PLAN_PIN = PASSED_PLAN_PIN
    CARRIED_PRIOR_CHARGE_NS = PASSED_ATTEMPT_PRIOR_CHARGE_NS
    evidence = REPAIR_TWO_UNRUN
    require(evidence["status"] == "BOUND_ORIGINAL_RANK_COMPILE_FAILED_TWO_UNRUN" and
            evidence["native_selection_allowed"] is True and
            evidence["maximum_two_target_continuations"] == 1,
            "Exact failed-rank and two-UNRUN evidence is still pending")
    for role, raw in (("original_public_result", result_raw), ("original_state", state_raw),
                      ("recovery_result", recovery_raw), ("compile_receipt", compile_raw),
                      ("compile_stderr", stderr_raw)):
        require(pin_bytes(raw) == evidence[role]["pin"],
                "Recovered latest-attempt evidence pin changed: " + role)
    require(pin_bytes(activation_raw) == evidence["original_activation"]["pin"] and
            pin_bytes(continuation_raw) == evidence["original_continuation_claim"]["pin"],
            "Consumed original continuation bytes changed")
    previous_activation = unique_json(activation_raw)
    previous_claim = unique_json(continuation_raw)
    require(previous_activation["enabled"] is True and
            previous_activation["status"] == "OWNER_APPROVED_ORIGINAL_RANK_THREE_UNRUN_CONTINUATION" and
            previous_activation["fresh_scope"] == FRESH_SCOPE and
            previous_activation["all_three_unrun_continuation"] == ALL_THREE_UNRUN and
            previous_activation["target_order"] == [target["module"] for target in ORIGINAL_TARGETS] and
            previous_activation["prepared_inputs"] == evidence["original_profile"]["fixed_inputs"] and
            previous_activation["approved_runner_sha256"] == evidence["original_profile"]["runner"]["sha256"] and
            previous_activation["approved_workflow_sha256"] == evidence["original_profile"]["workflow"]["sha256"],
            "Previous continuation was not the exact consumed original selection")
    require(previous_claim == expected_original_continuation_claim(
                previous_activation, previous_activation["approved_preparation_commit"],
                previous_activation["owner_authorization"], activation_raw),
            "The consumed original joint continuation was altered or reinterpreted")
    require(len(TARGETS) == len(ORIGINAL_TARGETS) == 3 and
            TARGETS[0]["module"] == ORIGINAL_TARGETS[0]["module"] and
            TARGETS[0]["source_pin"][1] != ORIGINAL_TARGETS[0]["source_pin"][1] and
            TARGETS[0]["source_git_sha1"] != ORIGINAL_TARGETS[0]["source_git_sha1"] and
            TARGETS[0]["audit_pin"] == ORIGINAL_TARGETS[0]["audit_pin"] and
            TARGETS[0]["audit_git_sha1"] == ORIGINAL_TARGETS[0]["audit_git_sha1"] and
            TARGETS[1:] == ORIGINAL_TARGETS[1:],
            "Repair or continuation changed a retained source, audit, or module")
    result, state, recovery, compile_receipt = (
        unique_json(raw) for raw in (result_raw, state_raw, recovery_raw, compile_raw))
    require(result["schema"] == "p196-rank-three-original-unrun-native-result-v1" and
            result["head"] == evidence["original_head"] and
            str(result["run"]) == str(evidence["original_run"]) and str(result["attempt"]) == "1" and
            result["status"] == "FAILED_NATIVE_ATTEMPT" and result["native_engine_started"] is True and
            type(result["engine_returncode"]) is int and result["engine_returncode"] != 0 and
            result["accepted_modules"] == [] and
            result["provider_compile"] == result["provider_replay"] == 0,
            "Latest original attempt is not the exact closed zero-admission failure")
    require(evidence["original_profile"]["engine"] == ENGINE_PIN and
            evidence["original_profile"]["plan"] == PLAN_PIN and
            result["uploaded_engine_roles"] == {
                "p196-zero-four-k2-control/run_exact.py": ENGINE_PIN,
                "p196-root95-evidence/run_exact.py": ENGINE_PIN},
            "The original engine roles or unchanged transport plan differ")
    require(result["engine_state_pin"] == pin_bytes(state_raw) and
            result["engine_status"] == state["status"] == "FAILED" and
            state["schema"] == "p196-root95-ci-durable-state-v1" and
            state["head"] == evidence["original_head"] and
            str(state["run_id"]) == str(evidence["original_run"]) and str(state["attempt"]) == "1" and
            state["accepted_provider_builds"] == state["accepted_provider_replays"] == 0 and
            len(state["targets"]) == 3 and
            [target["module"] for target in state["targets"]] == [target["module"] for target in ORIGINAL_TARGETS],
            "The complete latest STATE belongs to another scope or target order")
    first = state["targets"][0]
    original_first = evidence["original_manifest_targets"][0]
    require(first["module"] == ORIGINAL_TARGETS[0]["module"] and
            first["accepted"] is False and first["status"] == "FAILED" and
            first["source"] == original_first["source"] and first["audit"] == original_first["audit"] and
            first["endpoints"] == original_first["endpoints"] and
            first["accepted_provider_builds"] == first["accepted_provider_replays"] == 0 and
            first["stages"] == [compile_receipt] and first.get("object") is None and
            compile_receipt["kind"] == "compile" and compile_receipt["status"] == "FAILED" and
            type(compile_receipt["returncode"]) is int and compile_receipt["returncode"] != 0 and
            compile_receipt["timed_out"] is False and
            compile_receipt["object_before"] is None and compile_receipt["object_after"] is None and
            compile_receipt["source"] == original_first["source"] and
            compile_receipt["audit"] == original_first["audit"] and
            compile_receipt["providers_unchanged"] is True and compile_receipt["inputs_unchanged"] is True and
            compile_receipt["address_space_limit_bytes"] == 3221225472 and
            compile_receipt["wall_seconds_limit"] == 900 and
            compile_receipt["stderr"] == pin_bytes(stderr_raw) and
            stderr_raw == b"INTERNAL PANIC: out of memory\n",
            "Original first source did not fail exactly at the unrecovered-object compile boundary")
    require(state["targets"][1:] == [
                {"module": target["module"], "accepted": False, "status": "NOT_RUN"}
                for target in ORIGINAL_TARGETS[1:]],
            "One of the two retained targets has execution or acceptance")
    require(result["current_runner_charge_ns"] == evidence["latest_attempt_charge_ns"] == 137005976602 and
            result["prior_attempt_charge_ns"] == INITIAL_ATTEMPT_CHARGE_NS == 4953329421 and
            result["fresh_scope_measured_charge_ns"] == result["fresh_scope_budget_usage_ns"] ==
                evidence["measured_cumulative_charge_ns"] == CARRIED_PRIOR_CHARGE_NS == 141959306023 and
            CARRIED_PRIOR_CHARGE_NS == INITIAL_ATTEMPT_CHARGE_NS + evidence["latest_attempt_charge_ns"] and
            result["fresh_scope_cap_ns"] == evidence["original_scope_cap_ns"] == RUNNER_BUDGET_NS ==
                750000000000 and result["fresh_scope"] == FRESH_SCOPE and
            result["remaining_ns"] == evidence["reported_original_remaining_ns"] == 608040670063 and
            evidence["arithmetic_remaining_before_new_bootstrap_ns"] ==
                RUNNER_BUDGET_NS - CARRIED_PRIOR_CHARGE_NS == 608040693977 and
            result["refund"] is False and result["reset"] is False,
            "The latest or initial failed-attempt charge was reset, refunded, or transferred")
    require(result["original_unrun_evidence_pin"] ==
                evidence["original_profile"]["fixed_inputs"]["ALL_THREE_UNRUN_CONTINUATION.json"] and
            result["original_source_claims_preserved"] is True and result["new_source_claims"] == 0 and
            result["closed_prior_scope_pin"] == FIXED_INPUTS["CLOSED_PRIOR_SCOPE.json"] and
            result["closed_prior_scope_measured_charge_ns"] == 575305896158 and
            result["closed_prior_scope_unmeasured_reserve_ns"] == 120000000000 and
            result["prior_scope_budget_transfer_ns"] == result["prior_scope_refund_ns"] == 0 and
            result["prior_scope_reset"] is False and evidence["scope_transfer_ns"] == 0 and
            evidence["budget_reset"] is False and evidence["refund"] is False and
            evidence["original_claims_erased"] is False and evidence["original_claims_reused"] is False,
            "Original claim or separate closed-scope preservation changed")
    require(recovery["schema"] == "p196-original532758-failure-evidence-recovery-result-v1" and
            recovery["status"] == "PASS_ORIGINAL_DATA_RECOVERY_NOT_NATIVE_ACCEPTANCE" and
            recovery["native_invocations"] == recovery["provider_invocations"] ==
                recovery["source_claim_mutations"] == recovery["original_job_log_requests"] == 0 and
            len(recovery["originals"]) == 1,
            "Original recovery is not data-only authenticated custody")
    original = recovery["originals"][0]
    selected, facts, archive = original["selection"], original["facts"], original["archive"]
    require(selected["run"] == evidence["original_run"] and selected["job"] == evidence["original_job"] and
            selected["head"] == evidence["original_head"] and
            selected["artifact_id"] == evidence["original_artifact"]["id"] and
            archive["bytes"] == evidence["original_artifact"]["bytes"] == 2259800 and
            archive["sha256"] == evidence["original_artifact"]["sha256"] and
            archive["observed_git_blob"] == evidence["original_artifact"]["git_blob"] and
            archive["regular_files"] == 51 and
            facts["original_result"] == pin_bytes(result_raw) and
            facts["original_engine_state"] == pin_bytes(state_raw) and
            facts["original_accepted_modules"] == [] and facts["original_target_objects"] == [] and
            facts["all_selected_targets_unrun"] is False and facts["total_original_stage_records"] == 1 and
            facts["new_mathematical_admissions"] == facts["execution_by_recovery"] == 0 and
            facts["whole_current_charge_ns"] == 137005976602 and
            facts["prior_attempt_charge_ns"] == INITIAL_ATTEMPT_CHARGE_NS and
            facts["measured_cumulative_charge_ns"] == CARRIED_PRIOR_CHARGE_NS and
            facts["remaining_arithmetic_ns"] == 608040693977 and
            facts["original_reported_remaining_ns"] == 608040670063,
            "Whole original archive and cumulative accounting differ")
    observations = facts["original_target_observations"]
    require(len(observations) == 3 and
            [row["module"] for row in observations] == [target["module"] for target in ORIGINAL_TARGETS] and
            observations[0]["stage_count"] == 1 and observations[0]["accepted"] is False and
            observations[0]["exact_unrun_record"] is False and
            observations[0]["stages"][0]["receipt_pin"] == pin_bytes(compile_raw) and
            all(row["accepted"] is False and row["exact_unrun_record"] is True and
                row["stage_count"] == 0 and row["stages"] == [] and row["original_member_paths"] == []
                for row in observations[1:]),
            "Whole archive does not establish exactly two untouched original targets")
    return {
        "status": "PASS_EXACT_FAILED_RANK_COMPILE_AND_TWO_UNRUN",
        "original_run": evidence["original_run"], "original_head": evidence["original_head"],
        "original_result": pin_bytes(result_raw), "original_state": pin_bytes(state_raw),
        "recovery_result": pin_bytes(recovery_raw), "compile_receipt": pin_bytes(compile_raw),
        "compile_stderr": pin_bytes(stderr_raw), "original_activation": pin_bytes(activation_raw),
        "original_continuation_claim": pin_bytes(continuation_raw),
        "initial_attempt_charge_ns": INITIAL_ATTEMPT_CHARGE_NS,
        "latest_attempt_charge_ns": evidence["latest_attempt_charge_ns"],
        "measured_cumulative_charge_ns": CARRIED_PRIOR_CHARGE_NS,
        "original_scope_cap_ns": RUNNER_BUDGET_NS,
        "original_source_claims_preserved": True,
        "original_joint_continuation_preserved": True,
        "new_repaired_source_claim_count": 1, "new_two_unrun_continuation_count": 1,
        "retained_targets_original_stage_count": 0, "budget_reset": False, "refund": False
    }


def bounded_stage_observation(state):
    require(isinstance(state.get("targets"), list) and len(state["targets"]) == len(TARGETS) and
            [row.get("module") for row in state["targets"]] == [row["module"] for row in TARGETS],
            "Current stage observation has another target order")
    counts, first_failed = [], None
    for target in state["targets"]:
        stages = target.get("stages", [])
        require(isinstance(stages, list) and len(stages) <= 3,
                "Current stage observation exceeds the three original gates")
        require([stage.get("kind") for stage in stages] == ["compile", "replay", "audit"][:len(stages)],
                "Current stage observation changed the original gate order")
        counts.append({"module": target["module"], "stage_count": len(stages),
                       "target_status": target.get("status"), "accepted": target.get("accepted") is True})
        for stage in stages:
            require(stage.get("status") in ("PASS", "FAILED") and
                    type(stage.get("returncode")) is int and type(stage.get("timed_out")) is bool,
                    "Current original stage receipt has an incomplete status")
            if first_failed is None and stage["status"] == "FAILED":
                first_failed = {"module": target["module"], "gate": stage["kind"],
                                "status": stage["status"], "returncode": stage["returncode"],
                                "timed_out": stage["timed_out"],
                                "stdout": stage.get("stdout"), "stderr": stage.get("stderr")}
    return {"observation_kind": "ORDERED_ORIGINAL_CURRENT_STATE_RECEIPTS",
            "target_stage_counts": counts, "first_failed_stage": first_failed,
            "qualification": "Null first_failed_stage does not classify a setup, bootstrap, or control failure."}

def expected_completed_attempt_claims(activation, prep, owner, activation_raw):
    ENGINE_PIN = PASSED_ENGINE_PIN
    TARGETS = PASSED_TARGETS
    PLAN_PIN = PASSED_PLAN_PIN
    CARRIED_PRIOR_CHARGE_NS = PASSED_ATTEMPT_PRIOR_CHARGE_NS
    evidence = REPAIR_TWO_UNRUN
    activation_pin = {"bytes": len(activation_raw), "sha256": sha_bytes(activation_raw),
                      "git_blob_sha1": git_blob_sha1(activation_raw)}
    common = {
        "runner_sha256": activation["approved_runner_sha256"],
        "workflow_sha256": activation["approved_workflow_sha256"],
        "current_control_review_pin": activation["current_control_review_pin"],
        "closed_manifest_pin": activation["closed_manifest_pin"],
        "imported_audit_review_pin": activation["imported_audit_review_pin"],
        "engine_pin": ENGINE_PIN, "input_transport_plan_pin": PLAN_PIN,
        "physical_custody_sha256": activation["physical_custody_sha256"],
        "standard_pins_sha256": activation["standard_pins_sha256"],
        "target_order": activation["target_order"], "maximum_new_targets": 3,
        "limits": activation["limits"], "runner_budget_seconds": 750,
        "required_leaf_actions": ["compile", "default_replay", "full_literal_audit"],
        "original_scope": FRESH_SCOPE, "repair_and_two_unrun_evidence": evidence,
        "prior_attempt_charge_ns": CARRIED_PRIOR_CHARGE_NS,
        "original_scope_cap_ns": RUNNER_BUDGET_NS,
        "closed_prior_scope_pin": FIXED_INPUTS["CLOSED_PRIOR_SCOPE.json"]
    }
    identity = {
        "activation": activation_pin, "activation_id": activation["activation_id"],
        "preparation_commit": prep, "writer": owner["writer"],
        "issued_at_ms": owner["issued_at_ms"], "expires_at_ms": owner["expires_at_ms"],
        "original_source_claims_preserved": True,
        "original_joint_continuation_preserved": True,
        "source_claim_reuse": False, "automatic_retry": False, "refund": False,
        "bootstrap_failure_refunds_attempt": False
    }
    repaired = dict(identity)
    repaired.update({
        "schema": "p196-github-owner-consumed-source-attempt-v1",
        "status": "CONSUMED_FOR_ONE_NATIVE_ATTEMPT",
        "contract": dict(common, **TARGETS[0], fresh_scope=FRESH_SCOPE,
                         fresh_source_claim_count=1, mathematical_source_repair=True),
        "source_sha256": TARGETS[0]["source_pin"][1]
    })
    continued = dict(identity)
    continued.update({
        "schema": "p196-github-owner-consumed-original-two-unrun-continuation-v1",
        "status": "CONSUMED_FOR_ONE_ORIGINAL_TWO_UNRUN_CONTINUATION",
        "contract": dict(common, targets=TARGETS[1:], maximum_two_target_continuations=1),
        "new_source_claims": 0, "retained_targets": [target["module"] for target in TARGETS[1:]]
    })
    return [
        {"path": evidence["fresh_repaired_source_claim_path"], "claim": repaired},
        {"path": evidence["two_unrun_continuation_claim_path"], "claim": continued}
    ]


def expected_failed_pure_pair_claims(activation, prep, owner, activation_raw):
    PLAN_PIN = ORIGINAL_FIVE_PLAN_PIN
    TARGETS = FAILED_PURE_TARGETS
    SMALL_Q_SELECTION = FAILED_PURE_SELECTION
    CARRIED_PRIOR_CHARGE_NS = FAILED_PURE_PRIOR_CHARGE_NS
    activation_pin = {"bytes": len(activation_raw), "sha256": sha_bytes(activation_raw),
                      "git_blob_sha1": git_blob_sha1(activation_raw)}
    common = {
        "runner_sha256": activation["approved_runner_sha256"],
        "workflow_sha256": activation["approved_workflow_sha256"],
        "current_control_review_pin": activation["current_control_review_pin"],
        "closed_manifest_pin": activation["closed_manifest_pin"],
        "imported_audit_review_pin": activation["imported_audit_review_pin"],
        "engine_pin": ENGINE_PIN, "input_transport_plan_pin": PLAN_PIN,
        "physical_custody_sha256": activation["physical_custody_sha256"],
        "standard_pins_sha256": activation["standard_pins_sha256"],
        "target_order": activation["target_order"], "maximum_new_targets": 2,
        "limits": activation["limits"], "runner_budget_seconds": 750,
        "required_leaf_actions": ["compile", "default_replay", "full_literal_audit"],
        "original_scope": FRESH_SCOPE, "remaining_scope_selection": SMALL_Q_SELECTION,
        "prior_attempt_charge_ns": CARRIED_PRIOR_CHARGE_NS,
        "original_scope_cap_ns": RUNNER_BUDGET_NS,
        "closed_prior_scope_pin": FIXED_INPUTS["CLOSED_PRIOR_SCOPE.json"]
    }
    result = []
    for target, path in zip(TARGETS, SMALL_Q_SELECTION["source_claim_paths"]):
        claim = {
            "schema": "p196-github-owner-consumed-source-attempt-v1",
            "status": "CONSUMED_FOR_ONE_NATIVE_ATTEMPT",
            "activation": activation_pin, "activation_id": activation["activation_id"],
            "preparation_commit": prep, "writer": owner["writer"],
            "issued_at_ms": owner["issued_at_ms"], "expires_at_ms": owner["expires_at_ms"],
            "contract": dict(common, **target, fresh_source_claim_count=2),
            "source_sha256": target["source_pin"][1],
            "original_nine_consumed_records_preserved": True,
            "source_claim_reuse": False, "automatic_retry": False, "refund": False,
            "bootstrap_failure_refunds_attempt": False,
            "original_successful_targets_selected_again": False
        }
        result.append({"path": path, "claim": claim})
    return result


def expected_failed_rank66_claims(activation, prep, owner, activation_raw):
    TARGETS = ORIGINAL_RECOVERY_TARGETS
    PLAN_PIN = ORIGINAL_FIVE_PLAN_PIN
    CARRIED_PRIOR_CHARGE_NS = ORIGINAL_RANK66_CARRIED_CHARGE_NS
    SMALL_Q_SELECTION = ORIGINAL_RANK66_SELECTION
    activation_pin = {"bytes": len(activation_raw), "sha256": sha_bytes(activation_raw),
                      "git_blob_sha1": git_blob_sha1(activation_raw)}
    common = {
        "runner_sha256": activation["approved_runner_sha256"],
        "workflow_sha256": activation["approved_workflow_sha256"],
        "current_control_review_pin": activation["current_control_review_pin"],
        "closed_manifest_pin": activation["closed_manifest_pin"],
        "imported_audit_review_pin": activation["imported_audit_review_pin"],
        "engine_pin": ENGINE_PIN, "input_transport_plan_pin": PLAN_PIN,
        "physical_custody_sha256": activation["physical_custody_sha256"],
        "standard_pins_sha256": activation["standard_pins_sha256"],
        "target_order": activation["target_order"], "maximum_new_targets": 2,
        "limits": activation["limits"], "runner_budget_seconds": 750,
        "required_leaf_actions": ["compile", "default_replay", "full_literal_audit"],
        "original_scope": FRESH_SCOPE, "remaining_scope_selection": SMALL_Q_SELECTION,
        "original_rank66_unrun_evidence": RANK66_UNRUN,
        "prior_attempt_charge_ns": CARRIED_PRIOR_CHARGE_NS,
        "original_scope_cap_ns": RUNNER_BUDGET_NS,
        "closed_prior_scope_pin": FIXED_INPUTS["CLOSED_PRIOR_SCOPE.json"]
    }
    identity = {
        "activation": activation_pin, "activation_id": activation["activation_id"],
        "preparation_commit": prep, "writer": owner["writer"],
        "issued_at_ms": owner["issued_at_ms"], "expires_at_ms": owner["expires_at_ms"],
        "original_twelve_consumed_records_preserved": True,
        "original_rank16_selected_again": False,
        "source_claim_reuse": False, "automatic_retry": False, "refund": False,
        "bootstrap_failure_refunds_attempt": False
    }
    continued = dict(identity)
    continued.update({
        "schema": "p196-github-owner-consumed-original533072-rank66-unrun-continuation-v1",
        "status": "CONSUMED_FOR_ONE_ORIGINAL_RANK66_UNRUN_CONTINUATION",
        "contract": dict(common, **TARGETS[0], maximum_rank66_continuations=1,
                         original_consumed_claim=RANK66_UNRUN["original_records"][2],
                         original_audit_pin=RANK66_UNRUN["retained_source"]["audit_pin"],
                         original_audit_git_sha1=RANK66_UNRUN["retained_source"]["audit_git_sha1"],
                         audit_change="TWO_PRIVATE_MODIFIERS_REMOVED_TYPES_PROOFS_QUERIES_LITERAL"),
        "new_source_claims": 0,
        "retained_source_sha256": TARGETS[0]["source_pin"][1]
    })
    fresh = dict(identity)
    fresh.update({
        "schema": "p196-github-owner-consumed-source-attempt-v1",
        "status": "CONSUMED_FOR_ONE_NATIVE_ATTEMPT",
        "contract": dict(common, **TARGETS[1], fresh_source_claim_count=1,
                         identity_only_module=True, original_rank16_object_replay=False),
        "source_sha256": TARGETS[1]["source_pin"][1]
    })
    return [
        {"path": RANK66_UNRUN["continuation_claim_path"], "claim": continued},
        {"path": SMALL_Q_SELECTION["source_claim_paths"][0], "claim": fresh}
    ]
def expected_failed_schema_recovery_claims(activation, prep, owner, activation_raw):
    TARGETS = ORIGINAL_RECOVERY_TARGETS
    PLAN_PIN = ORIGINAL_FIVE_PLAN_PIN
    SMALL_Q_SELECTION = ORIGINAL_RECOVERY_SELECTION
    FIXED_INPUTS = ORIGINAL_RECOVERY_FIXED_INPUTS
    CARRIED_PRIOR_CHARGE_NS = ORIGINAL_RECOVERY_CHARGE_NS
    activation_pin = {"bytes": len(activation_raw), "sha256": sha_bytes(activation_raw),
                      "git_blob_sha1": git_blob_sha1(activation_raw)}
    contract = {
        "runner_sha256": activation["approved_runner_sha256"],
        "workflow_sha256": activation["approved_workflow_sha256"],
        "current_control_review_pin": activation["current_control_review_pin"],
        "closed_manifest_pin": activation["closed_manifest_pin"],
        "imported_audit_review_pin": activation["imported_audit_review_pin"],
        "engine_pin": ENGINE_PIN, "input_transport_plan_pin": PLAN_PIN,
        "physical_custody_sha256": activation["physical_custody_sha256"],
        "standard_pins_sha256": activation["standard_pins_sha256"],
        "target_order": activation["target_order"], "targets": TARGETS,
        "maximum_new_targets": 2, "limits": activation["limits"],
        "runner_budget_seconds": 750,
        "required_leaf_actions": ["compile", "default_replay", "full_literal_audit"],
        "original_scope": FRESH_SCOPE, "remaining_scope_selection": SMALL_Q_SELECTION,
        "exact_pre_target_failure": PRETARGET_FAILURE,
        "prior_attempt_charge_ns": CARRIED_PRIOR_CHARGE_NS,
        "original_scope_cap_ns": RUNNER_BUDGET_NS,
        "closed_prior_scope_pin": FIXED_INPUTS["CLOSED_PRIOR_SCOPE.json"],
        "maximum_pre_target_recoveries": 1,
        "original_rank66_maximum_continuations": RANK66_UNRUN["maximum_rank66_continuations"],
        "original_consumed_records": PRETARGET_FAILURE["original_records"],
        "source_and_audit_bytes_unchanged": True,
        "manifest_repair": "EXACT_ORIGINAL_ENGINE_REQUIRED_SCHEMA_AND_CURRENT_ACCOUNTING_ONLY"
    }
    claim = {
        "schema": "p196-github-owner-consumed-original533229-pretarget-recovery-v1",
        "status": "CONSUMED_FOR_ONE_ORIGINAL533229_PRETARGET_SCHEMA_RECOVERY",
        "activation": activation_pin, "activation_id": activation["activation_id"],
        "preparation_commit": prep, "writer": owner["writer"],
        "issued_at_ms": owner["issued_at_ms"], "expires_at_ms": owner["expires_at_ms"],
        "contract": contract,
        "original_fifteen_consumed_records_preserved": True,
        "original_rank66_continuation_preserved": True,
        "original_identity_source_claim_preserved": True,
        "original_rank16_selected_again": False,
        "exact_not_run_state_fabricated": False,
        "new_source_claims": 0, "new_rank66_unrun_continuations": 0,
        "source_claim_reuse": False, "automatic_retry": False, "refund": False,
        "bootstrap_failure_refunds_attempt": False
    }
    return [{"path": PRETARGET_FAILURE["continuation_claim_path"], "claim": claim}]


def expected_original533499_claims(activation, prep, owner, activation_raw):
    TARGETS = ORIGINAL_TERMINAL_TARGETS
    SMALL_Q_SELECTION = ORIGINAL_TERMINAL_SELECTION
    CARRIED_PRIOR_CHARGE_NS = ORIGINAL_TERMINAL_PRIOR_CHARGE_NS
    FIXED_INPUTS = ORIGINAL_TERMINAL_FIXED_INPUTS
    activation_pin = {"bytes": len(activation_raw), "sha256": sha_bytes(activation_raw),
                      "git_blob_sha1": git_blob_sha1(activation_raw)}
    common = {
        "runner_sha256": activation["approved_runner_sha256"],
        "workflow_sha256": activation["approved_workflow_sha256"],
        "current_control_review_pin": activation["current_control_review_pin"],
        "closed_manifest_pin": activation["closed_manifest_pin"],
        "imported_audit_review_pin": activation["imported_audit_review_pin"],
        "engine_pin": ENGINE_PIN, "input_transport_plan_pin": PLAN_PIN,
        "physical_custody_sha256": activation["physical_custody_sha256"],
        "standard_pins_sha256": activation["standard_pins_sha256"],
        "target_order": activation["target_order"], "maximum_new_targets": 1,
        "limits": activation["limits"], "runner_budget_seconds": 750,
        "required_leaf_actions": ["compile", "default_replay", "full_literal_audit"],
        "original_scope": FRESH_SCOPE, "remaining_scope_selection": SMALL_Q_SELECTION,
        "prior_attempt_charge_ns": CARRIED_PRIOR_CHARGE_NS,
        "original_scope_cap_ns": RUNNER_BUDGET_NS,
        "closed_prior_scope_pin": FIXED_INPUTS["CLOSED_PRIOR_SCOPE.json"]
    }
    result = []
    for target, path in zip(TARGETS, SMALL_Q_SELECTION["source_claim_paths"]):
        claim = {
            "schema": "p196-github-owner-consumed-source-attempt-v1",
            "status": "CONSUMED_FOR_ONE_NATIVE_ATTEMPT",
            "activation": activation_pin, "activation_id": activation["activation_id"],
            "preparation_commit": prep, "writer": owner["writer"],
            "issued_at_ms": owner["issued_at_ms"], "expires_at_ms": owner["expires_at_ms"],
            "contract": dict(common, **target, fresh_source_claim_count=1),
            "source_sha256": target["source_pin"][1],
            "original_seventeen_consumed_records_preserved": True,
            "source_claim_reuse": False, "automatic_retry": False, "refund": False,
            "bootstrap_failure_refunds_attempt": False,
            "original_successful_targets_selected_again": False,
            "rank66_selected_again": False, "identity_selected_again": False
        }
        result.append({"path": path, "claim": claim})
    return result


def expected_current_claims(activation, prep, owner, activation_raw):
    activation_pin = {"bytes": len(activation_raw), "sha256": sha_bytes(activation_raw),
                      "git_blob_sha1": git_blob_sha1(activation_raw)}
    common = {
        "runner_sha256": activation["approved_runner_sha256"],
        "workflow_sha256": activation["approved_workflow_sha256"],
        "current_control_review_pin": activation["current_control_review_pin"],
        "closed_manifest_pin": activation["closed_manifest_pin"],
        "imported_audit_review_pin": activation["imported_audit_review_pin"],
        "engine_pin": ENGINE_PIN, "input_transport_plan_pin": PLAN_PIN,
        "physical_custody_sha256": activation["physical_custody_sha256"],
        "standard_pins_sha256": activation["standard_pins_sha256"],
        "target_order": activation["target_order"], "maximum_new_targets": 1,
        "limits": activation["limits"], "runner_budget_seconds": 750,
        "required_leaf_actions": ["compile", "default_replay", "full_literal_audit"],
        "original_scope": FRESH_SCOPE, "remaining_scope_selection": SMALL_Q_SELECTION,
        "prior_attempt_charge_ns": CARRIED_PRIOR_CHARGE_NS,
        "original_scope_cap_ns": RUNNER_BUDGET_NS,
        "closed_prior_scope_pin": FIXED_INPUTS["CLOSED_PRIOR_SCOPE.json"]
    }
    result = []
    for target, path in zip(TARGETS, SMALL_Q_SELECTION["source_claim_paths"]):
        claim = {
            "schema": "p196-github-owner-consumed-source-attempt-v1",
            "status": "CONSUMED_FOR_ONE_NATIVE_ATTEMPT",
            "activation": activation_pin, "activation_id": activation["activation_id"],
            "preparation_commit": prep, "writer": owner["writer"],
            "issued_at_ms": owner["issued_at_ms"], "expires_at_ms": owner["expires_at_ms"],
            "contract": dict(common, **target, fresh_source_claim_count=1),
            "source_sha256": target["source_pin"][1],
            "original_nineteen_consumed_records_preserved": True,
            "source_claim_reuse": False, "automatic_retry": False, "refund": False,
            "bootstrap_failure_refunds_attempt": False,
            "original_successful_targets_selected_again": False,
            "rank66_selected_again": False, "identity_selected_again": False,
            "accepted243_selected_again": False
        }
        result.append({"path": path, "claim": claim})
    return result


def validate_original_rank66_unrun(result_raw, state_raw, custody_raw, index_raw,
                                   audit_raw, activation_raw, claim_raws):
    TARGETS = ORIGINAL_RECOVERY_TARGETS
    CARRIED_PRIOR_CHARGE_NS = ORIGINAL_RANK66_CARRIED_CHARGE_NS
    evidence = RANK66_UNRUN
    roles = evidence["original_roles"]
    supplied = {"result": result_raw, "state": state_raw, "custody": custody_raw,
                "member_index": index_raw, "audit_receipt": audit_raw}
    require(all(pin_bytes(raw) == roles[key]["pin"] for key, raw in supplied.items()),
            "Exact original533072 whole evidence pin changed")
    records = evidence["original_records"]
    require(len(records) == 3 and len(claim_raws) == 2 and
            pin_bytes(activation_raw) == records[0]["pin"] and
            all(pin_bytes(raw) == record["pin"] for raw, record in zip(claim_raws, records[1:])),
            "Original533072 consumed activation or source claim changed")
    previous = unique_json(activation_raw)
    expected = expected_failed_pure_pair_claims(
        previous, previous["approved_preparation_commit"],
        previous["owner_authorization"], activation_raw)
    require([row["path"] for row in expected] == [row["path"] for row in records[1:]] and
            all(unique_json(raw) == row["claim"] for raw, row in zip(claim_raws, expected)),
            "Original533072 source claims were relabeled, deleted, or reused")
    result, state, custody, index, audit = (
        unique_json(raw) for raw in (result_raw, state_raw, custody_raw, index_raw, audit_raw))
    require(result["schema"] == "p196-pure-rank16-rank66-native-result-v1" and
            result["status"] == "FAILED_NATIVE_ATTEMPT" and
            result["head"] == evidence["original_head"] == "7db4a033b26adbf00fd5300a0c5140472a72da6b" and
            str(result["run"]) == str(evidence["original_run"]) == "53307270538" and
            result["attempt"] == "1" and result["accepted_modules"] == [] and
            result["native_engine_started"] is True and result["engine_returncode"] == 1 and
            result["engine_status"] == "FAILED" and
            result["engine_state_pin"] == pin_bytes(state_raw),
            "Original533072 exact failed result identity changed")
    require(state["status"] == "FAILED" and state["head"] == evidence["original_head"] and
            str(state["run_id"]) == str(evidence["original_run"]) and state["attempt"] == "1" and
            state["accepted_provider_builds"] == state["accepted_provider_replays"] == 0 and
            len(state["targets"]) == 2,
            "Original533072 state identity or target count changed")
    first, second = state["targets"]
    require(first["module"] == FAILED_PURE_TARGETS[0]["module"] and
            first["status"] == "FAILED" and first["accepted"] is False and
            first["source"] == {"bytes": FAILED_PURE_TARGETS[0]["source_pin"][0],
                                "sha256": FAILED_PURE_TARGETS[0]["source_pin"][1],
                                "git_blob": FAILED_PURE_TARGETS[0]["source_git_sha1"]} and
            first["audit"] == {"bytes": FAILED_PURE_TARGETS[0]["audit_pin"][0],
                               "sha256": FAILED_PURE_TARGETS[0]["audit_pin"][1],
                               "git_blob": FAILED_PURE_TARGETS[0]["audit_git_sha1"]},
            "The first original target failure was changed or promoted")
    stages = first["stages"]
    require(len(stages) == 3 and [s["kind"] for s in stages] == ["compile", "replay", "audit"] and
            [s["status"] for s in stages] == ["PASS", "PASS", "FAILED"] and
            all(s["returncode"] == 0 and s["timed_out"] is False and
                s["providers_unchanged"] is True and s["inputs_unchanged"] is True
                for s in stages) and
            stages[2] == audit and
            audit["ordered_query_result"]["status"] == "REJECTED_ORDERED_QUERY_OUTPUT" and
            audit["ordered_query_result"]["error_type"] == "AssertionError",
            "Original compile/replay success or failed output gate was reinterpreted")
    require(second == {"module": FAILED_PURE_TARGETS[1]["module"],
                       "accepted": False, "status": "NOT_RUN"} and
            evidence["retained_source"] == FAILED_PURE_TARGETS[1] and
            TARGETS[0]["module"] == FAILED_PURE_TARGETS[1]["module"] and
            TARGETS[0]["source_pin"] == FAILED_PURE_TARGETS[1]["source_pin"] and
            TARGETS[0]["source_git_sha1"] == FAILED_PURE_TARGETS[1]["source_git_sha1"] and
            TARGETS[0]["audit_pin"] == [evidence["successor_audit"]["bytes"],
                                       evidence["successor_audit"]["sha256"]] and
            TARGETS[0]["audit_git_sha1"] == evidence["successor_audit"]["git_blob"],
            "Retained rank66 source is not the exact original NOT_RUN source")
    members = index["files"]
    require(index["file_count"] == len(members) == 67 and
            len({row["path"] for row in members}) == 67 and
            not any(row["path"].startswith(
                "p196-root95-evidence/targets/NonfullBThirteenOneTenthRankBound/")
                for row in members),
            "Original rank66 has execution evidence or incomplete original inventory")
    require(custody["schema"] == "root95-original533072-complete-original-evidence-custody-v1" and
            custody["status"] == "COMPLETE_ORIGINAL67_CUSTODY_NOT_NATIVE_ACCEPTANCE" and
            custody["original"]["head"] == evidence["original_head"] and
            custody["original"]["run"] == evidence["original_run"] and
            custody["original"]["job"] == evidence["original_job"] == 165086285423 and
            custody["original"]["artifact"] == evidence["original_artifact"]["id"] == 18469003147 and
            custody["original"]["archive"] == {
                "bytes": 2183251,
                "sha256": "6b9df5f0a760e709a614294dde025c4618ad1410b293d6719c1adbe76ae7253b",
                "git_blob": "0b7242393d98723bce06f2cc183c33693259b609"} and
            custody["original"]["members"] == 67 and
            custody["original"]["original_archive_acquisitions"] == 1 and
            custody["original"]["original_job_log_refetches"] == 0 and
            custody["original_text_redactions"] == 0,
            "Original exact custody or acquisition history changed")
    require(type(result["current_runner_charge_ns"]) is int and
            result["current_runner_charge_ns"] == evidence["current_attempt_charge_ns"] == 36774442267 and
            result["prior_attempt_charge_ns"] == evidence["prior_attempt_charge_ns"] == 407755723237 and
            result["fresh_scope_measured_charge_ns"] == result["fresh_scope_budget_usage_ns"] ==
                evidence["cumulative_charge_ns"] == CARRIED_PRIOR_CHARGE_NS == 444530165504 and
            CARRIED_PRIOR_CHARGE_NS == 407755723237 + 36774442267 and
            result["fresh_scope_cap_ns"] == evidence["original_scope_cap_ns"] == RUNNER_BUDGET_NS == 750000000000 and
            evidence["arithmetic_remaining_ns"] == RUNNER_BUDGET_NS-CARRIED_PRIOR_CHARGE_NS == 305469834496 and
            result["remaining_ns"] == evidence["sampled_remaining_ns"] == 305469804721 and
            result["refund"] is False and result["reset"] is False and
            result["prior_scope_budget_transfer_ns"] == result["prior_scope_refund_ns"] == 0 and
            result["provider_compile"] == result["provider_replay"] == 0,
            "Original533072 charge, remainder, provider boundary, or cap changed")
    require(evidence["maximum_rank66_continuations"] == 1 and
            evidence["original_claim_reuse"] is False and evidence["original_claim_mutation"] is False and
            evidence["native_refund"] is False and evidence["budget_reset"] is False and
            evidence["first_target_not_reexecuted"] is True and
            evidence["original117_provider_admission"] is False and
            evidence["original117_objects_selected"] == 0,
            "The scoped rank66 continuation was broadened")
    return {"status": "PASS_EXACT_ORIGINAL533072_RANK66_NOT_RUN_NO_RANK16_REPLAY",
            "run": evidence["original_run"], "job": evidence["original_job"],
            "head": evidence["original_head"],
            "result": pin_bytes(result_raw), "state": pin_bytes(state_raw),
            "custody": pin_bytes(custody_raw), "member_index": pin_bytes(index_raw),
            "audit_receipt": pin_bytes(audit_raw),
            "original_first_target_audit_gate": "FAILED_PRESERVED",
            "original_second_target": "NOT_RUN",
            "original_claims_preserved": True, "original_rank16_reexecution": 0,
            "current_original_charge_ns": 36774442267,
            "measured_cumulative_charge_ns": CARRIED_PRIOR_CHARGE_NS,
            "arithmetic_remaining_ns": 305469834496,
            "sampled_remaining_ns": 305469804721,
            "maximum_rank66_continuations": 1, "new_rank66_source_claims": 0}


def validate_original533229_pre_target_failure(result_raw, stderr_raw, index_raw, custody_raw,
                                               activation_raw, claim_raws,
                                               manifest_raw, engine_raw):
    TARGETS = ORIGINAL_RECOVERY_TARGETS
    CARRIED_PRIOR_CHARGE_NS = ORIGINAL_RECOVERY_CHARGE_NS
    evidence = PRETARGET_FAILURE
    roles = evidence["original_roles"]
    supplied = {"result": result_raw, "engine_stderr": stderr_raw,
                "member_index": index_raw, "custody": custody_raw}
    require(all(pin_bytes(raw) == roles[role]["pin"] for role, raw in supplied.items()),
            "Original533229 complete evidence pin changed")
    records = evidence["original_records"]
    require(len(records) == 3 and len(claim_raws) == 2 and
            pin_bytes(activation_raw) == records[0]["pin"] and
            all(pin_bytes(raw) == record["pin"] for raw, record in zip(claim_raws, records[1:])),
            "Original533229 consumed activation or claims changed")
    previous = unique_json(activation_raw)
    expected = expected_failed_rank66_claims(previous, previous["approved_preparation_commit"],
                                            previous["owner_authorization"], activation_raw)
    require([row["path"] for row in expected] == [row["path"] for row in records[1:]] and
            all(unique_json(raw) == row["claim"] for raw, row in zip(claim_raws, expected)),
            "Original rank66 continuation or identity claim was deleted, relabeled, or reused")
    result, index, custody, manifest = (
        unique_json(raw) for raw in (result_raw, index_raw, custody_raw, manifest_raw))
    require(pin_bytes(manifest_raw) == evidence["original_manifest"] ==
                ORIGINAL_RANK66_FIXED_INPUTS["MANIFEST.json"] and
            pin_bytes(engine_raw) == evidence["original_engine"] == ENGINE_PIN and
            manifest["schema"] == evidence["original_manifest_schema"] ==
                "p196-rank66-unrun-identity-native-manifest-v1" and
            evidence["required_manifest_schema"] == "p196-root95-ci-native-input-v1" and
            [t["module"] for t in manifest["targets"]] == [t["module"] for t in TARGETS] and
            evidence["preserved_targets"] == TARGETS,
            "Original incompatible manifest, exact engine, or unchanged targets differ")
    engine = engine_raw.decode("utf-8")
    require(engine.splitlines()[882] ==
                '    assert MANIFEST["schema"] == "p196-root95-ci-native-input-v1"' and
            engine.count(evidence["engine_main_entry_prefix"]) == 1 and
            evidence["engine_main_entry_prefix"].startswith(
                'def main():\n    assert MANIFEST["schema"] == "p196-root95-ci-native-input-v1"\n') and
            engine.index(evidence["engine_main_entry_prefix"]) <
                engine.index('    put(OUT / "MANIFEST.json", MANIFEST_FILE.read_bytes())') <
                engine.index('    save_state()\n    try:\n        sysroot, checker = runtime()') <
                engine.index('        for target in MANIFEST["targets"]:\n            if not run_target(') and
            stderr_raw.decode("utf-8") == evidence["exact_engine_stderr"],
            "Exact original first-assertion traceback or complete code ordering changed")
    require(result["schema"] == "p196-rank66-unrun-private-identities-native-result-v1" and
            result["status"] == "FAILED_CONTROL_OR_BOUNDED_NATIVE_ATTEMPT" and
            result["head"] == evidence["original_head"] ==
                "e9f1cfff8e6035edce8580ca0ed5d99fc7c52825" and
            str(result["run"]) == str(evidence["original_run"]) == "53322950891" and
            result["attempt"] == "1" and result["accepted_modules"] == [] and
            result["native_engine_started"] is True and result["engine_returncode"] == 1 and
            result["error_type"] == "VerificationError" and
            result["error"] == "No bounded original engine terminal state" and
            "engine_state_pin" not in result and "engine_status" not in result and
            "stage_observation" not in result and
            result["provider_compile"] == result["provider_replay"] == 0,
            "Original entry failure was relabeled as an exact target NOT_RUN state")
    require(result["original_twelve_consumed_records_preserved"] is True and
            result["original_source_claims_preserved"] is True and
            result["original_joint_continuation_preserved"] is True and
            result["new_source_claims"] == result["new_rank66_unrun_continuations"] == 1 and
            result["new_two_unrun_continuations"] == 0 and
            result["original_rank16_selected_again"] is False,
            "Original consumed claim semantics changed")
    members = index["files"]
    require(index["file_count"] == len(members) == 28 and
            len({row["path"] for row in members}) == 28 and
            index["binary_inventory"] == [] and index["archive_contents_executed"] is False and
            index["binary_objects_executed"] == index["binary_objects_exported"] == 0,
            "Original28 complete inventory changed")
    base = "p196-zero-four-k2-control/"
    expected_paths = {base+name for name in ORIGINAL_RANK66_FIXED_INPUTS}
    expected_paths.update(base+name for name in (
        "ACTIVATION.json", "BOOTSTRAP.json", "CURRENT_CONTROL_REVIEW.json",
        "ENTRY_AUTHORITY.json", "HOSTED_RUNNER.py", "OWNER_AUTHORITY.json",
        "RESULT.json", "WORKFLOW.yml", "engine.stderr.log", "engine.stdout.log"))
    require({row["path"] for row in members} == expected_paths and
            all(row["data_executed"] is False and row["compress_type"] == 0 for row in members) and
            sum(row["bytes"] for row in members) == 591645,
            "Original inventory has an omitted member, unexpected STATE, or target execution path")
    indexed = {row["path"]: {key: row[key] for key in ("bytes", "sha256", "git_blob")}
               for row in members}
    require(all(indexed[base+name] == expected for name, expected in ORIGINAL_RANK66_FIXED_INPUTS.items()) and
            indexed[base+"ACTIVATION.json"] == pin_bytes(activation_raw) and
            indexed[base+"HOSTED_RUNNER.py"] == evidence["original_runner"] and
            indexed[base+"WORKFLOW.yml"] == evidence["original_workflow"] and
            indexed[base+"RESULT.json"] == pin_bytes(result_raw) and
            indexed[base+"engine.stderr.log"] == pin_bytes(stderr_raw) and
            indexed[base+"engine.stdout.log"] == pin_bytes(b""),
            "Original complete input, result, or stream identities changed")
    selection = index["selection"]
    require(selection["run"] == evidence["original_run"] and
            selection["job"] == evidence["original_job"] == 165135702368 and
            selection["head"] == evidence["original_head"] and selection["attempt"] == 1 and
            selection["artifact_id"] == evidence["original_artifact"]["id"] == 18475941108 and
            selection["archive_bytes"] == 597143 and
            selection["archive_sha256"] == evidence["original_artifact"]["sha256"] and
            selection["original_files"] == selection["maximum_original_files"] == 28 and
            selection["original_job_log_refetch"] is False,
            "Original artifact/run/head binding changed")
    require(custody["schema"] == "ROOT95.Original533229.CompleteOriginalCustodyAuthority.v1" and
            custody["status"] == "PASS_ORIGINAL_CUSTODY_NATIVE_FAILURE_PRESERVED" and
            custody["original_run"] == evidence["original_run"] and
            custody["original_job"] == evidence["original_job"] and
            custody["original_head"] == evidence["original_head"] and
            custody["original_archive"]["bytes"] == 597143 and
            custody["original_archive"]["sha256"] == evidence["original_artifact"]["sha256"] and
            custody["original_archive"]["observed_git_blob"] ==
                evidence["original_artifact"]["observed_git_blob"] and
            custody["original_archive"]["regular_files"] == 28 and
            custody["original_archive_acquisitions"] == 1 and
            custody["original_job_log_refetches"] == 0 and
            custody["all_original_bytes_literal"] is True and
            custody["redactions"] == custody["binary_members"] == 0 and
            custody["original_result"] == pin_bytes(result_raw) and
            custody["original_engine_stderr"] == pin_bytes(stderr_raw) and
            custody["finding"]["exact_not_run_record"] is False,
            "Complete original custody or its qualified first-assertion finding changed")
    require(result["current_runner_charge_ns"] == evidence["current_attempt_charge_ns"] == 17718258769 and
            result["prior_attempt_charge_ns"] == evidence["prior_attempt_charge_ns"] ==
                ORIGINAL_RANK66_CARRIED_CHARGE_NS == 444530165504 and
            result["fresh_scope_measured_charge_ns"] == result["fresh_scope_budget_usage_ns"] ==
                evidence["cumulative_charge_ns"] == CARRIED_PRIOR_CHARGE_NS == 462248424273 and
            CARRIED_PRIOR_CHARGE_NS == ORIGINAL_RANK66_CARRIED_CHARGE_NS+17718258769 and
            result["fresh_scope_cap_ns"] == evidence["original_scope_cap_ns"] ==
                RUNNER_BUDGET_NS == 750000000000 and
            evidence["arithmetic_remaining_ns"] == RUNNER_BUDGET_NS-CARRIED_PRIOR_CHARGE_NS == 287751575727 and
            result["remaining_ns"] == evidence["sampled_remaining_ns"] == 287751548857 and
            result["refund"] is False and result["reset"] is False and
            result["prior_scope_budget_transfer_ns"] == result["prior_scope_refund_ns"] == 0 and
            evidence["maximum_pre_target_recoveries"] == 1 and
            evidence["fresh_source_claims"] == 0 and evidence["old_claim_reuse"] is False and
            evidence["old_claim_mutation"] is False and evidence["automatic_retry"] is False and
            evidence["refund"] is False and evidence["reset"] is False,
            "Current original charge, immutable claim boundaries, or remaining cap changed")
    return {"status": "PASS_EXACT_FIRST_ASSERTION_FAILURE_BEFORE_TARGET_ENTRY",
            "run": evidence["original_run"], "job": evidence["original_job"],
            "head": evidence["original_head"], "original_result": pin_bytes(result_raw),
            "original_engine_stderr": pin_bytes(stderr_raw), "complete_member_index": pin_bytes(index_raw),
            "original_custody": pin_bytes(custody_raw), "original_engine": pin_bytes(engine_raw),
            "original_incompatible_manifest": pin_bytes(manifest_raw),
            "original_engine_entered": True, "original_engine_returncode": 1,
            "exact_not_run_record": False, "derived_target_entry": "NOT_REACHED_BY_EXACT_FIRST_ASSERTION_AND_CODE_ORDER",
            "old_claims_preserved": True, "new_source_claims": 0,
            "measured_cumulative_charge_ns": CARRIED_PRIOR_CHARGE_NS,
            "arithmetic_remaining_ns": 287751575727, "sampled_remaining_ns": 287751548857}

def validate_completed_original_attempt(summary_raw, authority_raw, activation_raw, claim_raws):
    SMALL_Q_SELECTION = FAILED_PURE_SELECTION
    CARRIED_PRIOR_CHARGE_NS = FAILED_PURE_PRIOR_CHARGE_NS
    evidence = SMALL_Q_SELECTION["most_recent_success"]
    roles = evidence["original_roles"]
    require(evidence["status"] == "BOUND_ORIGINAL_PUBLISHED_CHARGE_CUSTODY_NOT_PROVIDER_ADMISSION" and
            SMALL_Q_SELECTION["native_selection_allowed"] is True and
            evidence["full_original_receipt_custody_pending"] is True and
            evidence["original117_provider_admission"] is False and
            SMALL_Q_SELECTION["original117_provider_admission"] is False and
            SMALL_Q_SELECTION["original117_provider_count"] == 0 and
            SMALL_Q_SELECTION["reused_passed_provider_modules"] == [] and
            pin_bytes(summary_raw) == roles["public_summary"]["pin"] and
            pin_bytes(authority_raw) == roles["charge_authority"]["pin"],
            "Original published accounting identity or provider boundary changed")
    records = evidence["original_records"]
    require(len(records) == 3 and len(claim_raws) == 2 and
            pin_bytes(activation_raw) == records[0]["pin"] and
            all(pin_bytes(raw) == record["pin"] for raw, record in zip(claim_raws, records[1:])),
            "Completed-attempt consumed record identity")
    previous = unique_json(activation_raw)
    expected = expected_completed_attempt_claims(previous, previous["approved_preparation_commit"],
                                                 previous["owner_authorization"], activation_raw)
    require([row["path"] for row in expected] == [row["path"] for row in records[1:]] and
            all(unique_json(raw) == row["claim"] for raw, row in zip(claim_raws, expected)),
            "Completed-attempt claims were changed or relabeled")
    summary, authority = unique_json(summary_raw), unique_json(authority_raw)
    modules = [target["module"] for target in PASSED_TARGETS]
    require(set(summary) == {"status", "current_runner_charge_ns", "remaining_ns",
                              "accepted_modules", "first_failed_stage"} and
            summary["status"] == "ALL_SELECTED_TARGETS_PASS" and
            summary["accepted_modules"] == modules and summary["first_failed_stage"] is None and
            type(summary["current_runner_charge_ns"]) is int and
            summary["current_runner_charge_ns"] == 265796417214 and
            type(summary["remaining_ns"]) is int and summary["remaining_ns"] == 342244252407,
            "Exact published terminal summary changed")
    require(authority["schema"] == "Root95OriginalRankRepairNativePassLogCustody_v1" and
            authority["status"] == "ACTUAL_NATIVE_ALL_THREE_PASS_FULL_ARTIFACT_CUSTODY_PENDING" and
            authority["run"] == evidence["run"] == 53287628552 and
            authority["job"] == evidence["job"] == 165024600431 and
            authority["head"] == evidence["head"] == "a28b58794108535708cca7c4c5cfb465a6bf09b0" and
            authority["public_result"] == summary and
            authority["current_runner_charge_ns"] == 265796417214 and
            authority["prior_charge_ns"] == PASSED_ATTEMPT_PRIOR_CHARGE_NS == 141959306023 and
            authority["cumulative_charge_ns"] == CARRIED_PRIOR_CHARGE_NS == 407755723237 and
            CARRIED_PRIOR_CHARGE_NS == PASSED_ATTEMPT_PRIOR_CHARGE_NS + 265796417214 and
            authority["scope_cap_ns"] == RUNNER_BUDGET_NS == 750000000000 and
            authority["arithmetic_remaining_ns"] == RUNNER_BUDGET_NS-CARRIED_PRIOR_CHARGE_NS == 342244276763 and
            authority["sampled_remaining_ns"] == summary["remaining_ns"] == 342244252407 and
            SMALL_Q_SELECTION["arithmetic_remaining_ns"] == 342244276763 and
            SMALL_Q_SELECTION["sampled_previous_remaining_ns"] == 342244252407,
            "Original cumulative charge or sampled remainder changed")
    require(authority["accepted_ledger_prior"] == 241 and authority["observed_native_passed_modules"] == 3 and
            authority["complete_receipt_custody_pending"] is True and
            authority["original_artifact"] == {
                "id": 18461992072, "bytes": 13055813,
                "sha256": "b6ee0dbb538a8a8f85c57116af454d56b4892e09aba793e9890090030f8c145f",
                "member_count_from_upload": 117} and
            authority["native_reexecution"] == authority["accepted_provider_replays"] == 0,
            "Original custody qualification or artifact identity changed")
    return {"status": "PASS_EXACT_ORIGINAL_PUBLISHED_CHARGE_NO_PROVIDER_ADMISSION",
            "run": evidence["run"], "job": evidence["job"], "head": evidence["head"],
            "public_summary": pin_bytes(summary_raw), "charge_authority": pin_bytes(authority_raw),
            "current_original_charge_ns": 265796417214,
            "measured_cumulative_charge_ns": CARRIED_PRIOR_CHARGE_NS,
            "arithmetic_remaining_ns": 342244276763, "sampled_remaining_ns": 342244252407,
            "completed_claims_preserved": True,
            "full_original_receipt_custody_pending": True, "original117_provider_admission": False,
            "reused_original117_objects": 0, "provider_execution": 0, "original_target_reexecution": 0}


def validate_original533347_closed_attempt(result_raw, state_raw, activation_raw, claim_raw):
    TARGETS = ORIGINAL_TERMINAL_TARGETS
    CARRIED_PRIOR_CHARGE_NS = ORIGINAL_TERMINAL_PRIOR_CHARGE_NS
    evidence = LATEST_NATIVE
    for role, raw in (("result", result_raw), ("state", state_raw)):
        require(pin_bytes(raw) == evidence["original_roles"][role]["pin"],
                "Original533347 complete evidence identity changed: " + role)
    require(pin_bytes(activation_raw) == evidence["original_records"][0]["pin"] and
            pin_bytes(claim_raw) == evidence["original_records"][1]["pin"],
            "Original533347 activation or consumed claim changed")
    activation = unique_json(activation_raw)
    expected = expected_failed_schema_recovery_claims(
        activation, activation["approved_preparation_commit"],
        activation["owner_authorization"], activation_raw)
    require(len(expected) == 1 and expected[0]["path"] == evidence["original_records"][1]["path"] and
            unique_json(claim_raw) == expected[0]["claim"] and
            activation["two_rank_remaining_scope"] == ORIGINAL_RECOVERY_SELECTION and
            activation["target_order"] == [t["module"] for t in ORIGINAL_RECOVERY_TARGETS] and
            activation["prepared_inputs"] == ORIGINAL_RECOVERY_FIXED_INPUTS and
            activation["approved_runner_sha256"] == evidence["original_runner"]["sha256"] and
            activation["closed_manifest_pin"] == [evidence["original_manifest"]["bytes"],
                                                   evidence["original_manifest"]["sha256"]],
            "Original533347 complete consumed contract differs")
    result, state = unique_json(result_raw), unique_json(state_raw)
    require(result["schema"] == "p196-rank66-private-identities-schema-recovery-native-result-v1" and
            result["status"] == "FAILED_NATIVE_ATTEMPT" and
            result["run"] == str(evidence["run"]) and result["head"] == evidence["head"] and
            result["attempt"] == "1" and result["native_engine_started"] is True and
            result["engine_returncode"] == 1 and result["engine_state_pin"] == pin_bytes(state_raw) and
            result["fresh_scope"] == FRESH_SCOPE and
            result["fresh_scope_cap_ns"] == RUNNER_BUDGET_NS and
            result["prior_attempt_charge_ns"] == ORIGINAL_RECOVERY_CHARGE_NS == 462248424273 and
            result["current_runner_charge_ns"] == evidence["current_charge_ns"] == 79643833007 and
            result["fresh_scope_measured_charge_ns"] == result["fresh_scope_budget_usage_ns"] ==
                evidence["cumulative_charge_ns"] == CARRIED_PRIOR_CHARGE_NS == 541892257280 and
            CARRIED_PRIOR_CHARGE_NS == ORIGINAL_RECOVERY_CHARGE_NS+79643833007 and
            result["remaining_ns"] == evidence["sampled_remaining_ns"] == 208107718185 and
            evidence["arithmetic_remaining_ns"] == RUNNER_BUDGET_NS-CARRIED_PRIOR_CHARGE_NS == 208107742720 and
            result["closed_prior_scope_measured_charge_ns"] == 575305896158 and
            result["closed_prior_scope_unmeasured_reserve_ns"] == 120000000000 and
            result["provider_compile"] == result["provider_replay"] == 0 and
            result["refund"] is False and result["reset"] is False,
            "Original533347 exact cumulative accounting or status changed")
    require(state["schema"] == "p196-root95-ci-durable-state-v1" and
            state["execution_kind"] == "GITHUB_ACTIONS_EXACT_RUNTIME" and
            state["head"] == evidence["head"] and state["run_id"] == str(evidence["run"]) and
            state["attempt"] == "1" and state["status"] == "FAILED" and
            state["accepted_provider_builds"] == state["accepted_provider_replays"] == 0 and
            len(state["targets"]) == 2 and
            [t["module"] for t in state["targets"]] == [t["module"] for t in ORIGINAL_RECOVERY_TARGETS],
            "Original533347 exact two-target state changed")
    passed, failed = state["targets"]
    for row, target in zip(state["targets"], ORIGINAL_RECOVERY_TARGETS):
        require(row["source"] == {"bytes": target["source_pin"][0], "sha256": target["source_pin"][1],
                                  "git_blob": target["source_git_sha1"]} and
                row["audit"] == {"bytes": target["audit_pin"][0], "sha256": target["audit_pin"][1],
                                 "git_blob": target["audit_git_sha1"]} and
                row["accepted_provider_builds"] == row["accepted_provider_replays"] == 0,
                "Original533347 target identity or provider preservation changed")
    require(passed["accepted"] is True and passed["status"] == "COMPILE_REPLAY_FULL_AUDIT_PASS" and
            [s["kind"] for s in passed["stages"]] == ["compile", "replay", "audit"] and
            all(s["status"] == "PASS" and s["returncode"] == 0 and s["timed_out"] is False and
                s["providers_unchanged"] is True and s["inputs_unchanged"] is True and
                s["only_permitted_axioms"] is True for s in passed["stages"]) and
            passed["object"]["bytes"] == 585120 and
            passed["object"]["git_blob"] == "927908e5ed689c2fd824528a6e76db7c6490bd01" and
            failed["accepted"] is False and failed["status"] == "FAILED" and
            len(failed["stages"]) == 1 and failed["stages"][0]["kind"] == "compile" and
            failed["stages"][0]["status"] == "FAILED" and failed["stages"][0]["returncode"] == 1 and
            failed["stages"][0]["timed_out"] is False and
            failed["stages"][0]["object_before"] is None and
            failed["stages"][0]["object_after"] is None and "object" not in failed and
            result["accepted_modules"] == [passed["module"]] and
            result["stage_observation"]["first_failed_stage"]["module"] == failed["module"] and
            result["stage_observation"]["first_failed_stage"]["gate"] == "compile",
            "Original rank66 pass or companion compile failure was reinterpreted")
    require([t["module"] for t in TARGETS] ==
            ["P196.Actual196NongrowthAdjacency.CoupledFiniteTerminalWindow"] and
            all(t["module"] not in [r["module"] for r in ORIGINAL_RECOVERY_TARGETS] for t in TARGETS),
            "A closed original source entered the fresh leaf selection")
    return {"status": "EXACT_CLOSED_ORIGINAL533347_ACCOUNTING_ONLY",
            "run": evidence["run"], "head": evidence["head"],
            "result_pin": pin_bytes(result_raw), "state_pin": pin_bytes(state_raw),
            "current_runner_charge_ns": 79643833007, "cumulative_charge_ns": CARRIED_PRIOR_CHARGE_NS,
            "arithmetic_remaining_ns": 208107742720, "sampled_remaining_ns": 208107718185,
            "original_rank66_not_selected": True, "original_identity_not_selected": True,
            "provider_rebuild": 0, "provider_replay": 0, "refund": False, "reset": False}


def validate_original533499_closed_attempt(result_raw, state_raw, acceptance_raw, activation_raw, claim_raw):
    evidence = CLOSED_TERMINAL
    for role, raw in (("result", result_raw), ("state", state_raw), ("acceptance", acceptance_raw)):
        require(pin_bytes(raw) == evidence["original_roles"][role]["pin"],
                "Original533499 complete published identity changed: " + role)
    require(pin_bytes(activation_raw) == evidence["original_records"][0]["pin"] and
            pin_bytes(claim_raw) == evidence["original_records"][1]["pin"],
            "Original533499 activation or consumed source claim changed")
    activation = unique_json(activation_raw)
    expected = expected_original533499_claims(
        activation, activation["approved_preparation_commit"],
        activation["owner_authorization"], activation_raw)
    require(len(expected) == 1 and expected[0]["path"] == evidence["original_records"][1]["path"] and
            unique_json(claim_raw) == expected[0]["claim"] and
            activation["fresh_terminal_selection"] == ORIGINAL_TERMINAL_SELECTION and
            activation["target_order"] == [t["module"] for t in ORIGINAL_TERMINAL_TARGETS] and
            activation["prepared_inputs"] == ORIGINAL_TERMINAL_FIXED_INPUTS and
            activation["approved_runner_sha256"] == evidence["original_runner"]["sha256"] and
            activation["closed_manifest_pin"] == [evidence["original_manifest"]["bytes"],
                                                   evidence["original_manifest"]["sha256"]],
            "Original533499 complete consumed contract changed")
    result, state, acceptance = (unique_json(raw) for raw in (result_raw, state_raw, acceptance_raw))
    require(result["schema"] == "p196-coupled-finite-terminal-fresh-native-result-v1" and
            result["status"] == result["engine_status"] == "ALL_SELECTED_TARGETS_PASS" and
            result["run"] == str(evidence["run"]) and result["head"] == evidence["head"] and
            result["attempt"] == "1" and result["native_engine_started"] is True and
            result["engine_returncode"] == 0 and result["engine_state_pin"] == pin_bytes(state_raw) and
            result["fresh_scope"] == FRESH_SCOPE and result["fresh_scope_cap_ns"] == RUNNER_BUDGET_NS and
            result["prior_attempt_charge_ns"] == ORIGINAL_TERMINAL_PRIOR_CHARGE_NS == 541892257280 and
            result["current_runner_charge_ns"] == evidence["current_charge_ns"] == 45402937417 and
            result["fresh_scope_measured_charge_ns"] == result["fresh_scope_budget_usage_ns"] ==
                evidence["cumulative_charge_ns"] == CARRIED_PRIOR_CHARGE_NS == 587295194697 and
            CARRIED_PRIOR_CHARGE_NS == ORIGINAL_TERMINAL_PRIOR_CHARGE_NS+45402937417 and
            result["remaining_ns"] == evidence["sampled_remaining_ns"] == 162704774387 and
            evidence["arithmetic_remaining_ns"] == RUNNER_BUDGET_NS-CARRIED_PRIOR_CHARGE_NS == 162704805303 and
            result["closed_prior_scope_measured_charge_ns"] == 575305896158 and
            result["closed_prior_scope_unmeasured_reserve_ns"] == 120000000000 and
            result["provider_compile"] == result["provider_replay"] == 0 and
            result["refund"] is False and result["reset"] is False,
            "Original533499 success status or exact cumulative accounting changed")
    target = ORIGINAL_TERMINAL_TARGETS[0]
    require(state["schema"] == "p196-root95-ci-durable-state-v1" and
            state["execution_kind"] == "GITHUB_ACTIONS_EXACT_RUNTIME" and
            state["head"] == evidence["head"] and state["run_id"] == str(evidence["run"]) and
            state["attempt"] == "1" and state["status"] == "ALL_SELECTED_TARGETS_PASS" and
            state["accepted_provider_builds"] == state["accepted_provider_replays"] == 0 and
            len(state["targets"]) == 1, "Original533499 exact one-target state changed")
    passed = state["targets"][0]
    require(passed["module"] == target["module"] and passed["accepted"] is True and
            passed["status"] == "COMPILE_REPLAY_FULL_AUDIT_PASS" and
            passed["source"] == {"bytes":target["source_pin"][0],"sha256":target["source_pin"][1],
                                  "git_blob":target["source_git_sha1"]} and
            passed["audit"] == {"bytes":target["audit_pin"][0],"sha256":target["audit_pin"][1],
                                 "git_blob":target["audit_git_sha1"]} and
            passed["accepted_provider_builds"] == passed["accepted_provider_replays"] == 0 and
            [s["kind"] for s in passed["stages"]] == ["compile","replay","audit"] and
            all(s["status"] == "PASS" and s["returncode"] == 0 and s["timed_out"] is False and
                s["providers_unchanged"] is True and s["inputs_unchanged"] is True and
                s["only_permitted_axioms"] is True for s in passed["stages"]) and
            all(passed["stages"][i]["ordered_query_result"]["status"] == "PASS_ALL_ORDERED_QUERIES"
                for i in (0,2)) and
            passed["stages"][0]["object_before"] is None and
            all(s["object_after"] == passed["object"] for s in passed["stages"]) and
            all(s["object_before"] == passed["object"] for s in passed["stages"][1:]) and
            passed["object"] == {"bytes":140952,
                "sha256":"ea0a6bb498963d9440a2a64dddc35f8beca1a94347e159776265b533d4c45ae9",
                "git_blob":"84e18668a5ec7a7e4e31386b92e6eaa85300e174"} and
            result["accepted_modules"] == [target["module"]] and
            result["stage_observation"]["first_failed_stage"] is None,
            "Original533499 accepted compile/replay/audit or unchanged object was reinterpreted")
    require(acceptance["status"] == "ACCEPTED_COMPILED_KERNEL_REPLAYED_FULL_TYPES_AXIOMS" and
            acceptance["owned_admission_after"] == evidence["accepted_component"] == 243 and
            acceptance["head"] == evidence["head"] and acceptance["run"] == evidence["run"] and
            acceptance["job"] == evidence["job"] and acceptance["module"] == target["module"] and
            acceptance["source"] == passed["source"] and acceptance["audit"] == passed["audit"] and
            acceptance["object"] == passed["object"] and
            acceptance["root_custody"]["passed"] == 103 and acceptance["root_custody"]["failed"] == 0 and
            acceptance["budget"] == {"cap_ns":RUNNER_BUDGET_NS,"prior_charge_ns":541892257280,
                "current_charge_ns":45402937417,"cumulative_charge_ns":CARRIED_PRIOR_CHARGE_NS,
                "arithmetic_remaining_ns":162704805303,"sampled_remaining_ns":162704774387,
                "refund":False,"reset":False},
            "Original accepted243 custody or budget authority changed")
    require(len(TARGETS) == 1 and TARGETS[0]["module"] ==
                "P196.Actual196NongrowthAdjacency.FinitePostTerminalColumns" and
            TARGETS[0]["source_pin"][1] != target["source_pin"][1] and
            SMALL_Q_SELECTION["accepted243_selected_again"] is False and
            SMALL_Q_SELECTION["latest_accepted_leaf"] == evidence,
            "Accepted243 or another closed source was selected again")
    return {"status":"EXACT_CLOSED_ORIGINAL533499_SUCCESS_ACCOUNTING_ONLY",
            "run":evidence["run"],"head":evidence["head"],
            "result_pin":pin_bytes(result_raw),"state_pin":pin_bytes(state_raw),
            "acceptance_pin":pin_bytes(acceptance_raw),
            "current_runner_charge_ns":45402937417,"cumulative_charge_ns":CARRIED_PRIOR_CHARGE_NS,
            "arithmetic_remaining_ns":162704805303,"sampled_remaining_ns":162704774387,
            "accepted243_selected_again":False,"reused_original243_objects":0,
            "provider_rebuild":0,"provider_replay":0,"refund":False,"reset":False}


def validate_owner_authorization(activation, script_path):
    require("task" not in activation and "approved_task_id" not in activation,
            "Repository authority cannot accept a substituted Serotine task")
    require(os.environ.get("GITHUB_ACTOR") == "sodium-qed" and
            os.environ.get("GITHUB_ACTOR_ID") == "128518157" and
            os.environ.get("GITHUB_TRIGGERING_ACTOR") == "sodium-qed" and
            os.environ.get("GITHUB_REPOSITORY_ID") == "1417407400" and
            os.environ.get("GITHUB_WORKFLOW_SHA") == os.environ["GITHUB_SHA"] and
            os.environ.get("GITHUB_WORKFLOW_REF") == REPOSITORY +
            "/" + WORKFLOW_PATH + "@refs/heads/main" and
            os.environ.get("GITHUB_JOB") == "verify" and
            os.environ.get("GITHUB_REF") == "refs/heads/main",
            "Wrong authenticated publishing account or workflow context")
    owner = activation["owner_authorization"]
    require(isinstance(owner, dict) and owner["kind"] ==
            "AUTHENTICATED_GITHUB_WRITER_ONE_FRESH_REMAINING_SCOPE" and
            owner["writer"] == {"login": "sodium-qed", "id": 128518157},
            "Missing explicit repository publishing authority")
    now = int(time.time() * 1000)
    require(type(owner["issued_at_ms"]) is int and type(owner["expires_at_ms"]) is int and
            owner["issued_at_ms"] <= now + 60000 and
            750000 <= owner["expires_at_ms"] - owner["issued_at_ms"] <= 3600000 and
            now + 750000 < owner["expires_at_ms"],
            "Authorization is stale or cannot cover the bounded runner")
    claim_paths = SMALL_Q_SELECTION["source_claim_paths"]
    act_path = PACKET + "/activations/" + ACTIVATION_KEY + ".json"
    require(owner["claim_paths"] == claim_paths and "claim_pin" not in owner and
            len(claim_paths) == len(set(claim_paths)) == len(TARGETS) == 1 and
            claim_paths == ["research/checkpoints/owner-native-verification/claims/" +
                            target["source_pin"][1] + ".json" for target in TARGETS] and
            SMALL_Q_SELECTION["fresh_source_claim_count"] == 1 and
            all(target["source_pin"][1] not in
                {old["source_pin"][1] for old in
                 [*ORIGINAL_TARGETS, *PASSED_TARGETS, *FAILED_PURE_TARGETS, *ORIGINAL_RECOVERY_TARGETS,
                  *ORIGINAL_TERMINAL_TARGETS]}
                for target in TARGETS) and
            all(path not in {record["path"] for record in SMALL_Q_SELECTION["closed_records"]}
                for path in claim_paths),
            "Wrong fresh source key or reuse of an original consumed source or continuation")
    event_path = Path(os.environ["GITHUB_EVENT_PATH"])
    require(event_path.is_file() and event_path.stat().st_size <= 8 * CHUNK,
            "Missing bounded actual push event")
    event_raw = event_path.read_bytes()
    event = unique_json(event_raw)
    head = os.environ["GITHUB_SHA"]
    prep = activation["approved_preparation_commit"]
    require(event["ref"] == "refs/heads/main" and event["before"] == prep and
            event["after"] == head and event["forced"] is False and
            event["deleted"] is False and event["created"] is False,
            "Actual push does not extend the reviewed preparation")
    require(event["repository"]["full_name"] == REPOSITORY and
            event["repository"]["id"] == 1417407400 and
            event["sender"]["login"] == "sodium-qed" and event["sender"]["id"] == 128518157,
            "Actual push sender or repository mismatch")
    commits = event["commits"]
    require(len(commits) == 1 and commits[0]["id"] == head and
            event["head_commit"]["id"] == head, "Activation push must contain one exact commit")
    requests = []
    permitted_absences = set()
    authority_deadline = time.monotonic() + 80
    def fetch_authority(url, maximum, absent=False):
        api_read = url.startswith("https://api.github.com/repos/" + REPOSITORY + "/")
        require(api_read, "Authority read escaped the authenticated repository API")
        require(not absent or url in permitted_absences,
                "Absence read lacks the positively verified added-path and parent identity")
        headers = {"User-Agent": "p196-owner-native-verification",
                   "Accept": "application/vnd.github+json"}
        token = os.environ.get("P196_AUTHORITY_TOKEN")
        require(isinstance(token, str) and bool(token),
                "Read-only GitHub authority token is unavailable")
        headers["Authorization"] = "Bearer " + token
        headers["X-GitHub-Api-Version"] = "2022-11-28"
        class NoAuthorityRedirect(urllib.request.HTTPRedirectHandler):
            def redirect_request(self, request, response, code, message, response_headers, newurl):
                return None
        opener = urllib.request.build_opener(NoAuthorityRedirect())
        for attempt in range(3):
            remaining = authority_deadline - time.monotonic()
            require(remaining > 0 and int(time.time() * 1000) < owner["expires_at_ms"],
                    "Bounded authority-read deadline exceeded")
            request = urllib.request.Request(url, headers=headers, method="GET")
            try:
                with opener.open(request, timeout=min(20, remaining)) as response:
                    require(response.status == 200 and not response.headers.get("Link"),
                            "Unexpected or paginated authority response")
                    raw = response.read(maximum + 1)
                require(len(raw) <= maximum and time.monotonic() < authority_deadline,
                        "Authority response exceeds byte or time bound")
                requests.append({"url": url, "status": 200, "bytes": len(raw),
                                 "sha256": sha_bytes(raw), "attempt": attempt + 1,
                                 "authenticated_api_read": api_read})
                return raw
            except urllib.error.HTTPError as error:
                code = error.code
                if absent and code == 404:
                    error.close()
                    requests.append({"url": url, "status": 404, "required_absence": True,
                                     "attempt": attempt + 1, "authenticated_api_read": True,
                                     "basis": "EXACT_ADDED_CLAIM_IN_VERIFIED_SOLE_PARENT_COMMIT"})
                    return None
                retry_after = error.headers.get("Retry-After")
                remaining_header = error.headers.get("X-RateLimit-Remaining")
                reset_header = error.headers.get("X-RateLimit-Reset")
                rate_message = ""
                if code == 403 and retry_after is None and remaining_header != "0":
                    rate_message = error.read(4097)[:4096].decode("utf-8", errors="replace").lower()
                error.close()
                rate_limited = code == 429 or (code == 403 and
                    (retry_after is not None or remaining_header == "0" or
                     "rate limit" in rate_message or "secondary rate" in rate_message))
                requests.append({"url": url, "status": code, "attempt": attempt + 1,
                                 "authenticated_api_read": api_read,
                                 "rate_limited": rate_limited})
                require(rate_limited and attempt < 2,
                        "Authority HTTP read failed closed: " + str(code))
                delay = 0.0
                directed_wait = False
                if retry_after is not None:
                    value = retry_after.strip()
                    if re.fullmatch(r"[0-9]+", value):
                        delay = float(int(value))
                    else:
                        parsed = email.utils.parsedate_to_datetime(value)
                        require(parsed.tzinfo is not None, "Retry-After date lacks timezone")
                        delay = max(0.0, parsed.timestamp() - time.time())
                    directed_wait = True
                if remaining_header == "0":
                    require(isinstance(reset_header, str) and
                            re.fullmatch(r"[0-9]+", reset_header.strip()),
                            "Primary authority rate limit lacks an exact reset")
                    delay = max(delay, int(reset_header.strip()) - time.time())
                    directed_wait = True
                if not directed_wait:
                    delay = 60.0 * (2 ** attempt)
                delay = max(1.0, delay)
                remaining = authority_deadline - time.monotonic()
                require(delay + 1.0 < remaining and
                        int((time.time() + delay) * 1000) < owner["expires_at_ms"],
                        "Required authority rate-limit wait exceeds the original deadline")
                requests[-1]["wait_seconds"] = delay
                until = time.monotonic() + delay
                while time.monotonic() < until:
                    require(time.monotonic() < authority_deadline and
                            int(time.time() * 1000) < owner["expires_at_ms"],
                            "Authority expired during rate-limit wait")
                    time.sleep(min(1.0, max(0.0, until - time.monotonic())))
        raise VerificationError("Bounded authority retries exhausted")
    api = "https://api.github.com/repos/" + REPOSITORY
    commit_raw = fetch_authority(api + "/commits/" + head + "?per_page=100", CHUNK)
    commit = unique_json(commit_raw)
    require(commit["sha"] == head and len(commit["parents"]) == 1 and
            commit["parents"][0]["sha"] == prep, "Actual commit has the wrong preparation parent")
    files = commit["files"]
    require(len(files) == 2 and {row["filename"] for row in files} == {act_path, *claim_paths} and
            all(row["status"] == "added" and "previous_filename" not in row for row in files),
            "Commit API must show exactly activation and one fresh source claim")
    current_tree_blobs = {row["filename"]: row["sha"] for row in files}
    require(all(isinstance(sha, str) and re.fullmatch(r"[0-9a-f]{40}", sha)
                for sha in current_tree_blobs.values()), "Current added-path blob identity is missing")
    permitted_absences.update(repository_contents_url(prep, path) for path in claim_paths)
    activation_raw = (script_path.parent / "ACTIVATION.json").read_bytes()
    require(git_blob_sha1(activation_raw) == current_tree_blobs[act_path],
            "Actual activation bytes differ from the authenticated commit tree")
    require(activation["fresh_scope"] == FRESH_SCOPE and
            activation["fresh_terminal_selection"] == SMALL_Q_SELECTION and
            SMALL_Q_SELECTION["status"] == "BOUND_ONE_FRESH_MATHEMATICAL_SOURCE_WITHIN_ORIGINAL_REMAINING_SCOPE" and
            SMALL_Q_SELECTION["native_selection_allowed"] is True and
            SMALL_Q_SELECTION["measured_cumulative_charge_ns"] == CARRIED_PRIOR_CHARGE_NS and
            SMALL_Q_SELECTION["original_scope_cap_ns"] == FRESH_SCOPE["cap_ns"] == RUNNER_BUDGET_NS and
            SMALL_Q_SELECTION["selected_target_order"] == [target["module"] for target in TARGETS] and
            SMALL_Q_SELECTION["fresh_source_claim_count"] == 1 and
            SMALL_Q_SELECTION["rank66_selected_again"] is False and
            SMALL_Q_SELECTION["identity_selected_again"] is False and
            SMALL_Q_SELECTION["latest_attempt"] == LATEST_NATIVE and
            RANK66_UNRUN["maximum_rank66_continuations"] == 1 and
            PRETARGET_FAILURE["maximum_pre_target_recoveries"] == 1 and
            SMALL_Q_SELECTION["new_allocation_ns"] == 0 and
            SMALL_Q_SELECTION["source_claim_reuse"] is False and
            SMALL_Q_SELECTION["refund"] is False and SMALL_Q_SELECTION["reset"] is False and
            REPAIR_TWO_UNRUN["maximum_two_target_continuations"] == 1 and
            ALL_THREE_UNRUN["maximum_joint_continuations"] == 1 and
            FRESH_SCOPE["prior_scope_reset"] is False and FRESH_SCOPE["prior_scope_refund_ns"] == 0 and
            FRESH_SCOPE["prior_scope_budget_transfer_ns"] == 0,
            "Unbound remaining source selection or changed cumulative scope")
    original_records = [ALL_THREE_UNRUN["original_activation"],
                        *ALL_THREE_UNRUN["original_source_claims"],
                        REPAIR_TWO_UNRUN["original_activation"],
                        REPAIR_TWO_UNRUN["original_continuation_claim"],
                        *SMALL_Q_SELECTION["most_recent_success"]["original_records"],
                        *RANK66_UNRUN["original_records"],
                        *PRETARGET_FAILURE["original_records"],
                        *LATEST_NATIVE["original_records"],
                        *CLOSED_TERMINAL["original_records"]]
    require(len(original_records) == len({record["path"] for record in original_records}) == 19 and
            all(record["commit"] == ALL_THREE_UNRUN["original_head"] for record in original_records[:4]) and
            all(record["commit"] == REPAIR_TWO_UNRUN["original_head"] for record in original_records[4:6]) and
            all(record["commit"] == SMALL_Q_SELECTION["most_recent_success"]["head"]
                for record in original_records[6:9]) and
            all(record["commit"] == RANK66_UNRUN["original_head"]
                for record in original_records[9:12]) and
            all(record["commit"] == PRETARGET_FAILURE["original_head"]
                for record in original_records[12:15]) and
            all(record["commit"] == LATEST_NATIVE["head"] for record in original_records[15:17]) and
            all(record["commit"] == CLOSED_TERMINAL["head"] for record in original_records[17:19]) and
            original_records == SMALL_Q_SELECTION["closed_records"] and
            all(path not in {record["path"] for record in original_records} for path in claim_paths),
            "Original consumed-record set or creation heads changed")
    original_raws = []
    for record in original_records:
        original_raw = fetch_repository_contents(fetch_authority, record["commit"], record["path"], 65536,
                                                expected=record["pin"])
        current_raw = fetch_repository_contents(fetch_authority, prep, record["path"], 65536,
                                               expected=record["pin"])
        require(original_raw == current_raw, "An original consumed record changed at current preparation")
        history = unique_json(fetch_authority(api + "/commits?sha=" + head +
                                             "&path=" + record["path"] + "&per_page=2", 2 * CHUNK))
        require(isinstance(history, list) and len(history) == 1 and
                history[0]["sha"] == record["commit"],
                "Original consumption history was deleted, recreated, or changed")
        original_raws.append(original_raw)
    for evidence in (ALL_THREE_UNRUN, REPAIR_TWO_UNRUN):
        old_run = unique_json(fetch_authority(api + "/actions/runs/" +
                                            str(evidence["original_run"]), CHUNK))
        old_job = unique_json(fetch_authority(api + "/actions/jobs/" +
                                            str(evidence["original_job"]), CHUNK))
        require(old_run["id"] == evidence["original_run"] and
                old_run["head_sha"] == evidence["original_head"] and
                old_run["run_attempt"] == 1 and old_run["status"] == "completed" and
                old_run["conclusion"] == "failure" and old_run["event"] == "push" and
                old_run["repository"]["full_name"] == REPOSITORY and
                old_run["repository"]["id"] == 1417407400 and
                old_job["id"] == evidence["original_job"] and
                old_job["run_id"] == evidence["original_run"] and
                old_job["head_sha"] == evidence["original_head"] and
                old_job["status"] == "completed" and old_job["conclusion"] == "failure",
                "An original attempt is not its exact completed failed run and job")
    recovered_raws = []
    for role in ("original_public_result", "original_state", "recovery_result"):
        record = ALL_THREE_UNRUN[role]
        recovered_raws.append(fetch_repository_contents(fetch_authority, record["commit"], record["path"],
                                                        record["pin"]["bytes"], expected=record["pin"]))
    original_observation = validate_original_all_three_unrun(
        *recovered_raws, original_raws[0], original_raws[1:4])
    latest_raws = []
    for role in ("original_public_result", "original_state", "recovery_result",
                 "compile_receipt", "compile_stderr"):
        record = REPAIR_TWO_UNRUN[role]
        latest_raws.append(fetch_repository_contents(fetch_authority, record["commit"], record["path"],
                                                     record["pin"]["bytes"], expected=record["pin"]))
    latest_observation = validate_rank_compile_failure_and_two_unrun(
        *latest_raws, original_raws[4], original_raws[5])
    completed_evidence = SMALL_Q_SELECTION["most_recent_success"]
    completed_run = unique_json(fetch_authority(api + "/actions/runs/" +
                                               str(completed_evidence["run"]), CHUNK))
    completed_job = unique_json(fetch_authority(api + "/actions/jobs/" +
                                               str(completed_evidence["job"]), CHUNK))
    require(completed_run["id"] == completed_evidence["run"] and
            completed_run["head_sha"] == completed_evidence["head"] and
            completed_run["run_attempt"] == 1 and completed_run["status"] == "completed" and
            completed_run["conclusion"] == "success" and completed_run["event"] == "push" and
            completed_run["repository"]["full_name"] == REPOSITORY and
            completed_run["repository"]["id"] == 1417407400 and
            completed_job["id"] == completed_evidence["job"] and
            completed_job["run_id"] == completed_evidence["run"] and
            completed_job["head_sha"] == completed_evidence["head"] and
            completed_job["status"] == "completed" and completed_job["conclusion"] == "success",
            "Original completed pass run and job identity changed")
    completed_raws = []
    for role in ("public_summary", "charge_authority"):
        record = completed_evidence["original_roles"][role]
        completed_raws.append(fetch_repository_contents(fetch_authority, record["commit"], record["path"],
                                                        record["pin"]["bytes"], expected=record["pin"]))
    completed_observation = validate_completed_original_attempt(
        *completed_raws, original_raws[6], original_raws[7:9])
    failed_run = unique_json(fetch_authority(api + "/actions/runs/" +
                                           str(RANK66_UNRUN["original_run"]), CHUNK))
    failed_job = unique_json(fetch_authority(api + "/actions/jobs/" +
                                           str(RANK66_UNRUN["original_job"]), CHUNK))
    require(failed_run["id"] == RANK66_UNRUN["original_run"] and
            failed_run["head_sha"] == RANK66_UNRUN["original_head"] and
            failed_run["run_attempt"] == 1 and failed_run["status"] == "completed" and
            failed_run["conclusion"] == "failure" and failed_run["event"] == "push" and
            failed_run["repository"]["full_name"] == REPOSITORY and
            failed_run["repository"]["id"] == 1417407400 and
            failed_job["id"] == RANK66_UNRUN["original_job"] and
            failed_job["run_id"] == RANK66_UNRUN["original_run"] and
            failed_job["head_sha"] == RANK66_UNRUN["original_head"] and
            failed_job["status"] == "completed" and failed_job["conclusion"] == "failure",
            "Original533072 is not its exact closed failed run and job")
    unrun_raws = []
    for role in ("result", "state", "custody", "member_index", "audit_receipt"):
        record = RANK66_UNRUN["original_roles"][role]
        unrun_raws.append(fetch_repository_contents(fetch_authority, record["commit"], record["path"],
                                                    record["pin"]["bytes"], expected=record["pin"]))
    unrun_observation = validate_original_rank66_unrun(
        *unrun_raws, original_raws[9], original_raws[10:12])
    pretarget_run = unique_json(fetch_authority(api + "/actions/runs/" +
                                               str(PRETARGET_FAILURE["original_run"]), CHUNK))
    pretarget_job = unique_json(fetch_authority(api + "/actions/jobs/" +
                                               str(PRETARGET_FAILURE["original_job"]), CHUNK))
    require(pretarget_run["id"] == PRETARGET_FAILURE["original_run"] and
            pretarget_run["head_sha"] == PRETARGET_FAILURE["original_head"] and
            pretarget_run["run_attempt"] == 1 and pretarget_run["status"] == "completed" and
            pretarget_run["conclusion"] == "failure" and pretarget_run["event"] == "push" and
            pretarget_run["repository"]["full_name"] == REPOSITORY and
            pretarget_run["repository"]["id"] == 1417407400 and
            pretarget_run["workflow_id"] == PRETARGET_FAILURE["original_workflow_id"] and
            pretarget_job["id"] == PRETARGET_FAILURE["original_job"] and
            pretarget_job["run_id"] == PRETARGET_FAILURE["original_run"] and
            pretarget_job["head_sha"] == PRETARGET_FAILURE["original_head"] and
            pretarget_job["status"] == "completed" and pretarget_job["conclusion"] == "failure",
            "Original533229 is not the exact completed pre-target failed run and job")
    pretarget_raws = []
    for role in ("result", "engine_stderr", "member_index", "custody"):
        record = PRETARGET_FAILURE["original_roles"][role]
        pretarget_raws.append(fetch_repository_contents(fetch_authority, record["commit"], record["path"],
                                                        record["pin"]["bytes"], expected=record["pin"]))
    pretarget_observation = validate_original533229_pre_target_failure(
        *pretarget_raws, original_raws[12], original_raws[13:15],
        (script_path.parent / "ORIGINAL_FAILED_MANIFEST.json").read_bytes(),
        (script_path.parent / "run_exact.py").read_bytes())
    accounting_raw = (script_path.parent / "PRIOR_SCHEMA_ACCOUNTING.json").read_bytes()
    require(pin_bytes(accounting_raw) == FIXED_INPUTS["PRIOR_SCHEMA_ACCOUNTING.json"],
            "Prepared original accounting projection changed")
    pretarget_observation["prior_native_accounting_pin"] = pin_bytes(accounting_raw)
    latest_run = unique_json(fetch_authority(api + "/actions/runs/" + str(LATEST_NATIVE["run"]), CHUNK))
    latest_job = unique_json(fetch_authority(api + "/actions/jobs/" + str(LATEST_NATIVE["job"]), CHUNK))
    require(latest_run["id"] == LATEST_NATIVE["run"] and
            latest_run["head_sha"] == LATEST_NATIVE["head"] and latest_run["run_attempt"] == 1 and
            latest_run["status"] == "completed" and latest_run["conclusion"] == "failure" and
            latest_run["event"] == "push" and latest_run["workflow_id"] == LATEST_NATIVE["workflow_id"] and
            latest_run["repository"]["full_name"] == REPOSITORY and
            latest_run["repository"]["id"] == 1417407400 and
            latest_job["id"] == LATEST_NATIVE["job"] and latest_job["run_id"] == LATEST_NATIVE["run"] and
            latest_job["head_sha"] == LATEST_NATIVE["head"] and latest_job["status"] == "completed" and
            latest_job["conclusion"] == "failure",
            "Original533347 is not its exact closed native attempt")
    closed_raws = []
    for role in ("result", "state"):
        record = LATEST_NATIVE["original_roles"][role]
        closed_raws.append(fetch_repository_contents(fetch_authority, record["commit"], record["path"],
                                                      record["pin"]["bytes"], expected=record["pin"]))
    closed_observation = validate_original533347_closed_attempt(
        *closed_raws, original_raws[15], original_raws[16])
    terminal_run = unique_json(fetch_authority(api + "/actions/runs/" + str(CLOSED_TERMINAL["run"]), CHUNK))
    terminal_job = unique_json(fetch_authority(api + "/actions/jobs/" + str(CLOSED_TERMINAL["job"]), CHUNK))
    require(terminal_run["id"] == CLOSED_TERMINAL["run"] and
            terminal_run["head_sha"] == CLOSED_TERMINAL["head"] and terminal_run["run_attempt"] == 1 and
            terminal_run["status"] == "completed" and terminal_run["conclusion"] == "success" and
            terminal_run["event"] == "push" and
            terminal_run["repository"]["full_name"] == REPOSITORY and
            terminal_run["repository"]["id"] == 1417407400 and
            terminal_job["id"] == CLOSED_TERMINAL["job"] and terminal_job["run_id"] == CLOSED_TERMINAL["run"] and
            terminal_job["head_sha"] == CLOSED_TERMINAL["head"] and terminal_job["status"] == "completed" and
            terminal_job["conclusion"] == "success",
            "Original533499 is not its exact closed successful native run and job")
    terminal_raws = []
    for role in ("result","state","acceptance"):
        record = CLOSED_TERMINAL["original_roles"][role]
        terminal_raws.append(fetch_repository_contents(fetch_authority, record["commit"], record["path"],
                                                        record["pin"]["bytes"], expected=record["pin"]))
    terminal_observation = validate_original533499_closed_attempt(
        *terminal_raws, original_raws[17], original_raws[18])
    verified_claims = []
    expected_claims = expected_current_claims(activation, prep, owner, activation_raw)
    require([row["path"] for row in expected_claims] == claim_paths,
            "Complete current claim construction changed its exact paths")
    for expected in expected_claims:
        claim_path = expected["path"]
        claim_raw = fetch_repository_contents(fetch_authority, head, claim_path, 65536)
        require(git_blob_sha1(claim_raw) == current_tree_blobs[claim_path],
                "Actual claim bytes differ from the authenticated commit tree")
        require(fetch_repository_contents(fetch_authority, prep, claim_path, 65536, absent=True) is None,
                "A selected fresh source or distinct continuation record was already consumed")
        history = unique_json(fetch_authority(api + "/commits?sha=" + head +
                                             "&path=" + claim_path + "&per_page=2", 2 * CHUNK))
        require(isinstance(history, list) and len(history) == 1 and history[0]["sha"] == head,
                "Current claim history contains an earlier attempt or deletion/recreation")
        claim = unique_json(claim_raw)
        require(claim == expected["claim"],
                "Complete final claim differs from its exact consumed body or status")
        verified_claims.append({"path": claim_path, "claim": claim, "bytes": len(claim_raw),
                                "sha256": sha_bytes(claim_raw)})
    require(activation["legacy_preflight"]["same_source_active_runs"] == [] and
            activation["legacy_preflight"]["same_source_admission_observed"] is False and
            activation["legacy_preflight"]["manager_consumed_dispatch_reused"] is False and
            activation["legacy_preflight"]["original_source_seven_dispatch_reused"] is False and
            activation["legacy_preflight"]["current_manager_coordination"],
            "Missing explicit current nonduplicate intake qualification")
    exact_write(script_path.parent / "OWNER_AUTHORITY.json",
                (json.dumps({"status": "PASS_ACTUAL_OWNER_PUSH_ONE_FRESH_REMAINING_SCOPE",
                             "fresh_scope": FRESH_SCOPE, "original_unrun": original_observation,
                             "latest_failure": latest_observation,
                             "completed_original_pass": completed_observation,
                             "original_rank66_unrun": unrun_observation,
                             "original533229_pre_target_failure": pretarget_observation,
                             "original533347_closed_attempt": closed_observation,
                             "original533499_closed_attempt": terminal_observation,
                             "remaining_scope_selection": SMALL_Q_SELECTION,
                             "prior_attempt_charge_ns": CARRIED_PRIOR_CHARGE_NS,
                             "closed_prior_scope_pin": FIXED_INPUTS["CLOSED_PRIOR_SCOPE.json"],
                             "actual_head": head, "preparation": prep,
                             "event_bytes": len(event_raw), "event_sha256": sha_bytes(event_raw),
                             "claims": verified_claims, "requests": requests,
                             "checked_unix_ns": time.time_ns()}, indent=2) + "\n").encode())


def validate_activation(activation, script_path):
    require(activation["schema"] == "p196-finite-post-terminal-two-column-native-activation-v1" and
            activation["enabled"] is True and activation["status"] ==
            "OWNER_APPROVED_ONE_FRESH_MATHEMATICAL_LEAF", "Activation is disabled")
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "Wrong repository")
    require(os.environ.get("GITHUB_REF_NAME") == BRANCH == activation["expected_branch"],
            "Wrong existing custody branch")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push", "Only the reviewed push route is allowed")
    require(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Automatic reruns are not authorized")
    require(re.fullmatch(r"[0-9a-f]{40}", os.environ["GITHUB_SHA"]), "No actual commit identity")
    require(activation["activation_id"] == ACTIVATION_KEY and
            re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]{7,100}", activation["activation_id"]),
            "Invalid unique activation identifier")
    require(re.fullmatch(r"[0-9a-f]{40}", activation["approved_preparation_commit"]),
            "Missing already-existing reviewed preparation commit")
    require(activation["approved_runner_sha256"] == fingerprint(script_path)["sha256"],
            "Current runner is not the approved runner")
    require(activation["target_order"] == [row["module"] for row in TARGETS] and
            activation["maximum_new_targets"] == 1, "Broadened native scope")
    require(activation["physical_custody_sha256"] == PHYSICAL_CUSTODY[1] and
            activation["standard_pins_sha256"] == STANDARD_PINS[1],
            "Wrong accepted-provider or runtime pins")
    require(activation["limits"] == LIMITS and activation["runner_budget_seconds"] == 750,
            "Resource envelope differs from approved proposal")
    require(activation["provider_restoration"] == {
        "mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 1,
        "provider_compile_count": 0, "provider_replay_count": 0,
        "new_provider_mathematical_credit": 0}, "Provider rebuilding or replay was requested")
    for key in ("closed_manifest_pin", "current_control_review_pin", "imported_audit_review_pin"):
        pin = activation[key]
        require(isinstance(pin, list) and len(pin) == 2 and
                isinstance(pin[0], int) and not isinstance(pin[0], bool) and 0 < pin[0] <= 2 * CHUNK and
                isinstance(pin[1], str) and re.fullmatch(r"[0-9a-f]{64}", pin[1]),
                "Missing complete current closure or control-review binding")
    require(tuple(activation["imported_audit_review_pin"]) == IMPORTED_AUDIT_REVIEW_PIN,
            "Focused imported audit review differs")
    require(activation.get("fresh_scope") == FRESH_SCOPE and
            FRESH_SCOPE["scope_kind"] == "DISTINCT_NEW_THREE_SOURCE_RESEARCH" and
            FRESH_SCOPE["cap_ns"] == RUNNER_BUDGET_NS == 750000000000 and
            FRESH_SCOPE["target_order"] == [row["module"] for row in ORIGINAL_TARGETS] and
            FRESH_SCOPE["prior_scope_budget_transfer_ns"] == 0 and
            FRESH_SCOPE["prior_scope_refund_ns"] == 0 and FRESH_SCOPE["prior_scope_reset"] is False and
            activation.get("fresh_terminal_selection") == SMALL_Q_SELECTION and
            SMALL_Q_SELECTION["status"] == "BOUND_ONE_FRESH_MATHEMATICAL_SOURCE_WITHIN_ORIGINAL_REMAINING_SCOPE" and
            SMALL_Q_SELECTION["native_selection_allowed"] is True and
            SMALL_Q_SELECTION["selected_target_order"] == [row["module"] for row in TARGETS] and
            SMALL_Q_SELECTION["measured_cumulative_charge_ns"] == CARRIED_PRIOR_CHARGE_NS == 587295194697 and
            SMALL_Q_SELECTION["original_scope_cap_ns"] == RUNNER_BUDGET_NS and
            SMALL_Q_SELECTION["arithmetic_remaining_ns"] == RUNNER_BUDGET_NS-CARRIED_PRIOR_CHARGE_NS == 162704805303 and
            SMALL_Q_SELECTION["sampled_previous_remaining_ns"] == 162704774387 and
            SMALL_Q_SELECTION["fresh_source_claim_count"] == 1 and
            SMALL_Q_SELECTION["total_consumed_records_preserved"] == 19 and
            SMALL_Q_SELECTION["latest_attempt"] == LATEST_NATIVE and
            SMALL_Q_SELECTION["latest_accepted_leaf"] == CLOSED_TERMINAL and
            SMALL_Q_SELECTION["accepted243_selected_again"] is False and
            SMALL_Q_SELECTION["rank66_selected_again"] is False and
            SMALL_Q_SELECTION["identity_selected_again"] is False and
            SMALL_Q_SELECTION["new_allocation_ns"] == 0 and
            SMALL_Q_SELECTION["refund"] is False and SMALL_Q_SELECTION["reset"] is False and
            SMALL_Q_SELECTION["source_claim_reuse"] is False and
            SMALL_Q_SELECTION["automatic_retry"] is False and
            ALL_THREE_UNRUN["prior_attempt_charge_ns"] == INITIAL_ATTEMPT_CHARGE_NS and
            all(key not in activation for key in (
                "rank_repair_two_unrun", "all_three_unrun_continuation", "prior_attempt_accounting",
                "minimal_unrun_continuation", "rank66_unrun_continuation",
                "pretarget_schema_failure", "two_rank_remaining_scope")),
            "Fresh leaf borrowed, reset, or failed to bind the existing remaining scope")
    validate_owner_authorization(activation, script_path)
    dedup = activation["deduplication"]
    require(dedup["selected_target_scope_checked"] is True and
            dedup["no_other_selected_target_launch_active"] is True and
            dedup["no_observed_selected_target_acceptance"] is True and
            dedup["old70705_unknown_not_reinterpreted"] is True,
            "Current native ownership or interrupted history has not been preserved")
    prior = activation["prior_accounting"]
    require(isinstance(prior, dict) and prior["prior_consumed_seconds"] is None and
            prior["all_column50_seconds"] is None and
            prior["old70705_status"] == "INTERRUPTED_UNKNOWN" and
            prior["unknown_historical_remainder"] == "UNQUANTIFIED",
            "Historical unknown cost was replaced by an exact total")
    known = prior["all_column50_known_lower_bound_seconds"]
    require(isinstance(known, str) and re.fullmatch(r"[0-9]+(?:\.[0-9]+)?", known) and
            Decimal(known).is_finite(), "Missing current known lower bound")
    require(isinstance(prior.get("historical_evidence"), list) and prior["historical_evidence"],
            "Missing retained historical receipt locators")


def remaining_ns(started):
    return RUNNER_BUDGET_NS-CARRIED_PRIOR_CHARGE_NS-(time.monotonic_ns()-started)


def stop_engine_group(process):
    if process is None:
        return {"started": False, "signals": []}
    signals = []
    try:
        os.killpg(process.pid, signal.SIGTERM)
        signals.append("SIGTERM")
    except ProcessLookupError:
        pass
    try:
        process.wait(timeout=2)
    except subprocess.TimeoutExpired:
        pass
    try:
        os.killpg(process.pid, signal.SIGKILL)
        signals.append("SIGKILL")
    except ProcessLookupError:
        pass
    try:
        process.wait(timeout=2)
    except subprocess.TimeoutExpired:
        raise VerificationError("Engine process group did not terminate")
    return {"started": True, "pid": process.pid, "signals": signals, "returncode": process.returncode}

def validate_prepared_inputs(control, activation):
    actual = {}
    for filename, expected in FIXED_INPUTS.items():
        path = control / filename
        require(path.is_file() and not path.is_symlink(), "Missing exact prepared file: " + filename)
        raw = path.read_bytes()
        require(pin_bytes(raw) == expected, "Prepared file pin changed: " + filename)
        actual[filename] = expected
    require(activation["closed_manifest_pin"] == [MANIFEST_PIN["bytes"], MANIFEST_PIN["sha256"]] and
            activation["engine_pin"] == ENGINE_PIN and activation["input_transport_plan_pin"] == PLAN_PIN and
            activation["prepared_inputs"] == FIXED_INPUTS,
            "Activation does not bind every exact engine/data input")
    review_raw = (control / "CURRENT_CONTROL_REVIEW.json").read_bytes()
    require([len(review_raw), sha_bytes(review_raw)] == activation["current_control_review_pin"],
            "Whole current control review differs")
    review = unique_json(review_raw)
    require(review["schema"] == "p196-finite-post-terminal-two-column-control-review-v1" and
            review["result"] == "PASS" and review["runner_pin"] == pin_bytes((control / "HOSTED_RUNNER.py").read_bytes()) and
            review["engine_pin"] == ENGINE_PIN and review["manifest_pin"] == MANIFEST_PIN and
            review["plan_pin"] == PLAN_PIN and review["prepared_inputs"] == FIXED_INPUTS and
            review["source_audit_review_pin"] == FIXED_INPUTS["SOURCE_AUDIT_REVIEW.json"] and
            review["fresh_scope_pin"] == FIXED_INPUTS["FRESH_SCOPE.json"] and
            review["closed_prior_scope_pin"] == FIXED_INPUTS["CLOSED_PRIOR_SCOPE.json"] and
            review["original_unrun_evidence_pin"] == FIXED_INPUTS["ALL_THREE_UNRUN_CONTINUATION.json"] and
            review["repair_two_unrun_evidence_pin"] == FIXED_INPUTS["RANK_REPAIR_TWO_UNRUN.json"] and
            review["fresh_terminal_selection_pin"] == FIXED_INPUTS["FRESH_TERMINAL_SELECTION.json"] and
            review["prior_native_accounting_pin"] == FIXED_INPUTS["PRIOR_NATIVE_ACCOUNTING.json"] and
            review["prior_terminal_accounting_pin"] == FIXED_INPUTS["PRIOR_TERMINAL_ACCOUNTING.json"] and
            review["previous_terminal_selection_pin"] == FIXED_INPUTS["PREVIOUS_TERMINAL_SELECTION.json"] and
            review["prior_attempt_charge_ns"] == CARRIED_PRIOR_CHARGE_NS and
            review["rank66_unrun_evidence_pin"] == FIXED_INPUTS["RANK66_UNRUN_CONTINUATION.json"] and
            review["previous_pure_pair_selection_pin"] == FIXED_INPUTS["PREVIOUS_PURE_PAIR_SELECTION.json"] and
            review["pretarget_schema_failure_pin"] == FIXED_INPUTS["PRETARGET_SCHEMA_FAILURE.json"] and
            review["previous_rank66_selection_pin"] == FIXED_INPUTS["PREVIOUS_RANK66_SELECTION.json"] and
            review["original_failed_manifest_pin"] == FIXED_INPUTS["ORIGINAL_FAILED_MANIFEST.json"] and
            review["previous_schema_recovery_selection_pin"] == FIXED_INPUTS["PREVIOUS_SCHEMA_RECOVERY_SELECTION.json"] and
            review["prior_schema_accounting_pin"] == FIXED_INPUTS["PRIOR_SCHEMA_ACCOUNTING.json"] and
            review["native_authorization"] is False,
            "Incomplete distinct control review or substituted scope")
    workflow_raw = (control / "WORKFLOW.yml").read_bytes()
    require(sha_bytes(workflow_raw) == activation["approved_workflow_sha256"] and
            review["workflow_pin"] == pin_bytes(workflow_raw),
            "Actual workflow differs from whole current control review")
    manifest = unique_json((control / "MANIFEST.json").read_bytes())
    require(manifest["schema"] == "p196-root95-ci-native-input-v1" and
            manifest["execution_kind"] == "GITHUB_ACTIONS_EXACT_RUNTIME" and
            1 <= len(manifest["targets"]) <= 2 and
            [t["module"] for t in manifest["targets"]] == [t["module"] for t in TARGETS] and
            len(manifest["providers"]) == 1 and manifest["branch"] == "main" and
            manifest["execution_controller"] == ENGINE_PIN and manifest["limits"] == LIMITS and
            manifest["accepted_provider_builds"] == manifest["accepted_provider_replays"] == 0,
            "Manifest scope or original limits changed")
    custody = unique_json((control / "ACCEPTED_PROVIDER_IDENTITIES.json").read_bytes())
    require(custody["providers"] == manifest["providers"], "Literal original provider rows changed")
    require(unique_json((control / "FRESH_SCOPE.json").read_bytes()) == FRESH_SCOPE,
            "Fresh budget scope differs from the immutable controller constant")
    require(unique_json((control / "ALL_THREE_UNRUN_CONTINUATION.json").read_bytes()) == ALL_THREE_UNRUN,
            "Original all-three UNRUN evidence differs from the immutable control")
    require(unique_json((control / "RANK_REPAIR_TWO_UNRUN.json").read_bytes()) == REPAIR_TWO_UNRUN,
            "Current failed-rank and two-UNRUN evidence differs from the immutable control")
    require(unique_json((control / "FRESH_TERMINAL_SELECTION.json").read_bytes()) == SMALL_Q_SELECTION,
            "Remaining original scope selection differs from the immutable controller")
    require(unique_json((control / "PREVIOUS_PURE_PAIR_SELECTION.json").read_bytes()) == FAILED_PURE_SELECTION and
            unique_json((control / "RANK66_UNRUN_CONTINUATION.json").read_bytes()) == RANK66_UNRUN,
            "Original pair selection or exact current unrun evidence changed")
    require(unique_json((control / "PRETARGET_SCHEMA_FAILURE.json").read_bytes()) == PRETARGET_FAILURE and
            unique_json((control / "PREVIOUS_RANK66_SELECTION.json").read_bytes()) == ORIGINAL_RANK66_SELECTION and
            pin_bytes((control / "ORIGINAL_FAILED_MANIFEST.json").read_bytes()) ==
                PRETARGET_FAILURE["original_manifest"] and
            [t["module"] for t in unique_json((control / "ORIGINAL_FAILED_MANIFEST.json").read_bytes())["targets"]] == [t["module"] for t in ORIGINAL_RECOVERY_TARGETS] and
            unique_json((control / "ORIGINAL_FAILED_MANIFEST.json").read_bytes())["providers"] ==
                unique_json((control / "ORIGINAL_FIVE_PROVIDER_IDENTITIES.json").read_bytes())["providers"] and
            unique_json((control / "PREVIOUS_SCHEMA_RECOVERY_SELECTION.json").read_bytes()) == ORIGINAL_RECOVERY_SELECTION,
            "Exact pre-target failure, previous consumed selection, sources, or provider identities changed")
    prior_passed = unique_json((control / "PRIOR_PASSED_ACCOUNTING.json").read_bytes())
    require(prior_passed["schema"] == "p196-original532876-published-charge-only-v1" and
            prior_passed["current_runner_charge_ns"] == 265796417214 and
            prior_passed["cumulative_charge_ns"] == FAILED_PURE_PRIOR_CHARGE_NS == 407755723237 and
            prior_passed["provider_admission"] is False and prior_passed["reused_original117_objects"] == 0,
            "Historical published passed-attempt accounting was changed")
    accounting = unique_json((control / "PRIOR_RANK66_ACCOUNTING.json").read_bytes())
    require(accounting["schema"] == "p196-original533072-complete-charge-and-unrun-v1" and
            accounting["status"] == "EXACT_PRIOR_NATIVE_FAILURE_CHARGE_NO_REFUND" and
            accounting["original_roles"] == RANK66_UNRUN["original_roles"] and
            accounting["original_records"] == RANK66_UNRUN["original_records"] and
            accounting["current_runner_charge_ns"] == 36774442267 and
            accounting["prior_attempt_charge_ns"] == FAILED_PURE_PRIOR_CHARGE_NS and
            accounting["cumulative_charge_ns"] == ORIGINAL_RANK66_CARRIED_CHARGE_NS == 444530165504 and
            accounting["scope_cap_ns"] == RUNNER_BUDGET_NS and
            accounting["arithmetic_remaining_ns"] == RUNNER_BUDGET_NS-ORIGINAL_RANK66_CARRIED_CHARGE_NS == 305469834496 and
            accounting["sampled_remaining_ns"] == 305469804721 and
            accounting["rank66_status"] == "NOT_RUN" and
            accounting["original_source_claims_preserved"] is True and
            accounting["provider_admission"] is False and accounting["reused_original117_objects"] == 0 and
            accounting["refund"] is False and accounting["reset"] is False,
            "Original533072 charge or rank66 nonexecution qualification changed")
    current_accounting = unique_json((control / "PRIOR_SCHEMA_ACCOUNTING.json").read_bytes())
    require(current_accounting["schema"] == "p196-original533229-exact-entry-failure-accounting-v1" and
            current_accounting["status"] == "EXACT_PRIOR_NATIVE_FAILURE_CHARGE_NO_REFUND" and
            current_accounting["original_roles"] == PRETARGET_FAILURE["original_roles"] and
            current_accounting["original_records"] == PRETARGET_FAILURE["original_records"] and
            current_accounting["current_runner_charge_ns"] == 17718258769 and
            current_accounting["prior_attempt_charge_ns"] == ORIGINAL_RANK66_CARRIED_CHARGE_NS and
            current_accounting["cumulative_charge_ns"] == ORIGINAL_RECOVERY_CHARGE_NS == 462248424273 and
            current_accounting["scope_cap_ns"] == RUNNER_BUDGET_NS and
            current_accounting["arithmetic_remaining_ns"] ==
                RUNNER_BUDGET_NS-ORIGINAL_RECOVERY_CHARGE_NS == 287751575727 and
            current_accounting["sampled_remaining_ns"] == 287751548857 and
            current_accounting["exact_not_run_record"] is False and
            current_accounting["native_engine_started"] is True and
            current_accounting["engine_returncode"] == 1 and
            current_accounting["original_source_claims_preserved"] is True and
            current_accounting["original_rank66_continuation_preserved"] is True and
            current_accounting["provider_admission"] is False and
            current_accounting["reused_original117_objects"] == 0 and
            current_accounting["refund"] is False and current_accounting["reset"] is False,
            "Original533229 exact charge or qualified pre-target failure was changed")
    newest_accounting = unique_json((control / "PRIOR_NATIVE_ACCOUNTING.json").read_bytes())
    require(newest_accounting["schema"] == "p196-original533347-exact-closed-attempt-accounting-v1" and
            newest_accounting["status"] == "EXACT_PRIOR_NATIVE_PARTIAL_FAILURE_CHARGE_NO_REFUND" and
            newest_accounting["original_roles"] == LATEST_NATIVE["original_roles"] and
            newest_accounting["original_records"] == LATEST_NATIVE["original_records"] and
            newest_accounting["current_runner_charge_ns"] == 79643833007 and
            newest_accounting["prior_attempt_charge_ns"] == ORIGINAL_RECOVERY_CHARGE_NS == 462248424273 and
            newest_accounting["cumulative_charge_ns"] == ORIGINAL_TERMINAL_PRIOR_CHARGE_NS == 541892257280 and
            newest_accounting["scope_cap_ns"] == RUNNER_BUDGET_NS and
            newest_accounting["arithmetic_remaining_ns"] == RUNNER_BUDGET_NS-ORIGINAL_TERMINAL_PRIOR_CHARGE_NS == 208107742720 and
            newest_accounting["sampled_remaining_ns"] == 208107718185 and
            newest_accounting["source_claims_preserved"] is True and
            newest_accounting["selected_original_targets"] == [] and
            newest_accounting["provider_rebuild"] == newest_accounting["provider_replay"] == 0 and
            newest_accounting["refund"] is False and newest_accounting["reset"] is False and
            newest_accounting["budget_transfer_ns"] == newest_accounting["new_budget_ns"] == 0,
            "Original533347 charge or closed source status changed")
    require(unique_json((control / "PREVIOUS_TERMINAL_SELECTION.json").read_bytes()) ==
                ORIGINAL_TERMINAL_SELECTION,
            "Original accepted243 selection was modified")
    terminal_accounting = unique_json((control / "PRIOR_TERMINAL_ACCOUNTING.json").read_bytes())
    require(terminal_accounting["schema"] == "p196-original533499-exact-accepted-leaf-accounting-v1" and
            terminal_accounting["status"] == "EXACT_PRIOR_NATIVE_SUCCESS_CHARGE_NO_REFUND" and
            terminal_accounting["original_roles"] == CLOSED_TERMINAL["original_roles"] and
            terminal_accounting["original_records"] == CLOSED_TERMINAL["original_records"] and
            terminal_accounting["current_runner_charge_ns"] == 45402937417 and
            terminal_accounting["prior_attempt_charge_ns"] == ORIGINAL_TERMINAL_PRIOR_CHARGE_NS and
            terminal_accounting["cumulative_charge_ns"] == CARRIED_PRIOR_CHARGE_NS == 587295194697 and
            terminal_accounting["scope_cap_ns"] == RUNNER_BUDGET_NS and
            terminal_accounting["arithmetic_remaining_ns"] == RUNNER_BUDGET_NS-CARRIED_PRIOR_CHARGE_NS == 162704805303 and
            terminal_accounting["sampled_remaining_ns"] == 162704774387 and
            terminal_accounting["source_claims_preserved"] is True and
            terminal_accounting["accepted_component"] == 243 and
            terminal_accounting["selected_original_targets"] == [] and
            terminal_accounting["reused_original243_objects"] == 0 and
            terminal_accounting["provider_rebuild"] == terminal_accounting["provider_replay"] == 0 and
            terminal_accounting["refund"] is False and terminal_accounting["reset"] is False and
            terminal_accounting["budget_transfer_ns"] == terminal_accounting["new_budget_ns"] == 0,
            "Original533499 charge or excluded accepted243 source changed")
    require(manifest["budget"] == {
        "allocation": "SAME_ORIGINAL_750_SECOND_SCOPE_NO_RESET", "cap_ns": RUNNER_BUDGET_NS,
        "bootstrap_included": True, "prior_measured_attempts": SMALL_Q_SELECTION["prior_measured_attempts"],
        "carried_charge_ns": CARRIED_PRIOR_CHARGE_NS, "arithmetic_remaining_before_bootstrap_ns": 162704805303,
        "sampled_previous_remaining_ns": 162704774387, "fresh_source_claims": 1,
        "old_consumed_records_preserved": 19, "refund": False, "reset": False, "budget_transfer": 0},
        "Manifest and supervisor cumulative budgets disagree")
    require([provider["module"] for provider in manifest["providers"]] == ["P196.Agent104P620Witness.PrefixInverse"] and
            all(provider["status"] == "ORIGINAL_ACCEPTED_IMPORT_ONLY" for provider in manifest["providers"]) and
            SMALL_Q_SELECTION["reused_passed_provider_modules"] == [] and
            SMALL_Q_SELECTION["original117_provider_count"] == 0 and
            SMALL_Q_SELECTION["original117_provider_admission"] is False,
            "A pending original117 supplier or an unrelated provider entered the exact one-provider closure")
    prior = unique_json((control / "CLOSED_PRIOR_SCOPE.json").read_bytes())
    require(prior["status"] == "CLOSED_PRIOR_SCOPE_RETAINED_NO_RESET_OR_TRANSFER" and
            prior["prior_scope_cap_ns"] == 750000000000 and
            prior["measured_cumulative_charge_ns"] == 575305896158 and
            prior["unmeasured_bootstrap_reserve_ns"] == 120000000000 and
            prior["remaining_arithmetic_ns"] == 54694103842 and
            prior["remaining_sampled_ns"] == 54694089866 and
            prior["new_scope_transfer_ns"] == 0 and prior["refund_ns"] == 0 and
            prior["reset"] is False and prior["last_run"] == 53263274019,
            "Closed original scope changed or was transferred")
    sources = unique_json((control / "SOURCE_AUDIT_REVIEW.json").read_bytes())
    require(sources["status"] == "SELECTED_SOURCE_AND_FULL_AUDIT_REVIEWS_COMPLETE" and
            [row["module"] for row in sources["targets"]] == [row["module"] for row in TARGETS] and
            all(row["source_review_complete"] is True and row["full_audit_review_complete"] is True
                for row in sources["targets"]),
            "A selected source or full imported audit still lacks its distinct peer")
    for target, selected, source_review in zip(manifest["targets"], TARGETS, sources["targets"]):
        for role, pin_key in (("source", "source_pin"), ("audit", "audit_pin")):
            path = target[role+"_path"]
            require(path in FIXED_INPUTS and target[role] == FIXED_INPUTS[path] and
                    [FIXED_INPUTS[path]["bytes"], FIXED_INPUTS[path]["sha256"]] == selected[pin_key] and
                    FIXED_INPUTS[path]["git_blob"] == selected[role+"_git_sha1"] and
                    source_review[role] == FIXED_INPUTS[path],
                    "Selected canonical source/audit path does not match actual preparation and peer")
    return actual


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


def emit_terminal_public_files(files, stream_id, deadline_ns):
    # Output-only data path. No downloads, commands, evaluation or claim mutations.
    maximum_file = 2 * CHUNK
    maximum_public = 4 * CHUNK
    maximum_wire = 8 * CHUNK
    token = os.environ.get("P196_AUTHORITY_TOKEN", "").encode()
    other_token = os.environ.get("P196_CI_TOKEN", "").encode()
    public = []
    raw_total = 0
    for name, raw, original in files:
        need(isinstance(name, str) and re.fullmatch(r"[A-Za-z0-9_./-]+", name) and
             ".." not in name and not name.startswith("/"), "PUBLIC_PATH")
        need(len(raw) <= maximum_file and time.monotonic_ns() < deadline_ns, "PUBLIC_FILE_OR_TIME")
        raw.decode("utf-8", "strict")
        reject_credentials(raw, token)
        reject_credentials(raw, other_token)
        raw_total += len(raw)
        need(raw_total <= maximum_public, "PUBLIC_TOTAL")
        public.append({"name": name, "raw": raw, "pin": pin_bytes(raw), "original": original})
    need(len({row["name"] for row in public}) == len(public) <= 32, "PUBLIC_FILE_SET")
    stream = hashlib.sha256()
    event_count = 0
    wire_bytes = 0
    def event(value, seal=False):
        nonlocal event_count, wire_bytes
        need(time.monotonic_ns() < deadline_ns, "PUBLIC_DEADLINE")
        value = dict(value, stream=stream_id)
        line = json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True)+"\n"
        encoded = line.encode("ascii")
        wire_bytes += len(encoded)+len("P196_TERMINAL_PUBLIC ")
        need(wire_bytes <= maximum_wire, "PUBLIC_WIRE")
        if not seal:
            stream.update(encoded)
            event_count += 1
        print("P196_TERMINAL_PUBLIC "+line.rstrip("\n"), flush=True)
    for row in public:
        event({"kind":"FILE_BEGIN","name":row["name"],"pin":row["pin"],
               "original_binary_pin":row["original"],"encoding":"UTF8"})
        chunks = [row["raw"][i:i+16384] for i in range(0,len(row["raw"]),16384)]
        for index, part in enumerate(chunks):
            event({"kind":"FILE_CHUNK","name":row["name"],"index":index,
                   "data":base64.b64encode(part).decode("ascii")})
        event({"kind":"FILE_END","name":row["name"],"pin":row["pin"],"chunks":len(chunks)})
    event({"kind":"STREAM_END","files":[{k:r[k] for k in ("name","pin","original")} for r in public],
           "events":event_count,"stream_sha256":stream.hexdigest(),"public_bytes":raw_total}, seal=True)
    return {"status":"PASS_BOUNDED_EXACT_CURRENT_LEAF_EXPORT","files":len(public),
            "public_bytes":raw_total,"wire_bytes":wire_bytes,"events_before_seal":event_count,
            "stream_sha256":stream.hexdigest(),"native_admission":False}


def emit_terminal_current_evidence(control, started):
    deadline_ns = min(time.monotonic_ns()+20000000000,
                      started+RUNNER_BUDGET_NS-CARRIED_PRIOR_CHARGE_NS-2000000000)
    need(time.monotonic_ns() < deadline_ns, "PUBLIC_NO_REMAINING_TIME")
    files = []
    evidence = Path(os.environ["RUNNER_TEMP"]) / "p196-root95-evidence"
    target = TARGETS[0]
    short = target["module"].split(".")[-1]
    def add(root, relative, public_name, required=False, expected=None):
        path = root/relative
        if not path.exists():
            need(not required, "PUBLIC_REQUIRED_FILE_MISSING")
            return
        need(path.is_file() and not path.is_symlink() and path.stat().st_size <= 2*CHUNK,
             "PUBLIC_REGULAR_FILE")
        raw = path.read_bytes()
        if expected is not None:
            need(pin_bytes(raw) == expected, "PUBLIC_ORIGINAL_PIN")
        files.append((public_name, raw, None))
    manifest = unique_json((control/"MANIFEST.json").read_bytes())
    selected = manifest["targets"][0]
    for role in ("source","audit"):
        add(control, selected[role+"_path"], "selected/"+role+".lean", True, selected[role])
    for leaf in ("engine.stdout.log","engine.stderr.log"):
        add(control, leaf, "control/"+leaf)
    state = None
    if (evidence/"STATE.json").exists():
        add(evidence, "STATE.json", "evidence/STATE.json")
        state = unique_json((evidence/"STATE.json").read_bytes())
    add(evidence, "FILE_INDEX.json", "evidence/FILE_INDEX.json")
    add(evidence, "PROVIDER_RESTORATION.json", "evidence/PROVIDER_RESTORATION.json")
    add(evidence, "runtime/RUNTIME_VERIFICATION.json", "evidence/runtime/RUNTIME_VERIFICATION.json")
    dest = evidence/"targets"/short
    for leaf in ("source.lean.txt","audit.lean.txt","INPUT.json","RESULT.json"):
        add(dest, leaf, "target/"+leaf)
    for gate in ("compile","replay","audit"):
        for suffix in (".json",".stdout.log",".stderr.log",".queries.json",".resources.jsonl"):
            add(dest, gate+suffix, "target/"+gate+suffix)
    if state is not None:
        rows = state.get("targets", [])
        need(len(rows) == 1 and rows[0].get("module") == target["module"], "PUBLIC_SELECTED_STATE")
        object_pin = rows[0].get("object")
        if object_pin is not None:
            path = dest/"objects"/(target["module"].replace(".","/")+".olean")
            need(path.is_file() and not path.is_symlink() and path.stat().st_size < CHUNK,
                 "PUBLIC_OBJECT_BOUND")
            raw = path.read_bytes()
            need(pin_bytes(raw) == object_pin, "PUBLIC_EXACT_OBJECT")
            reject_credentials(raw, os.environ.get("P196_AUTHORITY_TOKEN","").encode())
            reject_credentials(raw, os.environ.get("P196_CI_TOKEN","").encode())
            encoded = raw.hex().encode("ascii")+b"\n"
            need(bytes.fromhex(encoded.decode("ascii")) == raw, "PUBLIC_HEX_ROUNDTRIP")
            files.append(("objects/"+target["module"].replace(".","/")+".olean.hex.txt",
                          encoded, object_pin))
    return emit_terminal_public_files(files, "current-leaf-evidence", deadline_ns)


def emit_terminal_final_result(control, started):
    path = control/"RESULT.json"
    need(path.is_file() and not path.is_symlink() and path.stat().st_size <= 65536, "PUBLIC_FINAL_RESULT")
    return emit_terminal_public_files(
        [("control/RESULT.json",path.read_bytes(),None)], "current-leaf-result",
        min(time.monotonic_ns()+2000000000, started+RUNNER_BUDGET_NS-CARRIED_PRIOR_CHARGE_NS))


def main():
    control = Path(__file__).resolve().parent
    require(control == Path(os.environ["RUNNER_TEMP"]).resolve() / "p196-zero-four-k2-control",
            "Unexpected current control directory")
    boot_raw = (control / "BOOTSTRAP.json").read_bytes()
    boot = unique_json(boot_raw)
    started = boot["started_monotonic_ns"]
    require(type(started) is int and 0 < started <= time.monotonic_ns() and
            boot["head"] == os.environ["GITHUB_SHA"] and boot["run"] == os.environ["GITHUB_RUN_ID"] and
            boot["attempt"] == "1" and boot["native_started"] is False and
            boot["status"] == "BOOTSTRAP_EXACT_FILES_READY", "Invalid whole bootstrap origin")
    process = None
    observed = {"schema": "p196-finite-post-terminal-two-column-native-result-v1",
                "status": "CONTROL_STARTED", "accepted_modules": [], "native_engine_started": False,
                "head": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"],
                "attempt": os.environ["GITHUB_RUN_ATTEMPT"],
                "fresh_scope_cap_ns": RUNNER_BUDGET_NS, "fresh_scope": FRESH_SCOPE,
                "prior_attempt_charge_ns": CARRIED_PRIOR_CHARGE_NS,
                "original_unrun_evidence_pin": FIXED_INPUTS["ALL_THREE_UNRUN_CONTINUATION.json"],
                "repair_two_unrun_evidence_pin": FIXED_INPUTS["RANK_REPAIR_TWO_UNRUN.json"],
                "fresh_terminal_selection_pin": FIXED_INPUTS["FRESH_TERMINAL_SELECTION.json"],
                "prior_native_accounting_pin": FIXED_INPUTS["PRIOR_NATIVE_ACCOUNTING.json"],
                "prior_terminal_accounting_pin": FIXED_INPUTS["PRIOR_TERMINAL_ACCOUNTING.json"],
                "rank66_unrun_evidence_pin": FIXED_INPUTS["RANK66_UNRUN_CONTINUATION.json"],
                "pretarget_schema_failure_pin": FIXED_INPUTS["PRETARGET_SCHEMA_FAILURE.json"],
                "original_nineteen_consumed_records_preserved": True,
                "original_rank66_continuation_preserved": True,
                "exact_not_run_record_fabricated": False,
                "original_source_claims_preserved": True, "original_joint_continuation_preserved": True,
                "new_source_claims": 1, "new_rank66_unrun_continuations": 0,
                "new_pre_target_schema_recoveries": 0,
                "new_two_unrun_continuations": 0, "original_rank16_selected_again": False,
                "original_rank66_selected_again": False, "original_identity_selected_again": False,
                "accepted243_selected_again": False,
                "closed_prior_scope_pin": FIXED_INPUTS["CLOSED_PRIOR_SCOPE.json"],
                "prior_scope_budget_transfer_ns": 0, "prior_scope_refund_ns": 0,
                "prior_scope_reset": False,
                "refund": False, "reset": False, "provider_compile": 0, "provider_replay": 0}
    def deadline(_signum, _frame):
        raise VerificationError("Fresh whole-attempt envelope reached its finalization reserve")
    signal.signal(signal.SIGALRM, deadline)
    try:
        require(remaining_ns(started) > FINAL_RESERVE_NS, "Fresh whole-attempt budget is exhausted")
        signal.setitimer(signal.ITIMER_REAL, (remaining_ns(started)-FINAL_RESERVE_NS)/10**9)
        activation = unique_json((control / "ACTIVATION.json").read_bytes())
        actual_inputs = validate_prepared_inputs(control, activation)
        validate_activation(activation, Path(__file__).resolve())
        require(remaining_ns(started) > FINAL_RESERVE_NS, "Authority checks exhausted fresh whole-attempt budget")
        deadline_ns = started + RUNNER_BUDGET_NS-CARRIED_PRIOR_CHARGE_NS-FINAL_RESERVE_NS
        entry = {"status": "PASS_FRESH_OWNER_AND_CUMULATIVE_BUDGET",
                 "head": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"],
                 "parent_pid": os.getpid(), "engine_deadline_monotonic_ns": deadline_ns,
                 "engine_pin": ENGINE_PIN, "manifest_pin": MANIFEST_PIN,
                 "target_order": [t["module"] for t in TARGETS],
                 "owner_authority_pin": pin_bytes((control / "OWNER_AUTHORITY.json").read_bytes())}
        exact_write(control / "ENTRY_AUTHORITY.json", (json.dumps(entry, indent=2)+"\n").encode(), 0o444)
        with (control / "engine.stdout.log").open("xb") as out, (control / "engine.stderr.log").open("xb") as err:
            process = subprocess.Popen([sys.executable, "-u", str(control / "run_exact.py"),
                                        str(control / "MANIFEST.json")],
                                       cwd=control, stdout=out, stderr=err, start_new_session=True)
            observed["native_engine_started"] = True
            observed["engine_pid"] = process.pid
            observed["engine_returncode"] = process.wait(timeout=max(0.001, (deadline_ns-time.monotonic_ns())/10**9))
        observed["cleanup"] = stop_engine_group(process)
        process = None
        state_path = Path(os.environ["RUNNER_TEMP"]) / "p196-root95-evidence" / "STATE.json"
        require(state_path.is_file() and state_path.stat().st_size <= 16*CHUNK,
                "No bounded original engine terminal state")
        state_raw = state_path.read_bytes()
        state = unique_json(state_raw)
        observed["engine_state_pin"] = pin_bytes(state_raw)
        engine_copies = [control / "run_exact.py", state_path.parent / "run_exact.py"]
        require(all(path.is_file() and not path.is_symlink() and pin_bytes(path.read_bytes()) == ENGINE_PIN
                    for path in engine_copies), "Both actual uploaded engine roles must remain literal")
        observed["uploaded_engine_roles"] = {str(path.relative_to(Path(os.environ["RUNNER_TEMP"]))): ENGINE_PIN
                                             for path in engine_copies}
        observed["engine_status"] = state["status"]
        observed["stage_observation"] = bounded_stage_observation(state)
        observed["accepted_modules"] = [t["module"] for t in state["targets"] if t.get("accepted") is True]
        observed["status"] = ("ALL_SELECTED_TARGETS_PASS" if observed["engine_returncode"] == 0 and
                              state["status"] == "ALL_SELECTED_TARGETS_PASS" else "FAILED_NATIVE_ATTEMPT")
        require(all(pin_bytes((control / n).read_bytes()) == p for n,p in actual_inputs.items()),
                "Prepared controller or data changed during engine execution")
    except BaseException as error:
        observed["status"] = "FAILED_CONTROL_OR_BOUNDED_NATIVE_ATTEMPT"
        observed["error_type"] = type(error).__name__
        observed["error"] = str(error)
        observed["traceback"] = traceback.format_exc()
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        if process is not None:
            try:
                observed["cleanup"] = stop_engine_group(process)
            except BaseException as cleanup_error:
                observed["status"] = "FAILED_CONTROL_OR_BOUNDED_NATIVE_ATTEMPT"
                observed["cleanup"] = {"status": "FAILED_BOUNDED_CLEANUP",
                                       "error_type": type(cleanup_error).__name__,
                                       "error": str(cleanup_error)}
        export_started = time.monotonic_ns()
        try:
            export_seconds = min(20.0, max(0.001, (remaining_ns(started)-2000000000)/10**9))
            signal.setitimer(signal.ITIMER_REAL, export_seconds)
            observed["public_evidence_export"] = emit_terminal_current_evidence(control, started)
        except BaseException as export_error:
            observed["public_evidence_export"] = {
                "status":"FAILED_BOUNDED_PUBLIC_EXPORT_ARTIFACT_REMAINS_AUTHORITATIVE",
                "error_type":type(export_error).__name__,"native_admission":False}
        finally:
            signal.setitimer(signal.ITIMER_REAL, 0)
        observed["public_evidence_export_elapsed_ns"] = time.monotonic_ns()-export_started
        charged = time.monotonic_ns()-started
        observed["current_runner_charge_ns"] = charged
        observed["current_runner_charge_seconds"] = seconds(charged)
        observed["fresh_scope_measured_charge_ns"] = CARRIED_PRIOR_CHARGE_NS + charged
        observed["fresh_scope_budget_usage_ns"] = CARRIED_PRIOR_CHARGE_NS + charged
        observed["remaining_ns"] = max(0, remaining_ns(started))
        observed["closed_prior_scope_measured_charge_ns"] = 575305896158
        observed["closed_prior_scope_unmeasured_reserve_ns"] = 120000000000
        observed["historical_actual_total"] = None
        observed["unknown_historical_remainder"] = "UNQUANTIFIED"
        observed["charge_scope"] = "From bootstrap through bounded bulk evidence emission and this charge observation; final RESULT write, at most2s final RESULT emission, and artifact upload excluded."
        exact_write(control / "RESULT.json", (json.dumps(observed, indent=2)+"\n").encode())
    try:
        signal.setitimer(signal.ITIMER_REAL, min(2.0, max(0.001, remaining_ns(started)/10**9)))
        emit_terminal_final_result(control, started)
    except BaseException as result_export_error:
        print(json.dumps({"public_result_export":"FAILED_BOUNDED_OUTPUT",
                          "error_type":type(result_export_error).__name__}), flush=True)
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    print(json.dumps({"status": observed["status"], "current_runner_charge_ns": observed["current_runner_charge_ns"],
                      "remaining_ns": observed["remaining_ns"], "accepted_modules": observed["accepted_modules"],
                      "first_failed_stage": observed.get("stage_observation", {}).get("first_failed_stage")}), flush=True)
    return 0 if observed["status"] == "ALL_SELECTED_TARGETS_PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
