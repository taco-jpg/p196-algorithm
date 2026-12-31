#!/usr/bin/env python3
"""One separately authorized CaDiCaL attempt on n50/u0, three laps, all mass classes,
with original C240=C0, free center and actual C25[0]=8; lower-period returns allowed.
Inputs preserve original state encoding plus an exact prefix/head-only derivation.
A fresh Root grant is required. Preparation never runs this file. There is no
encoder, solver retry, installer, provider build or Lean invocation.
A validated SAT result is only a candidate.
"""
from pathlib import Path
from datetime import datetime, timezone
import argparse
import hashlib
import json
import os
import re
import resource
import signal
import stat
import subprocess
import sys
import time
import traceback

FIXED = json.loads(r'''{"attempt_id":"n50-u0-three-lap-free-center-head8-cadical-original01","n":50,"u":0,"laps":3,"variables":310572,"clauses":1066741,"literals":2847243,"input_pins":{"cnf":{"git_blob":"3cb2d4a1b6d90c38c292ce1a07e9d93230a1cbc7","bytes":22554751,"sha256":"910bbe8d59e840f28d3b48bfba6c50485dbeb55177554111a00132b7b4bf0ce3"},"preparation":{"git_blob":"f75af74e969fc31f94a0252323922e8a49eeaf67","bytes":1520583,"sha256":"083309ae92615fd60659bd64851582f85f2dc1c06add9535525e5c967cf2933d"},"encoder":{"git_blob":"0e653f50eb7e9c2a54a4d266c0a5d2a8d2bc9595","bytes":5541,"sha256":"efd2f039a8b6c600fb7d91664d21f202c18219357b1a0a8e88122a1e562a0c0e"},"original_map":{"git_blob":"3ee40d62abf8e3d1b5e01994ea5ea78869a9e0a8","bytes":2659,"sha256":"6bc40f61db41ec159217fa1cb78380d3ae7cafc590039c7601badeffd8fce263"},"encoder_base":{"git_blob":"142f72f5136450cf9b83c9b158374949b106e5fa","bytes":3928,"sha256":"77f6ee9917887d0b68711f5cea2e77354350b68ebe2dbbc466a4ba9e32879bfe"},"encoder_inverse":{"git_blob":"e2ea82c6d068e4710f77866941e112f4a1ee2559","bytes":6747,"sha256":"a1688131aae75aef1b4ac4f9d1ecca85b7162575efecc4214a80102b5bd29307"},"ports":{"git_blob":"f11a3e71e70cce35020e5bf55aada6f1f578d31a","bytes":642,"sha256":"e13558b33243d7a64eed2a4f145e4d471aceb2d70da85d3598e3626e1450d6b4"},"renderer":{"git_blob":"b771b244b76f63e0e60bbc3e58e061612c2c39f5","bytes":3812,"sha256":"aceea0beaaa5bfda017827da21df70275c571b1359f0ded57b4a56aa5a11b983"},"input_readback":{"git_blob":"f90375425ab0cf59e89cfed996465f6f6132f3e7","bytes":2767,"sha256":"6dbde2057f33ba70732421f8e546d2044ed2c95320c0afa5f1d65b890f548116"},"generation_result":{"git_blob":"719d737542e230fbb31cca786ec4d525fe34f655","bytes":3360,"sha256":"f23e6d9e0882855a7cee2aff9ecca674126cd0f9ce4142926a1ab23bbd2c6cf8"},"cnf_custody":{"git_blob":"83a00af7a4be88c0b69e9d958adda5070828d106","bytes":6612,"sha256":"1ee78ce742b0aead4258697611a423be44fc09817baf64ab975e2866b7c209e2"},"derivation":{"git_blob":"a05ae786e6dfdb6b25bc4c915cfd1324b1cfb2fa","bytes":17828,"sha256":"81bad1da83fea421519dd35cd9af26eecf66ee97c1ee3ab3fe8e98a24113e251"},"parent_derivation":{"git_blob":"234ff058a9dc46f9e5ae345cbd7281fcf349e6e9","bytes":10187,"sha256":"7f5741164378915679857328bdd68c2791b3f5f1056709ea64e3efd5dae85c94"}},"input_names":{"cnf":"instance.cnf","preparation":"PREPARATION.json","encoder":"encoder_center12_head6.js","original_map":"original_compact_map.js","encoder_base":"encoder_original.js","encoder_inverse":"ENCODER_INVERSE.json","ports":"PORTS.json","renderer":"render_candidate.js","input_readback":"INPUT_READBACK.json","generation_result":"GENERATION_RESULT.json","cnf_custody":"CNF_CUSTODY.json","derivation":"DERIVATION.json","parent_derivation":"PARENT_DERIVATION.json"},"initialHalf":[[2,3,4,5,6],[7,8,9,10,11],[12,13,14,15,16],[17,18,19,20,21],[22,23,24,25,26],[27,28,29,30,31],[32,33,34,35,36],[37,38,39,40,41],[42,43,44,45,46],[47,48,49,50,51],[52,53,54,55,56],[57,58,59,60,61],[62,63,64,65,66],[67,68,69,70,71],[72,73,74,75,76],[77,78,79,80,81],[82,83,84,85,86],[87,88,89,90,91],[92,93,94,95,96],[97,98,99,100,101],[102,103,104,105,106],[107,108,109,110,111],[112,113,114,115,116],[117,118,119,120,121],[122,123,124,125,126]],"ports":[[1,1,8],[1,1,0],[0,0,6],[1,1,0],[0,0,0],[0,0,0],[0,1,5],[1,1,0],[0,0,1],[0,0,0],[0,1,0],[1,0,0],[0,0,3],[1,0,0],[0,1,1],[0,0,0],[1,1,8],[1,1,0],[0,0,5],[0,0,0],[1,1,3],[0,0,0],[1,1,7],[1,1,0],[1,1,5],[0,0,0],[1,1,6],[0,1,0],[1,0,0],[0,1,0],[1,1,2],[1,0,0],[0,1,8],[1,1,0],[0,0,5],[1,0,0],[0,1,3],[1,1,0],[0,0,4],[1,1,0],[0,0,2],[0,0,0],[0,0,7],[0,1,0],[1,0,4],[1,0,0],[0,1,4],[1,1,0],[0,0,7],[0,1,0],[1,0,5],[1,0,0],[0,1,3],[0,1,0],[1,0,1],[0,0,0],[0,1,4],[0,0,0],[1,1,8],[0,1,0],[1,1,2],[1,0,0],[0,1,2],[0,0,0],[1,1,6],[0,0,0],[1,1,9],[1,1,0],[1,0,4],[0,1,0],[1,0,7],[1,1,0],[1,0,8],[1,1,0],[1,0,5],[0,1,0],[1,0,2],[1,0,0],[0,0,1],[0,0,0]],"ports_pin":{"git_blob":"f11a3e71e70cce35020e5bf55aada6f1f578d31a","bytes":642,"sha256":"e13558b33243d7a64eed2a4f145e4d471aceb2d70da85d3598e3626e1450d6b4"},"solver":{"artifact_id":17786433755,"original_run_id":51633588102,"manifest":{"git_blob":"fe59cc889495bd7c2e6adbab6080b03d8fcdf431","bytes":1755326,"sha256":"7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"},"manifest_row":{"path":"runtime/toolchain/bin/cadical","kind":"regular_file","mode":493,"bytes":1405384,"sha256":"3c7d860b0492309be6ebb54d60e68841a06d2cf92e833ef033d13aa666e1a80c"},"authority":"Root fully fetched and verified manifest; no binary/version call in this lane"},"limits":{"cpus":1,"as_bytes":8589934592,"cpu_seconds":4800,"wall_seconds":5100},"lean_consumer":{"git_blob":"18f617062bf4b5ad52d143fd994a8631e40e5c27","bytes":4793,"sha256":"2e7ba6175a0e4f255748428bc616de081b3c2f0a8685182057db3011d3c0ed07"},"selected_mass_filters":[],"prior_consumed_attempts":{"n24_one_lap":"3bdb0454c8531ee72317dd0102cc8b5040ea53b5","n16_three_lap_mass02":"7493e0c59a68d02ac734e5277d3e4e5fc0545271","n24_JS_memory256":"5b8bd4cd192aae98b23ef0ca156c49f442f7f240","n24_three_lap_allmass":"289ea4e436f8dddee9fe3410486cf41a27fab67c","n48_generation01_unknown":"3f70b57052cce66c71af57af6faa0ff9b6764a3f","n48_time25_head6_native":"e3880be159df3115fbf6b504295b9a0abcca8779","n48_time25head8_time45head9_native":"015dcd2c3e850d468b125ecc7494cb9d9ce07b9b","n64_six_return":"615c960339f6d8e38a780abdd88850808df0df92","n64_exact_head":"beaf9386789c91e187323219b67298970870463b","n50_center12_head6":"41e3e0d84fd0c39cd6d5771e4451a75fab9980bb","n50_free_center_head6":"856c6e3f5ff428cb35037441502a2193164c77eb"},"preparation_artifact":{"status":"QUALIFIED_ORIGINAL_N50_CENTER12_HEAD6_PREPARATION01_ARTIFACT","repository":"taco-jpg/p196-algorithm","generation_attempt_id":"n50-u0-three-lap-center12-head6-inputs-original01","run_id":52898408854,"head_sha":"511607772d3f99070edc881172868a85814dcd1e","artifact_id":18302477495,"artifact_name":"p196-root197-n50-center12-head6-preparation01-52898408854-attempt-1","archive_pin":{"bytes":46841510,"sha256":"32b29218cbb7db0371587d44bc951f0bc89cc6bd3192dc097499ea36f4355ddb"},"exact_members":{"instance.cnf":{"member":"p196-n50-center12-generated01/outputs/instance.cnf","pin":{"git_blob":"e3ec2ba6807f5b05827671a3fa8dc3ada318023c","bytes":22570292,"sha256":"fd1f17deed8363e528e17b4f24fc9b0df0d72888a2e026e118269f9995a3f0a6"}},"PREPARATION.json":{"member":"p196-n50-center12-generated01/outputs/PREPARATION.json","pin":{"git_blob":"f75af74e969fc31f94a0252323922e8a49eeaf67","bytes":1520583,"sha256":"083309ae92615fd60659bd64851582f85f2dc1c06add9535525e5c967cf2933d"}},"encoder_center12_head6.js":{"member":"p196-n50-center12-generated01/inputs/encoder_center12_head6.js","pin":{"git_blob":"0e653f50eb7e9c2a54a4d266c0a5d2a8d2bc9595","bytes":5541,"sha256":"efd2f039a8b6c600fb7d91664d21f202c18219357b1a0a8e88122a1e562a0c0e"}},"original_compact_map.js":{"member":"p196-n50-center12-generated01/inputs/original_compact_map.js","pin":{"git_blob":"3ee40d62abf8e3d1b5e01994ea5ea78869a9e0a8","bytes":2659,"sha256":"6bc40f61db41ec159217fa1cb78380d3ae7cafc590039c7601badeffd8fce263"}},"encoder_original.js":{"member":"p196-n50-center12-generated01/inputs/encoder_original.js","pin":{"git_blob":"142f72f5136450cf9b83c9b158374949b106e5fa","bytes":3928,"sha256":"77f6ee9917887d0b68711f5cea2e77354350b68ebe2dbbc466a4ba9e32879bfe"}},"ENCODER_INVERSE.json":{"member":"p196-n50-center12-generated01/inputs/ENCODER_INVERSE.json","pin":{"git_blob":"e2ea82c6d068e4710f77866941e112f4a1ee2559","bytes":6747,"sha256":"a1688131aae75aef1b4ac4f9d1ecca85b7162575efecc4214a80102b5bd29307"}},"PORTS.json":{"member":"p196-n50-center12-generated01/inputs/PORTS.json","pin":{"git_blob":"f11a3e71e70cce35020e5bf55aada6f1f578d31a","bytes":642,"sha256":"e13558b33243d7a64eed2a4f145e4d471aceb2d70da85d3598e3626e1450d6b4"}},"render_candidate.js":{"member":"p196-n50-center12-generated01/inputs/render_candidate.js","pin":{"git_blob":"7f5ae37c9dea01d90ec4e05fcf0135bae6483a78","bytes":5085,"sha256":"8c8a1b3b2d8597fa88a9f988442c409c8903e64eb34a6e86f6df179359ba8762"}},"INPUT_READBACK.json":{"member":"p196-n50-center12-generated01/outputs/INPUT_READBACK.json","pin":{"git_blob":"f90375425ab0cf59e89cfed996465f6f6132f3e7","bytes":2767,"sha256":"6dbde2057f33ba70732421f8e546d2044ed2c95320c0afa5f1d65b890f548116"}},"GENERATION_RESULT.json":{"member":"p196-n50-center12-generated01/outputs/RESULT.json","pin":{"git_blob":"719d737542e230fbb31cca786ec4d525fe34f655","bytes":3360,"sha256":"f23e6d9e0882855a7cee2aff9ecca674126cd0f9ce4142926a1ab23bbd2c6cf8"}},"CNF_CUSTODY.json":{"member":"p196-n50-center12-generated01/outputs/CNF_CUSTODY.json","pin":{"git_blob":"83a00af7a4be88c0b69e9d958adda5070828d106","bytes":6612,"sha256":"1ee78ce742b0aead4258697611a423be44fc09817baf64ab975e2866b7c209e2"}}},"maximum_archive_bytes":268435456,"maximum_extracted_bytes":268435456,"maximum_member_count":1024,"original_intake":{"git_blob":"3c56acbe087518fb067d09bb57d735fdd58803c6","bytes":37938,"sha256":"de72bd88a234cdfa006716c814ec20ff5696d0e0d3b9e0ba7335a2aad33a62b4"}},"preparation_metadata_source":{"pin":{"git_blob":"f75af74e969fc31f94a0252323922e8a49eeaf67","bytes":1520583,"sha256":"083309ae92615fd60659bd64851582f85f2dc1c06add9535525e5c967cf2933d"},"signed_lap_arrays":"generated_instance.lapHalves","signed_state_arrays":"generated_instance.stateRows","stage_metadata":"generated_instance.stageMeta","original_prefix":"generated_instance.centerApplication.originalPrefix","head_binding":"DERIVATION.json.head_binding","current_clause_histogram":"DERIVATION.json.clause_length_histogram","current_application_clauses":"DERIVATION.json.application_clauses","no_regeneration":true,"original_preparation_is_unchanged_provenance":true,"original_head_binding":"generated_instance.head_binding"},"positive_filters":[{"state_time":25,"coefficient_index":0,"value":8}],"selected_filters":["actual C25[0]=8; free center; all mass classes"],"original_prefix":{"variables":310572,"clauses":1066736,"nodes":310446},"application_clauses":[[-32060],[-32063],[-32068],[32073],[32076]],"original_prefix_cnf_pin":{"git_blob":"6444f7ad8caf3df5192bd09eed83418c095eb5cb","bytes":22554708,"sha256":"b951ca58eb703506b1692184b5a53ef1cc6db94ecb845e20b722ca97139f5431"},"generation_binding":{"control":{"git_blob":"a47cd4070db70fc284dcbb2c170dae5c96d06a12","bytes":12526,"sha256":"e211497a681a80a45f28d2815e70a2cb910744985db75ababbbebe415ae80e38"},"input_contract":{"git_blob":"df9abfb1133b07badf2ab14f2cd84fd9169077fd","bytes":17196,"sha256":"6c9763bb7eed8eb23b8a836b89648eb2ba066200085541454d596fc43f1f237e"},"bound_preparer":{"git_blob":"59cb832821964c0ab00d8219a6c665f49b2edf60","bytes":20649,"sha256":"3ad59c0d95500605abbe3699b442fffa278f62fdfeb6f1fac673eb54feadb5c4"},"generator":{"git_blob":"84454bd98749a4484f1d3acc537637ce282c56af","bytes":13945,"sha256":"566b052a962eb2709af9e4a7bd8468d2feee9d0d92aa2af7e9585f1ec8d0d699"},"source_packet":{"git_blob":"8e430a3eeb5d079c162b93669ffa874e3fc5026b","bytes":114430,"sha256":"7b157b82b99639cae7664e899002da21ea7775bc3fcea5283d6bd2534012417a"},"source_peer":{"git_blob":"76fe142077173a5d89704915c3a0d9eeee44f6ea","bytes":13636,"sha256":"8bbd400dbf370afcb80145825adc8c55cff3ea8ea24287bac32d9a46bc097a5c"},"output_manifest":{"git_blob":"ab1be86eb40865770878c2a69118e144b9bd94e7","bytes":10945,"sha256":"408d9e43171af6b6e438837a1fbcf7e90a2fc3caaeec3c0324f95c31fcaa58f3"},"preparation_commit":"46ccd1eee33f2addd50b4ebb5db932722b057ce7"},"center_filter":null,"requested_bit_pin_counts":{"center":0,"head":5,"total":5},"emitted_application_clause_counts":{"center":0,"head":5,"total":5},"head_binding":{"state_time":25,"row_width":49,"coefficient_index":0,"value":8,"bit_values_little_endian":[0,0,0,1,0],"signed_bits":[32060,32063,32068,32073,-32076]},"previous_application_reference":{"runner":{"git_blob":"27176600802e57ab18c462220091a4f5c14e86d0","bytes":80588,"sha256":"46640112e482927d93262834acf531033ab22ae44e386ceb1e01f1d32fa96c26"},"original_solver_result":{"git_blob":"856c6e3f5ff428cb35037441502a2193164c77eb","bytes":3066,"sha256":"3053de9788f2f2ee43298ab305a9d65ce174ab0a436ecdb5e1ee414124573f82"},"original_generation_intake":{"git_blob":"3c56acbe087518fb067d09bb57d735fdd58803c6","bytes":37938,"sha256":"de72bd88a234cdfa006716c814ec20ff5696d0e0d3b9e0ba7335a2aad33a62b4"},"authority_reusable":false,"selected_inputs_reusable":false,"original_prefix_and_signed_state_provenance_reused":true,"prior_center12_reference":{"runner":{"git_blob":"d3227a2d3b8f31702ef81626578793467076be41","bytes":93152,"sha256":"c62ff3792dc4bdc4d8ab32d5a2fb0f6faa9bfcb2702ca3fa9ab673a5eab6804d"},"original_solver_result":{"git_blob":"41e3e0d84fd0c39cd6d5771e4451a75fab9980bb","bytes":3634,"sha256":"452428ee9456bcecb3aa14393e449b5f3093c95a5bd1bbd4d7603b62e5271ff0"},"original_generation_intake":{"git_blob":"3c56acbe087518fb067d09bb57d735fdd58803c6","bytes":37938,"sha256":"de72bd88a234cdfa006716c814ec20ff5696d0e0d3b9e0ba7335a2aad33a62b4"},"authority_reusable":false,"selected_inputs_reusable":false,"original_prefix_and_signed_state_provenance_reused":true},"prior_head6_depth_prerequisites":{"scope":{"git_blob":"8f3d95df98530b90503b62839d1a0ec28692f4f9","bytes":11436,"sha256":"63086daf455131c9823e91ed1b7ec3547c4d893dab3af44bd1c85dd046c16393"},"accepted_endpoint":{"git_blob":"d5fa4cc1720201f4c7c0e28d966854760fab42f5","bytes":11880,"sha256":"580b90d83d2b989098cbb60c2241421dc23911763b82f76f383aaeb3767b4d14"}},"qualification":"Historical head6 depth qualification is preserved as provenance only; it is not a theorem about every selected head8 row."},"prerequisites":{"head8_scope":{"git_blob":"9c94c759ba8bb9e2e694a81a36368115085346d0","bytes":12203,"sha256":"d5c275276b8488b9930b971df35c26970c7db94d92e76fbe5e4f441d29b526a9"},"renderer_source_inverse":{"git_blob":"ed46e8199929ddcca1e01cec18e2e1bbf72013ea","bytes":83799,"sha256":"04b59e6e73058d65f7ee0858b3562e7d5b2e124708ed02dabaf5a3961d424066"},"input_adapter":{"git_blob":"b48afc085fcb46a643d58d1ab0f58ebb8b6612bd","bytes":15985,"sha256":"ea4be73d214ac297d6052bb2a69c7a52122e9ff4fe0850b372df01d8e6be6746"},"input_data_view":{"git_blob":"3316c3d2418e2cf5dc23e5be968c7f9b87f1b8eb","bytes":31442,"sha256":"32f468b001e3f490f43478fac8396e2e04717439ace42cf63355bc4079012ed5"},"parent_input_stager":{"git_blob":"ad25397c1774896ecd4468d7e551dd087ba35460","bytes":25057,"sha256":"058c9456c8add06f67f1c79d0e848691067ef18be62befd8c4a20966630fef26"},"input_source_contract":{"git_blob":"402dd7c44afbdf5e7bd406233385c76b33eb5305","bytes":34432,"sha256":"219244fb8be71a5a8b0a01ea12ad6047bcf5d9a60a13f55e3ded165865c52cee"},"original_artifact_view":{"git_blob":"ac3589f36d2db707ad0e31a027fd6b99a65bd761","bytes":76321,"sha256":"8f768348f6eff91c40338b47ef6e486503c30e2f7793a4c24895a8c837016d25"},"input_transport":{"git_blob":"8af31221245988365ae665d33d2e7bf5182e7e95","bytes":12731,"sha256":"196f5fcc612f6d1add928d8ac33cb6f20617ff2b7247b68f34aa9a6c52ff2b3e"}},"original_input_pins":{"cnf":{"git_blob":"e3ec2ba6807f5b05827671a3fa8dc3ada318023c","bytes":22570292,"sha256":"fd1f17deed8363e528e17b4f24fc9b0df0d72888a2e026e118269f9995a3f0a6"},"preparation":{"git_blob":"f75af74e969fc31f94a0252323922e8a49eeaf67","bytes":1520583,"sha256":"083309ae92615fd60659bd64851582f85f2dc1c06add9535525e5c967cf2933d"},"encoder":{"git_blob":"0e653f50eb7e9c2a54a4d266c0a5d2a8d2bc9595","bytes":5541,"sha256":"efd2f039a8b6c600fb7d91664d21f202c18219357b1a0a8e88122a1e562a0c0e"},"original_map":{"git_blob":"3ee40d62abf8e3d1b5e01994ea5ea78869a9e0a8","bytes":2659,"sha256":"6bc40f61db41ec159217fa1cb78380d3ae7cafc590039c7601badeffd8fce263"},"encoder_base":{"git_blob":"142f72f5136450cf9b83c9b158374949b106e5fa","bytes":3928,"sha256":"77f6ee9917887d0b68711f5cea2e77354350b68ebe2dbbc466a4ba9e32879bfe"},"encoder_inverse":{"git_blob":"e2ea82c6d068e4710f77866941e112f4a1ee2559","bytes":6747,"sha256":"a1688131aae75aef1b4ac4f9d1ecca85b7162575efecc4214a80102b5bd29307"},"ports":{"git_blob":"f11a3e71e70cce35020e5bf55aada6f1f578d31a","bytes":642,"sha256":"e13558b33243d7a64eed2a4f145e4d471aceb2d70da85d3598e3626e1450d6b4"},"renderer":{"git_blob":"7f5ae37c9dea01d90ec4e05fcf0135bae6483a78","bytes":5085,"sha256":"8c8a1b3b2d8597fa88a9f988442c409c8903e64eb34a6e86f6df179359ba8762"},"input_readback":{"git_blob":"f90375425ab0cf59e89cfed996465f6f6132f3e7","bytes":2767,"sha256":"6dbde2057f33ba70732421f8e546d2044ed2c95320c0afa5f1d65b890f548116"},"generation_result":{"git_blob":"719d737542e230fbb31cca786ec4d525fe34f655","bytes":3360,"sha256":"f23e6d9e0882855a7cee2aff9ecca674126cd0f9ce4142926a1ab23bbd2c6cf8"},"cnf_custody":{"git_blob":"83a00af7a4be88c0b69e9d958adda5070828d106","bytes":6612,"sha256":"1ee78ce742b0aead4258697611a423be44fc09817baf64ab975e2866b7c209e2"}},"original_input_names":{"cnf":"instance.cnf","preparation":"PREPARATION.json","encoder":"encoder_center12_head6.js","original_map":"original_compact_map.js","encoder_base":"encoder_original.js","encoder_inverse":"ENCODER_INVERSE.json","ports":"PORTS.json","renderer":"render_candidate.js","input_readback":"INPUT_READBACK.json","generation_result":"GENERATION_RESULT.json","cnf_custody":"CNF_CUSTODY.json"},"original_generation":{"generation_attempt_id":"n50-u0-three-lap-center12-head6-inputs-original01","solver_attempt_id":"n50-u0-three-lap-center12-head6-cadical-original01","preparation_schema":"p196.n50-center12-head6.preparation01.v1","result_schema":"p196.n50-center12-head6.preparation-result.v1","variables":310572,"clauses":1068431,"literals":2848933,"clause_length_histogram":{"1":2176,"2":352008,"3":714247},"application_clause_count":1695,"removed_center_clause_count":1690,"head_binding":{"state_time":25,"row_width":49,"coefficient_index":0,"value":6,"bit_values_little_endian":[0,1,1,0,0],"signed_bits":[32060,32063,32068,32073,-32076]},"positive_filters":[{"state_time":25,"coefficient_index":0,"value":6}],"head_application_clauses":[[-32060],[32063],[32068],[-32073],[32076]]},"intermediate_distinct_required":false,"clause_length_histogram":{"1":486,"2":352008,"3":714247},"derivation_schema":"p196.n50-free-center-head8.derivation.v1","derivation_status":"EXACT_ORIGINAL_PREFIX_PLUS_HEAD5","parent_derivation":{"schema":"p196.n50-free-center-head6.derivation.v1","status":"EXACT_ORIGINAL_PREFIX_PLUS_HEAD5","pin":{"git_blob":"234ff058a9dc46f9e5ae345cbd7281fcf349e6e9","bytes":10187,"sha256":"7f5741164378915679857328bdd68c2791b3f5f1056709ea64e3efd5dae85c94"},"input_names":{"cnf":"instance.cnf","preparation":"PREPARATION.json","encoder":"encoder_center12_head6.js","original_map":"original_compact_map.js","encoder_base":"encoder_original.js","encoder_inverse":"ENCODER_INVERSE.json","ports":"PORTS.json","renderer":"render_candidate.js","input_readback":"INPUT_READBACK.json","generation_result":"GENERATION_RESULT.json","cnf_custody":"CNF_CUSTODY.json","derivation":"DERIVATION.json"},"input_pins":{"cnf":{"bytes":22554750,"git_blob":"1841a40d0162048842f67285b4114131dde5b2fa","sha256":"334f63d8e98f7ffdc5f48b7a5555c75cb5fcd1e951d749d961f03a7e574e6d7f"},"preparation":{"git_blob":"f75af74e969fc31f94a0252323922e8a49eeaf67","bytes":1520583,"sha256":"083309ae92615fd60659bd64851582f85f2dc1c06add9535525e5c967cf2933d"},"encoder":{"git_blob":"0e653f50eb7e9c2a54a4d266c0a5d2a8d2bc9595","bytes":5541,"sha256":"efd2f039a8b6c600fb7d91664d21f202c18219357b1a0a8e88122a1e562a0c0e"},"original_map":{"git_blob":"3ee40d62abf8e3d1b5e01994ea5ea78869a9e0a8","bytes":2659,"sha256":"6bc40f61db41ec159217fa1cb78380d3ae7cafc590039c7601badeffd8fce263"},"encoder_base":{"git_blob":"142f72f5136450cf9b83c9b158374949b106e5fa","bytes":3928,"sha256":"77f6ee9917887d0b68711f5cea2e77354350b68ebe2dbbc466a4ba9e32879bfe"},"encoder_inverse":{"git_blob":"e2ea82c6d068e4710f77866941e112f4a1ee2559","bytes":6747,"sha256":"a1688131aae75aef1b4ac4f9d1ecca85b7162575efecc4214a80102b5bd29307"},"ports":{"git_blob":"f11a3e71e70cce35020e5bf55aada6f1f578d31a","bytes":642,"sha256":"e13558b33243d7a64eed2a4f145e4d471aceb2d70da85d3598e3626e1450d6b4"},"renderer":{"git_blob":"ba22e78a251ef7a3b19a3cc59ea445882017f092","bytes":3759,"sha256":"33740b44268ee5ce274baa033978d423ef69e18b8b50f4bf4a38d678c34f864c"},"input_readback":{"git_blob":"f90375425ab0cf59e89cfed996465f6f6132f3e7","bytes":2767,"sha256":"6dbde2057f33ba70732421f8e546d2044ed2c95320c0afa5f1d65b890f548116"},"generation_result":{"git_blob":"719d737542e230fbb31cca786ec4d525fe34f655","bytes":3360,"sha256":"f23e6d9e0882855a7cee2aff9ecca674126cd0f9ce4142926a1ab23bbd2c6cf8"},"cnf_custody":{"git_blob":"83a00af7a4be88c0b69e9d958adda5070828d106","bytes":6612,"sha256":"1ee78ce742b0aead4258697611a423be44fc09817baf64ab975e2866b7c209e2"},"derivation":{"git_blob":"234ff058a9dc46f9e5ae345cbd7281fcf349e6e9","bytes":10187,"sha256":"7f5741164378915679857328bdd68c2791b3f5f1056709ea64e3efd5dae85c94"}},"artifact":{"status":"QUALIFIED_ORIGINAL_FREE_CENTER_INPUT_DERIVATION01_ARTIFACT","repository":"taco-jpg/p196-algorithm","run_id":52910637762,"head_sha":"1d1fcb9fbd4555749a00fff7baf3eae757dfd70b","artifact_id":18307830665,"artifact_name":"root197-n50-free-center-inputs-52910637762-attempt-1","archive_pin":{"bytes":24259802,"sha256":"2cc7763e7166decfebbd33fd98f529b23d8fe806c2c3a8774bbd0a5b7f06de8c"},"member_match":"UNIQUE_EXACT_SUFFIX_COMMON_PREFIX","exact_members":{"instance.cnf":{"member_suffix":"derived/instance.cnf","pin":{"git_blob":"1841a40d0162048842f67285b4114131dde5b2fa","bytes":22554750,"sha256":"334f63d8e98f7ffdc5f48b7a5555c75cb5fcd1e951d749d961f03a7e574e6d7f"}},"PREPARATION.json":{"member_suffix":"derived/PREPARATION.json","pin":{"git_blob":"f75af74e969fc31f94a0252323922e8a49eeaf67","bytes":1520583,"sha256":"083309ae92615fd60659bd64851582f85f2dc1c06add9535525e5c967cf2933d"}},"encoder_center12_head6.js":{"member_suffix":"derived/encoder_center12_head6.js","pin":{"git_blob":"0e653f50eb7e9c2a54a4d266c0a5d2a8d2bc9595","bytes":5541,"sha256":"efd2f039a8b6c600fb7d91664d21f202c18219357b1a0a8e88122a1e562a0c0e"}},"original_compact_map.js":{"member_suffix":"derived/original_compact_map.js","pin":{"git_blob":"3ee40d62abf8e3d1b5e01994ea5ea78869a9e0a8","bytes":2659,"sha256":"6bc40f61db41ec159217fa1cb78380d3ae7cafc590039c7601badeffd8fce263"}},"encoder_original.js":{"member_suffix":"derived/encoder_original.js","pin":{"git_blob":"142f72f5136450cf9b83c9b158374949b106e5fa","bytes":3928,"sha256":"77f6ee9917887d0b68711f5cea2e77354350b68ebe2dbbc466a4ba9e32879bfe"}},"ENCODER_INVERSE.json":{"member_suffix":"derived/ENCODER_INVERSE.json","pin":{"git_blob":"e2ea82c6d068e4710f77866941e112f4a1ee2559","bytes":6747,"sha256":"a1688131aae75aef1b4ac4f9d1ecca85b7162575efecc4214a80102b5bd29307"}},"PORTS.json":{"member_suffix":"derived/PORTS.json","pin":{"git_blob":"f11a3e71e70cce35020e5bf55aada6f1f578d31a","bytes":642,"sha256":"e13558b33243d7a64eed2a4f145e4d471aceb2d70da85d3598e3626e1450d6b4"}},"render_candidate.js":{"member_suffix":"derived/render_candidate.js","pin":{"git_blob":"ba22e78a251ef7a3b19a3cc59ea445882017f092","bytes":3759,"sha256":"33740b44268ee5ce274baa033978d423ef69e18b8b50f4bf4a38d678c34f864c"}},"INPUT_READBACK.json":{"member_suffix":"derived/INPUT_READBACK.json","pin":{"git_blob":"f90375425ab0cf59e89cfed996465f6f6132f3e7","bytes":2767,"sha256":"6dbde2057f33ba70732421f8e546d2044ed2c95320c0afa5f1d65b890f548116"}},"GENERATION_RESULT.json":{"member_suffix":"derived/GENERATION_RESULT.json","pin":{"git_blob":"719d737542e230fbb31cca786ec4d525fe34f655","bytes":3360,"sha256":"f23e6d9e0882855a7cee2aff9ecca674126cd0f9ce4142926a1ab23bbd2c6cf8"}},"CNF_CUSTODY.json":{"member_suffix":"derived/CNF_CUSTODY.json","pin":{"git_blob":"83a00af7a4be88c0b69e9d958adda5070828d106","bytes":6612,"sha256":"1ee78ce742b0aead4258697611a423be44fc09817baf64ab975e2866b7c209e2"}},"DERIVATION.json":{"member_suffix":"derived/DERIVATION.json","pin":{"git_blob":"234ff058a9dc46f9e5ae345cbd7281fcf349e6e9","bytes":10187,"sha256":"7f5741164378915679857328bdd68c2791b3f5f1056709ea64e3efd5dae85c94"}},"INPUT_TRANSPORT.json":{"member_suffix":"transport/INPUT_TRANSPORT.json","pin":{"git_blob":"9642b16b6caec29b4bdf2ac03be250ce8490c6f1","bytes":7957,"sha256":"eb1d421753a474962561c451502def1f588eef2ff5f807f5ba1cf994f3138cd8"}},"ARTIFACT_METADATA.json":{"member_suffix":"transport/ARTIFACT_METADATA.json","pin":{"git_blob":"a2d3622cc0921839120996661c2f6ab582ebaa0b","bytes":778,"sha256":"897912599a2549499b1776d95e5b09bf96bbc1822a6a0c8d45ebcb00d39a4424"}}},"maximum_archive_bytes":268435456,"maximum_extracted_bytes":268435456,"maximum_member_count":1024},"adapter_pin":{"git_blob":"d9b75b09540ae52317b0400f3d929466f4f9fec5","bytes":10457,"sha256":"c26828d962da0b760385c9e2bb3a57aa55cfe1aaa9b3375d24a58cd7a76ac188"},"input_descriptor_pin":{"git_blob":"ac3589f36d2db707ad0e31a027fd6b99a65bd761","bytes":76321,"sha256":"8f768348f6eff91c40338b47ef6e486503c30e2f7793a4c24895a8c837016d25"},"renderer_pin":{"git_blob":"ba22e78a251ef7a3b19a3cc59ea445882017f092","bytes":3759,"sha256":"33740b44268ee5ce274baa033978d423ef69e18b8b50f4bf4a38d678c34f864c"},"head_binding":{"state_time":25,"row_width":49,"coefficient_index":0,"value":6,"bit_values_little_endian":[0,1,1,0,0],"signed_bits":[32060,32063,32068,32073,-32076]},"positive_filters":[{"state_time":25,"coefficient_index":0,"value":6}],"application_clauses":[[-32060],[32063],[32068],[-32073],[32076]]}}''')
ATTEMPT = FIXED["attempt_id"]

class InvalidEvidence(Exception):
    pass

def require(condition, message):
    if not condition:
        raise InvalidEvidence(message)

def json_bytes(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode("utf-8")

def pin_bytes(raw):
    return {
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest(),
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
    }

def pin_file(path):
    path = Path(path)
    before = path.stat()
    h1 = hashlib.sha1(b"blob " + str(before.st_size).encode("ascii") + b"\0")
    h256 = hashlib.sha256()
    count = 0
    with path.open("rb") as stream:
        while True:
            block = stream.read(1048576)
            if not block:
                break
            count += len(block)
            h1.update(block)
            h256.update(block)
    after = path.stat()
    require((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns) ==
            (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns),
            "file changed while hashing: " + str(path))
    require(count == before.st_size, "short file read")
    return {"git_blob": h1.hexdigest(), "bytes": count, "sha256": h256.hexdigest()}

def exact_pin(actual, expected):
    return all(actual.get(key) == value for key, value in expected.items()
               if key in ("git_blob", "bytes", "sha256") and value is not None)

def save_json(path, value, exclusive=False):
    path = Path(path)
    raw = json_bytes(value)
    if exclusive:
        with path.open("xb") as stream:
            stream.write(raw)
            stream.flush()
            os.fsync(stream.fileno())
    else:
        temp = path.with_name(path.name + ".tmp")
        with temp.open("wb") as stream:
            stream.write(raw)
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temp, path)
    return pin_bytes(raw)

def load_json(path):
    return json.loads(Path(path).read_text(encoding="utf-8"))

def stage_exact(source, target, expected):
    source, target = Path(source), Path(target)
    require(not source.is_symlink() and stat.S_ISREG(source.lstat().st_mode),
            "input is not an ordinary regular file")
    require(exact_pin(pin_file(source), expected), "input identity mismatch: " + str(source))
    with source.open("rb") as incoming, target.open("xb") as outgoing:
        while True:
            block = incoming.read(1048576)
            if not block:
                break
            outgoing.write(block)
        outgoing.flush()
        os.fsync(outgoing.fileno())
    target.chmod(0o444)
    require(exact_pin(pin_file(target), expected), "staged identity mismatch")
    return pin_file(target)

def dimacs_summary(path, model=None, expected_clause_histogram=None):
    header = None
    clauses = literals = max_variable = empty_clauses = unsatisfied = 0
    histogram = {}
    current = []
    first_bad = []
    with Path(path).open("r", encoding="ascii", newline=None) as stream:
        for line_number, line in enumerate(stream, 1):
            parts = line.split()
            if not parts or parts[0] == "c":
                continue
            if parts[0] == "p":
                require(header is None and clauses == 0 and not current,
                        "duplicate or misplaced DIMACS header")
                require(len(parts) == 4 and parts[:2] == ["p", "cnf"],
                        "invalid DIMACS header")
                header = [int(parts[2]), int(parts[3])]
                require(header == [FIXED["variables"], FIXED["clauses"]],
                        "wrong DIMACS dimensions")
                continue
            require(header is not None, "clause before DIMACS header")
            for token in parts:
                require(re.fullmatch(r"-?\d+", token) is not None,
                        "noninteger DIMACS token")
                lit = int(token)
                if lit != 0:
                    require(1 <= abs(lit) <= header[0], "DIMACS literal out of range")
                    current.append(lit)
                    literals += 1
                    max_variable = max(max_variable, abs(lit))
                    continue
                clauses += 1
                histogram[len(current)] = histogram.get(len(current), 0) + 1
                empty_clauses += int(not current)
                if model is not None:
                    satisfied = any((model[abs(x)] == 1) == (x > 0) for x in current)
                    if not satisfied:
                        unsatisfied += 1
                        if len(first_bad) < 32:
                            first_bad.append({"clause": clauses, "literals": list(current)})
                current.clear()
    require(header is not None and not current, "missing header or unterminated final clause")
    require(clauses == FIXED["clauses"] and literals == FIXED["literals"],
            "DIMACS clause/literal count mismatch")
    require(max_variable == FIXED["variables"] and empty_clauses == 0,
            "DIMACS variable/empty-clause mismatch")
    require(isinstance(expected_clause_histogram, dict), "exact prepared histogram absent")
    expected_histogram = {int(k): v for k, v in expected_clause_histogram.items()}
    require(histogram == expected_histogram, "DIMACS clause histogram mismatch")
    return {"variables": header[0], "clauses": clauses, "literals": literals,
            "max_variable": max_variable, "empty_clauses": empty_clauses,
            "clause_length_histogram": histogram,
            "all_clauses_evaluated": model is not None,
            "unsatisfied_clauses": unsatisfied if model is not None else None,
            "first_unsatisfied_clauses": first_bad}

def parse_native_output(path, exit_code):
    statuses = []
    model = bytearray(FIXED["variables"] + 1)
    model_lines = assigned = repeated_same = 0
    ended = False
    with Path(path).open("r", encoding="utf-8", errors="strict") as stream:
        for line in stream:
            parts = line.split()
            if not parts:
                continue
            if parts[0] == "s":
                statuses.append(" ".join(parts[1:]))
            elif parts[0] == "v":
                model_lines += 1
                for token in parts[1:]:
                    require(re.fullmatch(r"-?\d+", token) is not None, "invalid model token")
                    lit = int(token)
                    if lit == 0:
                        ended = True
                        continue
                    require(not ended, "model literals after terminal zero")
                    var = abs(lit)
                    require(1 <= var <= FIXED["variables"], "model variable out of range")
                    val = 1 if lit > 0 else 2
                    if model[var] != 0:
                        require(model[var] == val, "contradictory model assignment")
                        repeated_same += 1
                    else:
                        model[var] = val
                        assigned += 1
    if exit_code == 20:
        require(statuses == ["UNSATISFIABLE"] and model_lines == 0,
                "exit20 without one unambiguous UNSAT status")
        return {"kind": "UNSAT", "statuses": statuses, "model": None}
    require(exit_code == 10 and statuses == ["SATISFIABLE"],
            "nonterminal/malformed solver result")
    require(model_lines > 0 and ended, "missing or unterminated SAT model")
    require(assigned == FIXED["variables"] and all(model[1:]),
            "incomplete SAT model; no implicit completion is permitted")
    return {"kind": "SAT", "statuses": statuses, "model": model,
            "assigned_variables": assigned, "same_assignment_repetitions": repeated_same}

def decode_half(bit_rows, model, expected_count=24):
    require(len(bit_rows) == expected_count and all(len(row) == 5 for row in bit_rows),
            "wrong encoded half shape")
    half = []
    for bits in bit_rows:
        value = 0
        for bit, lit in enumerate(bits):
            require(type(lit) is int and 1 <= abs(lit) <= FIXED["variables"],
                    "invalid checkpoint bit literal")
            truth = (model[abs(lit)] == 1) if lit > 0 else (model[abs(lit)] == 2)
            value += int(truth) << bit
        require(0 <= value <= 18, "decoded coefficient outside0..18")
        half.append(value)
    return half

def compact_map_original_semantics(initial, ports, lap_number):
    """Direct integer transcription of compactMap in pinned3ee40d62.
    Only this scalar validation is performed, after SAT and complete CNF validation.
    The fixedPointBatch search function from that source is never called.
    """
    core = list(initial)
    carry_failures = delay_failures = 0
    first_failure = 80
    trace = []
    for t in range(80):
        lo, hi, delay = ports[t]
        before = list(core)
        require(core and all(type(x) is int and 0 <= x <= 18 for x in core),
                "invalid actual compact input")
        digits = []
        carry = lo
        for coefficient in core:
            value = coefficient + carry
            digits.append(value % 10)
            carry = value // 10
        normalized = list(digits)
        carry_ok = carry == hi
        delay_ok = t % 4 != 0 or digits[0] == delay
        if not carry_ok:
            carry_failures += 1
        if not delay_ok:
            delay_failures += 1
        if (not carry_ok or not delay_ok) and first_failure == 80:
            first_failure = t
        if t % 4 == 0:
            digits = digits[1:]
        elif t % 2 == 0:
            digits.append(delay)
        core = [digits[i] + digits[len(digits) - 1 - i] for i in range(len(digits))]
        require(len(core) == [49, 49, 50, 50][t % 4], "original width schedule mismatch")
        trace.append({"lap": lap_number, "step": t, "global_step": 80 * lap_number + t,
                      "port": [lo, hi, delay], "input": before, "normalized": normalized,
                      "final_carry": carry, "carry_ok": carry_ok, "delay_ok": delay_ok,
                      "output": list(core)})
    return {"C": core, "carryFailures": carry_failures, "delayFailures": delay_failures,
            "firstFailure": first_failure,
            "ok": carry_failures == 0 and delay_failures == 0, "trace": trace}

def validate_original_candidate(preparation, model):
    z = preparation["generated_instance"]
    halves = [decode_half(bits, model, expected_count=25) for bits in z["lapHalves"]]
    boundaries = [h + list(reversed(h)) for h in halves]
    require(len(boundaries) == 4 and all(len(c) == 50 for c in boundaries),
            "wrong original four-checkpoint widths")
    widths = [50, 49, 49, 50]
    states = [decode_half(bits, model, expected_count=widths[t % 4])
              for t, bits in enumerate(z["stateRows"])]
    require(len(states) == 241 and all(c == list(reversed(c)) for c in states),
            "invalid complete decoded state table")
    for k, row in enumerate(boundaries):
        require(states[80 * k] == row, "decoded checkpoint/state join differs")
    ports = preparation["original_donor_binding"]["selected_ports"]
    current = boundaries[0]
    laps = []
    actual_states = [list(current)]
    original_flags = []
    for lap in range(3):
        result = compact_map_original_semantics(current, ports, lap)
        require(result["ok"] and result["carryFailures"] == 0 and
                result["delayFailures"] == 0 and result["firstFailure"] == 80,
                "original compatibility failed at lap " + str(lap))
        require(result["C"] == boundaries[lap + 1],
                "model/original-map checkpoint mismatch at lap " + str(lap + 1))
        require(len(result["trace"]) == 80, "incomplete original lap trace")
        for t, record in enumerate(result["trace"]):
            global_step = 80 * lap + t
            require(record["global_step"] == global_step and
                    record["input"] == states[global_step] and
                    record["output"] == states[global_step + 1],
                    "original/model full state trace mismatch")
            require(record["carry_ok"] is True and record["delay_ok"] is True,
                    "an original compatibility flag failed")
            original_flags.append(record["carry_ok"] and record["delay_ok"])
            actual_states.append(list(record["output"]))
        laps.append(result)
        current = result["C"]
    require(len(actual_states) == 241 and actual_states == states and
            len(original_flags) == 240 and all(original_flags),
            "incomplete actual original240-step validation")
    head = FIXED["head_binding"]
    require(head["signed_bits"] == z["stateRows"][25][0] ==
            z["head_binding"]["signed_bits"],
            "head bits do not join exact state25/index0")
    head_truths = [int(model[abs(lit)] == (1 if lit > 0 else 2))
                   for lit in head["signed_bits"]]
    require(head_truths == [0, 0, 0, 1, 0] and states[25][0] == 8 and
            actual_states[25][0] == 8 and
            laps[0]["trace"][24]["output"] == actual_states[25] and
            laps[0]["trace"][25]["input"] == actual_states[25],
            "actual C25[0]=8 or five-bit trace join failed")
    require(boundaries[3] == boundaries[0], "actual C240 differs from C0")
    residues = [sum(h) % 9 for h in halves]
    return {"status": "VALIDATED_COMPUTATIONAL_CANDIDATE_NOT_LEAN_PROOF",
            "u": 0, "n": 50, "halves": halves, "rows": boundaries,
            "half_mass_mod9": residues, "selected_mass_filters": [], "laps": laps,
            "all_three_flags": [r["ok"] for r in laps],
            "original_flags": original_flags, "original_validated_steps": 240,
            "state_rows": states,
            "head_binding": head, "head_bit_truths": head_truths,
            "actual_head25": actual_states[25][0],
            "candidate_period": 3, "candidate_rows": boundaries,
            "selected_exact_closure": True, "lower_period_returns_allowed": True,
            "least_period_claim": False, "positive_filters": FIXED["positive_filters"],
            "center_filter": None, "intermediate_distinct_required": False,
            "hard_final_equality_required": True, "inner_port_binding_claim": False,
            "Lean_status": "NOT_EXECUTED", "literal196_entry_claim": False}


def lean_candidate(candidate):
    require(isinstance(candidate, dict) and isinstance(candidate.get("rows"), list) and
            len(candidate["rows"]) == 4, "expected four actual lap rows")
    rows = candidate["rows"]
    require(all(isinstance(row, list) and len(row) == 50 and row == list(reversed(row)) and
                all(type(x) is int and 0 <= x <= 18 for x in row) for row in rows),
            "invalid literal width50 coefficient row")
    require(rows[0] == rows[3], "requires C240=C0; lower-period returns are permitted")
    def literal(row):
        return "[" + ", ".join(str(x) for x in row) + "]"
    lines = [
        "import CompactArbitraryCycle",
        "namespace Root197FreeCenterN50Head8",
        "open Agent120.Neutral LatticeBand P8UniversalPump Rec0Rotation",
        "open Rec0Rotation.CompactArbitraryCycle",
        "set_option autoImplicit false",
        "set_option Elab.async false",
        "set_option maxRecDepth 100000",
        "set_option maxHeartbeats 0",
        "def firstCore : List Nat := " + literal(rows[0]),
        "def secondCore : List Nat := " + literal(rows[1]),
        "def thirdCore : List Nat := " + literal(rows[2]),
        "def cycleRows (j : Nat) : List Nat :=",
        "  if j=1 then secondCore else if j=2 then thirdCore else firstCore",
        "theorem witness : compactCycleCheck 0 3 cycleRows=true := by decide +kernel",
        "theorem core_data :",
        "    firstCore.length=50 ∧ firstCore.reverse=firstCore ∧",
        "    secondCore.length=50 ∧ secondCore.reverse=secondCore ∧",
        "    thirdCore.length=50 ∧ thirdCore.reverse=thirdCore := by decide +kernel",
        "theorem head25_eight :",
        "    (compactRun 0 firstCore 25).1.head?=some 8 := by decide +kernel",
        "theorem seed (q : Nat) (hq : 240≤q) :",
        "    0 < val 10 (template 0 q (replaceCore 0 periodicDonor firstCore)) ∧",
        "      Lychrel 10 (val 10 (template 0 q (replaceCore 0 periodicDonor firstCore))) ∧",
        "      wordIter 240 (template 0 q (replaceCore 0 periodicDonor firstCore)) =",
        "        template 0 (q+3) (replaceCore 0 periodicDonor firstCore) := by",
        "  have hs := compactCycleCheck_seed (u:=0) (k:=3) (F:=cycleRows)",
        "    (by omega) witness q (by omega)",
        "  simpa [cycleRows] using hs",
        "#print axioms witness",
        "#print axioms core_data",
        "#print axioms head25_eight",
        "#print axioms seed",
        "end Root197FreeCenterN50Head8",
        "",
    ]
    return "\n".join(lines)


def lean_candidate_audit():
    lines = [
        "import Candidate",
        "open Agent120.Neutral LatticeBand P8UniversalPump Rec0Rotation",
        "open Rec0Rotation.CompactArbitraryCycle Root197FreeCenterN50Head8",
        "set_option autoImplicit false",
        "set_option Elab.async false",
        "example : compactCycleCheck 0 3 cycleRows=true := witness",
        "example :",
        "    firstCore.length=50 ∧ firstCore.reverse=firstCore ∧",
        "    secondCore.length=50 ∧ secondCore.reverse=secondCore ∧",
        "    thirdCore.length=50 ∧ thirdCore.reverse=thirdCore := core_data",
        "example : (compactRun 0 firstCore 25).1.head?=some 8 := head25_eight",
        "example (q : Nat) (hq : 240≤q) :",
        "    0 < val 10 (template 0 q (replaceCore 0 periodicDonor firstCore)) ∧",
        "      Lychrel 10 (val 10 (template 0 q (replaceCore 0 periodicDonor firstCore))) ∧",
        "      wordIter 240 (template 0 q (replaceCore 0 periodicDonor firstCore)) =",
        "        template 0 (q+3) (replaceCore 0 periodicDonor firstCore) :=",
        "  Root197FreeCenterN50Head8.seed q hq",
        "#print axioms Root197FreeCenterN50Head8.witness",
        "#print axioms Root197FreeCenterN50Head8.core_data",
        "#print axioms Root197FreeCenterN50Head8.head25_eight",
        "#print axioms Root197FreeCenterN50Head8.seed",
        "",
    ]
    return "\n".join(lines)


def validate_preparation(p):
    require(p["schema"] == "p196.n50-center12-head6.preparation01.v1" and
            p["status"] == "GENERATED_AWAITING_INDEPENDENT_FILE_READBACK" and
            p["generation_attempt_id"] == FIXED["preparation_artifact"]["generation_attempt_id"] and
            p["solver_attempt_id"] == FIXED["original_generation"]["solver_attempt_id"],
            "wrong immutable original n50 preparation")
    require(p["selected_call"] == {"n": 50, "u": 0, "laps": 3,
                                   "selectMassThreeCycle": False}, "wrong prepared case")
    for field, key in (("encoder", "encoder"), ("encoder_base", "encoder_base"),
                       ("encoder_inverse", "encoder_inverse"), ("original_map", "original_map"),
                       ("renderer", "renderer")):
        require(p[field] == FIXED["original_input_pins"][key], "original source binding changed: " + field)
    require(p["whole_source_inverse_verified"] is True and
            p["source_inverse_document"]["base"] == FIXED["input_pins"]["encoder_base"] and
            p["source_inverse_document"]["selected"] == FIXED["input_pins"]["encoder"],
            "prepared source inverse differs")
    z = p["generated_instance"]
    application = z["centerApplication"]
    prefix = application["originalPrefix"]
    source_widths = [50, 49, 49, 50]
    output_widths = [49, 49, 50, 50]
    positive_filters = [{"state_time": 25, "coefficient_index": 0, "value": 6}]
    require(prefix == FIXED["original_prefix"] and
            set(prefix) == {"variables", "clauses", "nodes"} and
            all(type(prefix[k]) is int and prefix[k] >= 0 for k in prefix) and
            prefix["variables"] == FIXED["variables"] and prefix["variables"] >= 126 and
            prefix["nodes"] == prefix["variables"] - 126 and
            z["original_node_count"] == prefix["nodes"],
            "original prefix or zero-allocation metadata changed")
    require(z["initialHalf"] == FIXED["initialHalf"] ==
            [[2 + 5*i + bit for bit in range(5)] for i in range(25)],
            "initial half allocation changed")
    require(isinstance(z["lapHalves"], list) and len(z["lapHalves"]) == 4 and
            z["lapHalves"][0] == z["initialHalf"] and
            all(isinstance(h, list) and len(h) == 25 and
                all(isinstance(bits, list) and len(bits) == 5 and
                    all(type(lit) is int and 1 <= abs(lit) <= prefix["variables"]
                        for lit in bits) for bits in h) for h in z["lapHalves"]),
            "invalid original four signed lap arrays")
    require(isinstance(z["stateRows"], list) and len(z["stateRows"]) == 241,
            "missing complete signed state table")
    for t, row in enumerate(z["stateRows"]):
        require(isinstance(row, list) and len(row) == source_widths[t % 4] and
                row == list(reversed(row)) and
                all(isinstance(bits, list) and len(bits) == 5 and
                    all(type(lit) is int and 1 <= abs(lit) <= prefix["variables"]
                        for lit in bits) for bits in row),
                "invalid original signed state row")
    for k, h in enumerate(z["lapHalves"]):
        require(z["stateRows"][80*k] == h + list(reversed(h)),
                "signed state/checkpoint identity differs")
    require(p["original_donor_binding"]["selected_ports"] == FIXED["ports"] and
            p["original_donor_binding"]["ports_pin"] == FIXED["ports_pin"], "ports changed")
    row_bytes = (json.dumps(FIXED["ports"], separators=(",", ":")) + "\n").encode("utf-8")
    require(exact_pin(pin_bytes(row_bytes), FIXED["ports_pin"]), "port-row identity")
    require(len(FIXED["ports"]) == 80 and
            all(len(port) == 3 and port[0] in (0, 1) and port[1] in (0, 1) and
                type(port[2]) is int and 0 <= port[2] <= 9 for port in FIXED["ports"]),
            "invalid fixed ports")
    original = FIXED["original_generation"]
    require(z["variables"] == FIXED["variables"] and z["clauses"] == original["clauses"] and
            z["literal_count"] == original["literals"] and
            z["maximum_variable"] == FIXED["variables"] and
            z["cnf_pin"] == FIXED["original_input_pins"]["cnf"] and
            z["clause_length_histogram"] == original["clause_length_histogram"],
            "immutable original preparation dimensions changed")
    require(FIXED["selected_filters"] ==
            ["actual C25[0]=8; free center; all mass classes"] and
            FIXED["selected_mass_filters"] == [] and
            z["positive_filters"] == FIXED["original_generation"]["positive_filters"] == positive_filters and
            FIXED["positive_filters"] == [{"state_time": 25, "coefficient_index": 0, "value": 8}] and
            FIXED["center_filter"] is None and FIXED["intermediate_distinct_required"] is False,
            "fresh head-only/free-center/all-mass scope changed")
    stages = z["stageMeta"]
    require(z["checkpoints"] == [0, 80, 160, 240] and isinstance(stages, list) and
            len(stages) == 240 and z["original_step_widths_period4"] == output_widths and
            z["source_state_widths_period4"] == source_widths,
            "original step/checkpoint schedule changed")
    previous_variables, previous_clauses = 126, 76
    for i, stage in enumerate(stages):
        require(set(stage) == {"t", "width", "variables", "clauses"} and
                all(type(stage[k]) is int for k in stage) and
                stage["t"] == i and stage["width"] == output_widths[i % 4] and
                previous_variables <= stage["variables"] <= prefix["variables"] and
                previous_clauses <= stage["clauses"] <= prefix["clauses"],
                "original stage metadata differs")
        previous_variables, previous_clauses = stage["variables"], stage["clauses"]
    require(stages[-1]["variables"] == prefix["variables"], "application allocated variables")
    require(application["n"] == 50 and application["u"] == 0 and
            application["laps"] == 3 and application["all_mass"] is True and
            application["hard_final_return"] is True and z["hard_final_equality"] is True,
            "original transition/hard-return provenance changed")
    def append(target, raw):
        unique = list(dict.fromkeys(raw))
        if 1 in unique or any(-lit in unique for lit in unique):
            return
        target.append([lit for lit in unique if lit != -1])
    closure = []
    for initial_bits, final_bits in zip(z["initialHalf"], z["lapHalves"][3]):
        for initial, final in zip(initial_bits, final_bits):
            append(closure, [-initial, final])
            append(closure, [initial, -final])
    require(z["original_return_clauses"] == closure and
            prefix["clauses"] == stages[-1]["clauses"] + len(closure),
            "original C240 hard-return clauses changed")
    initial_clauses = [[1]]
    for bits in z["initialHalf"]:
        initial_clauses.extend([[-bits[4], -bits[3]], [-bits[4], -bits[2]],
                                [-bits[4], -bits[1], -bits[0]]])
    require(z["original_initial_clauses"] == initial_clauses,
            "original constant/domain prefix changed")
    suffix = []
    head = {"state_time": 25, "row_width": 49, "coefficient_index": 0, "value": 6,
            "bit_values_little_endian": [0, 1, 1, 0, 0],
            "signed_bits": z["stateRows"][25][0]}
    require(z["head_binding"] == FIXED["original_generation"]["head_binding"] == head and
            application["head_filter"] == {"state_time": 25, "coefficient_index": 0,
                                           "value": 6, "signed_bits": head["signed_bits"]},
            "original state25/index0 signed-bit join differs")
    require(FIXED["head_binding"] == {**head, "value": 8,
                "bit_values_little_endian": [0, 0, 0, 1, 0]} and
            FIXED["head_binding"]["signed_bits"] == z["stateRows"][25][0],
            "selected head8 does not share the exact original signed nodes")
    original_head_units = [[lit if wanted else -lit]
                           for lit, wanted in zip(head["signed_bits"], head["bit_values_little_endian"])]
    require(original_head_units == FIXED["original_generation"]["head_application_clauses"] ==
                [[-32060], [32063], [32068], [-32073], [32076]] and
            len(z["application_clauses"]) == 1695 and
            z["application_clauses"][-5:] == original_head_units,
            "immutable original head6 suffix provenance differs")
    for bit, wanted in enumerate(FIXED["head_binding"]["bit_values_little_endian"]):
        lit = FIXED["head_binding"]["signed_bits"][bit]
        append(suffix, [lit if wanted else -lit])
    require(FIXED["requested_bit_pin_counts"] == {"center": 0, "head": 5, "total": 5} and
            FIXED["emitted_application_clause_counts"] == {"center": 0, "head": 5, "total": 5} and
            FIXED["application_clauses"] == suffix ==
                [[-32060], [-32063], [-32068], [32073], [32076]] and
            FIXED["clauses"] == prefix["clauses"] + len(suffix) and
            z["original_prefix_cnf_pin"] == FIXED["original_prefix_cnf_pin"],
            "exact head-only suffix or original prefix changed")
    require(p["encoder_calls"] == 1 and p["solver_calls"] == p["native_proof_calls"] == 0,
            "original preparation entry accounting changed")


def verify_source_inverse(inputs, preparation):
    inverse = load_json(inputs / FIXED["input_names"]["encoder_inverse"])
    selected = (inputs / FIXED["input_names"]["encoder"]).read_text(encoding="utf-8")
    original = (inputs / FIXED["input_names"]["encoder_base"]).read_text(encoding="utf-8")
    require(inverse == preparation["source_inverse_document"] and
            inverse["base"] == FIXED["input_pins"]["encoder_base"] and
            inverse["selected"] == FIXED["input_pins"]["encoder"],
            "staged exact source-inverse document differs")
    reverted = selected
    for edit in reversed(inverse["patches"]):
        require(type(edit["before"]) is str and type(edit["after"]) is str and
                reverted.count(edit["after"]) == 1, "nonunique source inverse region")
        reverted = reverted.replace(edit["after"], edit["before"])
    require(reverted == original, "complete original encoder inverse differs")
    return {"status": "PASSED", "encoder": FIXED["input_pins"]["encoder"],
            "original_encoder": FIXED["input_pins"]["encoder_base"],
            "inverse": FIXED["input_pins"]["encoder_inverse"],
            "whole_source_inverse_verified": True, "encoder_calls": 0}


def verify_application_clause_file(path, preparation):
    z = preparation["generated_instance"]
    prefix = FIXED["original_prefix"]
    expected = FIXED["original_prefix_cnf_pin"]
    header = ("p cnf " + str(prefix["variables"]) + " " +
              str(prefix["clauses"]) + "\n").encode("ascii")
    sha = hashlib.sha256(header)
    git = hashlib.sha1(b"blob " + str(expected["bytes"]).encode("ascii") + b"\0")
    git.update(header)
    size = len(header)
    seen = 0
    transition_count = z["stageMeta"][-1]["clauses"]
    initial = z["original_initial_clauses"]
    closure = z["original_return_clauses"]
    suffix = FIXED["application_clauses"]
    initial_seen = return_seen = suffix_seen = 0
    with Path(path).open("rb") as stream:
        actual_header = stream.readline()
        require(actual_header == ("p cnf " + str(FIXED["variables"]) + " " +
                str(FIXED["clauses"]) + "\n").encode("ascii"),
                "derived head-only DIMACS header differs")
        for index, raw in enumerate(stream):
            seen += 1
            if index < prefix["clauses"]:
                sha.update(raw)
                git.update(raw)
                size += len(raw)
                if index < len(initial):
                    require(raw == (" ".join(map(str, initial[index])) + " 0\n").encode("ascii"),
                            "literal original constant/domain clause differs")
                    initial_seen += 1
                if index >= transition_count:
                    offset = index - transition_count
                    require(offset < len(closure), "extra original hard-return clause")
                    require(raw == (" ".join(map(str, closure[offset])) + " 0\n").encode("ascii"),
                            "literal original C240 hard-return clause differs")
                    return_seen += 1
            else:
                offset = index - prefix["clauses"]
                require(offset < len(suffix), "extra head-only application clause")
                require(raw == (" ".join(map(str, suffix[offset])) + " 0\n").encode("ascii"),
                        "literal exact head-only suffix differs")
                suffix_seen += 1
    actual = {"git_blob": git.hexdigest(), "bytes": size, "sha256": sha.hexdigest()}
    require(seen == FIXED["clauses"] and actual == expected and
            initial_seen == len(initial) and return_seen == len(closure) and
            suffix_seen == len(suffix),
            "complete original prefix/domain/return or application readback differs")
    return {"status": "PASSED", "original_prefix_cnf_pin": actual,
            "original_initial_clause_count": len(initial),
            "original_initial_domain_clauses_verified": True,
            "original_return_clause_count": len(closure),
            "original_hard_return_verified": True,
            "application_clause_count": len(suffix),
            "emitted_application_clause_counts": FIXED["emitted_application_clause_counts"],
            "requested_bit_pin_counts": FIXED["requested_bit_pin_counts"],
            "all_state_count": len(z["stateRows"]),
            "center_filter": None, "removed_center_clause_count": 1690,
            "head_binding": FIXED["head_binding"],
            "whole_original_prefix_verified": True,
            "application_suffix_matches": True,
            "added_variables": 0, "added_nodes": 0, "encoder_calls": 0}

def require_qualified_input_binding():
    binding = FIXED["preparation_artifact"]
    require(FIXED["attempt_id"] == "n50-u0-three-lap-free-center-head8-cadical-original01" and
            (FIXED["n"], FIXED["u"], FIXED["laps"]) == (50, 0, 3) and
            binding["status"] == "QUALIFIED_ORIGINAL_N50_CENTER12_HEAD6_PREPARATION01_ARTIFACT",
            "HELD: immutable original preparation artifact is not fully pinned")
    require(binding["repository"] == "taco-jpg/p196-algorithm" and
            binding["generation_attempt_id"] == "n50-u0-three-lap-center12-head6-inputs-original01",
            "wrong original artifact authority")
    require(type(binding["run_id"]) is int and binding["run_id"] > 0 and
            type(binding["artifact_id"]) is int and binding["artifact_id"] > 0 and
            re.fullmatch(r"[0-9a-f]{40}", binding["head_sha"] or "") is not None and
            binding["artifact_name"] ==
                "p196-root197-n50-center12-head6-preparation01-" + str(binding["run_id"]) + "-attempt-1",
            "unbound original run/artifact identity")
    def bound_pin(pin):
        return (isinstance(pin, dict) and set(pin) == {"git_blob", "bytes", "sha256"} and
                type(pin["bytes"]) is int and pin["bytes"] > 0 and
                isinstance(pin["git_blob"], str) and isinstance(pin["sha256"], str) and
                re.fullmatch(r"[0-9a-f]{40}", pin["git_blob"]) is not None and
                re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]) is not None)
    require(all(bound_pin(pin) for pin in FIXED["input_pins"].values()) and
            all(bound_pin(pin) for pin in FIXED["original_input_pins"].values()),
            "HELD: exact derived CNF/DERIVATION or original input pin is unbound")
    archive = binding["archive_pin"]
    require(isinstance(archive, dict) and set(archive) == {"bytes", "sha256"} and
            type(archive["bytes"]) is int and 0 < archive["bytes"] <= binding["maximum_archive_bytes"] and
            re.fullmatch(r"[0-9a-f]{64}", archive["sha256"]) is not None,
            "unbound original archive identity")
    prefix = FIXED["original_prefix"]
    clauses = FIXED["application_clauses"]
    require(FIXED["variables"] == 310572 and FIXED["clauses"] == 1066741 and
            FIXED["literals"] == 2847243 and FIXED["input_pins"]["cnf"]["bytes"] == 22554751 and
            prefix == {"variables": 310572, "clauses": 1066736, "nodes": 310446} and
            clauses == [[-32060], [-32063], [-32068], [32073], [32076]] and
            FIXED["clauses"] == prefix["clauses"] + len(clauses) and
            FIXED["requested_bit_pin_counts"] == {"center": 0, "head": 5, "total": 5} and
            FIXED["emitted_application_clause_counts"] == {"center": 0, "head": 5, "total": 5} and
            FIXED["clause_length_histogram"] == {"1": 486, "2": 352008, "3": 714247} and
            FIXED["center_filter"] is None and FIXED["intermediate_distinct_required"] is False and
            FIXED["selected_mass_filters"] == [] and
            FIXED["positive_filters"] == [{"state_time": 25, "coefficient_index": 0, "value": 8}],
            "fresh prefix-plus-head/free-center dimensions or scope changed")
    old_pin = FIXED["original_prefix_cnf_pin"]
    require(bound_pin(old_pin) and old_pin["bytes"] <= FIXED["input_pins"]["cnf"]["bytes"],
            "unbound complete original clause prefix")
    require(FIXED["preparation_metadata_source"] == {
                "pin": FIXED["original_input_pins"]["preparation"],
                "signed_lap_arrays": "generated_instance.lapHalves",
                "signed_state_arrays": "generated_instance.stateRows",
                "stage_metadata": "generated_instance.stageMeta",
                "original_prefix": "generated_instance.centerApplication.originalPrefix",
                "head_binding": "DERIVATION.json.head_binding",
                "original_head_binding": "generated_instance.head_binding",
                "current_clause_histogram": "DERIVATION.json.clause_length_histogram",
                "current_application_clauses": "DERIVATION.json.application_clauses",
                "no_regeneration": True, "original_preparation_is_unchanged_provenance": True},
            "signed arrays/stages do not bind immutable original preparation")
    role_paths = {
        "cnf": ("instance.cnf", "outputs/instance.cnf"),
        "preparation": ("PREPARATION.json", "outputs/PREPARATION.json"),
        "encoder": ("encoder_center12_head6.js", "inputs/encoder_center12_head6.js"),
        "original_map": ("original_compact_map.js", "inputs/original_compact_map.js"),
        "encoder_base": ("encoder_original.js", "inputs/encoder_original.js"),
        "encoder_inverse": ("ENCODER_INVERSE.json", "inputs/ENCODER_INVERSE.json"),
        "ports": ("PORTS.json", "inputs/PORTS.json"),
        "renderer": ("render_candidate.js", "inputs/render_candidate.js"),
        "input_readback": ("INPUT_READBACK.json", "outputs/INPUT_READBACK.json"),
        "generation_result": ("GENERATION_RESULT.json", "outputs/RESULT.json"),
        "cnf_custody": ("CNF_CUSTODY.json", "outputs/CNF_CUSTODY.json"),
    }
    require(set(FIXED["original_input_names"]) == set(FIXED["original_input_pins"]) == set(role_paths) and
            FIXED["original_input_names"] == {role: pair[0] for role, pair in role_paths.items()} and
            binding["exact_members"] ==
                {name: {"member": "p196-n50-center12-generated01/" + path,
                        "pin": FIXED["original_input_pins"][role]}
                 for role, (name, path) in role_paths.items()},
            "eleven immutable original artifact member/input bindings differ")
    current_names = {role: pair[0] for role, pair in role_paths.items()}
    current_names["derivation"] = "DERIVATION.json"
    current_names["parent_derivation"] = "PARENT_DERIVATION.json"
    require(set(FIXED["input_pins"]) == set(current_names) and
            FIXED["input_names"] == current_names and
            all(FIXED["input_pins"][role] == FIXED["original_input_pins"][role]
                for role in role_paths if role not in ("cnf", "renderer")) and
            FIXED["derivation_schema"] == "p196.n50-free-center-head8.derivation.v1" and
            FIXED["derivation_status"] == "EXACT_ORIGINAL_PREFIX_PLUS_HEAD5",
            "fresh derivative/original provenance role binding differs")
    parent = FIXED["parent_derivation"]
    parent_names = {key: name for key, name in current_names.items() if key != "parent_derivation"}
    require(parent["schema"] == "p196.n50-free-center-head6.derivation.v1" and
            parent["status"] == "EXACT_ORIGINAL_PREFIX_PLUS_HEAD5" and
            parent["input_names"] == parent_names and
            set(parent["input_pins"]) == set(parent_names) and
            all(bound_pin(wanted) for wanted in parent["input_pins"].values()) and
            parent["pin"] == parent["input_pins"]["derivation"] == FIXED["input_pins"]["parent_derivation"] and
            parent["input_pins"]["cnf"]["bytes"] == 22554750 and
            parent["head_binding"] == FIXED["original_generation"]["head_binding"] and
            parent["positive_filters"] == FIXED["original_generation"]["positive_filters"] and
            parent["application_clauses"] == FIXED["original_generation"]["head_application_clauses"] and
            parent["artifact"]["artifact_id"] == 18307830665 and
            parent["artifact"]["run_id"] == 52910637762 and
            parent["artifact"]["head_sha"] == "1d1fcb9fbd4555749a00fff7baf3eae757dfd70b" and
            all(bound_pin(parent[key]) for key in ("adapter_pin", "input_descriptor_pin", "renderer_pin")),
            "exact consumed head6 input parent is not fully pinned")
    require(bound_pin(binding["original_intake"]) and
            all(bound_pin(FIXED["generation_binding"][key]) for key in
                ("control", "input_contract", "bound_preparer", "generator",
                 "source_packet", "source_peer", "output_manifest")) and
            re.fullmatch(r"[0-9a-f]{40}", FIXED["generation_binding"]["preparation_commit"]) is not None and
            all(bound_pin(FIXED["prerequisites"][key]) for key in
                ("head8_scope", "renderer_source_inverse", "input_adapter",
                 "input_data_view", "parent_input_stager", "input_source_contract",
                 "original_artifact_view", "input_transport")) and
            FIXED["previous_application_reference"]["authority_reusable"] is False and
            FIXED["previous_application_reference"]["selected_inputs_reusable"] is False and
            FIXED["previous_application_reference"]["original_prefix_and_signed_state_provenance_reused"] is True,
            "unbound original provenance/fresh source identity")

def verify_preparation_artifact(evidence):
    evidence = Path(evidence).resolve()
    binding = FIXED["preparation_artifact"]
    receipt_path = evidence / "INPUT_TRANSPORT.json"
    metadata_path = evidence / "ARTIFACT_METADATA.json"
    require(receipt_path.stat().st_size <= 2097152 and metadata_path.stat().st_size <= 2097152,
            "oversized artifact receipt/metadata")
    receipt, metadata = load_json(receipt_path), load_json(metadata_path)
    require(receipt["status"] == "VERIFIED_EXACT_PREPARATION_ARTIFACT" and
            receipt["binding"] == binding and
            exact_pin(receipt["archive_pin"], binding["archive_pin"]) and
            receipt["solver_calls"] == receipt["encoder_calls"] == 0,
            "artifact transport was not qualified")
    require(exact_pin(pin_file(evidence / "input-artifact.zip"), binding["archive_pin"]),
            "downloaded original archive changed")
    require(metadata["id"] == binding["artifact_id"] and
            metadata["name"] == binding["artifact_name"] and metadata["expired"] is False and
            metadata["size_in_bytes"] == binding["archive_pin"]["bytes"] and
            metadata["digest"] == "sha256:" + binding["archive_pin"]["sha256"] and
            metadata["workflow_run"]["id"] == binding["run_id"] and
            metadata["workflow_run"]["head_sha"] == binding["head_sha"],
            "original artifact metadata identity differs")
    require(receipt["metadata_pin"] == pin_file(metadata_path) and
            receipt["extracted_files"] ==
                {name: row["pin"] for name, row in binding["exact_members"].items()},
            "artifact file readback manifest differs")
    return receipt_path, metadata_path

def verify_preparation_readback(inputs, artifact_evidence):
    readback = load_json(inputs / FIXED["input_names"]["input_readback"])
    terminal = load_json(inputs / FIXED["input_names"]["generation_result"])
    custody = load_json(inputs / FIXED["input_names"]["cnf_custody"])
    original = FIXED["original_generation"]
    original_pins = FIXED["original_input_pins"]
    require(readback["status"] == terminal["status"] == "PREPARED_EXACT_INPUTS_NO_SOLVER" and
            terminal["schema"] == original["result_schema"] and
            terminal["returncode"] == 0 and terminal["process_calls"] == 1 and
            terminal["encoder_entry_observed"] is True and terminal["verified"] == readback and
            terminal["solver_calls"] == terminal["native_proof_calls"] == 0,
            "immutable original preparation did not qualify")
    require(readback["preparation_pin"] == original_pins["preparation"] ==
                FIXED["input_pins"]["preparation"] and
            readback["cnf_pin"] == original_pins["cnf"] and
            readback["variables"] == original["variables"] and
            readback["clauses"] == original["clauses"] and
            readback["literals"] == original["literals"] and
            readback["original_prefix"] == FIXED["original_prefix"] and
            readback["application_clause_count"] == original["application_clause_count"] and
            readback["original_prefix_cnf_pin"] == FIXED["original_prefix_cnf_pin"] and
            readback["application_suffix_matches"] is True and
            readback["whole_original_prefix_verified"] is True and
            readback["original_initial_domain_clauses_verified"] is True and
            readback["original_hard_return_verified"] is True and
            readback["whole_source_inverse_verified"] is True and
            readback["source_inverse_pin"] == original_pins["encoder_inverse"] and
            readback["all_state_count"] == 241 and
            readback["head_binding"] == original["head_binding"] and
            readback["head_binding_verified"] is True and
            readback["added_variables"] == readback["added_nodes"] == 0 and
            readback["all_mass"] is True and
            readback["positive_filters"] == original["positive_filters"] and
            readback["hard_final_equality"] is True and
            readback["checkpoint_count"] == 4 and readback["original_flag_count"] == 240 and
            readback["encoder_calls"] == 1 and readback["solver_calls"] == 0,
            "immutable original prefix/state provenance differs")
    require(custody["cnf"] == original_pins["cnf"] and
            custody["whole_cnf_readback"] is True and custody["concatenation_verified"] is True and
            custody["ordinary_git_creation"] is False,
            "original artifact-file custody differs")
    parent_cfg = FIXED["parent_derivation"]
    parent_path = inputs / FIXED["input_names"]["parent_derivation"]
    parent = load_json(parent_path)
    require(pin_file(parent_path) == parent_cfg["pin"] == FIXED["input_pins"]["parent_derivation"] and
            parent["schema"] == parent_cfg["schema"] and parent["status"] == parent_cfg["status"] and
            parent["original_cnf_pin"] == original_pins["cnf"] and
            parent["original_prefix_cnf_pin"] == FIXED["original_prefix_cnf_pin"] and
            parent["cnf_pin"] == parent_cfg["input_pins"]["cnf"] and
            parent["preparation_pin"] == original_pins["preparation"] and
            parent["application_clauses"] == parent_cfg["application_clauses"] and
            parent["variables"] == FIXED["variables"] and parent["clauses"] == FIXED["clauses"] and
            parent["literals"] == FIXED["literals"] and
            parent["clause_length_histogram"] == FIXED["clause_length_histogram"] and
            parent["all_state_count"] == 241 and parent["checkpoint_count"] == 4 and
            parent["original_flag_count"] == 240 and
            parent["signed_state_checkpoint_joins_verified"] is True and
            parent["whole_original_prefix_verified"] is True and
            parent["original_hard_return_verified"] is True and
            parent["original_hard_return_clause_count"] == 250 and
            parent["original_initial_clause_count"] == 76 and
            parent["removed_center_clause_count"] == 1690 and
            parent["added_variables"] == parent["added_nodes"] ==
                parent["encoder_calls"] == parent["solver_calls"] ==
                parent["native_proof_calls"] == parent["map_calls"] == 0 and
            parent["center_filter"] is None and parent["intermediate_distinct_required"] is False and
            parent["positive_filters"] == original["positive_filters"] == parent_cfg["positive_filters"] and
            parent["head_binding"] == original["head_binding"] == parent_cfg["head_binding"] and
            parent["original_preparation_artifact"] == FIXED["preparation_artifact"] and
            parent["renderer_pin"] == parent_cfg["renderer_pin"] and
            parent["adapter_pin"] == parent_cfg["adapter_pin"] and
            parent["input_descriptor_pin"] == parent_cfg["input_descriptor_pin"] and
            parent["source_metadata_modified"] is False and
            parent["retained_files"] ==
                {parent_cfg["input_names"][key]: wanted for key, wanted in parent_cfg["input_pins"].items()
                 if key != "derivation"},
            "immutable exact head6 parent derivation differs")
    derived = load_json(inputs / FIXED["input_names"]["derivation"])
    require(derived["schema"] == FIXED["derivation_schema"] ==
                "p196.n50-free-center-head8.derivation.v1" and
            derived["status"] == FIXED["derivation_status"] ==
                "EXACT_ORIGINAL_PREFIX_PLUS_HEAD5" and
            derived["original_cnf_pin"] == original_pins["cnf"] and
            derived["original_prefix_cnf_pin"] == FIXED["original_prefix_cnf_pin"] and
            derived["cnf_pin"] == FIXED["input_pins"]["cnf"] and
            derived["preparation_pin"] == original_pins["preparation"] and
            derived["application_clauses"] == FIXED["application_clauses"] and
            derived["variables"] == FIXED["variables"] and
            derived["clauses"] == FIXED["clauses"] and
            derived["literals"] == FIXED["literals"] and
            derived["clause_length_histogram"] == FIXED["clause_length_histogram"] and
            derived["all_state_count"] == 241 and derived["checkpoint_count"] == 4 and
            derived["original_flag_count"] == 240 and
            derived["signed_state_checkpoint_joins_verified"] is True and
            derived["whole_original_prefix_verified"] is True and
            derived["original_hard_return_verified"] is True and
            derived["removed_center_clause_count"] == 1690 and
            derived["added_variables"] == derived["added_nodes"] == 0 and
            derived["encoder_calls"] == derived["solver_calls"] == derived["native_proof_calls"] == derived["map_calls"] == 0 and
            derived["center_filter"] is None and
            derived["positive_filters"] == FIXED["positive_filters"] and
            derived["intermediate_distinct_required"] is False and
            derived["head_binding"] == FIXED["head_binding"] and
            derived["original_hard_return_clause_count"] == 250 and
            derived["original_initial_clause_count"] == 76 and
            derived["original_preparation_artifact"] == FIXED["preparation_artifact"] and
            derived["renderer_pin"] == FIXED["input_pins"]["renderer"] and
            derived["adapter_pin"] == FIXED["prerequisites"]["input_adapter"] and
            derived["input_descriptor_pin"] == FIXED["prerequisites"]["input_data_view"] and
            derived["source_metadata_modified"] is False and
            derived["retained_files"] ==
                {FIXED["input_names"][key]: wanted for key, wanted in FIXED["input_pins"].items()
                 if key != "derivation"},
            "fresh exact prefix-plus-head derivation differs")
    require(derived["parent_cnf_pin"] == parent_cfg["input_pins"]["cnf"] and
            derived["parent_derivation_pin"] == parent_cfg["pin"] and
            derived["parent_preparation_artifact"] == parent_cfg["artifact"] and
            derived["parent_input_descriptor_pin"] == FIXED["prerequisites"]["input_data_view"] and
            derived["original_input_descriptor_pin"] == parent_cfg["input_descriptor_pin"] and
            derived["parent_head_binding"] == original["head_binding"] and
            derived["replaced_head_clause_count"] == 5 and
            derived["this_derivation_removed_center_clause_count"] == 0 and
            derived["original_transport_receipt_pin"] == parent["original_transport_receipt_pin"] ==
                parent_cfg["artifact"]["exact_members"]["INPUT_TRANSPORT.json"]["pin"] and
            derived["original_artifact_metadata_pin"] == parent["original_artifact_metadata_pin"] ==
                parent_cfg["artifact"]["exact_members"]["ARTIFACT_METADATA.json"]["pin"],
            "current/parent/original derivation lineage differs")
    require(derived["independent_readback"] == {
                "status": "EXACT_ORIGINAL_PREFIX_PLUS_HEAD8_READBACK",
                "cnf_pin": FIXED["input_pins"]["cnf"],
                "original_prefix_cnf_pin": FIXED["original_prefix_cnf_pin"],
                "clauses": FIXED["clauses"], "literals": FIXED["literals"],
                "maximum_variable": FIXED["variables"],
                "clause_length_histogram": FIXED["clause_length_histogram"],
                "head_units": FIXED["application_clauses"],
                "initial_clauses_verified": 76, "hard_return_clauses_verified": 250,
                "all_state_count": 241},
            "independent full target DIMACS readback differs")
    evidence = Path(artifact_evidence).resolve()
    parent_receipt_path = evidence / "PARENT_INPUT_STAGING.json"
    parent_metadata_path = evidence / "PARENT_ARTIFACT_METADATA.json"
    require(parent_receipt_path.stat().st_size <= 2097152 and
            parent_metadata_path.stat().st_size <= 2097152,
            "oversized parent derivation receipt")
    require(pin_file(parent_receipt_path) == derived["parent_staging_receipt_pin"] and
            pin_file(parent_metadata_path) == derived["parent_artifact_metadata_pin"],
            "DERIVATION-bound parent receipt bytes differ")
    parent_receipt, parent_metadata = load_json(parent_receipt_path), load_json(parent_metadata_path)
    binding = parent_cfg["artifact"]
    require(parent_receipt["schema"] == "p196.n50-free-center-head8.parent-input-staging.v1" and
            parent_receipt["status"] == "VERIFIED_EXACT_HEAD6_PARENT_INPUTS" and
            parent_receipt["descriptor_pin"] == FIXED["prerequisites"]["input_data_view"] and
            parent_receipt["transport_source_pin"] == FIXED["prerequisites"]["parent_input_stager"] and
            parent_receipt["binding"] == binding and
            exact_pin(parent_receipt["archive_pin"], binding["archive_pin"]) and
            parent_receipt["metadata_pin"] == pin_file(parent_metadata_path) and
            parent_receipt["staged_input_pins"] == parent_cfg["input_pins"] and
            parent_receipt["parent_derivation_pin"] == parent_cfg["pin"] and
            parent_receipt["parent_cnf_pin"] == parent_cfg["input_pins"]["cnf"] and
            parent_receipt["parent_archive_downloads"] == 1 and
            parent_receipt["original_archive_downloads"] == 0 and
            parent_receipt["original_receipt_bytes_replaced"] is False and
            parent_receipt["original_PREPARATION_modified"] is False and
            parent_receipt["data_transformations"] == 0 and
            parent_receipt["solver_calls"] == parent_receipt["encoder_calls"] ==
                parent_receipt["map_calls"] == parent_receipt["native_proof_calls"] == 0,
            "original parent staging receipt joins differ")
    require(parent_metadata["id"] == binding["artifact_id"] and
            parent_metadata["name"] == binding["artifact_name"] and parent_metadata["expired"] is False and
            parent_metadata["size_in_bytes"] == binding["archive_pin"]["bytes"] and
            parent_metadata["digest"] == "sha256:" + binding["archive_pin"]["sha256"] and
            parent_metadata["workflow_run"]["id"] == binding["run_id"] and
            parent_metadata["workflow_run"]["head_sha"] == binding["head_sha"],
            "original parent artifact metadata differs")
    return derived

def child_limits(cpu):
    os.setsid()
    os.sched_setaffinity(0, {cpu})
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_AS, (FIXED["limits"]["as_bytes"],) * 2)
    resource.setrlimit(resource.RLIMIT_CPU, (FIXED["limits"]["cpu_seconds"],) * 2)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--descriptor", required=True)
    parser.add_argument("--authorization", required=True)
    parser.add_argument("--inputs-dir", required=True)
    parser.add_argument("--input-artifact-evidence", required=True)
    parser.add_argument("--tools-root", required=True)
    parser.add_argument("--runtime-evidence", required=True)
    parser.add_argument("--work-base", required=True)
    args = parser.parse_args()
    base = Path(args.work_base).resolve()
    base.mkdir(parents=True, exist_ok=True)
    work = base / ATTEMPT
    work.mkdir(exist_ok=False)
    result = {
        "schema": "p196.n50-free-center-head8-native-cadical-result.v1",
        "attempt_id": ATTEMPT,
        "status": "PRECHECK_STARTED_NO_SOLVER_ENTRY",
        "solver_calls": 0,
        "formal_Lean_acceptance": False,
        "formal_witness_available": False,
        "candidate_status": "ABSENT",
        "candidate_lean_pin": None,
        "candidate_imported_audit_pin": None,
        "literal196_entry_claim": False,
        "previous_consumed_attempts": FIXED["prior_consumed_attempts"],
        "limits": FIXED["limits"],
        "started_utc": datetime.now(timezone.utc).isoformat(),
    }
    save_json(work / "RESULT.json", result)
    proc = None
    try:
        def handle_sigterm(signum, _frame):
            raise InterruptedError("received SIGTERM; outcome remains UNKNOWN")
        signal.signal(signal.SIGTERM, handle_sigterm)
        descriptor_path = Path(args.descriptor).resolve()
        authorization_path = Path(args.authorization).resolve()
        descriptor_raw = descriptor_path.read_bytes()
        authorization_raw = authorization_path.read_bytes()
        cfg = json.loads(descriptor_raw)
        authorization = json.loads(authorization_raw)
        descriptor_pin = pin_bytes(descriptor_raw)
        authorization_pin = pin_bytes(authorization_raw)
        runner_pin = pin_file(Path(__file__).resolve())
        require(cfg["attempt_id"] == ATTEMPT and cfg["maximum_solver_calls"] == 1,
                "wrong attempt descriptor")
        require(cfg["fixed"] == FIXED, "descriptor/frozen inputs differ")
        require_qualified_input_binding()
        require(exact_pin(runner_pin, cfg["runner"]["pin"]), "runner identity mismatch")
        require(authorization["schema"] == "p196.exact-native-sat-entry-authorization.v1" and
                authorization["status"] == "AUTHORIZED_SINGLE_NATIVE_ATTEMPT" and
                authorization["owner"] == "/root" and
                authorization["attempt_id"] == ATTEMPT and
                authorization["maximum_solver_calls"] == 1 and
                isinstance(authorization["grant_ref"], str) and
                bool(authorization["grant_ref"].strip()),
                "new exact Root entry grant is absent")
        require(exact_pin(descriptor_pin, authorization["descriptor_pin"]),
                "grant does not bind this descriptor")
        require(authorization["cnf_pin"] == FIXED["input_pins"]["cnf"] and
                authorization["solver_sha256"] == FIXED["solver"]["manifest_row"]["sha256"] and
                authorization["preparation_artifact"] == FIXED["preparation_artifact"] and
                authorization["derived_input_artifact"] == cfg["derived_input_artifact"],
                "grant input/solver/original-artifact mismatch")
        stage_exact(descriptor_path, work / "DESCRIPTOR.json", descriptor_pin)
        stage_exact(authorization_path, work / "AUTHORIZATION.json", authorization_pin)
        receipt_path, metadata_path = verify_preparation_artifact(args.input_artifact_evidence)
        stage_exact(receipt_path, work / "INPUT_TRANSPORT.json", pin_file(receipt_path))
        stage_exact(metadata_path, work / "ARTIFACT_METADATA.json", pin_file(metadata_path))
        inputs = work / "inputs"
        inputs.mkdir()
        staged = {}
        for name, filename in FIXED["input_names"].items():
            target = inputs / filename
            staged[name] = stage_exact(Path(args.inputs_dir).resolve() / filename,
                                      target, FIXED["input_pins"][name])
        prep = load_json(inputs / FIXED["input_names"]["preparation"])
        validate_preparation(prep)
        source_inverse_readback = verify_source_inverse(inputs, prep)
        derivation_readback = verify_preparation_readback(inputs, args.input_artifact_evidence)
        for parent_name in ("PARENT_INPUT_STAGING.json", "PARENT_ARTIFACT_METADATA.json"):
            parent_path = Path(args.input_artifact_evidence).resolve() / parent_name
            stage_exact(parent_path, work / parent_name, pin_file(parent_path))
        require(derivation_readback["original_transport_receipt_pin"] == pin_file(receipt_path) and
                derivation_readback["original_artifact_metadata_pin"] == pin_file(metadata_path),
                "derivation/original transport evidence identity differs")
        prepared_histogram = derivation_readback["clause_length_histogram"]
        cnf = inputs / FIXED["input_names"]["cnf"]
        application_readback = verify_application_clause_file(cnf, prep)
        save_json(work / "APPLICATION_PREFIX_VALIDATION.json", application_readback)
        initial_cnf = dimacs_summary(cnf, expected_clause_histogram=prepared_histogram)
        save_json(work / "INPUT_VALIDATION.json", {
            "status": "PASSED",
            "input_pins": staged,
            "dimacs": initial_cnf,
            "port_row": FIXED["ports_pin"],
            "signed_lap_checkpoints": prep["generated_instance"]["lapHalves"],
            "signed_state_metadata_source": FIXED["preparation_metadata_source"],
            "all_state_count": len(prep["generated_instance"]["stateRows"]),
            "original_flag_count": 240,
            "derivation_readback_pin": FIXED["input_pins"]["derivation"],
            "derivation_readback": derivation_readback,
            "head_binding": FIXED["head_binding"],
            "original_head_binding": FIXED["original_generation"]["head_binding"],
            "parent_derivation_pin": FIXED["input_pins"]["parent_derivation"],
            "selected_head_uses_original_signed_nodes": True,
            "original_prefix_cnf_pin": FIXED["original_prefix_cnf_pin"],
            "source_inverse_readback": source_inverse_readback,
            "application_readback": application_readback,
            "center_filter": FIXED["center_filter"],
            "positive_filters": FIXED["positive_filters"],
            "selected_mass_filters": [],
            "hard_final_equality_required": True,
            "intermediate_distinct_required": False,
            "original_preparation_artifact": FIXED["preparation_artifact"],
            "encoder_invocations": 0,
            "original_map_invocations_before_SAT": 0,
        })

        evidence = Path(args.runtime_evidence).resolve()
        runtime_path = evidence / "runtime.json"
        runtime = load_json(runtime_path)
        require(runtime["status"] == "PASSED" and
                runtime["artifact"]["id"] == FIXED["solver"]["artifact_id"] and
                runtime["artifact"]["run_id"] == FIXED["solver"]["original_run_id"] and
                runtime["toolchain"] == "leanprover/lean4:v4.19.0" and
                runtime["tool_builds"] == runtime["provider_compilations"] ==
                runtime["provider_replays"] == 0 and
                runtime["host_library_substitution"] is False,
                "exact tools-only restoration has not passed")
        manifest_path = evidence / "runtime-originals" / "runtime_manifest.json"
        manifest_pin = pin_file(manifest_path)
        require(exact_pin(manifest_pin, FIXED["solver"]["manifest"]),
                "original full runtime manifest identity mismatch")
        manifest = load_json(manifest_path)
        selected = [row for row in manifest["files"]
                    if row["path"] == FIXED["solver"]["manifest_row"]["path"]]
        require(len(selected) == 1, "nonunique/missing original solver manifest row")
        row = selected[0]
        expected = FIXED["solver"]["manifest_row"]
        require(row["type"] == "file" and all(row[key] == expected[key]
                for key in ("path", "mode", "bytes", "sha256")),
                "original solver row mismatch")
        tools_root = Path(args.tools_root).resolve()
        tool_path = tools_root / row["path"]
        require(not tool_path.is_symlink() and stat.S_ISREG(tool_path.lstat().st_mode),
                "solver is not an original regular file")
        solver = tool_path.resolve(strict=True)
        require(solver.is_relative_to(tools_root), "solver escapes restored tools root")
        require(stat.S_IMODE(solver.stat().st_mode) == row["mode"],
                "solver mode mismatch")
        solver_pin = pin_file(solver)
        require(solver_pin["bytes"] == row["bytes"] and
                solver_pin["sha256"] == row["sha256"], "solver bytes changed")
        stage_exact(runtime_path, work / "RUNTIME_RECEIPT.json", pin_file(runtime_path))
        save_json(work / "TOOL_CUSTODY.json", {
            "status": "PASSED",
            "original_manifest": manifest_pin,
            "original_manifest_row": row,
            "solver_path": str(solver),
            "actual_solver_pin": solver_pin,
            "runtime_receipt_pin": pin_file(runtime_path),
            "runtime_artifact_id": FIXED["solver"]["artifact_id"],
            "solver_version_probes": 0,
            "provider_builds": 0,
            "provider_replays": 0,
        })

        allowed_cpus = sorted(os.sched_getaffinity(0))
        require(bool(allowed_cpus), "no available CPU")
        cpu = allowed_cpus[0]
        argv = [str(solver), str(cnf)]
        env = {"LANG": "C", "LC_ALL": "C", "PATH": "/usr/bin:/bin"}
        entry = {
            "schema": "p196.exact-native-sat-start.v1",
            "attempt_id": ATTEMPT,
            "status": "ENTRY_REQUESTED_OUTCOME_UNKNOWN",
            "entry_time_utc": datetime.now(timezone.utc).isoformat(),
            "descriptor_pin": descriptor_pin,
            "authorization_pin": authorization_pin,
            "grant_ref": authorization["grant_ref"],
            "runner_pin": runner_pin,
            "input_pins": staged,
            "solver_pin": solver_pin,
            "argv": argv,
            "cwd": str(work),
            "environment": env,
            "limits": FIXED["limits"],
            "cpu_affinity": [cpu],
            "maximum_solver_calls": 1,
            "retry_policy": "NONE",
        }
        save_json(work / "ENTRY_LATCH.json", entry, exclusive=True)
        save_json(work / "START.json", entry, exclusive=True)
        result.update(status="SOLVER_ENTRY_REQUESTED_UNKNOWN", solver_calls=1)
        save_json(work / "RESULT.json", result)
        stdout_path = work / "solver.stdout"
        stderr_path = work / "solver.stderr"
        timed_out = False
        before_usage = resource.getrusage(resource.RUSAGE_CHILDREN)
        begun = time.monotonic()
        with stdout_path.open("xb") as stdout, stderr_path.open("xb") as stderr:
            proc = subprocess.Popen(argv, cwd=str(work), env=env,
                                    stdin=subprocess.DEVNULL, stdout=stdout, stderr=stderr,
                                    preexec_fn=lambda: child_limits(cpu))
            try:
                remaining = max(0.0, FIXED["limits"]["wall_seconds"] -
                                (time.monotonic() - begun))
                exit_code = proc.wait(timeout=remaining)
            except subprocess.TimeoutExpired:
                timed_out = True
                os.killpg(proc.pid, signal.SIGKILL)
                exit_code = proc.wait(timeout=10)
        after_usage = resource.getrusage(resource.RUSAGE_CHILDREN)
        terminal = {
            "status": "TIMEOUT_UNKNOWN" if timed_out else "PROCESS_TERMINATED",
            "exit_code": exit_code,
            "wall_seconds": time.monotonic() - begun,
            "cpu_user_seconds": after_usage.ru_utime - before_usage.ru_utime,
            "cpu_system_seconds": after_usage.ru_stime - before_usage.ru_stime,
            "maxrss_kib_cumulative_children": after_usage.ru_maxrss,
            "stdout": pin_file(stdout_path),
            "stderr": pin_file(stderr_path),
            "original_argv": argv,
            "original_cwd": str(work),
        }
        save_json(work / "SOLVER_TERMINAL.json", terminal)
        result["terminal"] = terminal
        require(exact_pin(pin_file(cnf), staged["cnf"]), "CNF changed during solve")
        require(pin_file(solver) == solver_pin, "solver changed during solve")
        if timed_out or exit_code not in (10, 20):
            result.update(status="UNKNOWN_NO_EXCLUSION", reason="timeout_or_nonterminal_exit")
            return 2

        parsed = parse_native_output(stdout_path, exit_code)
        if parsed["kind"] == "UNSAT":
            result.update(
                status="COMPUTATIONAL_RESTRICTED_UNSAT_UNCERTIFIED",
                solver_status="UNSAT",
                proof_certificate=None,
                formal_exclusion=False,
                restriction_scope={
                    "n": 50, "u": 0, "laps": 3,
                    "hard_final_equality_required": True,
                    "intermediate_distinct_required": False,
                    "actual_center_filter": FIXED["center_filter"],
                    "selected_mass_filters": [],
                    "positive_filters": FIXED["positive_filters"],
                },
            )
            return 0
        model = parsed["model"]
        model_literals = [i if model[i] == 1 else -i
                          for i in range(1, FIXED["variables"] + 1)]
        save_json(work / "MODEL.json", {
            "status": "COMPLETE_PARSED_SAT_ASSIGNMENT",
            "variables": FIXED["variables"],
            "literals": model_literals,
            "same_assignment_repetitions": parsed["same_assignment_repetitions"],
        })
        checked = dimacs_summary(cnf, model, expected_clause_histogram=prepared_histogram)
        save_json(work / "CLAUSE_VALIDATION.json", checked)
        require(checked["unsatisfied_clauses"] == 0, "SAT model violates frozen CNF")
        candidate = validate_original_candidate(prep, model)
        save_json(work / "CANDIDATE.json", candidate)
        candidate_text = lean_candidate(candidate)
        with (work / "Candidate.lean").open("xb") as stream:
            stream.write(candidate_text.encode("utf-8"))
            stream.flush()
            os.fsync(stream.fileno())
        with (work / "CandidateImportedAudit.lean").open("xb") as stream:
            stream.write(lean_candidate_audit().encode("utf-8"))
            stream.flush()
            os.fsync(stream.fileno())
        result.update(
            status="SAT_VALIDATED_COMPUTATIONAL_CANDIDATE_LEAN_PENDING",
            solver_status="SAT",
            validated_model_variables=FIXED["variables"],
            validated_CNF_clauses=FIXED["clauses"],
            original_compatible_laps=3,
            original_validated_steps=240,
            original_selected_closure=True,
            candidate_period=3,
            lower_period_returns_allowed=True,
            all_state_rows_validated=241,
            actual_head25=candidate["actual_head25"],
            head25_signed_bits=FIXED["head_binding"]["signed_bits"],
            candidate_status="VALIDATED_COMPUTATIONAL_CANDIDATE_LEAN_PENDING",
            least_period_claim=False,
            candidate_lean_pin=pin_file(work / "Candidate.lean"),
            candidate_imported_audit_pin=pin_file(work / "CandidateImportedAudit.lean"),
            hard_final_equality_required=True,
            intermediate_distinct_required=False,
            selected_mass_filters=[],
            positive_filters=FIXED["positive_filters"],
            center_filter=FIXED["center_filter"],
            inner_port_binding_claim=False,
            formal_exclusion=False,
            original_scalar_validator="direct_integer_transcription_of_pinned_compactMap_only",
        )
        return 0
    except BaseException as error:
        if proc is not None and proc.poll() is None:
            try:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.wait(timeout=10)
            except BaseException as cleanup_error:
                result["child_cleanup_error"] = repr(cleanup_error)
        result.update(
            status="UNKNOWN_NO_EXCLUSION" if result["solver_calls"] else
                   "PRECHECK_BLOCKED_NO_SOLVER_ENTRY",
            error={"type": type(error).__name__, "message": str(error),
                   "traceback": traceback.format_exc()},
            formal_exclusion=False,
        )
        return 2
    finally:
        result["ended_utc"] = datetime.now(timezone.utc).isoformat()
        try:
            outputs = []
            for path in sorted(work.rglob("*")):
                if path.is_file() and path.name not in ("RESULT.json", "OUTPUT_MANIFEST.json") \
                        and not path.name.endswith(".tmp"):
                    require(not path.is_symlink(), "unexpected output symlink")
                    outputs.append({"relative_path": path.relative_to(work).as_posix(),
                                    "original_local_path": str(path), "pin": pin_file(path)})
            manifest_pin = save_json(work / "OUTPUT_MANIFEST.json", {
                "schema": "p196.exact-native-sat-output-manifest.v1",
                "attempt_id": ATTEMPT,
                "outputs": outputs,
                "original_receipt_paths_rewritten": False,
                "cleanup_performed": False,
            })
            result["output_manifest_pin"] = manifest_pin
        except BaseException as export_error:
            result["output_manifest_error"] = repr(export_error)
            result["status"] = "UNKNOWN_NO_EXCLUSION" if result["solver_calls"] else \
                               "PRECHECK_BLOCKED_NO_SOLVER_ENTRY"
        save_json(work / "RESULT.json", result)
        print(json.dumps({
            "attempt_id": ATTEMPT,
            "status": result["status"],
            "solver_calls": result["solver_calls"],
            "result_path": str(work / "RESULT.json"),
            "result_pin": pin_file(work / "RESULT.json"),
        }, sort_keys=True), flush=True)
        if "output_manifest_error" in result:
            return 2

if __name__ == "__main__":
    sys.exit(main())
