"""Inert template for the original-P196 strengthened-profile runtime evidence gate.

This is a source-only .py.template; it is not installed as an active guard.
FROZEN_MANIFEST_SHA256 is intentionally None. All public operations refuse while
that literal or any original proof/control acceptance remains unbound.
A separately reviewed populated child, genuine evidence copy/readback and the
constructor's ordinary final review are required before replacing the old guard.
No compiler, checker, adapter, control program or solver is imported or invoked.
"""
from pathlib import Path, PurePosixPath
import hashlib, json, os, re

SCHEMA = "p196-profile-strengthened-proof-pin-v1"
MANIFEST_SCHEMA = "p196-profile-strengthened-frozen-evidence-v1"
PROJECT = "ProfileStrengthenedWitness"
ORDER = "cutoff21-then-init-only-then-z-group-projection-then-rc-route-projection"
PROOF_DIRECTORY = "dfa196_search/profile_strengthened_proof"
PIN_FILE = "profile_strengthened_gate_pin.json"
IDENTITY_FILE = "profile_strengthened_gate_identity.json"
BINDING_PATH = "dfa196_search/direct36_strengthened_profile_binding.json"
DRIVER_PATH = "dfa196_search/run_actual196_direct36_strengthened_profile.py"
DRIVER_COPY = PROOF_DIRECTORY + "/bound_constructor_driver.py.txt"
BINDING_COPY = PROOF_DIRECTORY + "/bound_constructor_binding.json"
ORIGINAL_UNCONDITIONAL_GUARD_SHA = "b2574665749b31ec02996c939cf4f27957a778f359d28385f42d403b16b9dff6"
ORIGINAL_BINDING_RAW_SHA = "7b0722f03eb47895cd8aea0bcf82a5bb8a4658a8795fac25414669e4840fb3a9"
BINDING_WITHOUT_NEW_PIN_CANONICAL_SHA256 = "1834fd90fa4d391bd9ba3a83db6a3734dff305bf8ddaac991d1d6671e04f3d44"
FROZEN_MANIFEST_SHA256 = "0022bad08a3e5337d6dc965b9ca4f5666e814f7080722f8c7ac5b48938392c30"
FROZEN_MANIFEST_BYTES = 65900
EMPTY_SHA = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
COMPILER_SHA = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_SHA = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
HELPER_SHA = "6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c"
MEMORY_LIMIT = 8589934592
ORIGINAL_ROOT = "/workspace/scratch/41adaf5a294f"
ORIGINAL_BASE = ORIGINAL_ROOT + "/anchored_successor_normalization/native/lean"
ORIGINAL_TOOLCHAIN = ORIGINAL_ROOT + "/anchored_successor_normalization/toolchain/lean-4.19.0-linux"
ORIGINAL_CHECKER = ORIGINAL_ROOT + "/anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
OLD_GATES = json.loads(r'''[
  "incoming_profile_gate",
  "anchored_successor_gate",
  "reachable_cutoff_gate",
  "inactive_tail_gate",
  "inactive_profile_gate",
  "reverse_profile_gate"
]''')
INHERITED_SNAPSHOT_CANONICAL_SHA256 = "135e27f9b3b60f03ca9aed9795d32c92a403204f61ddb22133de49bcb02131dc"
INHERITED_GUARD_FILES = json.loads(r'''[
  {
    "path": "dfa196_search/anchored_successor_gate.py",
    "bytes": 27350,
    "sha256": "d8f3295e6bacdf1b98ff275ff86a82a301d0a4a00d8e23b21547327a097f8d9b"
  },
  {
    "path": "dfa196_search/inactive_profile_gate.py",
    "bytes": 40521,
    "sha256": "73c079b8d6648aa03a7a221ba8aef9beadfff3ccb9769656fdd25726245c6583"
  },
  {
    "path": "dfa196_search/inactive_tail_gate.py",
    "bytes": 35778,
    "sha256": "3694471c69bf90e8bb7c4de827379c1624566a34fdf9f84e057bb9ce139b7aa4"
  },
  {
    "path": "dfa196_search/incoming_profile_gate.py",
    "bytes": 21849,
    "sha256": "2318dc35aa75ecb6a87cf3e6b46f4483dec921d3678948dfcee924f72b1c5543"
  },
  {
    "path": "dfa196_search/reachable_cutoff_gate.py",
    "bytes": 32681,
    "sha256": "dcd7e774ac14731f1b8346685cce5d78a0268959652bb89d104ff2fb82e3a325"
  },
  {
    "path": "dfa196_search/reverse_profile_gate.py",
    "bytes": 44700,
    "sha256": "1f2843876d1588723be2359e8d904b3c6d431b08d1376a64cfb4b8563612caec"
  },
  {
    "path": "dfa196_search/source_union_gate.py",
    "bytes": 7955,
    "sha256": "b47f8d2f9c165de9958e45b27947c5e4c1099198d254e5728e7c7e7577e33726"
  }
]''')
CONSTRUCTOR_FILES = json.loads(r'''[
  {
    "path": "dfa196_search/cutoff21_adapter.py",
    "bytes": 3993,
    "sha256": "cacc65d5cd73727955db842d154a5ae6c7daa451a77890673c0b809318d80271"
  },
  {
    "path": "dfa196_search/direct36_strengthened_profile_records.py",
    "bytes": 27423,
    "sha256": "08cc2a3bcd757828b9689a7b29e11326689e82839c1755c12b3f9527b6f274e3"
  },
  {
    "path": "dfa196_search/prefix_exclusion_direct36_strengthened_profile.py",
    "bytes": 8070,
    "sha256": "7bb2d3294ffb3bb87d7a2dad877924ecd7c12af330a569354b48568807ec7ece"
  },
  {
    "path": "dfa196_search/profile_output_projection_adapter.py",
    "bytes": 15079,
    "sha256": "9672eaa3e149edb34a311c335d5e23d3e17952b079f534ef3756479e88f19117"
  },
  {
    "path": "dfa196_search/profile_rc_init_only_adapter.py",
    "bytes": 8260,
    "sha256": "0da2e23ba756748a733a58cc05df25c10d0c645d34eaf54e20358019c8c181fd"
  },
  {
    "path": "dfa196_search/profile_rc_route_projection_adapter.py",
    "bytes": 16135,
    "sha256": "878d3134d941b736e5ac48e5f9525bb14cc1b62098b3c89a002b665b9afb244b"
  },
  {
    "path": "dfa196_search/run_actual196_direct36_strengthened_profile.py",
    "bytes": 46046,
    "sha256": "efe85480705c831eccf8c546c74fd8da58dcb97d09c85ff1d29df86a8fa5b992"
  }
]''')
SPECS = json.loads(r'''[
  {
    "key": "cutoff21",
    "short": "ReachableCutoffLowerBound",
    "module": "P196.FoldedDFAMonitor.AnchoredReachableOrder.ReachableCutoffLowerBound",
    "source_sha256": "b8d088a4432b2a9546e399faad7b4dd3e0fbd21c68ed6f2989ca0f9c2ba5be54",
    "endpoints": [
      "Agent104.DFASafety.AnchoredReachableOrder.ReachableCutoffLowerBound.run_restrict_prefix_valid",
      "Agent104.DFASafety.AnchoredReachableOrder.ReachableCutoffLowerBound.accepts_restrict_prefix_valid",
      "Agent104.DFASafety.AnchoredReachableOrder.ReachableCutoffLowerBound.accepts_restrict_prefix_foldPrefix",
      "Agent104.DFASafety.AnchoredReachableOrder.ReachableCutoffLowerBound.closed_restrict_prefix_iff",
      "Agent104.DFASafety.AnchoredReachableOrder.ReachableCutoffLowerBound.safe_restrict_prefix_iff",
      "Agent104.DFASafety.AnchoredReachableOrder.ReachableCutoffLowerBound.twenty_one_reachable_states",
      "Agent104.DFASafety.AnchoredReachableOrder.ReachableCutoffLowerBound.state20_active",
      "Agent104.DFASafety.AnchoredReachableOrder.ReachableCutoffLowerBound.concrete_reverse_witness_above_twenty"
    ],
    "closure_modules": 79,
    "object_sha256": "128c0f02bc9e0874234a42ed7bd76306c76d1a5d0a5245d9b6014ed7d6ef03e8",
    "object_bytes": 143904,
    "compile_receipt_sha256": "0e90538ccde95903dfad2e253d737e34d01617e267039becee007d53c17b0d1a",
    "compile_harness_sha256": "a7cf91d15da8977954a51d1a479099e95bdf5dfe0bccc69c4f205e15c940a057",
    "compile_command": [
      "/workspace/scratch/41adaf5a294f/anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean",
      "-j1",
      "-s262144",
      "-DwarningAsError=true",
      "-o",
      "/tmp/p196_reachable_cutoff_lower_bound_compile_staging/ReachableCutoffLowerBound/attempt_0001/module.olean",
      "/workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean/P196/FoldedDFAMonitor/AnchoredReachableOrder/ReachableCutoffLowerBound.lean"
    ],
    "compile_protection_sha256": "dede0b6974ea0d63d11e051b640a8675d630ac7a16464f0b552d5c0cd45441eb",
    "primary_sha256": "e83d49aa4d81b2098158679ea6f1fccd9c2f45935f285f3f0be546a409dadb55",
    "primary_schema": "p196-reachable-cutoff-lower-bound-full-verification-v1",
    "official_receipt_sha256": "4679d4b25a005d3ef4584768430bce8e88964316f95f6acac05d85f655709d98",
    "invocation_receipt_sha256": "53d36b0be7ad3bae0cacef387344e80c26307ff7c20422fecf199212ff2548b2",
    "invocation_schema": "p196-reachable-cutoff-lower-bound-recovery-invocation-v1",
    "plan_sha256": "0811e3e4d376ea94601804aa2d7a87bc4e10b380ff8682f8aea2c37637b09ccf",
    "wrapper_sha256": "af4b5efe23c67e86f9d52785f289669f9f052e3ad9f3b2238c49496460d8b50e",
    "execution_review_sha256": "d285b21b80e0528c1749216b2154bf7bcd0e6d275f78c551ac22f7ac18637821",
    "protected_map_sha256": "1ee3dfdb8d35ef286e6854e60c255aba9a565b6bfd165a96b3c2ba2fe34f32b9",
    "protected_map_count": 974,
    "prior_unknown_official_attempts": 1,
    "first_replay_field": "first_successful_official_replay",
    "acceptance_state": "FULL_PASS_EXISTING_EVIDENCE"
  },
  {
    "key": "rc_least_witness",
    "short": "ProfileRcLeastWitness",
    "module": "P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileRcLeastWitness",
    "source_sha256": "91f37554364dc0207065cc1c323a62a199db8295fe5211718248b19f06d4da01",
    "endpoints": [
      "Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.reach_subset",
      "Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.reach_unfold",
      "Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.reach_initial_iff",
      "Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.reach_direct_rows",
      "Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.reach_rows",
      "Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.reach_route_predecessor",
      "Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.supported_least_rows",
      "Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.concrete_profile_least_witness"
    ],
    "closure_modules": 79,
    "object_sha256": "76385503c9ba6c86179c1f52acb352ae18d8e4dcba723d5e919ad1c6b76c9117",
    "object_bytes": 383504,
    "compile_receipt_sha256": "8f5fde4588be5a25968b7abe91c455d91f42dee5ba6879094ad0e4d82cbd6f9a",
    "compile_harness_sha256": "7b9b7faae0ceda9f6a20ee457a993e5f2c0a3e7e11994bc1223a32802b82b5da",
    "compile_command": [
      "/workspace/scratch/41adaf5a294f/anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean",
      "-j1",
      "-s262144",
      "-DwarningAsError=true",
      "-o",
      "/tmp/p196_profile_rc_least_witness_compile_staging/ProfileRcLeastWitness/attempt_0001/module.olean",
      "/workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean/P196/FoldedDFAMonitor/AnchoredReachableOrder/ProfileRcLeastWitness.lean"
    ],
    "compile_protection_sha256": "3a00fca895062b35758332148c5e7fa5f90eda0e380d811113013b9903f77e51",
    "primary_sha256": "916736737e1093a83f87ee42dbfc087edd94b6ebfad7f8a9cb4d7c642a802b1e",
    "primary_schema": "p196-profile-rc-least-witness-full-verification-v1",
    "official_receipt_sha256": "5648eca9cd6fb7637c1f700b9e609711f2bee5d0928642c808dbf9560505b622",
    "invocation_receipt_sha256": "3a5a22996bf0b29dd07d2c874d3005fe58f50b15f65f2add3130e5a2e43b1a77",
    "invocation_schema": "p196-profile-rc-least-witness-first-replay-invocation-v1",
    "plan_sha256": "e1829364783888bdb399d4da56a652d0092f35e6da00bd45e3aafa1104ee66d3",
    "wrapper_sha256": "910616907cc6184e67d84ae92873a1ca74bee5ab3076c7ee2a961baf048f4c92",
    "execution_review_sha256": "e9ae60b64c4da6aba48362f1e5939df701cb1deb68d7e8f7b8721ce53c7852fa",
    "protected_map_sha256": "a9ea164bb6bea184a5ba490ead5524cc5ec518db5276171d2e445d9ba78e4bb9",
    "protected_map_count": 968,
    "prior_unknown_official_attempts": 0,
    "first_replay_field": "first_official_replay",
    "acceptance_state": "FULL_PASS_EXISTING_EVIDENCE"
  },
  {
    "key": "output_support",
    "short": "ProfileOutputSupport",
    "module": "P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileOutputSupport",
    "source_sha256": "9a258782c2da703bf5d4ee077015375af9e9f63dec34d34c52317ae2ec07c6d9",
    "endpoints": [
      "Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.OutputSupport.canonical_output_subset",
      "Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.OutputSupport.canonical_output_rows",
      "Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.OutputSupport.output_projection_clause_iff",
      "Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.OutputSupport.projection_rows_of_reverse",
      "Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.OutputSupport.guarded_output_reverse",
      "Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.OutputSupport.output_iff_of_rows",
      "Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.OutputSupport.supported_output_rows",
      "Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.OutputSupport.concrete_profile_output_witness"
    ],
    "closure_modules": 80,
    "object_sha256": "fe3bddeb0188fadc0096c4681013696531f9a0e6ac7c59ba404a438db45c731b",
    "object_bytes": 323648,
    "compile_receipt_sha256": "8fdefb3328c427b6543b1ed86abc37ef35efbc78b5fdbb10560c0834e740289c",
    "compile_harness_sha256": "59261a5c95cefd1f417a7dcb68920774a7dec1cdab2531876b67df234545e913",
    "compile_command": [
      "/workspace/scratch/41adaf5a294f/anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean",
      "-j1",
      "-s262144",
      "-DwarningAsError=true",
      "-o",
      "/tmp/p196_profile_output_support_compile_staging/ProfileOutputSupport/attempt_0001/module.olean",
      "/workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean/P196/FoldedDFAMonitor/AnchoredReachableOrder/ProfileOutputSupport.lean"
    ],
    "compile_protection_sha256": "9ac3ed51b121c725e0a70add7da37831cc4372d3bf95c0554318112a5201812b",
    "primary_sha256": "c5185247d4db3ba334813e467a10947579a0f808df497db7124ac64b87f17bd9",
    "primary_schema": "p196-profile-output-support-full-verification-v1",
    "official_receipt_sha256": "09b1cc40162a05229517ba7f179de4f89975fb41bf83c9a4a8f8c90086d82561",
    "invocation_receipt_sha256": "9179300fe4dbd7765f3ff67f1b273473c88a01449276ff11407374badd05580f",
    "invocation_schema": "p196-profile-output-support-first-replay-invocation-v1",
    "plan_sha256": "319bca8fb9cccf58e09aa9c9d1a8f6320508ca041dec1bcc73286ec2712d3d95",
    "wrapper_sha256": "868d26c0e3f8cfbf4c27a3c1d05c8de52057f4fc22900be4f13a3ebe22955e89",
    "execution_review_sha256": "9fb29a4f310f9804fdfc550904b30b20390d9c61ef0db5b57dba3d798f910223",
    "protected_map_sha256": "d4839c10a913496599f08218e460f305a6574a03a517eebefa7e29cba4baebf0",
    "protected_map_count": 1120,
    "prior_unknown_official_attempts": 0,
    "first_replay_field": "first_official_replay",
    "acceptance_state": "FULL_PASS_EXISTING_EVIDENCE"
  },
  {
    "key": "rc_route_projection",
    "short": "ProfileRcRouteProjection",
    "module": "P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileRcRouteProjection",
    "source_sha256": "ccbc4df255d6150e4945d377ed7b5de0267ab6be5f437610a2c9dc72fb5c280b",
    "endpoints": [
      "Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.RouteProjection.route_predecessor_implies_projection",
      "Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.RouteProjection.reach_projected_rows",
      "Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.RouteProjection.noninitial_projected_clause",
      "Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.RouteProjection.full_and_projected_rows"
    ],
    "closure_modules": 80,
    "object_sha256": "3fbed90b141cac5de39cde96c1b16c0335405eaef5c2ef63b4143e71ee234ff8",
    "object_bytes": 52368,
    "compile_receipt_sha256": "02deb1dbbf31efc9763eb2360205091bd63718aac3f33cfc807b131cd6d4ab43",
    "compile_harness_sha256": "98dd5da89d8f6ef7384e48c5ca437c01d41c8b6449500ea64fe9adb0f3c4f4b0",
    "compile_command": [
      "/workspace/scratch/41adaf5a294f/anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean",
      "-j1",
      "-s262144",
      "-DwarningAsError=true",
      "-o",
      "/tmp/p196_profile_rc_route_projection_compile_staging/ProfileRcRouteProjection/attempt_0001/module.olean",
      "/workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean/P196/FoldedDFAMonitor/AnchoredReachableOrder/ProfileRcRouteProjection.lean"
    ],
    "compile_protection_sha256": "c9403a83eb18d575eeebc55c21490b030edcefa936af66961911ec22a6003b91",
    "primary_sha256": "d191955b87078de8d2d337fb11535477dad7863a43e329ed26dfd5f6aaee61ba",
    "primary_schema": "p196-profile-rc-route-projection-full-verification-v1",
    "official_receipt_sha256": "1fca617ec5b3b5594a6cd0013c24be1b9dcc036082b714c544d00c48337bcb82",
    "invocation_receipt_sha256": "f906a02bb0abcd49490b80d4226b98d96f232b1b65eda1096731662e6db5fba7",
    "invocation_schema": "p196-profile-rc-route-projection-first-replay-invocation-v1",
    "plan_sha256": "b38d83ef93ea59bd75fb89318c8aeffb26183aa8e497ed85685ad1dc47dc9626",
    "wrapper_sha256": "f0fe4c413ffef8a0e6974a3471886f596234562d092476f09993f4c7fd242277",
    "execution_review_sha256": "b937f325d0c55f53d11f2db1f79d1720f77c7d5e4eff13c6b71740383ba653fc",
    "protected_map_sha256": "73c533c9b72d69c57debb9aaf539cb7dd9f759872a3992e85fa81a061a10fd6c",
    "protected_map_count": 1153,
    "prior_unknown_official_attempts": 0,
    "first_replay_field": "first_official_replay",
    "acceptance_state": "FULL_PASS_EXISTING_EVIDENCE"
  },
  {
    "key": "joint_witness",
    "short": "ProfileStrengthenedWitness",
    "module": "P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileStrengthenedWitness",
    "source_sha256": "470cfcae189c67c674eab2c7a2b1ce98e93c1d9ec64a1b96d440346f4338baca",
    "endpoints": [
      "Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.StrengthenedWitness.concrete_strengthened_witness"
    ],
    "closure_modules": 83,
    "object_sha256": "de56bd45618e070dd8b7eb8701bb2c460e870caab4b602e511eeb49f35c3a01e",
    "object_bytes": 203512,
    "compile_receipt_sha256": "d44ff77e94628a1f81ee22352cbe04dbbd2f7aaedbc87dc7c29891af0336cc7b",
    "compile_harness_sha256": "92b6b9ccd36ee67dbd3097dd9b8f335197dec58d41a1755b016719fc63c793e8",
    "compile_command": [
      "/workspace/scratch/41adaf5a294f/anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean",
      "-j1",
      "-s262144",
      "-DwarningAsError=true",
      "-o",
      "/tmp/p196_profile_strengthened_witness_compile_staging/ProfileStrengthenedWitness/attempt_0001/module.olean",
      "/workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean/P196/FoldedDFAMonitor/AnchoredReachableOrder/ProfileStrengthenedWitness.lean"
    ],
    "compile_protection_sha256": "b0b225e6789c6399cea57a3c7e7841b50ce00565ed2c34489a9fd3b1b526ee28",
    "primary_sha256": "8f2a95a6104d2bed95dc2b9fb6875b61d2eb43a8eb7cf0b5659ffa65481d25d5",
    "primary_schema": "p196-profile-strengthened-witness-full-verification-v1",
    "official_receipt_sha256": "354c33df6c5ee4a516df06d19c28d1ee198472afdaf32770235bf5a9f20dbc08",
    "invocation_receipt_sha256": "c369a0d127992a1a973377c988c11cbaeb3471f30e878a276a0cb6448d74dec9",
    "invocation_schema": "p196-profile-strengthened-witness-first-replay-invocation-v1",
    "plan_sha256": "f8e3dc320d128e949a86161fe545491216714881e360ae188a2261264585e502",
    "wrapper_sha256": "60e6e7262d7503842c32a3f7ece48b0c00864f915806c7a94a75cf7e5e8cebbf",
    "execution_review_sha256": "225bd1faa80db0ed2092223f49ead8787ffbaba0ef3dbb3ea0410e9caa6abf30",
    "protected_map_sha256": "9d36c6a7bd7fff6058de4556629ea2121677a3421f7e562b47bd95fb9da42a91",
    "protected_map_count": 1701,
    "prior_unknown_official_attempts": 0,
    "first_replay_field": "first_official_replay",
    "acceptance_state": "FULL_PASS_EXISTING_EVIDENCE"
  }
]''')
UNIT_CONTROL_FILES = json.loads(r'''[
  {
    "name": "control_plan.json",
    "bytes": 3065,
    "sha256": "674c2eeb2df2d9dbde17fc927a248d008842a3d874f15a296e7853110d9771e2"
  },
  {
    "name": "controls.py.txt",
    "bytes": 18220,
    "sha256": "97fdff5aea2b0ab7f5b0516c312434d8fbdd64a2a735f2bee0bfadc7ef80c887"
  },
  {
    "name": "execution_review.json",
    "bytes": 5049,
    "sha256": "7db7fff6a64f766e6aee84ff8f057b4e23ed368e430f98d0f680711790453617"
  },
  {
    "name": "source_review.json",
    "bytes": 8731,
    "sha256": "dd78c00c733fb2df84eeae477ed53b54959709910d8b9a63c7d8f498011835b7"
  },
  {
    "name": "actual_review.json",
    "bytes": 3941,
    "sha256": "a0a83d867d72c1f54468d57b2149ced8e4075cca7172386db6682f56d4367b4c"
  },
  {
    "name": "receipt.json",
    "bytes": 31511,
    "sha256": "354d6be23fa7caf57339520e5176b98ae5686cb91de73668ac315d356c82f434"
  },
  {
    "name": "invocation.json",
    "bytes": 810,
    "sha256": "c218b48a619180b16214a9e88777be468277b7c749de4c42ca08e5469778d614"
  },
  {
    "name": "provider.json",
    "bytes": 17130,
    "sha256": "7ccc94dea63b7b3807dd98f63f691e73f989fed8fee8ac19033dcc249943b356"
  }
]''')
SHARED_CONTROL_PROGRAM_SHA = "a946afd2854b5c1b1fc1d24b1fe0380209af4d45d0711b26a3718771d50648bf"
SHARED_CONTROL_PLAN_SHA = "5a5e3173bf4f7a53cfb6b16e999875f6906a6429ff74f3038de0ce3ed70eba43"
SHARED_CONTROL_SOURCE_REVIEW_SHA = "8f33c18bc3fcffeb78ebeb91b1155ed64edaba0742b6644381303ec19fe0fe2f"
SHARED_CONTROL_RESULT_SHA = "717147606bd1518a596159458fdcd1c8e7d48f15ddb48ff3f7633f61fb885ea4"
SHARED_CONTROL_INVOCATION_SHA = "936b8101655f2a82542ac3250623ec46a661a058ecf41f9c41bfe83ae2a3b9f8"
SHARED_CONTROL_ACTUAL_REVIEW_SHA = "5d6dce81a31f3b17e6aa41af329d811d7b838c82e0b773032341a87ef5e18260"
INTEGRATION_REVIEW_SHA = "9e206ad57312cbb6316730c4f5eba32d647fc359e3b5946f22d92fa05139c394"
PROOF_FIELDS = ["source", "object", "source_snapshot", "compile_receipt", "compile_log",
    "official_receipt", "replay_log", "audit_source", "audit_log", "invocation_receipt",
    "primary", "plan", "wrapper", "helper", "execution_review", "protected_snapshot"]


def need(ok, message):
    if not ok:
        raise ValueError(message)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def _path(root, relative):
    need(isinstance(relative, str) and "\\" not in relative,
         "A literal relative proof path is required")
    p = PurePosixPath(relative)
    need(relative == p.as_posix() and not p.is_absolute() and
         p.parts and all(part not in ("", ".", "..") for part in p.parts),
         "Unsafe proof path")
    result = root.joinpath(*p.parts)
    need(result.resolve().is_relative_to(root.resolve()),
         "Proof evidence leaves its owned directory")
    return result

def _raw(root, entry, expected=None, proof=False):
    need(isinstance(entry, dict) and set(entry) == {"path", "bytes", "sha256"},
         "Exact raw-file binding is required")
    need(type(entry["bytes"]) is int and entry["bytes"] > 0 and
         isinstance(entry["sha256"], str) and
         re.fullmatch(r"[0-9a-f]{64}", entry["sha256"]) and
         entry["sha256"] != EMPTY_SHA, "Empty or malformed evidence binding")
    if proof:
        need(entry["path"].startswith(PROOF_DIRECTORY + "/"),
             "New evidence must remain in the owned proof directory")
    if expected is not None:
        need(entry["sha256"] == expected, "Reviewed evidence identity changed")
    path = _path(root, entry["path"])
    need(path.is_file() and path.stat().st_size == entry["bytes"],
         "Bound evidence is absent or has another size: " + entry["path"])
    raw = path.read_bytes()
    need(len(raw) == entry["bytes"] and digest(raw) == entry["sha256"],
         "Bound evidence bytes changed: " + entry["path"])
    return raw

def _json(root, entry, expected=None, proof=False):
    return json.loads(_raw(root, entry, expected, proof))

def _audit(raw, endpoints):
    observed = {}
    order = []
    text = raw.decode("utf-8")
    position = 0
    pattern = re.compile(
        r"\s*'([^'\r\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*")
    while position < len(text):
        match = pattern.match(text, position)
        need(match is not None, "Unexpected fresh axiom-audit output")
        name, values = match.groups()
        need(name not in observed, "Duplicate axiom-audit endpoint")
        axioms = [] if values is None else [v.strip() for v in values.split(",") if v.strip()]
        need(len(axioms) == len(set(axioms)) and set(axioms) <= ALLOWED_AXIOMS,
             "Unapproved or duplicate axiom")
        observed[name] = axioms
        order.append(name)
        position = match.end()
    need(order == endpoints, "Fresh axiom audit does not cover the exact ordered endpoints")
    return observed

def _write_new(root, relative, raw):
    target = _path(root, relative)
    target.parent.mkdir(parents=True, exist_ok=True)
    need(target.resolve().is_relative_to(root.resolve()), "Copy target leaves owned run directory")
    with target.open("xb") as handle:
        handle.write(raw)
        handle.flush()
        os.fsync(handle.fileno())


def _canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=False, allow_nan=False).encode("utf-8")

def _same(left, right, message):
    need(_canonical(left) == _canonical(right), message)

def _integer(value, expected, message):
    need(type(value) is int and value == expected, message)

def _sha_value(value, message, allow_empty=False):
    need(type(value) is str and re.fullmatch(r"[0-9a-f]{64}", value) and
         (allow_empty or value != EMPTY_SHA), message)
    return value

def _map(value, message):
    need(type(value) is dict and value, message)
    for key, sha in value.items():
        need(type(key) is str and key, message)
        _sha_value(sha, message, allow_empty=True)
    return value

def _entry(root, descriptor, cache, expected=None):
    raw = _raw(root, descriptor, expected, True)
    path = descriptor["path"]
    if path in cache:
        need(cache[path] == raw, "One evidence path has conflicting bytes")
    cache[path] = raw
    return raw

def _complete():
    _sha_value(FROZEN_MANIFEST_SHA256,
               "UNBOUND: the actual complete five-proof/control manifest is not frozen")
    need(type(FROZEN_MANIFEST_BYTES) is int and FROZEN_MANIFEST_BYTES > 0,
         "UNBOUND: actual manifest size is absent")
    for value in (SHARED_CONTROL_RESULT_SHA, SHARED_CONTROL_INVOCATION_SHA,
                  SHARED_CONTROL_ACTUAL_REVIEW_SHA, INTEGRATION_REVIEW_SHA):
        _sha_value(value, "UNBOUND: genuine shared controls/integration review are absent")
    mandatory_hashes = ("source_sha256", "object_sha256", "compile_receipt_sha256",
        "compile_harness_sha256", "compile_protection_sha256", "primary_sha256",
        "official_receipt_sha256", "invocation_receipt_sha256", "plan_sha256",
        "wrapper_sha256", "execution_review_sha256", "protected_map_sha256")
    need(len(SPECS) == 5 and len({s["module"] for s in SPECS}) == 5 and
         sum(len(s["endpoints"]) for s in SPECS) == 29,
         "Exactly five distinct modules and twenty-nine ordered endpoints")
    for spec in SPECS:
        for key in mandatory_hashes:
            _sha_value(spec[key], "UNBOUND: actual proof identity is absent: " + spec["key"] + "/" + key)
        need(type(spec["object_bytes"]) is int and spec["object_bytes"] >= 64 and
             type(spec["protected_map_count"]) is int and spec["protected_map_count"] > 0 and
             type(spec["compile_command"]) is list and spec["compile_command"] and
             type(spec["primary_schema"]) is str and type(spec["invocation_schema"]) is str and
             type(spec["prior_unknown_official_attempts"]) is int and
             spec["prior_unknown_official_attempts"] >= 0 and
             spec["first_replay_field"] in ("first_official_replay", "first_successful_official_replay"),
             "UNBOUND: original successful proof provenance is incomplete")

def _closure(value, spec):
    need(type(value) is dict and len(value) == spec["closure_modules"] and
         spec["module"] in value, "Exact complete original transitive closure")
    for module, pair in value.items():
        need(type(module) is str and re.fullmatch(r"P196(?:\.[A-Za-z_][A-Za-z_0-9]*)+", module) and
             type(pair) is dict and set(pair) == {"source", "object"},
             "Malformed module or incomplete source/object pair")
        _sha_value(pair["source"], "Missing closure source identity")
        _sha_value(pair["object"], "Missing closure object identity")
    _same(value[spec["module"]],
          {"source":spec["source_sha256"], "object":spec["object_sha256"]},
          "The new target has another source or object")
    return value

def _module(root, spec, files, cache):
    need(type(files) is dict and set(files) == set(PROOF_FIELDS),
         "Every original proof-evidence role is required")
    raw = {role:_entry(root, files[role], cache) for role in PROOF_FIELDS}
    expected = {"source":spec["source_sha256"], "object":spec["object_sha256"],
        "source_snapshot":spec["source_sha256"],
        "compile_receipt":spec["compile_receipt_sha256"],
        "primary":spec["primary_sha256"], "plan":spec["plan_sha256"],
        "wrapper":spec["wrapper_sha256"], "helper":HELPER_SHA,
        "execution_review":spec["execution_review_sha256"],
        "official_receipt":spec["official_receipt_sha256"],
        "invocation_receipt":spec["invocation_receipt_sha256"]}
    for role, sha in expected.items():
        need(digest(raw[role]) == sha, "Source-bound original proof identity differs: " + role)
    need(raw["source"] == raw["source_snapshot"] and
         len(raw["object"]) == spec["object_bytes"] >= 64 and
         raw["object"].startswith(b"olean"),
         "A genuine compiled object and its exact source snapshot are required")
    cr = json.loads(raw["compile_receipt"])
    official = json.loads(raw["official_receipt"])
    inv = json.loads(raw["invocation_receipt"])
    primary = json.loads(raw["primary"])
    plan = json.loads(raw["plan"])
    review = json.loads(raw["execution_review"])
    snapshot = _map(json.loads(raw["protected_snapshot"]), "Exact original protected map required")
    need(digest(_canonical(snapshot)) == spec["protected_map_sha256"] and
         len(snapshot) == spec["protected_map_count"],
         "Original absolute and relative protected keys must remain separate")
    closure = _closure(inv["expected_closure"], spec)
    source_imports = []
    for line in raw["source"].decode("utf-8").splitlines():
        if line.startswith("import "):
            source_imports.extend(x for x in line[7:].split() if x.startswith("P196."))
    need(source_imports and len(source_imports) == len(set(source_imports)) and
         all(module in closure and module != spec["module"] for module in source_imports),
         "Every direct P196 import must occur in the accepted original closure")

    need(cr["schema"] == "p196-owned-new-module-local-compile-v2" and
         cr["status"] == "COMPILER_SUCCESS" and cr["module"] == spec["module"] and
         cr["source_sha256"] == spec["source_sha256"] and
         cr["object_sha256"] == spec["object_sha256"] and
         cr["compiler_sha256"] == COMPILER_SHA and
         cr["harness_sha256"] == spec["compile_harness_sha256"] and
         cr["compiler_log_sha256"] == digest(raw["compile_log"]) and
         cr["official_replay"] is False and cr["old_import_build"] is False and
         cr["protected_inputs_unchanged"] is True,
         "The actual strict successful compile must be retained")
    _integer(cr["returncode"], 0, "Compile did not succeed")
    _integer(cr["object_bytes"], spec["object_bytes"], "Compiled object size differs")
    _integer(cr["virtual_memory_limit_bytes"], MEMORY_LIMIT, "Compile memory bound differs")
    need(type(cr["timeout_seconds"]) is int and 0 < cr["timeout_seconds"] <= 1200,
         "Original compile timeout exceeds the accepted bound")
    _same(cr["command"], spec["compile_command"], "Original successful compile command changed")
    need(len(cr["command"]) == 7 and cr["command"][:5] ==
         [ORIGINAL_TOOLCHAIN + "/bin/lean", "-j1", "-s262144", "-DwarningAsError=true", "-o"] and
         cr["command"][-1] == ORIGINAL_BASE + "/" + spec["module"].replace(".", "/") + ".lean" and
         cr["LEAN_SYSROOT"] == ORIGINAL_TOOLCHAIN and cr["LEAN_PATH"] == ORIGINAL_BASE,
         "Original strict compile flags and runtime paths differ")
    before = _map(cr["protected_inputs_before"], "Original compile protections are absent")
    _same(before, cr["protected_inputs_after"], "Compile changed an original protected input")
    need(digest(_canonical(before)) == spec["compile_protection_sha256"],
         "Complete compile-time protection map changed")
    for module, pair in closure.items():
        stem = ORIGINAL_BASE + "/" + module.replace(".", "/")
        need(before.get(stem + ".lean") == pair["source"],
             "A source in the compile-time closure differs")
        if module != spec["module"]:
            need(before.get(stem + ".olean") == pair["object"],
                 "An imported compile-time object differs")

    need(official["schema"] == "p196-new-transport-first-official-replay-v1" and
         official["status"] == "PASS" and official["module"] == spec["module"] and
         official["source_recompile"] is False and
         official["compiler_sha256"] == COMPILER_SHA and official["checker_sha256"] == CHECKER_SHA,
         "Actual same-object official acceptance required")
    _same(official["endpoints"], spec["endpoints"], "Official endpoint order differs")
    _same(official["before"], closure, "Official source/object closure differs before replay")
    _same(official["after"], closure, "Official source/object closure differs after replay")
    _integer(official["address_space_limit_bytes"], MEMORY_LIMIT, "Official memory limit differs")
    _integer(official["timeout_per_step"], 1200, "Official step timeout differs")
    need(official["environment"]["LEAN_NUM_THREADS"] == "1" and
         official["environment"]["LEAN_PATH"] == ORIGINAL_BASE,
         "Original official environment differs")
    steps = official["steps"]
    need(type(steps) is list and len(steps) == 2 and
         [s["stage"] for s in steps] == ["official_kernel_replay", "imported_axiom_audit"],
         "Exactly the two completed original official stages are required")
    for step in steps:
        _integer(step["returncode"], 0, "An official stage is incomplete")
    replay, audit = steps
    _same(replay["command"], [ORIGINAL_CHECKER, "--verbose", spec["module"]],
          "Official replay target or checker differs")
    need(replay["log_sha256"] == digest(raw["replay_log"]) and
         raw["replay_log"].decode("utf-8").strip() == "replaying " + spec["module"],
         "Actual official replay log differs")
    need(len(audit["command"]) == 5 and audit["command"][:4] ==
         [ORIGINAL_TOOLCHAIN + "/bin/lean", "-j1", "-s65536", "-DwarningAsError=true"] and
         Path(audit["command"][4]).name == "AxiomAudit.lean" and
         audit["log_sha256"] == digest(raw["audit_log"]),
         "Original fresh imported audit command or log differs")
    expected_audit = "import " + spec["module"] + "\n" + "".join(
        "#print axioms " + endpoint + "\n" for endpoint in spec["endpoints"])
    need(raw["audit_source"] == expected_audit.encode("utf-8"),
         "The audit must name exactly the ordered exported endpoints")
    axioms = _audit(raw["audit_log"], spec["endpoints"])

    need(inv["schema"] == spec["invocation_schema"] and inv["status"] == "PASS" and
         inv["module"] == spec["module"] and inv["plan_sha256"] == spec["plan_sha256"] and
         inv["wrapper_sha256"] == spec["wrapper_sha256"] and inv["helper_sha256"] == HELPER_SHA and
         inv["LEAN_SYSROOT"] == ORIGINAL_TOOLCHAIN and inv["source_recompile"] is False and
         inv["official_receipt_sha256"] == spec["official_receipt_sha256"],
         "Actual reviewed same-object invocation differs")
    _same(inv["protected_before"], snapshot, "Full original invocation protection map differs")
    _same(inv["protected_after"], snapshot, "Invocation changed a protected input")
    _same(inv["ordered_axiom_audit"], axioms, "Invocation does not bind the actual ordered audit")
    _integer(inv["accepted_import_replays"], 0, "Accepted imports were replayed")
    _integer(inv["official_replays"], 1, "Actual successful target replay count differs")
    _integer(inv["fresh_endpoint_audits"], len(spec["endpoints"]), "Actual fresh audit count differs")
    if spec["key"] == "cutoff21":
        need(inv["original_attempt_classification"] == "UNKNOWN_NO_TERMINAL_RECEIPT_OBSERVED",
             "The interrupted original Cutoff attempt must remain UNKNOWN")
        _same(inv["original_evidence_before"], inv["original_evidence_after"],
              "Original interrupted Cutoff evidence changed")
        need(len(inv["original_evidence_before"]) == 16,
             "All sixteen original interrupted evidence bindings are required")

    need(primary["schema"] == spec["primary_schema"] and primary["status"] == "PASS" and
         primary["compiler_sha256"] == COMPILER_SHA and primary["checker_sha256"] == CHECKER_SHA and
         primary["helper_sha256"] == HELPER_SHA and primary["plan_sha256"] == spec["plan_sha256"] and
         primary["wrapper_sha256"] == spec["wrapper_sha256"] and
         primary["independent_execution_review_sha256"] == spec["execution_review_sha256"] and
         primary["invariant_existence_asserted"] is False and
         primary["all_time_196_claim"] is False and
         primary["full_native_cnf_equivalence_claimed"] is False,
         "Primary acceptance or its limited original-P196 scope differs")
    counts = {"module_count":1, "fresh_kernel_replays":1,
        "fresh_endpoint_audits":len(spec["endpoints"]), "incomplete_modules":0,
        "accepted_dependency_modules":len(closure)-1, "logical_module_count":len(closure),
        "accepted_dependency_compiles":0, "accepted_dependency_replays":0,
        "source_recompiles_during_official_gate":0, "native_queries":0,
        "protected_file_count":len(snapshot)}
    for key, value in counts.items():
        _integer(primary[key], value, "Primary acceptance count differs: " + key)
    _same(primary["protected_inputs"], snapshot, "Primary report omits original protected keys")
    need(type(primary["modules"]) is list and len(primary["modules"]) == 1,
         "Exactly one original module in each primary report")
    row = primary["modules"][0]
    need(row["name"] == spec["short"] and row["module"] == spec["module"] and
         row["source_sha256"] == spec["source_sha256"] and
         row["object_sha256"] == spec["object_sha256"] and
         row["compile_receipt_sha256"] == spec["compile_receipt_sha256"] and
         row["official_receipt_sha256"] == spec["official_receipt_sha256"] and
         row["invocation_receipt_sha256"] == spec["invocation_receipt_sha256"] and
         row[spec["first_replay_field"]] is True,
         "Primary module does not bind the original source/object/receipts")
    _integer(row["object_bytes"], spec["object_bytes"], "Primary object size differs")
    _integer(row["closure_modules"], len(closure), "Primary closure count differs")
    _integer(row["source_recompiles_during_official_gate"], 0, "Primary records a source recompile")
    _integer(row["old_import_replays"], 0, "Primary records an old import replay")
    _same(row["endpoints"], spec["endpoints"], "Primary ordered endpoints differ")
    _same(row["ordered_axiom_audit"], axioms, "Primary axioms differ from the original fresh log")
    if spec["prior_unknown_official_attempts"]:
        _integer(row["prior_interrupted_official_attempts"], spec["prior_unknown_official_attempts"],
                 "Original interrupted official attempts were lost")
    imported = {module:pair for module,pair in closure.items() if module != spec["module"]}
    _same(primary["accepted_module_pins"], imported, "Primary accepted import map differs")
    _same(plan["accepted_module_pins"], imported, "Original plan accepted import map differs")
    _same(plan["closures"][spec["short"]], closure, "Original frozen plan closure differs")
    for key, value in {"module_count":1, "endpoint_count":len(spec["endpoints"]),
                       "accepted_import_module_count":len(imported),
                       "accepted_imports_compiled":0, "accepted_imports_replayed":0}.items():
        _integer(plan[key], value, "Original plan count differs: " + key)
    need(plan["source_recompile"] is False and plan["compiler_sha256"] == COMPILER_SHA and
         plan["checker_sha256"] == CHECKER_SHA and len(plan["modules"]) == 1,
         "Original plan changed the accepted runtime or target scope")
    planned = plan["modules"][0]
    planned_endpoints = [e if e.startswith("Agent104.") else planned["namespace"] + "." + e
                         for e in planned["endpoints"]]
    _same(planned_endpoints, spec["endpoints"], "Original plan endpoint order differs")
    need(planned["module"] == spec["module"] and planned["source_sha256"] == spec["source_sha256"] and
         planned["object_sha256"] == spec["object_sha256"] and
         planned["compile_receipt_sha256"] == spec["compile_receipt_sha256"],
         "Original plan compile/source/object binding differs")
    for path, descriptor in plan["files"].items():
        need(type(path) is str and type(descriptor) is dict and
             snapshot.get(path) == descriptor["sha256"],
             "An original plan file is absent from the full protected snapshot")
    need(type(review["status"]) is str and review["status"].startswith("PASS_") and
         review["plan_sha256"] == spec["plan_sha256"] and
         review["wrapper_sha256"] == spec["wrapper_sha256"] and review["helper_sha256"] == HELPER_SHA,
         "Original independent execution review does not bind this invocation")
    return {"key":spec["key"], "module":spec["module"], "source_sha256":spec["source_sha256"],
        "object_sha256":spec["object_sha256"], "primary_sha256":spec["primary_sha256"],
        "official_receipt_sha256":spec["official_receipt_sha256"],
        "compile_receipt_sha256":spec["compile_receipt_sha256"],
        "invocation_receipt_sha256":spec["invocation_receipt_sha256"],
        "endpoints":spec["endpoints"], "ordered_axiom_audit":axioms,
        "closure":closure, "protected_file_count":len(snapshot)}


def _zero_fields(value, names, message):
    for name in names:
        _integer(value[name], 0, message + ": " + name)

def _selected(value, selector):
    need(type(selector) is list and selector and
         all(type(key) is str and key for key in selector),
         "An explicit original JSON field path is required")
    for key in selector:
        need(type(value) is dict and key in value, "Original receipt field is absent")
        value = value[key]
    return value

def _controls(root, groups, proofs, cache):
    need(type(groups) is dict and set(groups) == {"cutoff_init", "projections"},
         "Existing unit controls and separate first projection controls are both required")
    unit = groups["cutoff_init"]
    need(type(unit) is dict and set(unit) == {"files"} and
         set(unit["files"]) == {row["name"] for row in UNIT_CONTROL_FILES},
         "Exactly the eight existing unit-control evidence files must be retained")
    uraw = {}
    for row in UNIT_CONTROL_FILES:
        raw = _entry(root, unit["files"][row["name"]], cache, row["sha256"])
        need(len(raw) == row["bytes"], "Original unit-control file size changed")
        uraw[row["name"]] = raw
    receipt = json.loads(uraw["receipt.json"])
    invocation = json.loads(uraw["invocation.json"])
    program_sha = digest(uraw["controls.py.txt"])
    need(receipt["schema"] == "p196-init-cutoff-first-functional-controls-v1" and
         receipt["status"] == "PASS_FIRST_FUNCTIONAL_CONTROLS" and
         receipt["program_sha256"] == program_sha and
         receipt["combined_witness_acceptance_claimed"] is False and
         receipt["full_numeric_CNF_equivalence_claimed"] is False and receipt["P196"] == "UNRESOLVED",
         "The genuine completed unit controls must be reused unchanged")
    _zero_fields(receipt, ("exit_code", "Lean_calls", "proof_replays", "solver_queries",
        "native_census_calls", "native_query_calls", "old_controls_repeated"),
        "An old control or proof call was introduced")
    _same(receipt["inputs_before"], receipt["inputs_after"], "Original unit inputs changed")
    _same(receipt["adapter_calls"], {"cutoff":33, "init":49}, "Original unit control call counts changed")
    _same(receipt["historical_calls"], {}, "Original controls called a historical emitter")
    need(len(receipt["positive_cases"]) == 7 and len(receipt["refusals"]) == 75,
         "Original seven positives and seventy-five refusals must be retained")
    need(invocation["schema"] == "p196-first-init-cutoff-control-invocation-v1" and
         invocation["status"] == "PASS_FIRST_UNIT_CONTROL_INVOCATION" and
         invocation["receipt_sha256"] == digest(uraw["receipt.json"]) and
         invocation["run"] == "51739783379" and
         invocation["source"] == "eeadeedf3897990ddf88b79941274d1573badcd9",
         "Original first unit-control invocation changed")
    _integer(invocation["attempt"], 1, "Unit-control attempt differs")
    _integer(invocation["control_program_invocations"], 1, "Unit controls were repeated")
    _integer(invocation["receipt_bytes"], len(uraw["receipt.json"]), "Original unit receipt size differs")
    _zero_fields(invocation, ("exit_code", "Lean_calls", "native_queries", "solver_calls"),
                 "Unit-control invocation scope differs")
    by_name = {p["module"].split(".")[-1]:p for p in proofs.values()}
    need(len(receipt["proof_gates"]) == 2, "Two accepted unit-control proof identities")
    for old in receipt["proof_gates"]:
        need(old["name"] in ("ReachableCutoffLowerBound", "ProfileRcLeastWitness"),
             "Unexpected unit-control proof")
        current = by_name[old["name"]]
        for key in ("source_sha256", "object_sha256", "official_receipt_sha256", "primary_sha256"):
            need(old[key] == current[key], "Unit controls and accepted proof identity differ")
        need(old["endpoint"] in current["endpoints"], "Original unit-control endpoint differs")

    shared = groups["projections"]
    need(type(shared) is dict and set(shared) ==
         {"files", "invocation_selectors", "actual_review_selectors", "actual_run", "actual_source"},
         "Explicit original shared-control invocation and review field bindings required")
    roles = {"program", "plan", "source_review", "proof_binding", "proof_binding_review",
             "receipt", "invocation", "actual_review"}
    need(set(shared["files"]) == roles, "Complete original shared-control evidence is required")
    sraw = {role:_entry(root, shared["files"][role], cache) for role in roles}
    identities = {"program":SHARED_CONTROL_PROGRAM_SHA, "plan":SHARED_CONTROL_PLAN_SHA,
        "source_review":SHARED_CONTROL_SOURCE_REVIEW_SHA, "receipt":SHARED_CONTROL_RESULT_SHA,
        "invocation":SHARED_CONTROL_INVOCATION_SHA, "actual_review":SHARED_CONTROL_ACTUAL_REVIEW_SHA}
    for role, expected in identities.items():
        need(digest(sraw[role]) == expected, "Source-bound shared-control identity changed")
    sr = json.loads(sraw["receipt"])
    sp = json.loads(sraw["plan"])
    ss = json.loads(sraw["source_review"])
    sb = json.loads(sraw["proof_binding"])
    sbr = json.loads(sraw["proof_binding_review"])
    need(sr["schema"] == "p196-first-z-and-rc-projection-controls-v1" and
         sr["status"] == "PASS_FIRST_Z_AND_RC_PROJECTION_CONTROLS" and
         sr["program_sha256"] == SHARED_CONTROL_PROGRAM_SHA and
         sr["accepted_Rc_primary_sha256"] == proofs["rc_least_witness"]["primary_sha256"] and
         sr["full_numeric_CNF_equivalence_claimed"] is False and
         sr["joint_witness_acceptance_claimed"] is False and
         sr["synthetic_fixture_is_a_candidate"] is False and sr["P196"] == "UNRESOLVED" and
         sr["active_call"] is None,
         "Genuine completed shared controls with their exact limited scope required")
    _zero_fields(sr, ("exit_code", "solver_calls", "native_queries", "Lean_calls", "proof_replays",
        "old_controls_repeated", "old_clause_emitters_called", "native_row_census_calls",
        "SAT_variable_allocator_calls"), "Shared controls exceeded their first-new-control scope")
    _same(sr["adapter_calls"], {"z":79, "rc":79}, "Shared control calls differ from the reviewed program")
    _same(sr["forbidden_calls"], {}, "Shared controls called a prohibited historical operation")
    _same(sr["inputs_before"], sr["inputs_after"], "Shared control inputs changed")
    need(len(sr["positive_cases"]) == 8 and len(sr["refusals"]) == 142 and
         len(sr["emission_failures"]) == 4, "Exact reviewed shared-control coverage required")
    _same([[r["kind"], r["states"], r["allocation_order"]] for r in sr["positive_cases"]],
          sp["positive_cases"], "Shared positive case order differs")
    need(all(r["mutation"] is False for r in sr["refusals"]),
         "A preflight refusal mutated an input")
    need({(r["kind"],r["mode"]) for r in sr["emission_failures"]} ==
         {(kind,mode) for kind in ("z","rc") for mode in ("after_first_append","postcondition")} and
         all(r["started"] is True and r["applied"] is False and r["retry_mutation"] is False and
             r["rollback_claimed"] is False for r in sr["emission_failures"]),
         "Both original partial-emission failures and their retry refusals are required")
    need(ss["status"] == "PASS_Z_AND_RC_FIRST_PROJECTION_CONTROL_SOURCE_REVIEW" and
         ss["program_sha256"] == SHARED_CONTROL_PROGRAM_SHA and
         ss["plan_sha256"] == SHARED_CONTROL_PLAN_SHA and
         sp["program_sha256"] == SHARED_CONTROL_PROGRAM_SHA,
         "The completed controls do not match the exact reviewed new source")
    need(sb["status"] == "BOUND_ACTUAL_Z_AND_ROUTE_ACCEPTANCE" and
         set(sb["groups"]) == {"z","rc"} and
         sbr["status"] == "PASS_PROJECTION_CONTROL_ACTUAL_BINDING_REVIEW" and
         sbr["program_sha256"] == SHARED_CONTROL_PROGRAM_SHA and
         sbr["plan_sha256"] == SHARED_CONTROL_PLAN_SHA and
         sbr["binding_sha256"] == digest(sraw["proof_binding"]) and
         sr["proof_binding_sha256"] == digest(sraw["proof_binding"]) and
         sr["proof_binding_review_sha256"] == digest(sraw["proof_binding_review"]),
         "Actual accepted Z/Route bindings and their independent review are required")
    need(len(sr["proof_gates"]) == 2 and {r["group"] for r in sr["proof_gates"]} == {"z","rc"},
         "Exactly the two new projection proof identities are required")
    for row in sr["proof_gates"]:
        key = "output_support" if row["group"] == "z" else "rc_route_projection"
        current, bound = proofs[key], sb["groups"][row["group"]]
        for field in ("source_sha256", "object_sha256", "primary_sha256", "official_receipt_sha256",
                      "compile_receipt_sha256", "invocation_receipt_sha256"):
            need(row[field] == current[field] == bound[field],
                 "Controls are bound to another proof source, object or receipt")
        need(row["module"] == current["module"], "Control proof module differs")
        _integer(row["endpoints"], len(current["endpoints"]), "Control proof endpoint count differs")
    actual_run, actual_source = shared["actual_run"], shared["actual_source"]
    need(type(actual_run) is int and actual_run > 0 and type(actual_source) is str and
         re.fullmatch(r"[0-9a-f]{40}", actual_source), "Actual shared-control execution is unbound")
    selectors = shared["invocation_selectors"]
    need(set(selectors) == {"status", "receipt_sha256", "run", "source", "attempt",
                            "program_invocations", "exit_code"},
         "Exact original invocation role selectors required")
    si = json.loads(sraw["invocation"])
    need(type(_selected(si, selectors["status"])) is str and
         _selected(si, selectors["status"]).startswith("PASS_") and
         _selected(si, selectors["receipt_sha256"]) == SHARED_CONTROL_RESULT_SHA and
         str(_selected(si, selectors["run"])) == str(actual_run) and
         _selected(si, selectors["source"]) == actual_source,
         "Actual shared-control original invocation differs")
    _integer(_selected(si,selectors["attempt"]), 1, "Shared controls were retried")
    _integer(_selected(si,selectors["program_invocations"]), 1, "Shared controls were repeated")
    _integer(_selected(si,selectors["exit_code"]), 0, "Shared controls did not complete")
    review_selectors = shared["actual_review_selectors"]
    need(set(review_selectors) == {"status", "receipt_sha256", "invocation_sha256",
                                  "program_sha256", "plan_sha256"},
         "Exact independent original-result review role selectors required")
    ar = json.loads(sraw["actual_review"])
    need(type(_selected(ar,review_selectors["status"])) is str and
         _selected(ar,review_selectors["status"]).startswith("PASS_") and
         _selected(ar,review_selectors["receipt_sha256"]) == SHARED_CONTROL_RESULT_SHA and
         _selected(ar,review_selectors["invocation_sha256"]) == SHARED_CONTROL_INVOCATION_SHA and
         _selected(ar,review_selectors["program_sha256"]) == SHARED_CONTROL_PROGRAM_SHA and
         _selected(ar,review_selectors["plan_sha256"]) == SHARED_CONTROL_PLAN_SHA,
         "Independent readback must bind the actual first control execution")
    return {"unit_receipt_sha256":digest(uraw["receipt.json"]),
        "unit_invocation_sha256":digest(uraw["invocation.json"]),
        "unit_controls_reused_without_repetition":True,
        "shared_receipt_sha256":SHARED_CONTROL_RESULT_SHA,
        "shared_invocation_sha256":SHARED_CONTROL_INVOCATION_SHA,
        "shared_actual_review_sha256":SHARED_CONTROL_ACTUAL_REVIEW_SHA,
        "control_programs_invoked_here":0}


def _bound_constructor(root, pin, guard_sha, *, run, outer):
    """Verify the exact permitted guard/binding literals without a hash cycle."""
    driver_entry = next(row for row in CONSTRUCTOR_FILES if row["path"] == DRIVER_PATH)
    driver_path = DRIVER_COPY if run else DRIVER_PATH
    binding_path = BINDING_COPY if run else BINDING_PATH
    driver_file, binding_file = _path(root, driver_path), _path(root, binding_path)
    need(driver_file.is_file() and binding_file.is_file(),
         "The exact bound driver and original constructor binding must be retained")
    need(driver_file.stat().st_size <= driver_entry["bytes"] + 4096 and
         binding_file.stat().st_size <= 4 * 1024 * 1024,
         "Bound constructor evidence exceeds its fixed size envelope")
    driver_raw, binding_raw = driver_file.read_bytes(), binding_file.read_bytes()
    binding = json.loads(binding_raw)
    need(type(binding) is dict and "profile_strengthened_gate" in binding,
         "The bound original constructor context is absent")
    _same(binding["profile_strengthened_gate"], pin, "Bound source pin differs")
    remainder = dict(binding)
    del remainder["profile_strengthened_gate"]
    need(digest(_canonical(remainder)) == BINDING_WITHOUT_NEW_PIN_CANONICAL_SHA256,
         "Any original sample/cache/history, existing gate, or constructor binding changed")
    if run:
        need(outer["direct_closure_binding_sha256"] == digest(binding_raw),
             "Run configuration does not bind the exact retained source binding")
    else:
        _same(outer, binding, "Source context changed between metadata reads")
    guard_before = "    'profile_strengthened_gate_guard': ('dfa196_search/profile_strengthened_gate.py', '" + ORIGINAL_UNCONDITIONAL_GUARD_SHA + "'),\n"
    guard_after = "    'profile_strengthened_gate_guard': ('dfa196_search/profile_strengthened_gate.py', '" + guard_sha + "'),\n"
    binding_before = "    'direct_bound_5': ('dfa196_search/direct36_strengthened_profile_binding.json', '" + ORIGINAL_BINDING_RAW_SHA + "'),\n"
    binding_after = "    'direct_bound_5': ('dfa196_search/direct36_strengthened_profile_binding.json', '" + digest(binding_raw) + "'),\n"
    comment_before = ("    # Prospective calls only: the source-only guard above always refuses.\n"
                      "    # Actual proof/control binding must be replaced and reviewed before entry.\n")
    comment_after = ("    # Genuine proof/control binding is independently reviewed before entry.\n"
                     "    # Check the complete evidence gate before emitting any new family.\n")
    need(guard_sha != ORIGINAL_UNCONDITIONAL_GUARD_SHA and
         digest(binding_raw) != ORIGINAL_BINDING_RAW_SHA,
         "An unchanged unbound guard or binding cannot be installed")
    recovered = driver_raw
    for before, after in ((guard_before, guard_after), (binding_before, binding_after),
                          (comment_before, comment_after)):
        old, new = before.encode("utf-8"), after.encode("utf-8")
        need(recovered.count(new) == 1 and recovered.count(old) == 0,
             "Only the exact three reviewed constructor-enablement substitutions are allowed")
        recovered = recovered.replace(new, old, 1)
    need(len(recovered) == driver_entry["bytes"] and
         digest(recovered) == driver_entry["sha256"],
         "The bound driver does not recover the exact reviewed prospective driver")
    return driver_raw, binding_raw

def _context(root, pin, inherited, *, run):
    path = "config.json" if run else BINDING_PATH
    outer = json.loads(_path(root, path).read_bytes())
    _integer(outer["states"], 36, "Only the explicitly reviewed original36 context is allowed")
    _same(outer["profile_strengthened_gate"], pin, "Caller pin differs from the exact constructor context")
    for key in OLD_GATES:
        _same(outer[key], inherited[key], "One of the six inherited proof gates was replaced: " + key)
    _same(outer["incoming_profile_gate"]["source_union_gate"], inherited["source_union_gate"],
          "The inherited nested source-union5/35 gate differs")
    if run:
        need(outer["full_original_closure"] is True and
             outer["four_case_constraints"] is False and outer["native_proof_logging"] is True and
             outer["prefix_exclusions"] == "explicit_new_common_suffix_213" and
             outer["profile_strengthened_order"] == ORDER and
             outer["native_search_state_reused"] is False and
             outer["native_learned_clauses_restored"] is False,
             "Original full-query, prefix, proof-capture or no-resume requirements differ")
        _integer(outer["retained_completed_refinements"], 6805, "Original retained refinements differ")
    else:
        _same(outer["source_union_gate"], inherited["source_union_gate"],
              "The original top-level source-union gate differs")
        _integer(outer["completed_refinements"], 6805, "Original retained refinement binding differs")
        for entry in INHERITED_GUARD_FILES:
            _raw(root, entry, entry["sha256"])
        for entry in CONSTRUCTOR_FILES:
            if entry["path"] != DRIVER_PATH:
                _raw(root, entry, entry["sha256"])
    return outer

def _joint(proofs):
    union = {}
    for proof in proofs.values():
        for module, pair in proof["closure"].items():
            if module in union:
                _same(union[module], pair, "A shared accepted dependency has conflicting identities")
            else:
                union[module] = pair
    joint = proofs["joint_witness"]
    _same(joint["closure"], union, "The single joint witness must import the exact full five-proof union")
    _integer(len(union), 83, "Exact simultaneous joint closure must contain eighty-three modules")
    for key, proof in proofs.items():
        need(proof["module"] in joint["closure"], "A required family is absent from the joint proof")
        _same(joint["closure"][proof["module"]],
              {"source":proof["source_sha256"], "object":proof["object_sha256"]},
              "The joint proof imports another version of a required family")
    need(joint["endpoints"] == [
        "Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness."
        "StrengthenedWitness.concrete_strengthened_witness"],
        "Only the exact same-witness strengthened theorem enables combination")
    return len(union)

def _integration(root, entry, proofs, controls, constructors, cache):
    data = json.loads(_entry(root, entry, cache, INTEGRATION_REVIEW_SHA))
    need(data["schema"] == "p196-profile-strengthened-constructor-integration-review-v1" and
         data["status"] == "PASS_PROFILE_STRENGTHENED_CONSTRUCTOR_INTEGRATION_REVIEW" and
         data["same_joint_witness_required"] is True and
         data["inherited_six_gates_unchanged"] is True and
         data["candidate_and_native_proof_checks_unchanged"] is True and
         data["all_45_finish_sources_retained"] is True and
         data["all_6805_refinements_retained"] is True and
         data["all_213_prefix_exclusions_retained"] is True and
         data["transition_conjunct_encoded"] is False and
         data["projection_converses_claimed"] is False and
         data["cycle_elimination_claimed"] is False and
         data["full_numeric_CNF_equivalence_claimed"] is False and
         data["inherited_snapshot_canonical_sha256"] == INHERITED_SNAPSHOT_CANONICAL_SHA256,
         "A concrete independent integration review is required")
    _integer(data["modules"], 5, "Integration review proof count differs")
    _integer(data["endpoints"], 29, "Integration review endpoint count differs")
    _same(data["canonical_constructor_sources"], CONSTRUCTOR_FILES,
          "Canonical prospective constructor snapshots differ")
    need(data["constructor_enablement_policy"] == "EXACT_GUARD_HASH_BINDING_HASH_AND_COMMENT_INVERSE" and
         data["binding_without_new_pin_canonical_sha256"] == BINDING_WITHOUT_NEW_PIN_CANONICAL_SHA256 and
         data["actual_guard_and_driver_hashes_bound_externally"] is True,
         "The source-bound integration review must avoid a guard/driver hash cycle")
    _same(data["primary_sha256"], {key:value["primary_sha256"] for key,value in proofs.items()},
          "Integration review is not bound to the five actual accepted proofs")
    _same(data["control_receipt_sha256"],
          {"cutoff_init":controls["unit_receipt_sha256"], "projections":controls["shared_receipt_sha256"]},
          "Integration review is not bound to both actual control families")
    _same(data["full_record_handoffs"], {
        "add_profile_rc_init_only":{"keyword":"closure_record", "value":"closure_extension"},
        "add_profile_output_projection":{"keyword":"closure_record", "value":"closure_extension"},
        "add_profile_rc_route_projection":{"keyword":"closure_record", "value":"closure_extension"},
        "add_reverse_profile_collectors":{"record":"closure_extension", "next_argument":"collector_support"}},
        "The repaired original full-record handoffs must remain exact")
    _zero_fields(data, ("Lean_calls", "checker_calls", "control_calls", "solver_calls", "native_queries"),
                 "Integration review must be source/evidence only")
    return {"sha256":INTEGRATION_REVIEW_SHA, "status":data["status"]}


def _check(root, pin, *, run):
    # Every public operation checks these unbound literals before reading or writing evidence.
    _complete()
    root = Path(root).resolve()
    need(type(pin) is dict and set(pin) == {"schema", "status", "project", "module_count",
        "endpoint_count", "states", "order", "runtime_accepted", "guard", "evidence_manifest"},
        "Exact final five-proof runtime pin required")
    need(pin["schema"] == SCHEMA and pin["status"] == "FULL_KERNEL_PASS" and
         pin["project"] == PROJECT and pin["order"] == ORDER and pin["runtime_accepted"] is True,
         "An unbound preparation pin cannot enable the runtime gate")
    _integer(pin["module_count"], 5, "Exact five-module proof scope")
    _integer(pin["endpoint_count"], 29, "Exact twenty-nine-endpoint proof scope")
    _integer(pin["states"], 36, "Exact original36 construction scope")
    need(pin["guard"]["path"] == "dfa196_search/profile_strengthened_gate.py",
         "Only the separately reviewed installed guard path is accepted")
    guard_raw = _raw(root, pin["guard"], digest(Path(__file__).read_bytes()))
    entry = pin["evidence_manifest"]
    need(entry["path"] == PROOF_DIRECTORY + "/frozen_evidence_manifest.json" and
         type(entry["bytes"]) is int and entry["bytes"] == FROZEN_MANIFEST_BYTES,
         "Exact complete evidence-manifest path and size required")
    manifest_raw = _raw(root, entry, FROZEN_MANIFEST_SHA256, True)
    manifest = json.loads(manifest_raw)
    need(type(manifest) is dict and set(manifest) == {
        "schema", "status", "specs", "proofs", "inherited_snapshot", "constructor_snapshots",
        "controls", "integration_review", "payloads", "execution_policy"} and
        manifest["schema"] == MANIFEST_SCHEMA and manifest["status"] == "BOUND_ACTUAL_FULL_EVIDENCE",
        "Only the final source-bound complete evidence manifest is permitted")
    _same(manifest["specs"], SPECS, "Manifest proof identities differ from the reviewed source")
    _same(manifest["execution_policy"], {
        "metadata_only":True, "accepted_proof_replays":0, "old_controls_repeated":0,
        "adapter_calls":0, "solver_calls":0, "native_queries":0},
        "No proof, adapter, control or native invocation is part of this gate")
    cache = {}
    inherited = json.loads(_entry(root, manifest["inherited_snapshot"], cache))
    need(digest(_canonical(inherited)) == INHERITED_SNAPSHOT_CANONICAL_SHA256 and
         set(inherited) == {"source_union_gate", *OLD_GATES},
         "The six complete original gate objects and nested source union must remain exact")
    outer = _context(root, pin, inherited, run=run)
    driver_raw, binding_raw = _bound_constructor(root, pin, digest(guard_raw), run=run, outer=outer)
    constructors = manifest["constructor_snapshots"]
    need(type(constructors) is dict and set(constructors) == {r["path"] for r in CONSTRUCTOR_FILES},
         "Exact seven constructor, record, prefix and adapter source snapshots required")
    for original in CONSTRUCTOR_FILES:
        raw = _entry(root, constructors[original["path"]], cache, original["sha256"])
        need(len(raw) == original["bytes"], "Constructor source snapshot size differs")
    need(type(manifest["proofs"]) is dict and
         set(manifest["proofs"]) == {s["key"] for s in SPECS}, "Exactly the five proof groups required")
    proofs = {s["key"]:_module(root, s, manifest["proofs"][s["key"]], cache) for s in SPECS}
    union_count = _joint(proofs)
    controls = _controls(root, manifest["controls"], proofs, cache)
    integration = _integration(root, manifest["integration_review"], proofs, controls, constructors, cache)
    payloads = [{"path":path, "bytes":len(raw), "sha256":digest(raw)}
                for path, raw in sorted(cache.items())]
    _same(manifest["payloads"], payloads, "Complete evidence copy inventory differs")
    identity = {"status":"PASS_BOUND_PROFILE_STRENGTHENED_FOUR_FAMILIES", "project":PROJECT,
        "modules":5, "endpoints":29, "states":36, "order":ORDER,
        "logical_module_union":union_count,
        "source_sha256":{k:p["source_sha256"] for k,p in proofs.items()},
        "object_sha256":{k:p["object_sha256"] for k,p in proofs.items()},
        "primary_sha256":{k:p["primary_sha256"] for k,p in proofs.items()},
        "official_receipt_sha256":{k:p["official_receipt_sha256"] for k,p in proofs.items()},
        "full_protection_counts":{k:p["protected_file_count"] for k,p in proofs.items()},
        "inherited_snapshot_canonical_sha256":INHERITED_SNAPSHOT_CANONICAL_SHA256,
        "inherited_separate_proof_groups":list(OLD_GATES),
        "controls":controls, "integration_review":integration,
        "manifest_sha256":FROZEN_MANIFEST_SHA256,
        "guard_sha256":digest(guard_raw), "source_payload_count":len(payloads),
        "bound_constructor_driver_sha256":digest(driver_raw),
        "bound_constructor_binding_sha256":digest(binding_raw),
        "binding_without_new_pin_canonical_sha256":BINDING_WITHOUT_NEW_PIN_CANONICAL_SHA256,
        "constructor_enablement_policy":"EXACT_GUARD_HASH_BINDING_HASH_AND_COMMENT_INVERSE",
        "copied_file_count":len(payloads) + 6,
        "same_original_DFA_Rc_Z_Y_raw_and_cutoff":True,
        "joint_endpoint":proofs["joint_witness"]["endpoints"][0],
        "necessary_projections_only":True, "full_predecessor_theorems_retained":True,
        "transition_conjunct_encoded":False, "projection_converse_claimed":False,
        "cycle_elimination_claimed":False, "full_numeric_CNF_equivalence_claimed":False,
        "predicted_accounting":{"status":"PREDICTED_UNTIL_ORIGINAL_NATIVE_EMISSION",
            "states":36, "added_clauses":356400, "added_variables":0,
            "added_literal_occurrences":14819760, "maximum_added_clause_length":361,
            "parent_clauses":25080963, "parent_variables":638502,
            "predicted_total_clauses":25437363, "predicted_total_variables":638502},
        "actual_native_emission_asserted":False, "P196":"UNRESOLVED",
        "proof_calls_here":0, "control_calls_here":0, "solver_calls_here":0, "native_queries_here":0}
    # The two self-dependent constructor files are verified by exact inverse above;
    # their actual hashes are recorded in identity and pinned by the outer launch packet.
    # They stay outside the source-bound manifest, exactly like the guard and manifest.
    cache[DRIVER_COPY] = driver_raw
    cache[BINDING_COPY] = binding_raw
    cache[pin["guard"]["path"]] = guard_raw
    cache[entry["path"]] = manifest_raw
    return identity, cache, inherited

def check_gate(root, pin):
    """Read and validate original evidence only, after all actual bindings are frozen."""
    identity, cache, inherited = _check(root, pin, run=False)
    return identity

def copy_gate_receipts(root, run_dir, pin):
    """Copy exact already verified evidence; preserve partial output on a write failure."""
    root, run_dir = Path(root).resolve(), Path(run_dir).resolve()
    identity, cache, inherited = _check(root, pin, run=False)
    need(root != run_dir, "The run copy must be separate from the immutable source root")
    _context(run_dir, pin, inherited, run=True)
    outputs = dict(cache)
    outputs[PIN_FILE] = (json.dumps(pin, sort_keys=True, indent=2, allow_nan=False) + "\n").encode()
    outputs[IDENTITY_FILE] = (json.dumps(identity, sort_keys=True, indent=2, allow_nan=False) + "\n").encode()
    for path in outputs:
        target = _path(run_dir, path)
        need(not target.exists() and not target.is_symlink(),
             "Refuse to overwrite any prior gate copy or partial attempt")
    for path, raw in sorted(outputs.items()):
        _write_new(run_dir, path, raw)
    for path, raw in outputs.items():
        target = _path(run_dir, path)
        need(target.is_file() and target.stat().st_size == len(raw) and
             digest(target.read_bytes()) == digest(raw), "Exact copied evidence readback failed")
    checked, _, _ = _check(run_dir, pin, run=True)
    _same(checked, identity, "Source and run-copy gate identities differ")
    return identity

def check_run_gate(run_dir, pin):
    """Validate the original copied evidence and exact run context without replay."""
    run_dir = Path(run_dir).resolve()
    _complete()
    _same(json.loads(_path(run_dir, PIN_FILE).read_bytes()), pin, "Copied final proof pin differs")
    identity, cache, inherited = _check(run_dir, pin, run=True)
    _same(json.loads(_path(run_dir, IDENTITY_FILE).read_bytes()), identity,
          "Copied complete gate identity differs")
    return identity
