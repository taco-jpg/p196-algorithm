#!/usr/bin/env python3
"""Inactive fresh ZeroFour repair plus original UNRUN K2 continuation; all old costs retained."""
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
PACKET = "research/checkpoints/actual196-zero-four-k2-measured-compile-continuation/bounded-profile/authenticated-api-transport"
ACTIVATION_KEY = "87a6ddd0c2b41df117dcc118d354bd095ea54504f197a34965dc086f915c6eff"
WORKFLOW_PATH = ".github/workflows/p196-zero-four-k2-unrun-continuation-api.yml"
TARGETS = json.loads(r'''[{"module":"P196.Actual196NongrowthAdjacency.NongrowingZeroFourNextGuard","source_pin":[3452,"97e372de396e5cd2088aa2151d988b0f5e97315f9a3d2abcf4848f622c55a981"],"source_git_sha1":"5f9373f1c505b2a374a08c6037ef2332545123a7","audit_pin":[3307,"db61279e0f752fdc3f3a744d17c9661af5251082a294bdf2406f82686c4bb5c2"],"audit_git_sha1":"2c3d7ac1c80f5c5d3570dd63e897a77ef9ebe5dd","source_review_blob":"21299042827a0fa169d3b4f904e204fe8996ff62"},{"module":"P196.Research.Root95HundredFirstHitControls","source_pin":[1494,"b6b8be073cc52ef5748dc81b6f76a2a58e4a8020cd06fabb614e79c73c2946cc"],"source_git_sha1":"a38606425a016e2ed5262733a8182c7e165295fb","audit_pin":[1040,"9daf88710a7c80d381d989161d3c8ee4fc9b7632d7f2f6ec7b4593f9b664aaa3"],"audit_git_sha1":"6caa2dbeeace322f486c98f43a91dcd5bb2141e2","source_review_blob":"82ddb04c743da52278efc59e0e5b0e186540be3c"}]''')
ENGINE_PIN = json.loads(r'''{"bytes":47947,"sha256":"d97a2d4be812174783f94b51389c26cd32a789ce32384359a561e990e7243e4f","git_blob":"d29150c165db367a4a0f905b125ca6905e2d2357"}''')
PLAN_PIN = json.loads(r'''{"bytes":5581,"sha256":"76d2d7c874d42199bdd668fd8665fffc0bf0bcc537e69e4b402a50e19468079f","git_blob":"dff12874cda7d0af7f6bbf8228689ba1136d43b6"}''')
MANIFEST_PIN = json.loads(r'''{"bytes":21769,"sha256":"cff73aac47b10ab8e57dc5b1eaee82fe9f73f94d41492af3130a9c833d0484c3","git_blob":"1e64078128bb9cec5ae7739c2847ee88c411cf0f"}''')
FIXED_INPUTS = json.loads(r'''{"run_exact.py":{"bytes":47947,"sha256":"d97a2d4be812174783f94b51389c26cd32a789ce32384359a561e990e7243e4f","git_blob":"d29150c165db367a4a0f905b125ca6905e2d2357"},"MANIFEST.json":{"bytes":21769,"sha256":"cff73aac47b10ab8e57dc5b1eaee82fe9f73f94d41492af3130a9c833d0484c3","git_blob":"1e64078128bb9cec5ae7739c2847ee88c411cf0f"},"PLAN.json":{"bytes":5581,"sha256":"76d2d7c874d42199bdd668fd8665fffc0bf0bcc537e69e4b402a50e19468079f","git_blob":"dff12874cda7d0af7f6bbf8228689ba1136d43b6"},"ACCEPTED_PROVIDER_IDENTITIES.json":{"bytes":7467,"sha256":"4152adb80712b611da96fc19af6f6a1a9e30e0b2b66553950b0983e246d07e1a","git_blob":"c17b387a6ba0a0b37c244423f12f93d69585d047"},"SOURCE_AUDIT_REVIEW.json":{"bytes":8452,"sha256":"a09d5f01f8e28271f2d07388976918be21d5e3f6f4467f9f29d5860f7e3bfd6d","git_blob":"3598a190c4b3f7ed9dbf3b16c9b5498ff9d3fefc"},"PRIOR_ATTEMPT_ACCOUNTING.json":{"bytes":12440,"sha256":"9afd1f06c12eb46352ec68ff24edf0fdb89137d2f5531f1175558cfd71d6d003","git_blob":"09c5a5da4e21bfe055dcb38a45985909f45265b1"},"MINIMAL_UNRUN_CONTINUATION.json":{"bytes":8340,"sha256":"623533ca4052e4d70c1ef6b6d806f2234098871a6a466938d24f6e4cf6009819","git_blob":"77b8e4340880931f6e926ca1120757272ec424c6"},"P196/Actual196NongrowthAdjacency/NongrowingZeroFourNextGuard.lean":{"bytes":3452,"sha256":"97e372de396e5cd2088aa2151d988b0f5e97315f9a3d2abcf4848f622c55a981","git_blob":"5f9373f1c505b2a374a08c6037ef2332545123a7"},"Audits/NongrowingZeroFourNextGuard.lean":{"bytes":3307,"sha256":"db61279e0f752fdc3f3a744d17c9661af5251082a294bdf2406f82686c4bb5c2","git_blob":"2c3d7ac1c80f5c5d3570dd63e897a77ef9ebe5dd"},"P196/Research/Root95HundredFirstHitControls.lean":{"bytes":1494,"sha256":"b6b8be073cc52ef5748dc81b6f76a2a58e4a8020cd06fabb614e79c73c2946cc","git_blob":"a38606425a016e2ed5262733a8182c7e165295fb"},"Audits/Root95HundredFirstHitControls.lean":{"bytes":1040,"sha256":"9daf88710a7c80d381d989161d3c8ee4fc9b7632d7f2f6ec7b4593f9b664aaa3","git_blob":"6caa2dbeeace322f486c98f43a91dcd5bb2141e2"}}''')
PHYSICAL_CUSTODY = (7467, "4152adb80712b611da96fc19af6f6a1a9e30e0b2b66553950b0983e246d07e1a")
STANDARD_PINS = (998707, "0731067ccc520c6882651ddc8386d1dbb8b9f34634a991a0192d4a3a3ee80283")
IMPORTED_AUDIT_REVIEW_PIN = (8452, "a09d5f01f8e28271f2d07388976918be21d5e3f6f4467f9f29d5860f7e3bfd6d")
PRIOR_ATTEMPT_ACCOUNTING = json.loads(r'''{"schema":"p196-four-closed-attempts-minimal-pair-accounting-v1","status":"FOUR_EXACT_ORIGINAL_CHARGES_AND_SEPARATE_BOOTSTRAP_RESERVE_BOUND","ready":true,"cumulative_cap_ns":750000000000,"prior_total_charge_ns":492462930320,"unmeasured_bootstrap_reserve_ns":120000000000,"remaining_before_new_bootstrap_ns":137537069680,"original_attempts":[{"run":53212731435,"job":164785132053,"head":"5e757ae009f0f5c57d323a5d7763fa7848aa67c7","attempt":1,"receipt":{"commit":"6d6fa18635e545005e20e7d16aedd09d32b11368","path":"research/checkpoints/actual196-manager-interior-second-high-original-run-53212731435/public/LEAN_VERIFICATION.redacted.json","pin":{"bytes":766913,"sha256":"53a15241314af2aec0e8adcc13021734f12a04b31de8c6fd031ad7a39e85b2fe","git_blob":"adf3d154178627d9da489ad14e4737028e52bb21"}},"whole_charge_ns":113860630803,"whole_charge_seconds":"113.860630803","accepted_modules":[],"c2_status":"UNRUN","target_order":["P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior","P196.Direct196Nongrowth.ThreeEntryElevenReturnSecondHighModel"],"expected_status":"FAILED_PARTIAL_0_ADMITTED","expected_accepted":[],"expected_final_module_status":"UNRUN","expected_carried_charge_ns":0},{"run":53219270295,"job":164805788990,"head":"3e7d47acd1a300b7450d6c0be495cd3c64c7ff46","attempt":1,"receipt":{"commit":"622aa4310041ef3ca001aae4489dd462503879b3","path":"research/checkpoints/actual196-interior-c2-unrun-continuation/artifact-recovery/original-run-53219270295/public/LEAN_VERIFICATION.redacted.json","pin":{"bytes":770787,"sha256":"4bf149e5d9ff9cb3185f100e03d2ff34042b36f562ff36519784af2eea37a40b","git_blob":"a411426009a0eafee4bbf9cd7503168c137d1559"}},"whole_charge_ns":126628945516,"whole_charge_seconds":"126.628945516","accepted_modules":[],"c2_status":"UNRUN","original_artifact":{"repository":"taco-jpg/p196-algorithm","repository_id":1417407400,"run":53219270295,"job":164805788990,"head":"3e7d47acd1a300b7450d6c0be495cd3c64c7ff46","attempt":1,"artifact_id":18432598263,"artifact_name":"p196-owner-manager-first-pair-source-seven-compatible-native-53219270295-1","archive_bytes":3823085,"archive_sha256":"05ccde4134f3a00220b37d3580b5c6acf2ba2c5b0c52c8f36e070e8a3f0d72b5","original_files":31,"activation_pin":{"bytes":32669,"sha256":"97e4c7396068d6781293e69896afe222d360b551fa9ac72eb3fe7e14197b9ed7","git_blob":"6750ab7f6e83ff499271144783c7b84b57dc13e7"},"runner_pin":{"bytes":156088,"sha256":"38e19d9f9504235910c020530ab0e243ebf1b4d7ced256e193cef62d1d22fb8a","git_blob":"62adbcd65e95b8846bf70587181c1225b7cf3bf6"},"workflow_sha256":"971ee558054960e4606e0228ffd8969bc2a1f18b43d7d1464e2fa7f8e1e76a16","original_job_log":{"bytes":19643,"git_blob":"94df66afab0b5fb97982d8a0fdec408775ea4609","already_fetched_once_by_root":true,"refetch_permitted":false}},"target_order":["P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior","P196.Direct196Nongrowth.ThreeEntryElevenReturnSecondHighModel"],"expected_status":"FAILED_PARTIAL_0_ADMITTED","expected_accepted":[],"expected_final_module_status":"UNRUN","expected_carried_charge_ns":113860630803},{"run":53224913688,"job":164824089258,"head":"6b04cab1f751f6a49e1c7436c4ceb47dd62c029d","attempt":1,"receipt":{"commit":"4f10f72ff0f0ebd7c0857479c5d3f1342580e96e","path":"research/checkpoints/actual196-interior-explicit-nat-le-trans/source-only/original-run-53224913688/LEAN_VERIFICATION.redacted.json","pin":{"bytes":775110,"sha256":"f20bc8c0d9efa9577121c39a505ffdaf55bbd894b942821de3357bf107e48d4e","git_blob":"5de5f2583e260ea8c461699f5f3a65311bae2196"}},"whole_charge_ns":112038683262,"whole_charge_seconds":"112.038683262","accepted_modules":[],"unrun_module":"P196.Actual196NongrowthAdjacency.SourceNineFourthGap","unrun_status":"UNRUN","target_order":["P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior","P196.Actual196NongrowthAdjacency.SourceNineFourthGap"],"original_artifact":{"id":18434609026,"bytes":3866946,"sha256":"6aa650e3f7a208fd9519b3b3668a46a8b7ddd540e1a75c4f5903ba7f324e00de"},"expected_status":"FAILED_PARTIAL_0_ADMITTED","expected_accepted":[],"expected_final_module_status":"UNRUN","expected_carried_charge_ns":240489576319},{"run":53235475044,"job":164858328674,"head":"94c83cbd2615b0862912be55a583f82040a11a7b","attempt":1,"receipt":{"commit":"1849881d2ab26c7ebc3c6b2d9196d64f7801169e","path":"research/checkpoints/actual196-interior-source-nine-gap-bootstrap-recovery/original-run-53235475044/data-recovered/public/LEAN_VERIFICATION.redacted.json","pin":{"bytes":1605691,"sha256":"f8c2219c8d88fab6ef7e34d1b337cd5cf181e97257d1207b87a42adb62affa5b","git_blob":"d47947964a7617df3310238c5cf0836f2480176f"}},"whole_charge_ns":139934670739,"whole_charge_seconds":"139.934670739","target_order":["P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior","P196.Actual196NongrowthAdjacency.SourceNineFourthGap"],"expected_status":"FAILED_PARTIAL_1_ADMITTED","expected_accepted":["P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior"],"expected_final_module_status":"FAILED_PARTIAL_COMPONENT_NOT_ACCEPTED","expected_carried_charge_ns":352528259581}],"preserved_consumed_records":[{"kind":"ORIGINAL_SOURCE_CLAIM","commit":"5e757ae009f0f5c57d323a5d7763fa7848aa67c7","path":"research/checkpoints/owner-native-verification/claims/796c8cdbd62e1dbc9882beab1083cfba245f807181e89bdb67273a37cc2725b6.json","pin":{"bytes":3891,"sha256":"288dfe78d75fc36fbbc7149d9dff86e9ca5f08fbe79b689bae34b1adc4d2d7ca","git_blob":"842c840862149c1950cd998970dfd49667a2a803"},"creation_head":"5e757ae009f0f5c57d323a5d7763fa7848aa67c7"},{"kind":"CONSUMED_UNRUN_CONTINUATION","commit":"3e7d47acd1a300b7450d6c0be495cd3c64c7ff46","path":"research/checkpoints/owner-native-verification/continuations/796c8cdbd62e1dbc9882beab1083cfba245f807181e89bdb67273a37cc2725b6.json","pin":{"bytes":6507,"sha256":"db3dec9ef1172747d2f0c0de368a883a1bbde5ae24f77e2577016cefdf8de3ee","git_blob":"ec73f79a87470c105859e7284975c3c80721a878"},"creation_head":"3e7d47acd1a300b7450d6c0be495cd3c64c7ff46"},{"kind":"CONSUMED_FAILED_INTERIOR_SOURCE_CLAIM","commit":"6b04cab1f751f6a49e1c7436c4ceb47dd62c029d","path":"research/checkpoints/owner-native-verification/claims/75bc126df52ec85da06cb728f0b936b2cb963bc1a263492daafb64d94e7722f8.json","pin":{"bytes":8802,"sha256":"b102605de78207810c44922cf676bc722fd5a542818bf2b18d82851a7fce7551","git_blob":"a80753e7d20630eee0aa81bf7ebd504c0255f58b"},"creation_head":"6b04cab1f751f6a49e1c7436c4ceb47dd62c029d"},{"kind":"CONSUMED_UNRUN_GAP_SOURCE_CLAIM","commit":"6b04cab1f751f6a49e1c7436c4ceb47dd62c029d","path":"research/checkpoints/owner-native-verification/claims/38c0d67d65a3d537bb38bf454f1844796390d28ad1ada32d50d46af4a679b85c.json","pin":{"bytes":8799,"sha256":"7fdb921d9764da1c090a28a2c23916a5ed52c95239803bc31b6e7a4558621ff6","git_blob":"317f3e3742daf40c9f3e5f6662164fdb69c4d496"},"creation_head":"6b04cab1f751f6a49e1c7436c4ceb47dd62c029d"},{"commit":"0066b81b5aeac1d39e2a64ae17a255939d5eb7dd","path":"research/checkpoints/owner-native-verification/claims/1cd719f03896bd40c43fd2360d3298dda32556378655c5655ed0ec809d9e9879.json","kind":"CONSUMED_ZERO_NATIVE_INTERIOR_SOURCE_CLAIM","creation_head":"0066b81b5aeac1d39e2a64ae17a255939d5eb7dd","pin":{"bytes":14413,"sha256":"aa6fb1d148cabe6a03aa3451064f5ade96e4c4718d6d4a5db55d6903cb318610","git_blob":"555c4bc744d1611bf9502b075a00b9d78885af0d"}},{"commit":"0066b81b5aeac1d39e2a64ae17a255939d5eb7dd","path":"research/checkpoints/owner-native-verification/continuations/38c0d67d65a3d537bb38bf454f1844796390d28ad1ada32d50d46af4a679b85c.json","kind":"CONSUMED_ZERO_NATIVE_GAP_CONTINUATION","creation_head":"0066b81b5aeac1d39e2a64ae17a255939d5eb7dd","pin":{"bytes":14410,"sha256":"8459d749ab0d4c80ee29cf49e247a00fecb46458e153fa1ef7345e79c89d7f60","git_blob":"6894ce46c1139e8eae47b99a4519fd38b1bb375e"}},{"kind":"CONSUMED_JOINT_BOOTSTRAP_RECOVERY","commit":"94c83cbd2615b0862912be55a583f82040a11a7b","creation_head":"94c83cbd2615b0862912be55a583f82040a11a7b","path":"research/checkpoints/owner-native-verification/bootstrap-recoveries/53229931283.json","pin":{"bytes":21237,"sha256":"40d4f1d13b497cbc1ebec48ee5e4c3d9f99970f1c7eb1c01c719261386b5a078","git_blob":"eda5bbfecd80a30fb0f6689db0e5ca1a41c6269a"}}],"original_bootstrap":{"run":53229931283,"head":"0066b81b5aeac1d39e2a64ae17a255939d5eb7dd","attempt":1,"bootstrap":{"commit":"7df94391b78dab70722caa3356fb2e13eaed6239","path":"research/checkpoints/actual196-interior-source-nine-gap-unrun-continuation/original-run-53229931283/data-recovered/control/BOOTSTRAP.json","pin":{"bytes":3220,"sha256":"eeb786e86b209b406a125065eebf368d326c191ca3a610c2ebb938f57196887b","git_blob":"e0817bf605e9eccae5f9c89431e69412138a3899"}},"data_result":{"commit":"7df94391b78dab70722caa3356fb2e13eaed6239","path":"research/checkpoints/actual196-interior-source-nine-gap-unrun-continuation/original-run-53229931283/data-recovered/RECOVERY_RESULT.json","pin":{"bytes":6863,"sha256":"dd69f5e52968f8885da0c632ec8e232cc69736164a1c77901fdbf33c96d9c863","git_blob":"e9789bcefe4dacaeb7b0fea106afc351e32cff98"}},"member_index":{"commit":"7df94391b78dab70722caa3356fb2e13eaed6239","path":"research/checkpoints/actual196-interior-source-nine-gap-unrun-continuation/original-run-53229931283/data-recovered/ORIGINAL_MEMBER_INDEX.json","pin":{"bytes":3585,"sha256":"9e0eec49d6b03b10d593826e53edb8bd8a61220b76c00792addc02f8e73d1d74","git_blob":"389a485e4b3c500ef047f455e4c0d32b3b4749da"}},"input_binding":{"commit":"7df94391b78dab70722caa3356fb2e13eaed6239","path":"research/checkpoints/actual196-interior-source-nine-gap-unrun-continuation/original-run-53229931283/data-recovered/ORIGINAL_INPUT_BINDING.json","pin":{"bytes":3647,"sha256":"c9684a18407e6597e7db605991ecf7105a96d7ca196aa01da7a5710c9a8883d9","git_blob":"7b2a3c5d92afdbffcbac8bc94f32c4d0b2469a78"}},"exact_actual_cost_ns":null,"reserve_ns":120000000000,"original_gap_maximum_continuations":1,"maximum_bootstrap_recoveries":1},"refund":false,"reset":false,"c2_selected":false,"old_gap_selected":false,"accepted_interior_selected":false,"old_claim_reuse":false,"qualification":"Two genuinely fresh minimal-source claims only. All seven consumed records, four exact whole charges and unknown bootstrap cost remain immutable;120s is a reserve, never measured cost."}''')
LIMITS = json.loads(r'''{"cpu_seconds":300,"wall_seconds_per_stage":900,"address_space_bytes":3221225472,"threads":1,"workflow_minutes":180}''')
RUNNER_BUDGET_NS = 750000000000
ORIGINAL_CARRIED_PRIOR_CHARGE_NS = 492462930320
MINIMAL_FAILED_CHARGE_NS = 37483640344
CARRIED_PRIOR_CHARGE_NS = 529946570664
MINIMAL_UNRUN_CONTINUATION = json.loads(r'''{"schema":"p196-zero-four-fresh-k2-unrun-continuation-v1","ready":true,"original_run":{"run":53244426302,"job":164886965560,"head":"6f15027230c83be51bd1e01e8ab966b4b79e22b6","attempt":1,"whole_charge_ns":37483640344,"conclusion":"failure"},"original_result":{"commit":"794144beb31325af45562f20468d49e57116e2b4","path":"research/checkpoints/actual196-zero-four-k2-original-evidence-recovery/fixed-member-layout-repair/authorized-claim/original-evidence-53248284904/native532444/files/p196-zero-four-k2-control/RESULT.json","pin":{"bytes":1419,"sha256":"a72910cb7cd0bb098b6336ce5d30f26f7d9fc1c9072852b5a634760da9f310c4","git_blob":"82bf21bb7b82e6133586604ebe12d87582b5c9ab"}},"original_state":{"commit":"794144beb31325af45562f20468d49e57116e2b4","path":"research/checkpoints/actual196-zero-four-k2-original-evidence-recovery/fixed-member-layout-repair/authorized-claim/original-evidence-53248284904/native532444/files/p196-root95-evidence/STATE.json","pin":{"bytes":4097,"sha256":"45ef015af4b9d8ddaf8c457f0ce52dbc0d50666f811f36e8e11538ae8e549ef6","git_blob":"04bfee221c62369b4ac07809fa5a6a7e0aed2e35"}},"original_failed_target":{"commit":"794144beb31325af45562f20468d49e57116e2b4","path":"research/checkpoints/actual196-zero-four-k2-original-evidence-recovery/fixed-member-layout-repair/authorized-claim/original-evidence-53248284904/native532444/files/p196-root95-evidence/targets/NongrowingZeroFourNextGuard/RESULT.json","pin":{"bytes":3209,"sha256":"1efc075be3f94e759772fb54214706ecb5aac4457b4817587199c40cddbd9a23","git_blob":"26c904b63730fd1abe5240aea73716ed6450a98a"}},"original_compile":{"commit":"794144beb31325af45562f20468d49e57116e2b4","path":"research/checkpoints/actual196-zero-four-k2-original-evidence-recovery/fixed-member-layout-repair/authorized-claim/original-evidence-53248284904/native532444/files/p196-root95-evidence/targets/NongrowingZeroFourNextGuard/compile.json","pin":{"bytes":1735,"sha256":"960f368d8da3ac67452f37c0f5aad2892a4284c18a6a4bc125ff7ff5b0f2033d","git_blob":"b469de836b6809ecfccb08ecb71daf3ff3551ff0"}},"original_stdout":{"commit":"794144beb31325af45562f20468d49e57116e2b4","path":"research/checkpoints/actual196-zero-four-k2-original-evidence-recovery/fixed-member-layout-repair/authorized-claim/original-evidence-53248284904/native532444/files/p196-root95-evidence/targets/NongrowingZeroFourNextGuard/compile.stdout.log","pin":{"bytes":1605,"sha256":"14fc6512794a9ced63bf3f5ab02573b1c4279d4534e4091fa38a8308ede7f2fc","git_blob":"adecc9e07a9ef2dd5aa1f485536a4a74446f0ac7"}},"original_custody":{"commit":"794144beb31325af45562f20468d49e57116e2b4","path":"research/checkpoints/actual196-zero-four-k2-original-evidence-recovery/fixed-member-layout-repair/authorized-claim/original-evidence-53248284904/CUSTODY.json","pin":{"bytes":17224,"sha256":"86d09a558dd6edef165942e33aefe86b8cd8a5d8ee8b0b3550aa89ed5ba7b057","git_blob":"0bdf70f472aaafb7115624d7b96829e307b8bea8"}},"original_activation":{"commit":"6f15027230c83be51bd1e01e8ab966b4b79e22b6","path":"research/checkpoints/actual196-zero-four-k2-minimal-native-intake/bounded-profile/activations/6495dfecdfd9879b14950f49ec97742b4a5cc416453cf77063e7e375486238b4.json","pin":{"bytes":20517,"sha256":"ab6026980f1959a4f500ab53cde12fb8c8a2a9bfd3a52a66867ac66fdaf107d7","git_blob":"3160cd278643755f486912562a332efa93cf27c2"}},"original_targets":[{"module":"P196.Actual196NongrowthAdjacency.NongrowingZeroFourNextGuard","source_pin":[3335,"3a5521f020ec6b37eda793fbf59b9db8fa66facdec8ae53db14a425b84715209"],"source_git_sha1":"6b9b4d4d78a2972c0487666e8703274d741739c4","audit_pin":[3307,"db61279e0f752fdc3f3a744d17c9661af5251082a294bdf2406f82686c4bb5c2"],"audit_git_sha1":"2c3d7ac1c80f5c5d3570dd63e897a77ef9ebe5dd"},{"module":"P196.Research.Root95HundredFirstHitControls","source_pin":[1494,"b6b8be073cc52ef5748dc81b6f76a2a58e4a8020cd06fabb614e79c73c2946cc"],"source_git_sha1":"a38606425a016e2ed5262733a8182c7e165295fb","audit_pin":[1040,"9daf88710a7c80d381d989161d3c8ee4fc9b7632d7f2f6ec7b4593f9b664aaa3"],"audit_git_sha1":"6caa2dbeeace322f486c98f43a91dcd5bb2141e2"}],"consumed_claims":[{"commit":"6f15027230c83be51bd1e01e8ab966b4b79e22b6","path":"research/checkpoints/owner-native-verification/claims/3a5521f020ec6b37eda793fbf59b9db8fa66facdec8ae53db14a425b84715209.json","pin":{"bytes":16571,"sha256":"1b77df9f8ff2f24514184acac25bfbfdf230b427cb0ff4a13c13094c64f906d2","git_blob":"0acbb4433550266679a04fbef1fecf367c97d314"},"kind":"CONSUMED_FAILED_ZERO_FOUR_SOURCE_CLAIM","creation_head":"6f15027230c83be51bd1e01e8ab966b4b79e22b6"},{"commit":"6f15027230c83be51bd1e01e8ab966b4b79e22b6","path":"research/checkpoints/owner-native-verification/claims/b6b8be073cc52ef5748dc81b6f76a2a58e4a8020cd06fabb614e79c73c2946cc.json","pin":{"bytes":16554,"sha256":"c8bcf93b32632ce477351329a83535aaae2954f29f9764a17491d5eb6d29381f","git_blob":"d94bc9d80b1912a759120a51169edfe6b683f630"},"kind":"CONSUMED_UNRUN_K2_SOURCE_CLAIM","creation_head":"6f15027230c83be51bd1e01e8ab966b4b79e22b6"}],"continuation_path":"research/checkpoints/owner-native-verification/continuations/b6b8be073cc52ef5748dc81b6f76a2a58e4a8020cd06fabb614e79c73c2946cc.json","original_preparation":"85f58b11ce65e8062bf9e6f70d96d254db638723","original_activation_id":"6495dfecdfd9879b14950f49ec97742b4a5cc416453cf77063e7e375486238b4","original_engine":{"bytes":47947,"sha256":"d97a2d4be812174783f94b51389c26cd32a789ce32384359a561e990e7243e4f","git_blob":"d29150c165db367a4a0f905b125ca6905e2d2357"},"original_limits":{"cpu_seconds":300,"wall_seconds_per_stage":900,"address_space_bytes":3221225472,"threads":1,"workflow_minutes":180},"original_artifact":{"id":18444350516,"bytes":1771520,"sha256":"478c65b96dcfe6ee993b5924147f828ed31d902ee8c29f520c8b3ee14218d301","files":43},"measured_prior_four_ns":492462930320,"measured_original_minimal_ns":37483640344,"total_measured_ns":529946570664,"unmeasured_bootstrap_reserve_ns":120000000000,"bootstrap_unknown_actual_ns":null,"reserve_is_measured":false,"arithmetic_remaining_ns":100053429336,"original_sampled_remaining_ns":100053409607,"maximum_unrun_continuations":1,"old_claim_reuse":false,"automatic_retry":false,"refund":false,"reset":false,"accepted_interior_reselected":false,"old_c2_or_gap_selected":false,"qualification":"Fresh repaired ZeroFour source plus the original zero-stage K2 target under a distinct single-use continuation. Nine existing consumed records remain immutable; no old claim is deleted, reused or relabelled.","original_member_index":{"commit":"794144beb31325af45562f20468d49e57116e2b4","path":"research/checkpoints/actual196-zero-four-k2-original-evidence-recovery/fixed-member-layout-repair/authorized-claim/original-evidence-53248284904/native532444/ORIGINAL_MEMBER_INDEX.json","pin":{"bytes":17554,"sha256":"73e29e5e9ee391b13afed5c24ea3ad6ae7a41f00871aa382b99bea49d4c51b9f","git_blob":"2e34169ec7ce85d6ed63d1a2859c2d3167e2324d"}},"original_recovery_result":{"commit":"794144beb31325af45562f20468d49e57116e2b4","path":"research/checkpoints/actual196-zero-four-k2-original-evidence-recovery/fixed-member-layout-repair/authorized-claim/original-evidence-53248284904/RECOVERY_RESULT.json","pin":{"bytes":29139,"sha256":"81600e08cf89be07036bcba5f241617d52d8afcf32bed129df32576f024b1ee1","git_blob":"3fff087dec3fa97d6a81cea6e9ede9c114b277e5"}}}''')
UNMEASURED_BOOTSTRAP_RESERVE_NS = 120000000000
FINAL_RESERVE_NS = 30000000000
CHUNK = 1024 * 1024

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

def validate_prior_attempt_accounting(activation, head, prep, fetch_authority):
    data = PRIOR_ATTEMPT_ACCOUNTING
    require(data["ready"] is True and activation.get("prior_attempt_accounting") == data,
            "Exact original accounting is required")
    require(data["cumulative_cap_ns"] == RUNNER_BUDGET_NS == 750000000000 and
            data["prior_total_charge_ns"] == ORIGINAL_CARRIED_PRIOR_CHARGE_NS == 492462930320 and
            data["unmeasured_bootstrap_reserve_ns"] == UNMEASURED_BOOTSTRAP_RESERVE_NS == 120000000000 and
            data["remaining_before_new_bootstrap_ns"] == 137537069680 and
            RUNNER_BUDGET_NS-ORIGINAL_CARRIED_PRIOR_CHARGE_NS-UNMEASURED_BOOTSTRAP_RESERVE_NS == 137537069680 and
            data["refund"] is False and data["reset"] is False and data["old_claim_reuse"] is False,
            "Original cost, unknown-bootstrap reserve or remaining envelope changed")
    excluded = {"P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior",
                "P196.Direct196Nongrowth.ThreeEntryElevenReturnSecondHighModel",
                "P196.Actual196NongrowthAdjacency.SourceNineFourthGap"}
    require(not excluded.intersection(t["module"] for t in TARGETS) and
            not any(k in activation for k in ("unrun_continuation", "gap_unrun_continuation", "bootstrap_recovery")),
            "This selection cannot reuse an older target or recovery authority")
    require([(x["run"], x["head"]) for x in data["original_attempts"]] == [
        (53212731435, "5e757ae009f0f5c57d323a5d7763fa7848aa67c7"),
        (53219270295, "3e7d47acd1a300b7450d6c0be495cd3c64c7ff46"),
        (53224913688, "6b04cab1f751f6a49e1c7436c4ceb47dd62c029d"),
        (53235475044, "94c83cbd2615b0862912be55a583f82040a11a7b")],
        "Different original attempts supplied")
    api = "https://api.github.com/repos/" + REPOSITORY
    def fetch_pinned(location, maximum=2*CHUNK):
        require(re.fullmatch(r"[0-9a-f]{40}", location["commit"]) and
                re.fullmatch(r"[A-Za-z0-9_./-]+", location["path"]) and
                ".." not in location["path"], "Invalid immutable input location")
        raw = fetch_repository_blob(fetch_authority, location, maximum)
        require(pin_bytes(raw) == location["pin"], "Immutable original input changed")
        return raw
    receipts, bound = [], []
    for index, row in enumerate(data["original_attempts"]):
        raw = fetch_pinned(row["receipt"])
        receipt = unique_json(raw)
        original = unique_json(fetch_authority(api + "/actions/runs/" + str(row["run"]), 2*CHUNK))
        require(original["id"] == row["run"] and original["head_sha"] == row["head"] and
                original["run_attempt"] == row["attempt"] == 1 and original["status"] == "completed" and
                original["conclusion"] == "failure" and original["repository"]["full_name"] == REPOSITORY,
                "Original run is not the exact closed failed attempt")
        gh = receipt["github"]
        require(gh["GITHUB_REPOSITORY"] == REPOSITORY and gh["GITHUB_RUN_ID"] == str(row["run"]) and
                gh["GITHUB_SHA"] == row["head"] and gh["GITHUB_RUN_ATTEMPT"] == "1",
                "Original receipt identity changed")
        require(receipt["status"] == row["expected_status"] and
                receipt["accepted_modules"] == receipt["component_verified_prefix"] == row["expected_accepted"] and
                receipt["canonical_pool_admission"] is False and
                receipt["target_order"] == row["target_order"] and len(receipt["modules"]) == 2 and
                receipt["modules"][1]["module"] == row["target_order"][1] and
                receipt["modules"][1]["status"] == row["expected_final_module_status"] and
                receipt["modules"][1]["accepted"] is False,
                "Original component or failed/unrun qualification changed")
        if index < 3:
            require(not receipt["generated_objects_preserved"] and
                    all(row["target_order"][1] not in s["label"] for s in receipt["stages"]),
                    "An unused original target was executed")
        else:
            require(receipt["modules"][0]["accepted"] is True and
                    receipt["modules"][0]["status"] == "PASS_COMPILE_DEFAULT_REPLAY_FULL_LITERAL_AUDIT" and
                    [s["kind"] for s in receipt["stages"][3:6]] ==
                    ["compile", "default_replay", "full_literal_audit"] and
                    all(s["status"] == "PASS" and s["returncode"] == 0 and s["protected_unchanged"] is True
                        for s in receipt["stages"][3:6]) and
                    receipt["stages"][6]["kind"] == "compile" and
                    receipt["stages"][6]["status"] == "FAILED_ACTUAL_STAGE",
                    "Original verified Interior or failed Gap evidence changed")
        require(all(receipt[k] == 0 for k in ("accepted_provider_stage_reruns_started",
                    "accepted_provider_replays_started", "accepted_source_recompilations_started",
                    "provider_reconstruction_attempts")) and
                receipt["provider_verification_is_repeated"] is False,
                "Original provider execution was reinterpreted")
        charge = receipt["current_runner_charge_ns"]
        require(type(charge) is int and charge > 0 and charge == row["whole_charge_ns"] and
                receipt["current_runner_charge_seconds"] == row["whole_charge_seconds"] == seconds(charge) and
                receipt["runner_budget_seconds"] == 750 and receipt["runtime_inputs_unchanged"] is True and
                receipt["final_input_integrity_errors"] == [] and type(receipt["terminal_observed_unix_ns"]) is int,
                "Incomplete or changed original whole charge")
        receipts.append(receipt)
        bound.append({"run": row["run"], "head": row["head"], "receipt": row["receipt"]["pin"],
                      "whole_charge_ns": charge, "status": receipt["status"],
                      "accepted_components": receipt["accepted_modules"]})
    require(sum(r["current_runner_charge_ns"] for r in receipts) == ORIGINAL_CARRIED_PRIOR_CHARGE_NS and
            receipts[1]["unrun_continuation_prior_charge_ns"] == receipts[0]["current_runner_charge_ns"] and
            receipts[1]["continuation_cumulative_charge_ns"] == 240489576319 and
            receipts[2]["carried_prior_charge_ns"] == 240489576319 and
            receipts[3]["carried_prior_charge_ns"] == 352528259581 and
            receipts[3]["fresh_pair_cumulative_charge_ns"] == ORIGINAL_CARRIED_PRIOR_CHARGE_NS and
            receipts[3]["unmeasured_bootstrap_reserve_ns"] == UNMEASURED_BOOTSTRAP_RESERVE_NS and
            receipts[3]["bootstrap_reserve_is_measured_cost"] is False and
            receipts[3]["bootstrap_unknown_actual_cost_ns"] is None and
            receipts[3]["fresh_pair_remaining_ns"] == 137537069680,
            "Original cumulative accounting was reset or refunded")
    bootstrap = data["original_bootstrap"]
    boot = unique_json(fetch_pinned(bootstrap["bootstrap"], 65536))
    proof = unique_json(fetch_pinned(bootstrap["data_result"], 65536))
    index = unique_json(fetch_pinned(bootstrap["member_index"], 65536))
    input_binding = unique_json(fetch_pinned(bootstrap["input_binding"], 65536))
    old_run = unique_json(fetch_authority(api + "/actions/runs/" + str(bootstrap["run"]), 2*CHUNK))
    require(old_run["id"] == 53229931283 and old_run["head_sha"] == bootstrap["head"] ==
            "0066b81b5aeac1d39e2a64ae17a255939d5eb7dd" and old_run["run_attempt"] == 1 and
            old_run["status"] == "completed" and old_run["conclusion"] == "failure" and
            old_run["repository"]["full_name"] == REPOSITORY,
            "Unknown-cost bootstrap failure is not the original closed run")
    require(boot["status"] == "FAILED_BOOTSTRAP_NO_NATIVE" and boot["native_started"] is False and
            boot["error_type"] == "HTTPError" and boot["error"] == "HTTP Error 404: Not Found" and
            len(boot["downloads"]) == 5 and "elapsed_ns" not in boot and
            "ended_monotonic_ns" not in boot and bootstrap["exact_actual_cost_ns"] is None and
            bootstrap["reserve_ns"] == UNMEASURED_BOOTSTRAP_RESERVE_NS and
            bootstrap["maximum_bootstrap_recoveries"] == bootstrap["original_gap_maximum_continuations"] == 1,
            "Unknown actual bootstrap cost or original recovery ceiling changed")
    records = data["preserved_consumed_records"]
    require(len(records) == 7 and len({r["path"] for r in records}) == 7 and
            records[-1]["path"] == "research/checkpoints/owner-native-verification/bootstrap-recoveries/53229931283.json" and
            records[-1]["creation_head"] == "94c83cbd2615b0862912be55a583f82040a11a7b",
            "Consumed original claim selection changed")
    for record in records:
        original = fetch_pinned(record, 131072)
        current = fetch_repository_contents(fetch_authority, prep, record["path"], 131072, expected=record["pin"])
        require(original == current, "Original consumed claim changed at preparation")
        history = unique_json(fetch_authority(api + "/commits?sha=" + head +
                                             "&path=" + record["path"] + "&per_page=2", 2*CHUNK))
        require(isinstance(history, list) and len(history) == 1 and
                history[0]["sha"] == record["creation_head"], "Original consumed claim history changed")
    return {"status": "FOUR_ORIGINAL_CHARGES_SEVEN_CONSUMED_RECORDS_AND_UNKNOWN_RESERVE_PRESERVED",
            "original_attempts": bound, "measured_prior_charge_ns": ORIGINAL_CARRIED_PRIOR_CHARGE_NS,
            "unmeasured_bootstrap_reserve_ns": UNMEASURED_BOOTSTRAP_RESERVE_NS,
            "bootstrap_reserve_is_measured_cost": False, "unknown_bootstrap_actual_ns": None,
            "remaining_before_new_bootstrap_ns": 137537069680,
            "preserved_record_pins": [{"path": r["path"], "pin": r["pin"], "creation_head": r["creation_head"]}
                                     for r in records],
            "refund": False, "reset": False, "scope": "ORIGINAL_FOUR_RECEIPT_BASELINE_ONLY"}

def validate_minimal_unrun_evidence(data, result, state, failed, compile_receipt, original_activation, original_claims):
    require(data["schema"] == "p196-zero-four-fresh-k2-unrun-continuation-v1" and
            data["ready"] is True and data["maximum_unrun_continuations"] == 1 and
            data["old_claim_reuse"] is False and data["automatic_retry"] is False and
            data["refund"] is False and data["reset"] is False,
            "The separately reviewed UNRUN continuation is not exact")
    old = data["original_run"]
    require(old["run"] == 53244426302 and old["job"] == 164886965560 and old["attempt"] == 1 and
            old["head"] == "6f15027230c83be51bd1e01e8ab966b4b79e22b6" and
            old["whole_charge_ns"] == 37483640344,
            "Different original minimal attempt supplied")
    require(result["schema"] == "p196-zero-four-k2-bounded-native-result-v1" and
            result["status"] == "FAILED_NATIVE_ATTEMPT" and
            result["head"] == old["head"] and result["run"] == str(old["run"]) and
            result["attempt"] == "1" and result["native_engine_started"] is True and
            result["engine_returncode"] == 1 and result["engine_status"] == "FAILED" and
            result["accepted_modules"] == [] and result["provider_compile"] == result["provider_replay"] == 0,
            "Original minimal outcome is not the complete failed zero-admission attempt")
    charge = result["current_runner_charge_ns"]
    require(type(charge) is int and charge == old["whole_charge_ns"] == MINIMAL_FAILED_CHARGE_NS and
            result["current_runner_charge_seconds"] == seconds(charge) and
            result["original_cap_ns"] == RUNNER_BUDGET_NS == 750000000000 and
            result["prior_measured_charge_ns"] == ORIGINAL_CARRIED_PRIOR_CHARGE_NS == 492462930320 and
            result["measured_cumulative_charge_ns"] == CARRIED_PRIOR_CHARGE_NS == 529946570664 and
            result["budget_usage_including_reserve_ns"] == 649946570664 and
            result["unmeasured_bootstrap_reserve_ns"] == UNMEASURED_BOOTSTRAP_RESERVE_NS == 120000000000 and
            result["bootstrap_reserve_is_measured_cost"] is False and
            result["unknown_bootstrap_actual_ns"] is None and
            result["refund"] is False and result["reset"] is False and
            type(result["remaining_ns"]) is int and result["remaining_ns"] == 100053409607 and
            RUNNER_BUDGET_NS-CARRIED_PRIOR_CHARGE_NS-UNMEASURED_BOOTSTRAP_RESERVE_NS == 100053429336,
            "Original charge, reserve or sampled/arithmetic remainder changed")
    require(state["schema"] == "p196-root95-ci-durable-state-v1" and
            state["execution_kind"] == "GITHUB_ACTIONS_EXACT_RUNTIME" and
            state["head"] == old["head"] and state["run_id"] == str(old["run"]) and
            state["attempt"] == "1" and state["status"] == "FAILED" and
            state["accepted_provider_builds"] == state["accepted_provider_replays"] == 0 and
            len(state["targets"]) == 2 and state["targets"][0] == failed and
            state["targets"][1] == {"module": "P196.Research.Root95HundredFirstHitControls",
                                    "accepted": False, "status": "NOT_RUN"},
            "K2 did not remain exactly UNRUN or the original engine state changed")
    require(failed["module"] == "P196.Actual196NongrowthAdjacency.NongrowingZeroFourNextGuard" and
            failed["accepted"] is False and failed["status"] == "FAILED" and
            failed["accepted_provider_builds"] == failed["accepted_provider_replays"] == 0 and
            failed["stages"] == [compile_receipt] and "object" not in failed,
            "Failed ZeroFour was promoted or acquired later stages/object")
    require(compile_receipt["kind"] == "compile" and compile_receipt["status"] == "FAILED" and
            compile_receipt["returncode"] == 1 and compile_receipt["timed_out"] is False and
            compile_receipt["object_before"] is None and compile_receipt["object_after"] is None and
            compile_receipt["providers_unchanged"] is True and compile_receipt["inputs_unchanged"] is True and
            compile_receipt["ordered_query_result"] is None and compile_receipt["only_permitted_axioms"] is False,
            "Original failed compile/no-object boundary changed")
    require(original_activation["enabled"] is True and
            original_activation["status"] == "OWNER_APPROVED_ZERO_FOUR_K2_FRESH_TWO_SOURCE_THREE_GATES" and
            original_activation["activation_id"] == "6495dfecdfd9879b14950f49ec97742b4a5cc416453cf77063e7e375486238b4" and
            original_activation["approved_preparation_commit"] == "85f58b11ce65e8062bf9e6f70d96d254db638723" and
            original_activation["target_order"] == [t["module"] for t in TARGETS] and
            original_activation["prior_attempt_accounting"] == PRIOR_ATTEMPT_ACCOUNTING and
            original_activation["engine_pin"] == ENGINE_PIN and len(original_claims) == 2,
            "Original exact activation or retained accounting changed")
    activation_pin = data["original_activation"]["pin"]
    for index, claim in enumerate(original_claims):
        target = data["original_targets"][index]
        require(claim["schema"] == "p196-github-owner-consumed-source-attempt-v1" and
                claim["status"] == "CONSUMED_FOR_ONE_NATIVE_ATTEMPT" and
                claim["activation"] == {"bytes": activation_pin["bytes"],
                                       "sha256": activation_pin["sha256"],
                                       "git_blob_sha1": activation_pin["git_blob"]} and
                claim["activation_id"] == original_activation["activation_id"] and
                claim["preparation_commit"] == original_activation["approved_preparation_commit"] and
                claim["writer"] == original_activation["owner_authorization"]["writer"] and
                all(claim["contract"][key] == target[key] for key in (
                    "module", "source_pin", "source_git_sha1", "audit_pin", "audit_git_sha1")) and
                claim["contract"]["prior_attempt_accounting"] == PRIOR_ATTEMPT_ACCOUNTING and
                claim["bootstrap_failure_refunds_attempt"] is False,
                "An original consumed source claim was relabelled or weakened")
    old_zero, old_k2 = data["original_targets"]
    require(old_zero["source_git_sha1"] == "6b9b4d4d78a2972c0487666e8703274d741739c4" and
            old_k2["source_git_sha1"] == "a38606425a016e2ed5262733a8182c7e165295fb" and
            all(old_k2[k] == TARGETS[1][k] for k in (
                "module", "source_pin", "source_git_sha1", "audit_pin", "audit_git_sha1")) and
            TARGETS[0]["module"] == old_zero["module"] and
            TARGETS[0]["source_pin"] != old_zero["source_pin"] and
            TARGETS[0]["source_git_sha1"] != old_zero["source_git_sha1"] and
            TARGETS[0]["audit_pin"] == old_zero["audit_pin"] and
            TARGETS[0]["audit_git_sha1"] == old_zero["audit_git_sha1"],
            "The selection is not one fresh ZeroFour repair plus the unchanged UNRUN K2")
    require([failed["source"]["bytes"], failed["source"]["sha256"]] == old_zero["source_pin"] and
            failed["source"]["git_blob"] == old_zero["source_git_sha1"] and
            [failed["audit"]["bytes"], failed["audit"]["sha256"]] == old_zero["audit_pin"] and
            failed["audit"]["git_blob"] == old_zero["audit_git_sha1"],
            "The failed original source/audit was substituted")
    return {"status": "ORIGINAL_ZERO_FOUR_FAILED_K2_ZERO_STAGES_NO_OBJECT",
            "original_run": old["run"], "original_head": old["head"],
            "whole_charge_ns": charge, "measured_cumulative_charge_ns": CARRIED_PRIOR_CHARGE_NS,
            "unknown_bootstrap_reserve_ns": UNMEASURED_BOOTSTRAP_RESERVE_NS,
            "bootstrap_reserve_is_measured_cost": False,
            "arithmetic_remaining_ns": 100053429336, "original_sampled_remaining_ns": 100053409607,
            "k2_executed_stages": 0, "k2_accepted": False, "failed_zero_four_accepted": False,
            "old_claim_reuse": False, "refund": False, "reset": False}

def validate_minimal_unrun_continuation(activation, head, prep, fetch_authority):
    data = MINIMAL_UNRUN_CONTINUATION
    require(activation.get("minimal_unrun_continuation") == data,
            "Missing exact separately reviewed original K2 UNRUN continuation")
    api = "https://api.github.com/repos/" + REPOSITORY
    def fetch_pinned(location):
        require(re.fullmatch(r"[0-9a-f]{40}", location["commit"]) and
                re.fullmatch(r"[A-Za-z0-9_./-]+", location["path"]) and
                ".." not in location["path"], "Invalid immutable minimal evidence location")
        raw = fetch_repository_blob(fetch_authority, location, 65536)
        require(pin_bytes(raw) == location["pin"], "Original minimal evidence pin changed")
        return raw
    raw_result = fetch_pinned(data["original_result"])
    raw_state = fetch_pinned(data["original_state"])
    raw_failed = fetch_pinned(data["original_failed_target"])
    raw_compile = fetch_pinned(data["original_compile"])
    raw_stdout = fetch_pinned(data["original_stdout"])
    raw_activation = fetch_pinned(data["original_activation"])
    raw_claims = [fetch_pinned(row) for row in data["consumed_claims"]]
    result, state = unique_json(raw_result), unique_json(raw_state)
    failed, compile_receipt = unique_json(raw_failed), unique_json(raw_compile)
    evidence = validate_minimal_unrun_evidence(
        data, result, state, failed, compile_receipt,
        unique_json(raw_activation), [unique_json(raw) for raw in raw_claims])
    require(result["engine_state_pin"] == pin_bytes(raw_state) and
            compile_receipt["stdout"] == pin_bytes(raw_stdout),
            "Original stage/state/log identity join changed")
    old = data["original_run"]
    run = unique_json(fetch_authority(api+"/actions/runs/"+str(old["run"]), 2*CHUNK))
    require(run["id"] == old["run"] and run["head_sha"] == old["head"] and
            run["run_attempt"] == old["attempt"] == 1 and run["status"] == "completed" and
            run["conclusion"] == "failure" and run["repository"]["full_name"] == REPOSITORY,
            "Original minimal attempt is not the exact completed failure")
    member_index = unique_json(fetch_pinned(data["original_member_index"]))
    recovery = unique_json(fetch_pinned(data["original_recovery_result"]))
    require(recovery["status"] == "PASS_ORIGINAL_DATA_RECOVERY_NOT_NATIVE_ACCEPTANCE" and
            recovery["native_invocations"] == recovery["provider_invocations"] ==
            recovery["source_claim_mutations"] == recovery["original_job_log_requests"] == 0 and
            recovery["authority"]["run_id"] == "53248284904" and
            recovery["authority"]["head"] == "70b8e5474afdaae9bd6dea86abbc7e3663a344da",
            "Original DATA recovery was substituted or assigned native credit")
    original = next(row for row in recovery["originals"] if row["selection"]["run"] == old["run"])
    require(original["selection"]["head"] == old["head"] and
            original["selection"]["artifact_id"] == 18444350516 and
            original["archive"]["bytes"] == 1771520 and
            original["archive"]["sha256"] == "478c65b96dcfe6ee993b5924147f828ed31d902ee8c29f520c8b3ee14218d301" and
            original["archive"]["regular_files"] == 43 and
            member_index["selection"] == original["selection"] and
            member_index["file_count"] == len(member_index["files"]) == 43 and
            member_index["archive_contents_executed"] is False and
            member_index["binary_objects_exported"] is False,
            "Original archive/member identity changed")
    members = member_index["files"]
    expected_engine_paths = {"p196-zero-four-k2-control/run_exact.py",
                             "p196-root95-evidence/run_exact.py"}
    engines = [row for row in members if row["path"].split("/")[-1] == "run_exact.py"]
    require({row["path"] for row in engines} == expected_engine_paths and len(engines) == 2 and
            all({k: row[k] for k in ("bytes", "sha256", "git_blob")} == ENGINE_PIN for row in engines),
            "Both original uploaded engine roles must match exactly")
    require(not any("targets/Root95HundredFirstHitControls/" in row["path"] or
                    "targets/NongrowingZeroFourNextGuard/objects/" in row["path"] for row in members),
            "Original UNRUN K2 or rejected ZeroFour object unexpectedly exists")
    records = data["consumed_claims"]
    require(len(records) == 2 and records[0]["path"] ==
            "research/checkpoints/owner-native-verification/claims/3a5521f020ec6b37eda793fbf59b9db8fa66facdec8ae53db14a425b84715209.json" and
            records[1]["path"] ==
            "research/checkpoints/owner-native-verification/claims/b6b8be073cc52ef5748dc81b6f76a2a58e4a8020cd06fabb614e79c73c2946cc.json" and
            data["continuation_path"] ==
            "research/checkpoints/owner-native-verification/continuations/b6b8be073cc52ef5748dc81b6f76a2a58e4a8020cd06fabb614e79c73c2946cc.json",
            "The original claims or the distinct continuation key changed")
    for row, raw in zip(records, raw_claims):
        require(row["commit"] == row["creation_head"] == old["head"] and
                fetch_repository_contents(fetch_authority, prep, row["path"], 65536, expected=row["pin"]) == raw,
                "An original consumed minimal source claim changed")
        history = unique_json(fetch_authority(api+"/commits?sha="+head+"&path="+row["path"]+"&per_page=2", 2*CHUNK))
        require(isinstance(history, list) and len(history) == 1 and history[0]["sha"] == old["head"],
                "An original minimal claim was deleted, recreated or reused")
    old_act = data["original_activation"]
    require(fetch_repository_contents(fetch_authority, prep, old_act["path"], 65536, expected=old_act["pin"]) == raw_activation,
            "The original minimal activation changed at preparation")
    old_act_history = unique_json(fetch_authority(api+"/commits?sha="+head+"&path="+old_act["path"]+"&per_page=2", 2*CHUNK))
    require(isinstance(old_act_history, list) and len(old_act_history) == 1 and
            old_act_history[0]["sha"] == old["head"], "The original activation history changed")
    evidence.update({"result_pin": pin_bytes(raw_result), "state_pin": pin_bytes(raw_state),
                     "failed_target_pin": pin_bytes(raw_failed), "compile_pin": pin_bytes(raw_compile),
                     "old_claim_pins": [pin_bytes(raw) for raw in raw_claims],
                     "old_activation_pin": pin_bytes(raw_activation),
                     "original_engine_roles": sorted(expected_engine_paths),
                     "original_archive_bytes": 1771520,
                     "original_archive_sha256": original["archive"]["sha256"],
                     "new_continuation_path": data["continuation_path"],
                     "maximum_unrun_continuations": 1})
    return evidence

def expected_current_claim(activation, prep, owner, target, index, activation_raw):
    contract = {
        "module": target["module"], "source_pin": target["source_pin"],
        "source_git_sha1": target["source_git_sha1"],
        "audit_pin": target["audit_pin"], "audit_git_sha1": target["audit_git_sha1"],
        "source_review_blob": target["source_review_blob"],
        "imported_audit_review_pin": activation["imported_audit_review_pin"],
        "runner_sha256": activation["approved_runner_sha256"],
        "workflow_sha256": activation["approved_workflow_sha256"],
        "current_control_review_pin": activation["current_control_review_pin"],
        "closed_manifest_pin": activation["closed_manifest_pin"],
        "physical_custody_sha256": activation["physical_custody_sha256"],
        "standard_pins_sha256": activation["standard_pins_sha256"],
        "engine_pin": ENGINE_PIN, "input_transport_plan_pin": PLAN_PIN,
        "unmeasured_bootstrap_reserve_ns": UNMEASURED_BOOTSTRAP_RESERVE_NS,
        "target_order": activation["target_order"], "maximum_new_targets": 2,
        "limits": activation["limits"], "runner_budget_seconds": 750,
        "required_leaf_actions": ["compile", "default_replay", "full_literal_audit"],
        "prior_attempt_accounting": PRIOR_ATTEMPT_ACCOUNTING,
        "minimal_unrun_continuation": MINIMAL_UNRUN_CONTINUATION
    }
    return {
        "schema": ("p196-github-owner-consumed-source-attempt-v1" if index == 0 else
                   "p196-github-owner-unrun-k2-continuation-v1"),
        "status": ("CONSUMED_FOR_ONE_NATIVE_ATTEMPT" if index == 0 else
                   "CONSUMED_FOR_ONE_UNRUN_K2_CONTINUATION"),
        "activation": {"bytes": len(activation_raw), "sha256": sha_bytes(activation_raw),
                       "git_blob_sha1": git_blob_sha1(activation_raw)},
        "activation_id": activation["activation_id"], "preparation_commit": prep,
        "writer": owner["writer"], "issued_at_ms": owner["issued_at_ms"],
        "expires_at_ms": owner["expires_at_ms"], "contract": contract,
        "serotine_identity_or_fence_claimed": False,
        "existing_serotine_workflows_modified": False,
        "bootstrap_failure_refunds_attempt": False
    }

def validate_owner_authorization(activation, script_path):
    require("task" not in activation and "approved_task_id" not in activation,
            "Repository authority cannot accept a substituted Serotine task")
    require(os.environ.get("GITHUB_ACTOR") == "sodium-qed" and
            os.environ.get("GITHUB_ACTOR_ID") == "128518157" and
            os.environ.get("GITHUB_TRIGGERING_ACTOR") == "sodium-qed" and
            os.environ.get("GITHUB_REPOSITORY_ID") == "1417407400" and
            os.environ.get("GITHUB_WORKFLOW_SHA") == os.environ["GITHUB_SHA"] and
            os.environ.get("GITHUB_WORKFLOW_REF") == REPOSITORY +
            "/.github/workflows/p196-zero-four-k2-unrun-continuation-api.yml@refs/heads/main" and
            os.environ.get("GITHUB_JOB") == "verify" and
            os.environ.get("GITHUB_REF") == "refs/heads/main",
            "Wrong authenticated publishing account or workflow context")
    owner = activation["owner_authorization"]
    require(isinstance(owner, dict) and owner["kind"] ==
            "AUTHENTICATED_GITHUB_WRITER_FRESH_ZERO_FOUR_AND_UNRUN_K2" and
            owner["writer"] == {"login": "sodium-qed", "id": 128518157},
            "Missing explicit repository publishing authority")
    now = int(time.time() * 1000)
    require(type(owner["issued_at_ms"]) is int and type(owner["expires_at_ms"]) is int and
            owner["issued_at_ms"] <= now + 60000 and
            750000 <= owner["expires_at_ms"] - owner["issued_at_ms"] <= 3600000 and
            now + 750000 < owner["expires_at_ms"],
            "Authorization is stale or cannot cover the bounded runner")
    claim_paths = ["research/checkpoints/owner-native-verification/claims/" +
                   TARGETS[0]["source_pin"][1] + ".json", MINIMAL_UNRUN_CONTINUATION["continuation_path"]]
    act_path = PACKET + "/activations/" + ACTIVATION_KEY + ".json"
    require(owner["claim_paths"] == claim_paths and "claim_pin" not in owner and
            len(set(claim_paths)) == 2,
            "Wrong fresh repair/UNRUN continuation keys or circular binding")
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
    require(len(files) == 3 and {row["filename"] for row in files} == {act_path, *claim_paths} and
            all(row["status"] == "added" and "previous_filename" not in row for row in files),
            "Commit API must show exactly the activation, fresh repair claim and UNRUN continuation")
    current_tree_blobs = {row["filename"]: row["sha"] for row in files}
    require(all(isinstance(sha, str) and re.fullmatch(r"[0-9a-f]{40}", sha)
                for sha in current_tree_blobs.values()), "Current added-path blob identity is missing")
    permitted_absences.update(repository_contents_url(prep, path) for path in claim_paths)
    activation_raw = (script_path.parent / "ACTIVATION.json").read_bytes()
    require(git_blob_sha1(activation_raw) == current_tree_blobs[act_path],
            "Actual activation bytes differ from the authenticated commit tree")
    original_accounting = validate_prior_attempt_accounting(activation, head, prep, fetch_authority)
    continuation_evidence = validate_minimal_unrun_continuation(activation, head, prep, fetch_authority)
    verified_claims = []
    for index, (target, claim_path) in enumerate(zip(TARGETS, claim_paths)):
        claim_raw = fetch_repository_contents(fetch_authority, head, claim_path, 65536)
        require(git_blob_sha1(claim_raw) == current_tree_blobs[claim_path],
                "Actual claim bytes differ from the authenticated commit tree")
        require(fetch_repository_contents(fetch_authority, prep, claim_path, 65536, absent=True) is None,
                "A selected source already has a consumed attempt at preparation")
        history = unique_json(fetch_authority(api + "/commits?sha=" + head +
                                             "&path=" + claim_path + "&per_page=2", 2 * CHUNK))
        require(isinstance(history, list) and len(history) == 1 and history[0]["sha"] == head,
                "Source consumption history contains an earlier attempt or deletion/recreation")
        claim = unique_json(claim_raw)
        require(claim == expected_current_claim(activation, prep, owner, target, index, activation_raw),
                "Complete final claim differs from its exact consumed current body or status")
        verified_claims.append({"path": claim_path, "claim": claim, "bytes": len(claim_raw),
                                "sha256": sha_bytes(claim_raw)})
    require(activation["legacy_preflight"]["same_source_active_runs"] == [] and
            activation["legacy_preflight"]["same_source_admission_observed"] is False and
            activation["legacy_preflight"]["manager_consumed_dispatch_reused"] is False and
            activation["legacy_preflight"]["original_source_seven_dispatch_reused"] is False and
            activation["legacy_preflight"]["current_manager_coordination"],
            "Missing explicit current nonduplicate intake qualification")
    exact_write(script_path.parent / "OWNER_AUTHORITY.json",
                (json.dumps({"status": "PASS_ACTUAL_OWNER_PUSH_FRESH_REPAIR_AND_UNRUN_K2_CLAIM",
                             "original_accounting": original_accounting,
                             "minimal_continuation_evidence": continuation_evidence,
                             "actual_head": head, "preparation": prep,
                             "event_bytes": len(event_raw), "event_sha256": sha_bytes(event_raw),
                             "claims": verified_claims, "requests": requests,
                             "checked_unix_ns": time.time_ns()}, indent=2) + "\n").encode())

def validate_activation(activation, script_path):
    require(activation["enabled"] is True and activation["status"] ==
            "OWNER_APPROVED_ZERO_FOUR_REPAIR_AND_UNRUN_K2_THREE_GATES", "Activation is disabled")
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "Wrong repository")
    require(os.environ.get("GITHUB_REF_NAME") == BRANCH == activation["expected_branch"],
            "Wrong existing custody branch")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push", "Only the reviewed push route is allowed")
    require(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Automatic reruns are not authorized")
    require(re.fullmatch(r"[0-9a-f]{40}", os.environ["GITHUB_SHA"]), "No actual commit identity")
    require(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]{7,100}", activation["activation_id"]),
            "Invalid unique activation identifier")
    require(re.fullmatch(r"[0-9a-f]{40}", activation["approved_preparation_commit"]),
            "Missing already-existing reviewed preparation commit")
    require(activation["approved_runner_sha256"] == fingerprint(script_path)["sha256"],
            "Current runner is not the approved runner")
    require(activation["target_order"] == [row["module"] for row in TARGETS] and
            activation["maximum_new_targets"] == 2, "Broadened native scope")
    require(activation["physical_custody_sha256"] == PHYSICAL_CUSTODY[1] and
            activation["standard_pins_sha256"] == STANDARD_PINS[1],
            "Wrong accepted-provider or runtime pins")
    require(activation["limits"] == LIMITS and activation["runner_budget_seconds"] == 750,
            "Resource envelope differs from approved proposal")
    require(activation["provider_restoration"] == {
        "mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 3,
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
    require(PRIOR_ATTEMPT_ACCOUNTING["ready"] is True and
            activation.get("prior_attempt_accounting") == PRIOR_ATTEMPT_ACCOUNTING,
            "All four original charges and separate unknown-bootstrap reserve must be bound before native selection")
    require(activation.get("minimal_unrun_continuation") == MINIMAL_UNRUN_CONTINUATION and
            CARRIED_PRIOR_CHARGE_NS == ORIGINAL_CARRIED_PRIOR_CHARGE_NS+MINIMAL_FAILED_CHARGE_NS,
            "Additional closed original attempt is missing or refunded")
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
    return RUNNER_BUDGET_NS-CARRIED_PRIOR_CHARGE_NS-UNMEASURED_BOOTSTRAP_RESERVE_NS-(time.monotonic_ns()-started)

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
    require(review["schema"] == "p196-zero-four-repair-k2-unrun-control-review-v1" and
            review["result"] == "PASS" and review["runner_pin"] == pin_bytes((control / "HOSTED_RUNNER.py").read_bytes()) and
            review["engine_pin"] == ENGINE_PIN and review["manifest_pin"] == MANIFEST_PIN and
            review["plan_pin"] == PLAN_PIN and review["prepared_inputs"] == FIXED_INPUTS and
            review["source_audit_review_pin"] == FIXED_INPUTS["SOURCE_AUDIT_REVIEW.json"] and
            review["prior_accounting_pin"] == FIXED_INPUTS["PRIOR_ATTEMPT_ACCOUNTING.json"] and
            review["minimal_unrun_continuation_pin"] == FIXED_INPUTS["MINIMAL_UNRUN_CONTINUATION.json"] and
            review["native_authorization"] is False,
            "Incomplete distinct control review or substituted scope")
    workflow_raw = (control / "WORKFLOW.yml").read_bytes()
    require(sha_bytes(workflow_raw) == activation["approved_workflow_sha256"] and
            review["workflow_pin"] == pin_bytes(workflow_raw),
            "Actual workflow differs from whole current control review")
    manifest = unique_json((control / "MANIFEST.json").read_bytes())
    require([t["module"] for t in manifest["targets"]] == [t["module"] for t in TARGETS] and
            len(manifest["providers"]) == 3 and manifest["branch"] == "main" and
            manifest["execution_controller"] == ENGINE_PIN and manifest["limits"] == LIMITS and
            manifest["accepted_provider_builds"] == manifest["accepted_provider_replays"] == 0,
            "Manifest scope or original limits changed")
    custody = unique_json((control / "ACCEPTED_PROVIDER_IDENTITIES.json").read_bytes())
    require(custody["providers"] == manifest["providers"], "Literal original provider rows changed")
    require(unique_json((control / "PRIOR_ATTEMPT_ACCOUNTING.json").read_bytes()) == PRIOR_ATTEMPT_ACCOUNTING,
            "Accounting file differs from the immutable controller constant")
    require(unique_json((control / "MINIMAL_UNRUN_CONTINUATION.json").read_bytes()) == MINIMAL_UNRUN_CONTINUATION,
            "UNRUN evidence file differs from the immutable controller constant")
    for target, selected in zip(manifest["targets"], TARGETS):
        for role, pin_key in (("source", "source_pin"), ("audit", "audit_pin")):
            path = target[role+"_path"]
            require(path in FIXED_INPUTS and target[role] == FIXED_INPUTS[path] and
                    [FIXED_INPUTS[path]["bytes"], FIXED_INPUTS[path]["sha256"]] == selected[pin_key] and
                    FIXED_INPUTS[path]["git_blob"] == selected[role+"_git_sha1"],
                    "Selected canonical source/audit path does not match the actual preparation")
    return actual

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
    observed = {"schema": "p196-zero-four-repair-k2-unrun-bounded-native-result-v1",
                "status": "CONTROL_STARTED", "accepted_modules": [], "native_engine_started": False,
                "head": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"],
                "attempt": os.environ["GITHUB_RUN_ATTEMPT"],
                "original_cap_ns": RUNNER_BUDGET_NS, "prior_measured_charge_ns": CARRIED_PRIOR_CHARGE_NS,
                "unmeasured_bootstrap_reserve_ns": UNMEASURED_BOOTSTRAP_RESERVE_NS,
                "bootstrap_reserve_is_measured_cost": False, "unknown_bootstrap_actual_ns": None,
                "refund": False, "reset": False, "provider_compile": 0, "provider_replay": 0}
    def deadline(_signum, _frame):
        raise VerificationError("Original cumulative envelope reached its finalization reserve")
    signal.signal(signal.SIGALRM, deadline)
    try:
        require(remaining_ns(started) > FINAL_RESERVE_NS, "Original cumulative budget is exhausted")
        signal.setitimer(signal.ITIMER_REAL, (remaining_ns(started)-FINAL_RESERVE_NS)/10**9)
        activation = unique_json((control / "ACTIVATION.json").read_bytes())
        actual_inputs = validate_prepared_inputs(control, activation)
        validate_activation(activation, Path(__file__).resolve())
        require(remaining_ns(started) > FINAL_RESERVE_NS, "Authority checks exhausted original budget")
        deadline_ns = started + RUNNER_BUDGET_NS-CARRIED_PRIOR_CHARGE_NS-UNMEASURED_BOOTSTRAP_RESERVE_NS-FINAL_RESERVE_NS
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
        charged = time.monotonic_ns()-started
        observed["current_runner_charge_ns"] = charged
        observed["current_runner_charge_seconds"] = seconds(charged)
        observed["measured_cumulative_charge_ns"] = CARRIED_PRIOR_CHARGE_NS+charged
        observed["budget_usage_including_reserve_ns"] = CARRIED_PRIOR_CHARGE_NS+UNMEASURED_BOOTSTRAP_RESERVE_NS+charged
        observed["remaining_ns"] = max(0, remaining_ns(started))
        observed["known_global_lower_bound_seconds"] = format(Decimal("19947.77299845999273839986")+Decimal(charged)/Decimal(10**9), "f")
        observed["historical_actual_total"] = None
        observed["unknown_historical_remainder"] = "UNQUANTIFIED"
        observed["charge_scope"] = "From current bootstrap monotonic origin through this observation; final write and upload excluded."
        exact_write(control / "RESULT.json", (json.dumps(observed, indent=2)+"\n").encode())
    print(json.dumps({"status": observed["status"], "current_runner_charge_ns": observed["current_runner_charge_ns"],
                      "remaining_ns": observed["remaining_ns"], "accepted_modules": observed["accepted_modules"]}), flush=True)
    return 0 if observed["status"] == "ALL_SELECTED_TARGETS_PASS" else 1

if __name__ == "__main__":
    sys.exit(main())
