#!/usr/bin/env python3
"""Disabled outer controller; use the reviewed first-step launcher.
The established runtime owner supplies the authenticated GitHub task/attempt ledger.
No provider proof, claim, retry, activation, or adoption is automatic.
"""
import time
if "P196_CAPTURED_START" not in globals() or "P196_OUTER_BYTES" not in globals():
    raise SystemExit("REQUIRES_REVIEWED_FIRST_STEP_LAUNCHER")
START = P196_CAPTURED_START
START_WALL = P196_CAPTURED_WALL
PRIOR_SECONDS = 178.08720870599993
REMAINING = 421.91279129400004
DEADLINE = START + REMAINING
import ast
import base64
import ctypes
import datetime
import hashlib
import json
import math
import os
from pathlib import Path
import re
import resource
import selectors
import signal
import subprocess
import sys
import urllib.error
import urllib.parse
import urllib.request
import zipfile

TASK = "p196-manager365-growing-return-controls-native"
REPO = "taco-jpg/p196-algorithm"
WORKFLOW = ".github/workflows/p196-growing-return-continuation3-once.yml"
BRANCH = "ci/p196-growing-return-five-once"
TRIGGER_PATH = "research/checkpoints/manager365/growing_return_native/CONTINUATION3_ACTIVATION.json"
ACTIVATION_MESSAGE = "Activate P196 growing-return continuation 3 [p196-growing-return-continuation3-once]"
JOB = "continue_five"
TOTAL = 600.0
WORK_STOP = DEADLINE - 15.0
KILL_AT = DEADLINE - 12.0
SEAL_AT = DEADLINE - 6.0
EXIT_AT = DEADLINE - 2.0
API_CAP = 4194304
LOG_CAP = 8388608
PIN = json.loads(r'''{"driver":{"bytes":50949,"sha256":"7a5ef21af3a35cb33359dad04ae36c50f6bd101bfd8fe39313e200cc5e7f45f5","git_blob":"98cf05b15b54c8c0b7ccccf75df5678374f4fe62"},"input":{"bytes":1834277,"sha256":"4982672dd835644936c06e09acbd13a314598d9aa36d28881d41354802fb1b2a","git_blob":"0854c7a24ed3e571879ea4f234ab8c5a8d72bdcc"},"restorer":{"bytes":6570,"sha256":"9882d095da07f2890bd6909cfd3d9aed1def19fbba409769a45e399ec3eef194","git_blob":"a68b0543c4ab5930fe340af1bb3f8cf0fe85d1cb"},"receipt":{"bytes":692,"sha256":"76a4a340850940a6bd4ef6577dbeb1638fa9bcdf0a860d86e433cdbd905fb0be","git_blob":"13592f0885bd0afe5524be26c412609a3f6720bc"},"manifest":{"bytes":1755326,"sha256":"7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9","git_blob":"fe59cc889495bd7c2e6adbab6080b03d8fcdf431"},"archive":{"bytes":563141676,"sha256":"5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8"},"bundle":{"bytes":561113965,"sha256":"0afe2758510887ad4ed57fbe0e38e7be76732d550f2a0fc3e4ec44f650d87f80"}}''')
MODULES = json.loads(r'''["P196.Direct196Nongrowth.TwoEntryGrowingCoupledNineCore","P196.Direct196Nongrowth.TwoEntryGrowingCoupledNineFamily","P196.Direct196Nongrowth.TwoEntryFirstCarryReturnCore","P196.Direct196Nongrowth.TwoEntryPostReturnCarryCore","P196.Direct196Nongrowth.TwoEntryFullWordThirteenControl"]''')
PRIOR_BINDING = json.loads(r'''{"original_run_id":52888368899,"original_run_attempt":1,"original_head_sha":"191f7aeb36e6699edd2fcddb757895aa4c597323","original_workflow_id":475148525,"original_execution":{"bytes":653490,"sha256":"44e53a300a14c60acbb06fbdf17798f98980b4d607669d11a87cf5e4a4829e82","git_blob":"3c603750f688391919b816301fd99ed4b5b51448"},"original_outer_result":{"bytes":1452,"sha256":"14b988dd72f7a7bbf88d60a0c3e078e5fd93d943ef295f123c5202b17e223521","git_blob":"52996d491f2daaa50d0a4a9710604e5e4ebca7bf"},"original_binding":{"bytes":2777,"sha256":"8a311ad7f17709b981bc9f7f651e1cfa18c686d887313428e63697cc4998dc46","git_blob":"cc5da20b41ba4b22c95564f09a54de097b284a5a"},"original_journal":{"bytes":8096,"sha256":"090fcd9efbd4ddcad1d16b15916a4cdfefc91ed637cfa84acf3a1fa147aee900","git_blob":"a43253e6295d0c99973e8188ea558ae46a352e5f"},"original_recovery":{"bytes":23511,"sha256":"c4faaab99b2f5eeea250d1bba308364180bb4fc8521ee42d04de491b6479ca70","git_blob":"2a5e880e6f9b7b17383d23cb3e213c993f918cca"},"original_archive":{"artifact_id":18298441029,"run_id":52888368899,"head_sha":"191f7aeb36e6699edd2fcddb757895aa4c597323","identity":{"bytes":8204962,"sha256":"6537f9114938c276d031a0570f6182e6b958ac43d4860ffd4d039530fb0f9840"}},"original_attempt":1,"continuation_attempt":3,"original_cap_seconds":600,"prior_seconds":178.08720870599993,"remaining_seconds":421.91279129400004,"first_three_source_compile":0,"first_three_replay":0,"new_proof_stages":6,"original_entry_seconds":71.851875443,"consumed_continuation":{"run_id":52893349926,"run_attempt":1,"head_sha":"17efc349b6f416b1d8046e3f0e86f3168b903baa","workflow_id":475176743,"workflow_path":".github/workflows/p196-growing-return-continuation-once.yml","continuation_attempt":1,"driver":{"bytes":37665,"sha256":"97ba4a76e6fdb568c41b6bc4325aa3d911827de891381870cefe8d1080eaa4f6","git_blob":"987d26c57f95f6843cf5de20b422081a74bf1d86"},"input":{"bytes":885677,"sha256":"a6cca904ea8fdfa0bcb40546e6d1c86e97ef0f1ac4452b86cce6ac3f7b57f60a","git_blob":"a8caa3509681ce00dc6be15cfb4ae404e1195073"},"outer":{"bytes":46304,"sha256":"dbdb8c93bc842b2483631de045fcb7b7383df958e5e0415f763b659758e773ba","git_blob":"1331fce563a962347c27b5c695c5c8c7b83b9be8"},"workflow":{"bytes":64486,"sha256":"1e35783ea44c218da4829bce40fd2a908345451baceefd26037b0f3d0e4aac99","git_blob":"c3d8a1559268545be556ab7b0e05b4891b7b8079"},"execution":{"bytes":170341,"sha256":"ee2960729a404cc254849f595e0f85fb9b16eb4ce2b0766d97dd006f4d20e8af","git_blob":"fbabc629554d5cc458de1ab1bcd55590871a6bf1"},"outer_result":{"bytes":1669,"sha256":"730ae792870b3d049de3a8f511f6ea9fc5ba30a9cb03c78412fff5e182fe5228","git_blob":"00410f17343b47b73b385bd0a98af0f841801a95"},"binding":{"bytes":5208,"sha256":"5e4544f445af159b38f59ccb257aec437f4e72b613b92632fb595165df8b6ef2","git_blob":"cada12ed46d78a39ce718646f5032b46fcd20102"},"journal":{"bytes":11890,"sha256":"f01728a07cb48fc49d39f1d3729c5112b29b49603f92425e6ad52d04600b9fc9","git_blob":"bdcf1766abaab82b910711ed66421a8e55e75876"},"audit_log":{"bytes":423,"sha256":"7c7aa3b45a9fdd1d5eceb449e83429387cbfc576fa122f758e2ddf5f4376d6b8","git_blob":"d40a337c338689ed01428d5bfd116c0ebbf6a72f"},"recovery_index":{"bytes":55428,"sha256":"3542421e1fde7a22b6441860420aff36eed4312480274536b722024bf985c17f","git_blob":"7be6025d01e2e06386d27595feb2635907a72ddb"},"archive":{"artifact_id":18299294864,"name":"p196-growing-return-continuation-52893349926-1","run_id":52893349926,"head_sha":"17efc349b6f416b1d8046e3f0e86f3168b903baa","identity":{"bytes":11645302,"sha256":"1a344898f24913f3878d8039b765d2e84fb31a11daeb67c614fa9b9da8754536"}},"conservative_cumulative_seconds":124.77603842599999},"first_three_full_audit":0,"consumed_continuation2":{"run_id":52897286606,"run_attempt":1,"head_sha":"691e9303fc47ea4e52f58b1a8aee8a9ca950a3e5","workflow_id":475198575,"workflow_path":".github/workflows/p196-growing-return-continuation2-once.yml","continuation_attempt":2,"driver":{"bytes":45563,"sha256":"1f9b27cf8382ac269ac3bc7b622c77073654c3bf6ae3aeaf312b9d145184dc79","git_blob":"8a0cc6b2287f9dcaac4e6736e58d4b7f531565e4"},"input":{"bytes":1164166,"sha256":"686b89c0f69d798204566a04484d2640b73f516bd3483dd32e7a8e0a2a6c5536","git_blob":"5c5872346b02317eb32e958cb713570a9c2fe961"},"outer":{"bytes":58926,"sha256":"4b2cc3c53793b9c1279ad3d09392254dd457ee4106c1935aad497fd2e81846ee","git_blob":"3d1d39bc3d9e58056bc334c2348346a370224d56"},"workflow":{"bytes":81415,"sha256":"ca47b6c23e3de86e11ef0f061c94d3585f632905627b6047a2d19353e676b548","git_blob":"c24f33a11a4494731769f3f5ed55d1298cd57a08"},"execution":{"bytes":361626,"sha256":"3f803037b203bfbbd22792e680957cb40f48a6efa67ce4dbeb343498715c2c2e","git_blob":"b5784183cbb3e80939bb4a7ddfda987dd4f48eaa"},"outer_result":{"bytes":1693,"sha256":"0d3b86b0bb335fb0b64a899a446d4012d4bd1e4134aa79caceb389615893cb21","git_blob":"ec2cd0aa4a895cfc095b1299a46013035f876001"},"binding":{"bytes":8508,"sha256":"7ecadcf2b6466cc09f6f420c70604a5d7c249eff07235f6bf07fa7dc865c071d","git_blob":"001f8db1da6f2c37a5383c536fac771b6d110bb8"},"journal":{"bytes":11698,"sha256":"61202bbf506d1cf5a8e5aac3ed5341358c33092e1cc385e202d356d764eb64c0","git_blob":"86c523ff7c0fc7eb53033cbcbee31ec64a222422"},"audit_log":{"bytes":1503,"sha256":"733d88536e326eed28615cba500ad1c128733f6f189112f705aeb115e40ea467","git_blob":"061ffd02c0a8608c3f766041026afdc16443394f"},"failure_log":{"bytes":5114,"sha256":"76f07495e54257ba936faa14cc7f2df5e64b2d464d94257e8fe062b869aadd07","git_blob":"546c5127202443fdd3d7ea207b1346d8e18273b1"},"recovery_index":{"bytes":75035,"sha256":"bf4c699b5b3651bc4bcd981979f0fe83a40b4fec4789e88dc9c915a613194520","git_blob":"5e4c81ad477b00afab86ff5a77520f7c4e06938b"},"archive":{"artifact_id":18301863176,"name":"p196-growing-return-continuation2-52897286606-1","run_id":52897286606,"head_sha":"691e9303fc47ea4e52f58b1a8aee8a9ca950a3e5","identity":{"bytes":16863054,"sha256":"84d99ee9d935afca80e670ac093e604bdf7b193fb283d6e88935317ab02e9255"}},"conservative_cumulative_seconds":178.08720870599993},"first_return_admission":{"bytes":149581,"sha256":"ef9264c9d1ae5bb184436f0f64f1dd2d480161b29c180cac9ee80602d65e4d32","git_blob":"5e4c91b71447cb4f97d82382f6b841cebaa4a453"},"post_return_source_repair":{"before":{"bytes":20969,"sha256":"3925f43641d7f37618c18120b6bc8337afdaf4b874e9b1b8e26b35b0e7756a51","git_blob":"4996a2812c638133918204ed6cb41222ad4e483b"},"after":{"bytes":21106,"sha256":"28f3cd7a1d47dae19521367bb4f071beb71c5724d9691aab17cbf19ccd583c33","git_blob":"7362c06975febbc82495338138d618f525457cfb"},"inverse":{"bytes":45002,"sha256":"19730f9b4dc50945d29aa114aacd99a00c5982a2e31d9a46d9d7273b6c43d264","git_blob":"f70cd723251ac4cb8b01e417c4a08cc8b69947ca"},"unchanged_audit":{"bytes":9287,"sha256":"e3f2695aca07ead5cd9e0368e76ea6cc0de1313a21aa93e004cdad930403dba0","git_blob":"458f07aabbd1324637eefb013e14f37cfc96ccf3"}}}''')
ORIGINAL_BOUND = json.loads(r'''{"schema":"p196.growing-return.owner-run-binding.v1","status":"AUTHORIZED_ONE_FRESH_RUN","task":"p196-manager365-growing-return-controls-native","repository":"taco-jpg/p196-algorithm","run_id":52888368899,"run_attempt":1,"expected_head_sha":"191f7aeb36e6699edd2fcddb757895aa4c597323","workflow_path":".github/workflows/p196-growing-return-five-once.yml","workflow_id":475148525,"workflow_identity":{"bytes":46595,"sha256":"a19e9873d43269061c67b40183cc039ff089e0e70fd1149881cdb76692cfd7a1","git_blob":"0938b4e38d9ac3ab73215f2c342ea6f1b9a32bd7"},"trigger_identity":{"bytes":1412,"sha256":"82639650cd56a8c49cc60a1502bbd70229f9264f11ce210bfb0c9b42d18528ca","git_blob":"ef665f8e8ddff859387278342f2bb9ebd90b8602"},"nonce":"manager365-original1-20261231T024000Z","frozen":{"driver":{"bytes":26970,"sha256":"f46dbdac21d31a6b8baa5c2c84655013b047c52968ee94d0f30d6ac0a9255591","git_blob":"81f083ea7a8f6b40976c511a3786879128bf3dd5"},"input":{"bytes":846358,"sha256":"c911cb9853ac04daa8948b217f24dc692abd02d69c32bb741c07d40cd0fbbb85","git_blob":"9039d1bedec7a9fba3c2a6c6040665727c6256ce"},"restorer":{"bytes":6570,"sha256":"9882d095da07f2890bd6909cfd3d9aed1def19fbba409769a45e399ec3eef194","git_blob":"a68b0543c4ab5930fe340af1bb3f8cf0fe85d1cb"},"outer":{"bytes":32977,"sha256":"c53e30833d8555982850b05511eef39549d4bacd830faa5a46a2f45a8b293e7b","git_blob":"cf7c3fe1c6d3e986b2d6c934004dc7d02f0e2bde"}},"owner_task_ledger":{"status":"ACCEPTED_FRESH_TASK","task":"p196-manager365-growing-return-controls-native","accepted_by":"sodium-qed","authorization_reference":"https://github.com/taco-jpg/p196-algorithm/issues/506#issuecomment-8241336195","native_attempts_before":0,"charged_seconds_before":0,"task_specific_acquisition_before_this_launcher":false,"budget_seconds":600,"single_attempt_workflow":".github/workflows/p196-growing-return-five-once.yml","attempt_history":[{"run_id":52888368899,"run_attempt":1,"head_sha":"191f7aeb36e6699edd2fcddb757895aa4c597323","trigger_identity":{"bytes":1412,"sha256":"82639650cd56a8c49cc60a1502bbd70229f9264f11ce210bfb0c9b42d18528ca","git_blob":"ef665f8e8ddff859387278342f2bb9ebd90b8602"},"nonce":"manager365-original1-20261231T024000Z"}]},"frozen61_authority":false,"frozen_exact173_authority":false,"consumed949_f13_authority":false,"native24_authority":false,"automatic_retry":false,"provider_proof":false}''')
CONSUMED_BOUND = json.loads(r'''{"schema":"p196.growing-return.continuation-run-binding.v1","status":"AUTHORIZED_ONE_CONTINUATION_RUN","task":"p196-manager365-growing-return-controls-native","repository":"taco-jpg/p196-algorithm","run_id":52893349926,"run_attempt":1,"expected_head_sha":"17efc349b6f416b1d8046e3f0e86f3168b903baa","workflow_path":".github/workflows/p196-growing-return-continuation-once.yml","workflow_id":475176743,"workflow_identity":{"bytes":64486,"sha256":"1e35783ea44c218da4829bce40fd2a908345451baceefd26037b0f3d0e4aac99","git_blob":"c3d8a1559268545be556ab7b0e05b4891b7b8079"},"trigger_identity":{"bytes":3301,"sha256":"dd3931943c946b98331d7a70e3cf4172dec245d4800a1399e67c88e052579c7f","git_blob":"b9140257a227b692b2b52b09668ad1be87ff5e25"},"nonce":"manager365-continuation1-20261231T031720Z","original_attempt":1,"continuation_attempt":1,"prior":{"original_run_id":52888368899,"original_run_attempt":1,"original_head_sha":"191f7aeb36e6699edd2fcddb757895aa4c597323","original_workflow_id":475148525,"original_execution":{"bytes":653490,"sha256":"44e53a300a14c60acbb06fbdf17798f98980b4d607669d11a87cf5e4a4829e82","git_blob":"3c603750f688391919b816301fd99ed4b5b51448"},"original_outer_result":{"bytes":1452,"sha256":"14b988dd72f7a7bbf88d60a0c3e078e5fd93d943ef295f123c5202b17e223521","git_blob":"52996d491f2daaa50d0a4a9710604e5e4ebca7bf"},"original_binding":{"bytes":2777,"sha256":"8a311ad7f17709b981bc9f7f651e1cfa18c686d887313428e63697cc4998dc46","git_blob":"cc5da20b41ba4b22c95564f09a54de097b284a5a"},"original_journal":{"bytes":8096,"sha256":"090fcd9efbd4ddcad1d16b15916a4cdfefc91ed637cfa84acf3a1fa147aee900","git_blob":"a43253e6295d0c99973e8188ea558ae46a352e5f"},"original_recovery":{"bytes":23511,"sha256":"c4faaab99b2f5eeea250d1bba308364180bb4fc8521ee42d04de491b6479ca70","git_blob":"2a5e880e6f9b7b17383d23cb3e213c993f918cca"},"original_archive":{"artifact_id":18298441029,"run_id":52888368899,"head_sha":"191f7aeb36e6699edd2fcddb757895aa4c597323","identity":{"bytes":8204962,"sha256":"6537f9114938c276d031a0570f6182e6b958ac43d4860ffd4d039530fb0f9840"}},"original_attempt":1,"continuation_attempt":1,"original_cap_seconds":600,"prior_seconds":71.851875443,"remaining_seconds":528.148124557,"first_three_source_compile":0,"first_three_replay":0,"new_proof_stages":7},"frozen":{"driver":{"bytes":37665,"sha256":"97ba4a76e6fdb568c41b6bc4325aa3d911827de891381870cefe8d1080eaa4f6","git_blob":"987d26c57f95f6843cf5de20b422081a74bf1d86"},"input":{"bytes":885677,"sha256":"a6cca904ea8fdfa0bcb40546e6d1c86e97ef0f1ac4452b86cce6ac3f7b57f60a","git_blob":"a8caa3509681ce00dc6be15cfb4ae404e1195073"},"restorer":{"bytes":6570,"sha256":"9882d095da07f2890bd6909cfd3d9aed1def19fbba409769a45e399ec3eef194","git_blob":"a68b0543c4ab5930fe340af1bb3f8cf0fe85d1cb"},"outer":{"bytes":46304,"sha256":"dbdb8c93bc842b2483631de045fcb7b7383df958e5e0415f763b659758e773ba","git_blob":"1331fce563a962347c27b5c695c5c8c7b83b9be8"}},"owner_task_ledger":{"status":"ACCEPTED_SINGLE_CONTINUATION","task":"p196-manager365-growing-return-controls-native","accepted_by":"sodium-qed","authorization_reference":"https://github.com/taco-jpg/p196-algorithm/issues/506#issuecomment-8241336195","native_attempts_before":1,"continuation_attempts_before":0,"charged_seconds_before":71.851875443,"remaining_seconds_before":528.148124557,"continuation_acquisition_before_this_launcher":false,"budget_seconds":600,"single_attempt_workflow":".github/workflows/p196-growing-return-continuation-once.yml","attempt_history":[{"run_id":52888368899,"run_attempt":1,"head_sha":"191f7aeb36e6699edd2fcddb757895aa4c597323","trigger_identity":{"bytes":1412,"sha256":"82639650cd56a8c49cc60a1502bbd70229f9264f11ce210bfb0c9b42d18528ca","git_blob":"ef665f8e8ddff859387278342f2bb9ebd90b8602"},"nonce":"manager365-original1-20261231T024000Z"},{"run_id":52893349926,"run_attempt":1,"head_sha":"17efc349b6f416b1d8046e3f0e86f3168b903baa","original_attempt":1,"continuation_attempt":1,"trigger_identity":{"bytes":3301,"sha256":"dd3931943c946b98331d7a70e3cf4172dec245d4800a1399e67c88e052579c7f","git_blob":"b9140257a227b692b2b52b09668ad1be87ff5e25"},"nonce":"manager365-continuation1-20261231T031720Z"}]},"frozen61_authority":false,"frozen_exact173_authority":false,"consumed949_f13_authority":false,"native24_authority":false,"automatic_retry":false,"provider_proof":false}''')
CONSUMED2_BOUND = json.loads(r'''{"schema":"p196.growing-return.continuation-run-binding.v1","status":"AUTHORIZED_ONE_CONTINUATION_RUN","task":"p196-manager365-growing-return-controls-native","repository":"taco-jpg/p196-algorithm","run_id":52897286606,"run_attempt":1,"expected_head_sha":"691e9303fc47ea4e52f58b1a8aee8a9ca950a3e5","workflow_path":".github/workflows/p196-growing-return-continuation2-once.yml","workflow_id":475198575,"workflow_identity":{"bytes":81415,"sha256":"ca47b6c23e3de86e11ef0f061c94d3585f632905627b6047a2d19353e676b548","git_blob":"c24f33a11a4494731769f3f5ed55d1298cd57a08"},"trigger_identity":{"bytes":6109,"sha256":"709084f55d8c8541aa04064ad0bdf039c3d4f902a8434965b1841ad616bb8f23","git_blob":"ce024b642e97156cfe7436401bb069cc982e262a"},"nonce":"manager365-continuation2-20261231T035420Z","original_attempt":1,"continuation_attempt":2,"prior":{"original_run_id":52888368899,"original_run_attempt":1,"original_head_sha":"191f7aeb36e6699edd2fcddb757895aa4c597323","original_workflow_id":475148525,"original_execution":{"bytes":653490,"sha256":"44e53a300a14c60acbb06fbdf17798f98980b4d607669d11a87cf5e4a4829e82","git_blob":"3c603750f688391919b816301fd99ed4b5b51448"},"original_outer_result":{"bytes":1452,"sha256":"14b988dd72f7a7bbf88d60a0c3e078e5fd93d943ef295f123c5202b17e223521","git_blob":"52996d491f2daaa50d0a4a9710604e5e4ebca7bf"},"original_binding":{"bytes":2777,"sha256":"8a311ad7f17709b981bc9f7f651e1cfa18c686d887313428e63697cc4998dc46","git_blob":"cc5da20b41ba4b22c95564f09a54de097b284a5a"},"original_journal":{"bytes":8096,"sha256":"090fcd9efbd4ddcad1d16b15916a4cdfefc91ed637cfa84acf3a1fa147aee900","git_blob":"a43253e6295d0c99973e8188ea558ae46a352e5f"},"original_recovery":{"bytes":23511,"sha256":"c4faaab99b2f5eeea250d1bba308364180bb4fc8521ee42d04de491b6479ca70","git_blob":"2a5e880e6f9b7b17383d23cb3e213c993f918cca"},"original_archive":{"artifact_id":18298441029,"run_id":52888368899,"head_sha":"191f7aeb36e6699edd2fcddb757895aa4c597323","identity":{"bytes":8204962,"sha256":"6537f9114938c276d031a0570f6182e6b958ac43d4860ffd4d039530fb0f9840"}},"original_attempt":1,"continuation_attempt":2,"original_cap_seconds":600,"prior_seconds":124.77603842599999,"remaining_seconds":475.223961574,"first_three_source_compile":0,"first_three_replay":0,"new_proof_stages":7,"original_entry_seconds":71.851875443,"consumed_continuation":{"run_id":52893349926,"run_attempt":1,"head_sha":"17efc349b6f416b1d8046e3f0e86f3168b903baa","workflow_id":475176743,"workflow_path":".github/workflows/p196-growing-return-continuation-once.yml","continuation_attempt":1,"driver":{"bytes":37665,"sha256":"97ba4a76e6fdb568c41b6bc4325aa3d911827de891381870cefe8d1080eaa4f6","git_blob":"987d26c57f95f6843cf5de20b422081a74bf1d86"},"input":{"bytes":885677,"sha256":"a6cca904ea8fdfa0bcb40546e6d1c86e97ef0f1ac4452b86cce6ac3f7b57f60a","git_blob":"a8caa3509681ce00dc6be15cfb4ae404e1195073"},"outer":{"bytes":46304,"sha256":"dbdb8c93bc842b2483631de045fcb7b7383df958e5e0415f763b659758e773ba","git_blob":"1331fce563a962347c27b5c695c5c8c7b83b9be8"},"workflow":{"bytes":64486,"sha256":"1e35783ea44c218da4829bce40fd2a908345451baceefd26037b0f3d0e4aac99","git_blob":"c3d8a1559268545be556ab7b0e05b4891b7b8079"},"execution":{"bytes":170341,"sha256":"ee2960729a404cc254849f595e0f85fb9b16eb4ce2b0766d97dd006f4d20e8af","git_blob":"fbabc629554d5cc458de1ab1bcd55590871a6bf1"},"outer_result":{"bytes":1669,"sha256":"730ae792870b3d049de3a8f511f6ea9fc5ba30a9cb03c78412fff5e182fe5228","git_blob":"00410f17343b47b73b385bd0a98af0f841801a95"},"binding":{"bytes":5208,"sha256":"5e4544f445af159b38f59ccb257aec437f4e72b613b92632fb595165df8b6ef2","git_blob":"cada12ed46d78a39ce718646f5032b46fcd20102"},"journal":{"bytes":11890,"sha256":"f01728a07cb48fc49d39f1d3729c5112b29b49603f92425e6ad52d04600b9fc9","git_blob":"bdcf1766abaab82b910711ed66421a8e55e75876"},"audit_log":{"bytes":423,"sha256":"7c7aa3b45a9fdd1d5eceb449e83429387cbfc576fa122f758e2ddf5f4376d6b8","git_blob":"d40a337c338689ed01428d5bfd116c0ebbf6a72f"},"recovery_index":{"bytes":55428,"sha256":"3542421e1fde7a22b6441860420aff36eed4312480274536b722024bf985c17f","git_blob":"7be6025d01e2e06386d27595feb2635907a72ddb"},"archive":{"artifact_id":18299294864,"name":"p196-growing-return-continuation-52893349926-1","run_id":52893349926,"head_sha":"17efc349b6f416b1d8046e3f0e86f3168b903baa","identity":{"bytes":11645302,"sha256":"1a344898f24913f3878d8039b765d2e84fb31a11daeb67c614fa9b9da8754536"}},"conservative_cumulative_seconds":124.77603842599999}},"frozen":{"driver":{"bytes":45563,"sha256":"1f9b27cf8382ac269ac3bc7b622c77073654c3bf6ae3aeaf312b9d145184dc79","git_blob":"8a0cc6b2287f9dcaac4e6736e58d4b7f531565e4"},"input":{"bytes":1164166,"sha256":"686b89c0f69d798204566a04484d2640b73f516bd3483dd32e7a8e0a2a6c5536","git_blob":"5c5872346b02317eb32e958cb713570a9c2fe961"},"restorer":{"bytes":6570,"sha256":"9882d095da07f2890bd6909cfd3d9aed1def19fbba409769a45e399ec3eef194","git_blob":"a68b0543c4ab5930fe340af1bb3f8cf0fe85d1cb"},"outer":{"bytes":58926,"sha256":"4b2cc3c53793b9c1279ad3d09392254dd457ee4106c1935aad497fd2e81846ee","git_blob":"3d1d39bc3d9e58056bc334c2348346a370224d56"}},"owner_task_ledger":{"status":"ACCEPTED_SINGLE_CONTINUATION","task":"p196-manager365-growing-return-controls-native","accepted_by":"sodium-qed","authorization_reference":"https://github.com/taco-jpg/p196-algorithm/issues/506#issuecomment-8241336195","native_attempts_before":2,"continuation_attempts_before":1,"charged_seconds_before":124.77603842599999,"remaining_seconds_before":475.223961574,"continuation_acquisition_before_this_launcher":false,"budget_seconds":600,"single_attempt_workflow":".github/workflows/p196-growing-return-continuation2-once.yml","attempt_history":[{"run_id":52888368899,"run_attempt":1,"head_sha":"191f7aeb36e6699edd2fcddb757895aa4c597323","trigger_identity":{"bytes":1412,"sha256":"82639650cd56a8c49cc60a1502bbd70229f9264f11ce210bfb0c9b42d18528ca","git_blob":"ef665f8e8ddff859387278342f2bb9ebd90b8602"},"nonce":"manager365-original1-20261231T024000Z"},{"run_id":52893349926,"run_attempt":1,"head_sha":"17efc349b6f416b1d8046e3f0e86f3168b903baa","original_attempt":1,"continuation_attempt":1,"trigger_identity":{"bytes":3301,"sha256":"dd3931943c946b98331d7a70e3cf4172dec245d4800a1399e67c88e052579c7f","git_blob":"b9140257a227b692b2b52b09668ad1be87ff5e25"},"nonce":"manager365-continuation1-20261231T031720Z"},{"run_id":52897286606,"run_attempt":1,"head_sha":"691e9303fc47ea4e52f58b1a8aee8a9ca950a3e5","original_attempt":1,"continuation_attempt":2,"trigger_identity":{"bytes":6109,"sha256":"709084f55d8c8541aa04064ad0bdf039c3d4f902a8434965b1841ad616bb8f23","git_blob":"ce024b642e97156cfe7436401bb069cc982e262a"},"nonce":"manager365-continuation2-20261231T035420Z"}]},"frozen61_authority":false,"frozen_exact173_authority":false,"consumed949_f13_authority":false,"native24_authority":false,"automatic_retry":false,"provider_proof":false}''')
ROOT = None
CHILD = None
JOURNAL = None
if not (isinstance(START, (int, float)) and math.isfinite(START)
        and isinstance(START_WALL, (int, float)) and math.isfinite(START_WALL)
        and 0 <= time.monotonic() - START < REMAINING):
    raise SystemExit("INVALID_OR_EXHAUSTED_LAUNCHER_CLOCK")
CONTROL = {"schema": "p196.growing-return.continuation-outer.v1", "task": TASK,
           "status": "DISABLED", "cumulative_seconds": 600,
           "original_run_id": 52888368899, "original_attempt": 1, "continuation_attempt": 3,
           "prior_seconds": PRIOR_SECONDS, "continuation_allowance_seconds": REMAINING,
           "provider_proof_calls": 0, "automatic_retry": 0, "adopted": False}

class Stop(Exception):
    pass

def left(reserve=0.0):
    remain = DEADLINE - time.monotonic() - reserve
    if remain <= 0:
        raise Stop("OUTER_CUMULATIVE_DEADLINE")
    return remain

def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def exact(raw, pin, label):
    got = identity(raw)
    for key in ("bytes", "sha256", "git_blob"):
        if key in pin and got[key] != pin[key]:
            raise Stop("IDENTITY_MISMATCH_" + label + "_" + key)
    return got

def unique_json(raw):
    def pairs(items):
        out = {}
        for key, value in items:
            if key in out:
                raise Stop("DUPLICATE_JSON_KEY")
            out[key] = value
        return out
    return json.loads(raw, object_pairs_hook=pairs)

def save(path, obj):
    left(2.0)
    raw = (json.dumps(obj, indent=2, ensure_ascii=False) + "\n").encode()
    if len(raw) > API_CAP:
        raise Stop("RECEIPT_SIZE_CAP")
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(path.name + ".partial")
    with tmp.open("wb") as out:
        out.write(raw)
        out.flush()
    os.replace(tmp, path)
    return identity(raw)

def note(kind, **fields):
    row = {"kind": kind, "utc": utc(), "elapsed_seconds": time.monotonic() - START,
           "cumulative_elapsed_seconds": PRIOR_SECONDS + (time.monotonic() - START), **fields}
    raw = (json.dumps(row, separators=(",", ":"), ensure_ascii=False) + "\n").encode()
    if len(raw) > 65536:
        raise Stop("EVENT_SIZE_CAP")
    if JOURNAL is not None:
        os.write(JOURNAL, raw)
    sys.stdout.write(raw.decode())
    sys.stdout.flush()

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

HTTP = urllib.request.build_opener(NoRedirect())

def api(path, label, cap=API_CAP):
    left(15.0)
    if not path.startswith("/repos/" + REPO + "/"):
        raise Stop("API_REPOSITORY_SCOPE")
    request = urllib.request.Request("https://api.github.com" + path, headers={
        "Authorization": "Bearer " + os.environ["GITHUB_TOKEN"],
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "P196-growing-return-existing-owner"})
    try:
        with HTTP.open(request, timeout=min(20.0, left(15.0))) as response:
            raw = response.read(cap + 1)
            if len(raw) > cap:
                raise Stop("API_RESPONSE_CAP_" + label)
    except urllib.error.HTTPError as error:
        body = error.read(65536)
        (ROOT / "evidence" / (label + ".http-error")).write_bytes(body)
        note("API_FAILURE", label=label, status=error.code, body_identity=identity(body))
        raise Stop("API_HTTP_FAILURE_" + label) from None
    except (urllib.error.URLError, TimeoutError):
        raise Stop("API_TRANSPORT_FAILURE_" + label) from None
    observed = identity(raw)
    path = ROOT / "evidence" / (label + "." + observed["sha256"] + ".api.json")
    if not path.exists():
        with path.open("xb") as out:
            out.write(raw)
    note("GITHUB_READ", label=label, identity=observed)
    return unique_json(raw)

def fetch_blob(pin, label):
    obj = api("/repos/" + REPO + "/git/blobs/" + pin["git_blob"], label,
              max(65536, pin["bytes"] * 2 + 65536))
    if obj.get("sha") != pin["git_blob"] or obj.get("encoding") != "base64":
        raise Stop("BLOB_ENVELOPE_" + label)
    raw = base64.b64decode("".join(obj["content"].split()), validate=True)
    exact(raw, pin, label)
    path = ROOT / "inputs" / label
    path.parent.mkdir(exist_ok=True)
    with path.open("xb") as out:
        out.write(raw)
    return path, raw

def check_run_and_owner():
    env = os.environ
    if env.get("GITHUB_ACTIONS") != "true" or env.get("GITHUB_REPOSITORY") != REPO:
        raise Stop("NOT_EXPECTED_GITHUB_ACTIONS_REPOSITORY")
    if env.get("GITHUB_RUN_ATTEMPT") != "1" or env.get("GITHUB_JOB") != JOB:
        raise Stop("RERUN_OR_WRONG_JOB")
    if env.get("GITHUB_REF_NAME") != BRANCH:
        raise Stop("WRONG_DEDICATED_BRANCH")
    run_id = int(env["GITHUB_RUN_ID"])
    run = api("/repos/" + REPO + "/actions/runs/" + str(run_id), "actual_run")
    if (run.get("id") != run_id or run.get("run_attempt") != 1
        or run.get("event") != "push" or run.get("status") != "in_progress"
        or run.get("head_sha") != env.get("GITHUB_SHA")
        or run.get("path", "").split("@")[0] != WORKFLOW
        or run.get("head_branch") != BRANCH
        or run.get("actor", {}).get("login") != env.get("GITHUB_ACTOR")
        or run.get("actor", {}).get("id") != 128518157
        or run.get("head_commit", {}).get("message") != ACTIVATION_MESSAGE):
        raise Stop("ACTUAL_PUSH_RUN_BINDING_MISMATCH")
    flow = api("/repos/" + REPO + "/actions/workflows/" + str(run["workflow_id"]), "actual_workflow")
    if flow.get("path") != WORKFLOW:
        raise Stop("WORKFLOW_PATH_MISMATCH")
    history = api("/repos/" + REPO + "/actions/workflows/" + str(run["workflow_id"])
                  + "/runs?per_page=100", "persistent_workflow_history")
    histories = history.get("workflow_runs", [])
    if history.get("total_count") != 1 or len(histories) != 1 or histories[0].get("id") != run_id:
        raise Stop("TASK_WORKFLOW_ALREADY_HAS_ANOTHER_RUN")
    original = api("/repos/" + REPO + "/actions/runs/52888368899", "consumed_original_run")
    if (run_id == 52888368899 or original.get("id") != 52888368899
        or original.get("run_attempt") != 1 or original.get("status") != "completed"
        or original.get("conclusion") != "failure"
        or original.get("head_sha") != PRIOR_BINDING["original_head_sha"]
        or original.get("workflow_id") != PRIOR_BINDING["original_workflow_id"]
        or original.get("path", "").split("@")[0] != ORIGINAL_BOUND["workflow_path"]
        or original.get("head_branch") != BRANCH
        or original.get("actor", {}).get("login") != "sodium-qed"
        or original.get("actor", {}).get("id") != 128518157):
        raise Stop("ORIGINAL_CONSUMED_RUN_MISMATCH")
    old_history = api("/repos/" + REPO + "/actions/workflows/475148525/runs?per_page=100",
                      "consumed_original_workflow_history")
    old_runs = old_history.get("workflow_runs", [])
    if (old_history.get("total_count") != 1 or len(old_runs) != 1
        or old_runs[0].get("id") != 52888368899 or old_runs[0].get("run_attempt") != 1):
        raise Stop("UNACCOUNTED_ORIGINAL_RUN_OR_RERUN")
    consumed = api("/repos/" + REPO + "/actions/runs/52893349926", "consumed_continuation1_run")
    if (run_id == 52893349926 or consumed.get("id") != 52893349926
        or consumed.get("run_attempt") != 1 or consumed.get("status") != "completed"
        or consumed.get("conclusion") != "failure"
        or consumed.get("head_sha") != CONSUMED_BOUND["expected_head_sha"]
        or consumed.get("workflow_id") != CONSUMED_BOUND["workflow_id"]
        or consumed.get("path", "").split("@")[0] != CONSUMED_BOUND["workflow_path"]
        or consumed.get("head_branch") != BRANCH
        or consumed.get("actor", {}).get("login") != "sodium-qed"
        or consumed.get("actor", {}).get("id") != 128518157):
        raise Stop("CONSUMED_CONTINUATION1_RUN_MISMATCH")
    consumed_history = api("/repos/" + REPO + "/actions/workflows/475176743/runs?per_page=100",
                           "consumed_continuation1_workflow_history")
    consumed_runs = consumed_history.get("workflow_runs", [])
    if (consumed_history.get("total_count") != 1 or len(consumed_runs) != 1
        or consumed_runs[0].get("id") != 52893349926
        or consumed_runs[0].get("run_attempt") != 1):
        raise Stop("UNACCOUNTED_CONTINUATION1_RUN_OR_RERUN")
    consumed = api("/repos/" + REPO + "/actions/runs/52897286606", "consumed_continuation2_run")
    if (run_id == 52897286606 or consumed.get("id") != 52897286606
        or consumed.get("run_attempt") != 1 or consumed.get("status") != "completed"
        or consumed.get("conclusion") != "failure"
        or consumed.get("head_sha") != CONSUMED2_BOUND["expected_head_sha"]
        or consumed.get("workflow_id") != CONSUMED2_BOUND["workflow_id"]
        or consumed.get("path", "").split("@")[0] != CONSUMED2_BOUND["workflow_path"]
        or consumed.get("head_branch") != BRANCH
        or consumed.get("actor", {}).get("login") != "sodium-qed"
        or consumed.get("actor", {}).get("id") != 128518157):
        raise Stop("CONSUMED_CONTINUATION2_RUN_MISMATCH")
    consumed_history = api("/repos/" + REPO + "/actions/workflows/475198575/runs?per_page=100",
                           "consumed_continuation2_workflow_history")
    consumed_runs = consumed_history.get("workflow_runs", [])
    if (consumed_history.get("total_count") != 1 or len(consumed_runs) != 1
        or consumed_runs[0].get("id") != 52897286606
        or consumed_runs[0].get("run_attempt") != 1):
        raise Stop("UNACCOUNTED_CONTINUATION2_RUN_OR_RERUN")
    expected_login = env.get("P196_OWNER_LOGIN", "")
    if expected_login != "sodium-qed" or expected_login != env.get("GITHUB_ACTOR"):
        raise Stop("GITHUB_RUNTIME_OWNER_NOT_BOUND")
    comment_id = int(env["P196_BINDING_COMMENT_ID"])
    if comment_id != 8241336195:
        raise Stop("OWNER_LEDGER_COMMENT_NOT_BOUND")
    want_frozen = {"driver": PIN["driver"], "input": PIN["input"],
                   "restorer": PIN["restorer"], "outer": identity(P196_OUTER_BYTES)}
    trigger_api = api("/repos/" + REPO + "/contents/" + TRIGGER_PATH + "?ref=" + run["head_sha"], "trigger")
    if trigger_api.get("encoding") != "base64":
        raise Stop("TRIGGER_ENCODING")
    trigger_raw = base64.b64decode("".join(trigger_api["content"].split()), validate=True)
    trigger_id = identity(trigger_raw)
    if trigger_api.get("sha") != trigger_id["git_blob"]:
        raise Stop("TRIGGER_GIT_IDENTITY")
    trigger = unique_json(trigger_raw)
    if (trigger.get("schema") != "p196.growing-return.continuation-push.v1"
        or trigger.get("status") != "ACTIVATE_SINGLE_CONTINUATION"
        or trigger.get("task") != TASK or trigger.get("repository") != REPO
        or trigger.get("branch") != BRANCH or trigger.get("owner_login") != expected_login
        or trigger.get("binding_comment_id") != comment_id or trigger.get("attempt") != 1
        or trigger.get("original_attempt") != 1 or trigger.get("continuation_attempt") != 3
        or trigger.get("prior") != PRIOR_BINDING
        or trigger.get("frozen") != want_frozen
        or not isinstance(trigger.get("nonce"), str)
        or re.fullmatch(r"[A-Za-z0-9._-]{16,128}", trigger["nonce"]) is None):
        raise Stop("EXACT_PUSH_TRIGGER_MISMATCH")
    commit = api("/repos/" + REPO + "/commits/" + run["head_sha"], "activation_commit")
    changed = commit.get("files", [])
    parents = commit.get("parents", [])
    if (commit.get("sha") != run["head_sha"] or len(parents) != 1
        or parents[0].get("sha") != trigger.get("parent_commit")
        or commit.get("commit", {}).get("message") != ACTIVATION_MESSAGE
        or len(changed) != 1 or changed[0].get("filename") != TRIGGER_PATH
        or changed[0].get("status") not in ("added", "modified")):
        raise Stop("ACTIVATION_MUST_CHANGE_ONLY_TRIGGER")
    begin = "P196_GROWING_RETURN_CONTINUATION3_BINDING_BEGIN"
    end = "P196_GROWING_RETURN_CONTINUATION3_BINDING_END"
    binding = None
    poll_end = min(START + 120.0, WORK_STOP - 20.0)
    while time.monotonic() < poll_end:
        comment = api("/repos/" + REPO + "/issues/comments/" + str(comment_id), "owner_binding")
        text = comment.get("body", "")
        if (comment.get("user", {}).get("login") != expected_login
            or comment.get("user", {}).get("id") != 128518157):
            raise Stop("BINDING_COMMENT_AUTHOR")
        if text.count(begin) == 1 and text.count(end) == 1 and text.index(begin) < text.index(end):
            raw = text.split(begin, 1)[1].split(end, 1)[0].strip()
            try:
                binding = unique_json(raw)
            except (ValueError, Stop):
                raise Stop("BINDING_MUST_BE_UNIQUE_PLAIN_JSON") from None
            break
        time.sleep(min(3.0, max(0.0, poll_end - time.monotonic())))
    if binding is None:
        raise Stop("OWNER_BINDING_NOT_PUBLISHED")
    if (binding.get("schema") != "p196.growing-return.continuation-run-binding.v1"
        or binding.get("status") != "AUTHORIZED_ONE_CONTINUATION_RUN"
        or binding.get("task") != TASK or binding.get("repository") != REPO
        or binding.get("run_id") != run_id or binding.get("run_attempt") != 1
        or binding.get("expected_head_sha") != run["head_sha"]
        or binding.get("workflow_path") != WORKFLOW
        or binding.get("workflow_id") != run["workflow_id"]
        or binding.get("original_attempt") != 1 or binding.get("continuation_attempt") != 3
        or binding.get("prior") != PRIOR_BINDING
        or binding.get("frozen") != want_frozen
        or binding.get("trigger_identity") != trigger_id
        or binding.get("nonce") != trigger["nonce"]):
        raise Stop("OWNER_BINDING_FROZEN_RUN_MISMATCH")
    ledger = binding.get("owner_task_ledger", {})
    expected_attempt = {"run_id": run_id, "run_attempt": 1, "head_sha": run["head_sha"],
                        "original_attempt": 1, "continuation_attempt": 3,
                        "trigger_identity": trigger_id, "nonce": trigger["nonce"]}
    if (ledger.get("status") != "ACCEPTED_SINGLE_CONTINUATION" or ledger.get("task") != TASK
        or ledger.get("accepted_by") != expected_login
        or ledger.get("native_attempts_before") != 3 or ledger.get("continuation_attempts_before") != 2
        or ledger.get("charged_seconds_before") != PRIOR_SECONDS
        or ledger.get("remaining_seconds_before") != REMAINING
        or ledger.get("continuation_acquisition_before_this_launcher") is not False
        or ledger.get("budget_seconds") != 600
        or ledger.get("single_attempt_workflow") != WORKFLOW
        or ledger.get("attempt_history") != CONSUMED2_BOUND["owner_task_ledger"]["attempt_history"] + [expected_attempt]
        or not isinstance(ledger.get("authorization_reference"), str)
        or not ledger["authorization_reference"].strip()
        or ledger["authorization_reference"] in ("UNBOUND", "PENDING")):
        raise Stop("GITHUB_OWNER_TASK_LEDGER_MISMATCH")
    if any(binding.get(k) is not False for k in
           ("frozen61_authority", "frozen_exact173_authority", "consumed949_f13_authority",
            "native24_authority", "automatic_retry", "provider_proof")):
        raise Stop("BORROWED_AUTHORITY_OR_SCOPE")
    workflow = api("/repos/" + REPO + "/contents/" + WORKFLOW + "?ref=" + run["head_sha"], "workflow_source")
    if workflow.get("encoding") != "base64":
        raise Stop("WORKFLOW_ENCODING")
    workflow_raw = base64.b64decode("".join(workflow["content"].split()), validate=True)
    exact(workflow_raw, binding["workflow_identity"], "actual_workflow")
    if (workflow.get("sha") != binding["workflow_identity"].get("git_blob")
        or trigger.get("workflow_identity") != binding["workflow_identity"]):
        raise Stop("WORKFLOW_GIT_IDENTITY")
    old_begin = "P196_GROWING_RETURN_OWNER_BINDING_BEGIN"
    old_end = "P196_GROWING_RETURN_OWNER_BINDING_END"
    if text.count(old_begin) != 1 or text.count(old_end) != 1 or text.index(old_begin) >= text.index(old_end):
        raise Stop("ORIGINAL_BINDING_MUST_REMAIN_IN_TASK_LEDGER")
    old_binding = unique_json(text.split(old_begin, 1)[1].split(old_end, 1)[0].strip())
    if old_binding != ORIGINAL_BOUND:
        raise Stop("CONSUMED_ORIGINAL_BINDING_CHANGED")
    consumed_begin = "P196_GROWING_RETURN_CONTINUATION_BINDING_BEGIN"
    consumed_end = "P196_GROWING_RETURN_CONTINUATION_BINDING_END"
    if (text.count(consumed_begin) != 1 or text.count(consumed_end) != 1
        or text.index(consumed_begin) >= text.index(consumed_end)):
        raise Stop("CONSUMED_CONTINUATION1_BINDING_MUST_REMAIN")
    consumed_binding = unique_json(text.split(consumed_begin, 1)[1].split(consumed_end, 1)[0].strip())
    if consumed_binding != CONSUMED_BOUND:
        raise Stop("CONSUMED_CONTINUATION1_BINDING_CHANGED")
    consumed2_begin = "P196_GROWING_RETURN_CONTINUATION2_BINDING_BEGIN"
    consumed2_end = "P196_GROWING_RETURN_CONTINUATION2_BINDING_END"
    if (text.count(consumed2_begin) != 1 or text.count(consumed2_end) != 1
        or text.index(consumed2_begin) >= text.index(consumed2_end)):
        raise Stop("CONSUMED_CONTINUATION2_BINDING_MUST_REMAIN")
    consumed2_binding = unique_json(text.split(consumed2_begin, 1)[1].split(consumed2_end, 1)[0].strip())
    if consumed2_binding != CONSUMED2_BOUND:
        raise Stop("CONSUMED_CONTINUATION2_BINDING_CHANGED")
    save(ROOT / "history" / "BOUND_OWNER.json", binding)
    note("OWNER_TASK_RUN_BOUND", run_id=run_id, run_attempt=1, head=run["head_sha"],
         owner_login=expected_login,
         ledger_url="https://github.com/" + REPO + "/issues/506#issuecomment-" + str(comment_id),
         authority="Authenticated GitHub owner/task/run ledger under the existing research authorization; no registry lease is required or created.")
    return binding

def download_runtime():
    meta = api("/repos/" + REPO + "/actions/artifacts/17786433755", "runtime_artifact")
    if (meta.get("id") != 17786433755 or meta.get("name") != "p196-native-runtime-51633588102-1"
        or meta.get("expired") is not False or meta.get("size_in_bytes") != PIN["archive"]["bytes"]
        or meta.get("digest") != "sha256:" + PIN["archive"]["sha256"]
        or meta.get("workflow_run", {}).get("id") != 51633588102
        or meta.get("workflow_run", {}).get("head_sha") != "f4f212529c90473e67ab365a992af37a9d9d5df9"):
        raise Stop("RUNTIME_ARTIFACT_METADATA_MISMATCH")
    url = "https://api.github.com/repos/" + REPO + "/actions/artifacts/17786433755/zip"
    request = urllib.request.Request(url, headers={"Authorization": "Bearer " + os.environ["GITHUB_TOKEN"],
                                                  "Accept": "application/vnd.github+json"})
    try:
        response = HTTP.open(request, timeout=min(30.0, left(20.0)))
    except urllib.error.HTTPError as error:
        if error.code not in (301, 302, 303, 307, 308):
            raise Stop("RUNTIME_ARCHIVE_API_HTTP_" + str(error.code)) from None
        location = error.headers.get("Location", "")
        parsed = urllib.parse.urlsplit(location)
        if (parsed.scheme != "https" or parsed.username or parsed.password
            or parsed.port not in (None, 443) or not parsed.hostname
            or not parsed.hostname.endswith(".blob.core.windows.net")):
            raise Stop("UNEXPECTED_ARCHIVE_REDIRECT_HOST")
        # Deliberately no Authorization header on the storage host.
        try:
            response = HTTP.open(urllib.request.Request(location), timeout=min(30.0, left(20.0)))
        except (urllib.error.HTTPError, urllib.error.URLError, TimeoutError):
            raise Stop("RUNTIME_STORAGE_DOWNLOAD_FAILURE") from None
    except (urllib.error.URLError, TimeoutError):
        raise Stop("RUNTIME_ARCHIVE_API_TRANSPORT_FAILURE") from None
    path = ROOT / "runtime.zip.partial"
    digest = hashlib.sha256()
    count = 0
    with response, path.open("xb") as out:
        while True:
            left(20.0)
            block = response.read(1048576)
            if not block:
                break
            count += len(block)
            if count > PIN["archive"]["bytes"]:
                raise Stop("RUNTIME_ARCHIVE_BYTE_CAP")
            digest.update(block)
            out.write(block)
    if count != PIN["archive"]["bytes"] or digest.hexdigest() != PIN["archive"]["sha256"]:
        raise Stop("RUNTIME_ARCHIVE_IDENTITY_MISMATCH")
    archive = ROOT / "runtime.zip"
    path.rename(archive)
    download = ROOT / "runtime-download"
    download.mkdir()
    wanted = {"export_receipt.json": PIN["receipt"], "runtime_manifest.json": PIN["manifest"],
              "runtime.tar.gz": PIN["bundle"]}
    with zipfile.ZipFile(archive) as z:
        for name, pin in wanted.items():
            matches = [x for x in z.infolist() if x.filename == name]
            if (len(matches) != 1 or matches[0].file_size != pin["bytes"] or matches[0].is_dir()
                or matches[0].flag_bits & 1 or matches[0].compress_type not in (0, 8)):
                raise Stop("RUNTIME_ZIP_SELECTED_MEMBER")
            h = hashlib.sha256()
            git = hashlib.sha1(b"blob " + str(pin["bytes"]).encode() + b"\0")
            size = 0
            with z.open(matches[0]) as inp, (download / name).open("xb") as out:
                while True:
                    left(20.0)
                    block = inp.read(1048576)
                    if not block:
                        break
                    size += len(block)
                    if size > pin["bytes"]:
                        raise Stop("RUNTIME_MEMBER_BYTE_CAP")
                    h.update(block)
                    git.update(block)
                    out.write(block)
            if size != pin["bytes"] or h.hexdigest() != pin["sha256"] or (
                "git_blob" in pin and git.hexdigest() != pin["git_blob"]):
                raise Stop("RUNTIME_MEMBER_IDENTITY_MISMATCH")
    for name in ("export_receipt.json", "runtime_manifest.json"):
        os.link(download / name, ROOT / "evidence" / name)
    note("ORIGINAL_RUNTIME_ARCHIVE_VERIFIED", bytes=count, sha256=digest.hexdigest(),
         extracted_members=list(wanted), source_artifact=17786433755)
    return download

def restore_original_artifact(c):
    if c.get("archive") != PRIOR_BINDING["original_archive"] or len(c.get("selected_members", [])) != 19:
        raise Stop("ORIGINAL_ARCHIVE_SELECTION_MISMATCH")
    original_pin = c["archive"]["identity"]
    meta = api("/repos/" + REPO + "/actions/artifacts/18298441029", "original_artifact")
    if (meta.get("id") != 18298441029 or meta.get("name") != "p196-growing-return-52888368899-1"
        or meta.get("expired") is not False or meta.get("size_in_bytes") != original_pin["bytes"]
        or meta.get("digest") != "sha256:" + original_pin["sha256"]
        or meta.get("workflow_run", {}).get("id") != 52888368899
        or meta.get("workflow_run", {}).get("head_sha") != "191f7aeb36e6699edd2fcddb757895aa4c597323"):
        raise Stop("ORIGINAL_ARTIFACT_METADATA_MISMATCH")
    url = "https://api.github.com/repos/" + REPO + "/actions/artifacts/18298441029/zip"
    request = urllib.request.Request(url, headers={"Authorization": "Bearer " + os.environ["GITHUB_TOKEN"],
                                                  "Accept": "application/vnd.github+json"})
    try:
        response = HTTP.open(request, timeout=min(30.0, left(20.0)))
    except urllib.error.HTTPError as error:
        if error.code not in (301, 302, 303, 307, 308):
            raise Stop("ORIGINAL_ARCHIVE_API_HTTP_" + str(error.code)) from None
        location = error.headers.get("Location", "")
        parsed = urllib.parse.urlsplit(location)
        if (parsed.scheme != "https" or parsed.username or parsed.password
            or parsed.port not in (None, 443) or not parsed.hostname
            or not parsed.hostname.endswith(".blob.core.windows.net")):
            raise Stop("UNEXPECTED_ARCHIVE_REDIRECT_HOST")
        # Deliberately no Authorization header on the storage host.
        try:
            response = HTTP.open(urllib.request.Request(location), timeout=min(30.0, left(20.0)))
        except (urllib.error.HTTPError, urllib.error.URLError, TimeoutError):
            raise Stop("ORIGINAL_STORAGE_DOWNLOAD_FAILURE") from None
    except (urllib.error.URLError, TimeoutError):
        raise Stop("ORIGINAL_ARCHIVE_API_TRANSPORT_FAILURE") from None
    path = ROOT / "original-artifact.zip.partial"
    digest = hashlib.sha256()
    count = 0
    with response, path.open("xb") as out:
        while True:
            left(20.0)
            block = response.read(1048576)
            if not block:
                break
            count += len(block)
            if count > original_pin["bytes"]:
                raise Stop("ORIGINAL_ARCHIVE_BYTE_CAP")
            digest.update(block)
            out.write(block)
    if count != original_pin["bytes"] or digest.hexdigest() != original_pin["sha256"]:
        raise Stop("ORIGINAL_ARCHIVE_IDENTITY_MISMATCH")
    archive = ROOT / "original-artifact.zip"
    path.rename(archive)
    directory = ROOT / "original"
    directory.mkdir()
    seen = set()
    verified = []
    with zipfile.ZipFile(archive) as z:
        if len(z.infolist()) != 44:
            raise Stop("ORIGINAL_ARCHIVE_MEMBER_COUNT")
        for member in c["selected_members"]:
            left(20.0)
            name, target = member["path"], Path(member["relative"])
            if (name != "52888368899-attempt1/" + member["relative"] or name in seen
                or target.is_absolute() or not target.parts
                or any(part in (".", "..") for part in target.parts)):
                raise Stop("ORIGINAL_SELECTED_PATH")
            seen.add(name)
            selected = [x for x in z.infolist() if x.filename == name]
            pin = member["identity"]
            if (len(selected) != 1 or selected[0].file_size != pin["bytes"]
                or selected[0].is_dir() or selected[0].flag_bits & 1
                or selected[0].compress_type not in (0, 8)
                or format(selected[0].CRC, "08x") != member["zip_crc32"]
                or ((selected[0].external_attr >> 16) & 0o170000) not in (0, 0o100000)):
                raise Stop("ORIGINAL_ZIP_MEMBER_METADATA")
            dest = directory / target
            dest.parent.mkdir(parents=True, exist_ok=True)
            sha = hashlib.sha256()
            git = hashlib.sha1(b"blob " + str(pin["bytes"]).encode() + b"\0")
            size = 0
            with z.open(selected[0]) as inp, dest.open("xb") as out:
                while True:
                    left(20.0)
                    block = inp.read(1048576)
                    if not block:
                        break
                    size += len(block)
                    if size > pin["bytes"]:
                        raise Stop("ORIGINAL_MEMBER_BYTE_CAP")
                    sha.update(block)
                    git.update(block)
                    out.write(block)
            got = {"bytes": size, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}
            if got != pin:
                raise Stop("ORIGINAL_MEMBER_IDENTITY")
            verified.append({"path": name, "restored_path": str(dest), "identity": got})
    prior_binding = unique_json((directory / "history/BOUND_OWNER.json").read_bytes())
    if prior_binding != ORIGINAL_BOUND:
        raise Stop("ORIGINAL_ARCHIVE_OWNER_BINDING")
    save(ROOT / "history/ORIGINAL_CUSTODY.json",
         {"status": "EXACT_ORIGINAL_SELECTED_MEMBERS_RESTORED", "archive": c["archive"],
          "members": verified, "native_calls": 0, "provider_proof_calls": 0})
    note("ORIGINAL_ARTIFACT_SELECTED_CUSTODY", members=len(verified), archive=original_pin,
         original_run_id=52888368899, new_proof_calls=0)
    return directory

def restore_consumed_continuation(c, key, directory_name, expected_bound, expected_count):
    p = c[key]
    for key, value in PRIOR_BINDING[key].items():
        if p.get(key) != value:
            raise Stop("CONSUMED_CONTINUATION_SELECTION")
    meta = api("/repos/" + REPO + "/actions/artifacts/" + str(p["archive"]["artifact_id"]),
               directory_name + "_artifact")
    a = p["archive"]
    if (meta.get("id") != a["artifact_id"] or meta.get("name") != a["name"]
        or meta.get("expired") is not False or meta.get("size_in_bytes") != a["identity"]["bytes"]
        or meta.get("digest") != "sha256:" + a["identity"]["sha256"]
        or meta.get("workflow_run", {}).get("id") != p["run_id"]
        or meta.get("workflow_run", {}).get("head_sha") != p["head_sha"]):
        raise Stop("CONSUMED_CONTINUATION_ARTIFACT_METADATA")
    index_record = p["recovery_index_record"]
    raw_index = index_record["body"].encode()
    exact(raw_index, p["recovery_index"], "consumed recovery index")
    index = unique_json(raw_index)
    if (index.get("original_run") != p["run_id"] or index.get("original_head") != p["head_sha"]
        or index.get("artifact_id") != a["artifact_id"] or index.get("archive") != a["identity"]
        or index.get("archive_whole_verified") is not True):
        raise Stop("CONSUMED_RECOVERY_ORIGINAL_JOIN")
    recovered = {m["path"]: m for m in index["members"]}
    directory = ROOT / directory_name
    directory.mkdir()
    verified = []
    if len(p["records"]) != expected_count:
        raise Stop("CONSUMED_FAILURE_RECORD_COUNT")
    for record in p["records"]:
        target = Path(record["path"])
        if (target.is_absolute() or not target.parts
            or any(part in (".", "..") for part in target.parts)):
            raise Stop("CONSUMED_FAILURE_RECORD_PATH")
        member = recovered.get(record["original_archive_path"])
        if (member is None or member["identity"] != record["identity"]
            or member["zip_crc32"] != record["zip_crc32"]
            or member["status"] != "CREATED_AND_WHOLE_READ"):
            raise Stop("CONSUMED_FAILURE_RECORD_CUSTODY")
        raw = record["body"].encode()
        exact(raw, record["identity"], "consumed " + record["path"])
        dest = directory / target
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open("xb") as out:
            out.write(raw)
        verified.append({"path": record["path"], "identity": identity(raw),
                         "original_archive_path": record["original_archive_path"]})
    with (directory / "RECOVERY_INDEX.json").open("xb") as out:
        out.write(raw_index)
    if unique_json((directory / "history/BOUND_OWNER.json").read_bytes()) != expected_bound:
        raise Stop("CONSUMED_FAILURE_OWNER_BINDING")
    save(ROOT / "history" / (directory_name.upper().replace("-", "_") + "_CUSTODY.json"),
         {"status": "EXACT_RECOVERED_ORIGINAL_TEXT_RESTORED", "run_id": p["run_id"],
          "archive": a, "recovery_index": p["recovery_index"], "members": verified,
          "conservative_prior_seconds": p["conservative_cumulative_seconds"], "proof_calls": 0})
    note("CONSUMED_CONTINUATION_PRESERVED", run_id=p["run_id"], records=len(verified),
         prior_seconds=p["conservative_cumulative_seconds"], source_objects_recompiled=0)
    return directory

def run_child(argv, env, label):
    left(20.0)
    note("CHILD_DISPATCH", label=label, argv=argv)
    proc = subprocess.Popen(argv, cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            start_new_session=True)
    selector = selectors.DefaultSelector()
    streams = {}
    for stream, suffix in ((proc.stdout, "stdout"), (proc.stderr, "stderr")):
        out = (ROOT / "evidence" / (label + "." + suffix)).open("xb")
        selector.register(stream, selectors.EVENT_READ)
        streams[stream.fileno()] = [out, 0]
    try:
        while selector.get_map() or proc.poll() is None:
            if time.monotonic() >= WORK_STOP:
                raise Stop("WORK_CUTOFF_WITH_CLEANUP_RESERVE")
            for key, _ in selector.select(0.1):
                block = os.read(key.fileobj.fileno(), 65536)
                if not block:
                    selector.unregister(key.fileobj)
                    continue
                out, size = streams[key.fd]
                if size + len(block) > LOG_CAP:
                    out.write(block[:LOG_CAP - size])
                    raise Stop("OUTER_CHILD_LOG_CAP")
                out.write(block)
                streams[key.fd][1] += len(block)
        code = proc.wait(timeout=1.0)
    finally:
        if proc.poll() is None:
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
        selector.close()
        for out, _ in streams.values():
            out.close()
        proc.stdout.close()
        proc.stderr.close()
    note("CHILD_TERMINAL", label=label, returncode=code)
    if code != 0:
        raise Stop("CHILD_FAILED_" + label)
    return code

def worker():
    resource.setrlimit(resource.RLIMIT_AS, (8589934592, 8589934592))
    resource.setrlimit(resource.RLIMIT_STACK, (67108864, 67108864))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    binding = check_run_and_owner()
    driver, driver_raw = fetch_blob(PIN["driver"], "execute_serial.py")
    bundle, bundle_raw = fetch_blob(PIN["input"], "INPUT_BUNDLE.json")
    restorer, restorer_raw = fetch_blob(PIN["restorer"], "runtime_bootstrap.py")
    left(20.0)
    syntax_start = time.monotonic()
    try:
        ast.parse(driver_raw, filename="execute_serial.py", mode="exec")
    except SyntaxError as error:
        note("DRIVER_SYNTAX_ONLY_FAILED", driver=PIN["driver"], executed=False,
             elapsed_parse_seconds=time.monotonic() - syntax_start,
             diagnostic={"message": error.msg, "line": error.lineno,
                         "offset": error.offset, "source_line": error.text})
        raise Stop("DRIVER_SYNTAX_ONLY_PARSE_FAILURE") from None
    left(20.0)
    note("DRIVER_SYNTAX_ONLY_PASS", driver=PIN["driver"], executed=False,
         parser="Python ast.parse", elapsed_parse_seconds=time.monotonic() - syntax_start,
         inside_original_cumulative_clock=True, native_calls=0)
    ast.parse(restorer_raw, filename="runtime_bootstrap.py")
    data = unique_json(bundle_raw)
    if data["driver_identity"] != PIN["driver"] or [x["module"] for x in data["targets"]] != MODULES:
        raise Stop("FROZEN_INPUT_SCOPE")
    original_directory = restore_original_artifact(data["continuation"])
    consumed_directory = restore_consumed_continuation(data["continuation"],
        "consumed_continuation", "consumed-continuation1", CONSUMED_BOUND, 8)
    consumed2_directory = restore_consumed_continuation(data["continuation"],
        "consumed_continuation2", "consumed-continuation2", CONSUMED2_BOUND, 9)
    download = download_runtime()
    private_temp = ROOT / "runtime-private"
    private_temp.mkdir()
    safe_env = {key: os.environ[key] for key in ("HOME", "PATH", "LANG", "LC_ALL", "TMPDIR") if key in os.environ}
    safe_env.update({"RUNNER_TEMP": str(private_temp), "P196_RUNTIME_DOWNLOAD": str(download)})
    run_child([sys.executable, str(restorer)], safe_env, "RUNTIME_RESTORE")
    runtime_root = private_temp / "p196-2fda-native162"
    runtime_receipt = runtime_root / "evidence" / "runtime.json"
    runtime = unique_json(runtime_receipt.read_bytes())
    lean_root = runtime_root / "tools/runtime/toolchain"
    checker = runtime_root / "tools/runtime/checker/.lake/build/bin/lean4checker"
    if (runtime.get("status") != "PASSED" or runtime.get("verified_members") != 5145
        or runtime.get("tool_builds") != 0 or runtime.get("provider_compilations") != 0
        or runtime.get("provider_replays") != 0
        or runtime.get("compiler", {}).get("path") != str(lean_root / "bin/lean")
        or runtime.get("checker", {}).get("path") != str(checker)):
        raise Stop("ORIGINAL_RESTORER_NOT_PASSED")
    note("ORIGINAL_RUNTIME_RECEIPT_AVAILABLE", path=str(runtime_receipt))
    ledger = binding["owner_task_ledger"]
    owner = {"task": TASK, "status": "ACCEPTED_CONTINUATION_OWNER",
             "owner": ledger["accepted_by"],
             "authorization_reference": ledger["authorization_reference"],
             "claim_reference": "https://github.com/" + REPO + "/issues/506#issuecomment-" + os.environ["P196_BINDING_COMMENT_ID"],
             "task_start_monotonic": START,
             "cumulative_budget_seconds": 600, "native_attempts_before": 3,
             "original_attempt": 1, "continuation_attempt": 3, "original_run_id": 52888368899,
             "prior_seconds": PRIOR_SECONDS, "remaining_seconds": REMAINING,
             "original_execution": PRIOR_BINDING["original_execution"]["git_blob"],
             "original_outer_result": PRIOR_BINDING["original_outer_result"]["git_blob"],
             "consumed_run_id": 52893349926,
             "consumed_execution": PRIOR_BINDING["consumed_continuation"]["execution"]["git_blob"],
             "consumed_journal": PRIOR_BINDING["consumed_continuation"]["journal"]["git_blob"],
             "consumed2_run_id": 52897286606,
             "consumed2_execution": PRIOR_BINDING["consumed_continuation2"]["execution"]["git_blob"],
             "consumed2_journal": PRIOR_BINDING["consumed_continuation2"]["journal"]["git_blob"],
             "frozen61_authority": False, "frozen_exact173_authority": False,
             "consumed949_f13_authority": False}
    owner_path = ROOT / "history" / "OWNER_RECORD.json"
    save(owner_path, owner)
    note("NATIVE_DRIVER_DISPATCH_INTENT", driver=PIN["driver"], input=PIN["input"],
         continuation_start_monotonic=START, elapsed_setup_seconds=time.monotonic() - START,
         remaining_seconds=left(), original_attempt=1, continuation_attempt=3,
         prior_seconds=PRIOR_SECONDS, new_proof_stages=6)
    driver_env = dict(safe_env)
    driver_env.pop("P196_RUNTIME_DOWNLOAD", None)
    driver_env["GITHUB_TOKEN"] = os.environ["GITHUB_TOKEN"]
    run_child([sys.executable, str(driver), "--bundle", str(bundle),
               "--bundle-sha256", PIN["input"]["sha256"], "--owner-record", str(owner_path),
               "--workdir", str(ROOT / "driver"), "--lean-root", str(lean_root),
               "--checker", str(checker), "--task-start-monotonic", repr(START),
               "--original-root", str(original_directory), "--consumed-root", str(consumed_directory),
                "--consumed2-root", str(consumed2_directory)],
              driver_env, "DRIVER")
    execution = unique_json((ROOT / "driver/EXECUTION.json").read_bytes())
    if execution.get("status") != "CONTINUATION_SIX_GATES_PASS_NOT_ADOPTED":
        raise Stop("DRIVER_SUCCESS_STATUS_MISSING")
    if (len(execution.get("targets", [])) != 5 or len(execution.get("stages", [])) != 6
        or len(execution.get("inherited_gate_evidence", [])) != 9
        or execution.get("prior_seconds") != PRIOR_SECONDS
        or execution.get("first_three_source_compiles") != 0 or execution.get("first_three_replays") != 0
        or execution.get("first_three_audits") != 0):
        raise Stop("DRIVER_SUCCESS_INVENTORY")
    note("CONTINUATION_DRIVER_RETURNED_ZERO", status=execution["status"], new_stages=6,
         inherited_stages=9, original_attempt=1, continuation_attempt=3, adoption=False)

def descendants():
    children = {}
    for name in os.listdir("/proc"):
        if not name.isdigit():
            continue
        try:
            data = Path("/proc", name, "stat").read_text()
            tail = data[data.rfind(")") + 2:].split()
            children.setdefault(int(tail[1]), []).append(int(name))
        except (OSError, ValueError, IndexError):
            continue
    found = []
    pending = [os.getpid()]
    while pending:
        p = pending.pop()
        for child in children.get(p, []):
            found.append(child)
            pending.append(child)
    return found

def stop_tree(sig):
    for pid in reversed(descendants()):
        try:
            os.kill(pid, sig)
        except ProcessLookupError:
            pass

def preserve_links():
    pairs = [(ROOT / "driver" / name, ROOT / "evidence" / ("driver-" + name))
             for name in ("EXECUTION.json", "PREFLIGHT.json", "OWNER_RECORD.json")]
    pairs.append((ROOT / "runtime-private/p196-2fda-native162/evidence/runtime.json",
                  ROOT / "evidence/RUNTIME.json"))
    for module in MODULES:
        relative = Path(*module.split("."))
        for suffix in (".olean", ".ilean"):
            for origin in ("lib", "sources", "quarantine/lib"):
                pairs.append((ROOT / "driver" / origin / relative.with_suffix(suffix),
                              ROOT / "capture" / origin / relative.with_suffix(suffix)))
        for stage in ("01-strict", "02-official-replay", "03-full-audit"):
            pairs.append((ROOT / "driver/targets" / module / (stage + ".log"),
                          ROOT / "capture/logs" / module / (stage + ".log")))
        directory = ROOT / "driver/capture" / module
        manifest = directory / "MANIFEST.json"
        pairs.append((manifest, ROOT / "capture/gzip" / module / "MANIFEST.json"))
        if directory.is_dir():
            names = sorted(x.name for x in directory.iterdir() if re.fullmatch(r"part\d{3}\.json", x.name))
            if len(names) <= 256:
                pairs.extend((directory / name, ROOT / "capture/gzip" / module / name) for name in names)
    for source, dest in pairs:
        if time.monotonic() >= SEAL_AT:
            return
        try:
            if source.is_symlink() or not source.is_file():
                continue
            dest.parent.mkdir(parents=True, exist_ok=True)
            if dest.exists() and os.path.samestat(source.stat(), dest.stat()):
                continue
            temp = dest.with_name(dest.name + ".link-partial")
            if temp.exists():
                temp.unlink()
            os.link(source, temp)
            os.replace(temp, dest)
        except (FileNotFoundError, ProcessLookupError):
            continue

def alarm(signum, frame):
    stop_tree(signal.SIGKILL)
    os._exit(124)

OWN_ROOT = False

def main():
    global ROOT, CHILD, JOURNAL, OWN_ROOT
    if os.environ.get("P196_OUTER_ENABLED") != "ENABLED_BY_REVIEWED_RUNTIME_OWNER":
        raise SystemExit("DISABLED_PENDING_REAL_RUNTIME_OWNER")
    if os.environ.get("GITHUB_RUN_ATTEMPT") != "1":
        raise SystemExit("RERUN_REJECTED_BEFORE_ACQUISITION")
    if not os.environ.get("GITHUB_TOKEN"):
        raise SystemExit("MISSING_EXISTING_GITHUB_READ_TOKEN")
    # The continuation job has timeout-minutes: 8; the precise remaining ledger is stricter.
    signal.signal(signal.SIGALRM, alarm)
    signal.setitimer(signal.ITIMER_REAL, max(0.001, EXIT_AT - time.monotonic()))
    libc = ctypes.CDLL(None, use_errno=True)
    if libc.prctl(36, 1, 0, 0, 0) != 0:  # PR_SET_CHILD_SUBREAPER
        raise SystemExit("SUBREAPER_REQUIRED")
    run_id = os.environ["GITHUB_RUN_ID"]
    if not re.fullmatch(r"[1-9][0-9]*", run_id):
        raise SystemExit("INVALID_RUN_ID")
    parent = Path(os.environ["RUNNER_TEMP"]).resolve() / "p196-growing-return-attempts"
    parent.mkdir(exist_ok=True)
    ROOT = parent / (run_id + "-continuation3-attempt1")
    ROOT.mkdir(exist_ok=False)
    OWN_ROOT = True
    (ROOT / "history").mkdir()
    (ROOT / "evidence").mkdir()
    JOURNAL = os.open(ROOT / "history/SETUP_ATTEMPT.jsonl",
                      os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_APPEND, 0o600)
    CONTROL.update(status="CONTINUATION_ACQUISITION_STARTED", continuation_start_monotonic=START,
                   continuation_start_wall=START_WALL, outer_identity=identity(P196_OUTER_BYTES),
                   run_id=run_id, run_attempt=1, proof_work_stop=WORK_STOP,
                   kill_at=KILL_AT, seal_at=SEAL_AT, exit_at=EXIT_AT)
    save(ROOT / "history/START.json", CONTROL)
    note("CONTINUATION_ACQUISITION_START", run_id=run_id, continuation_start_monotonic=START,
         continuation_start_wall=START_WALL, budget_seconds=600, prior_seconds=PRIOR_SECONDS,
         remaining_seconds=REMAINING, driver_workdir=str(ROOT / "driver"))
    CHILD = os.fork()
    if CHILD == 0:
        signal.setitimer(signal.ITIMER_REAL, 0)
        try:
            worker()
        except BaseException as error:
            # Do not print exceptions that might contain signed URLs or credentials.
            message = str(error) if isinstance(error, Stop) else "UNEXPECTED_" + type(error).__name__
            note("WORKER_FAILED", error_type=type(error).__name__, code=message)
            os._exit(1)
        os._exit(0)
    status = None
    terminated = False
    while time.monotonic() < KILL_AT:
        preserve_links()
        pid, value = os.waitpid(CHILD, os.WNOHANG)
        if pid == CHILD:
            status = value
            break
        if time.monotonic() >= WORK_STOP and not terminated:
            note("OUTER_WORK_CUTOFF")
            stop_tree(signal.SIGTERM)
            terminated = True
        time.sleep(0.1)
    stop_tree(signal.SIGKILL)
    while time.monotonic() < SEAL_AT:
        try:
            pid, value = os.waitpid(-1, os.WNOHANG)
            if pid == CHILD and status is None:
                status = value
            if pid == 0:
                if not descendants():
                    break
                stop_tree(signal.SIGKILL)
                time.sleep(0.05)
        except ChildProcessError:
            break
    preserve_links()
    code = os.waitstatus_to_exitcode(status) if status is not None else 124
    if descendants():
        code = 124
        CONTROL["cleanup_status"] = "DESCENDANTS_NOT_REAPED_BEFORE_SEAL"
    else:
        CONTROL["cleanup_status"] = "NO_REMAINING_TASK_DESCENDANTS"
    CONTROL.update(status="DRIVER_COMPLETED_REVIEW_REQUIRED" if code == 0 else "FAILED_OR_BUDGET_STOP",
                   worker_returncode=code, elapsed_seconds=time.monotonic() - START,
                   cumulative_elapsed_seconds=PRIOR_SECONDS + (time.monotonic() - START),
                   remaining_seconds=max(0.0, DEADLINE - time.monotonic()),
                   capture_scope="Exact linked logs, original receipts, selected target objects and existing gzip parts only; partial products are never providers.",
                   binary_hashing_scope="Driver identities and original runtime verification; no acceptance inferred from unsealed partial files.",
                   owner_authentication_scope="Actual GitHub owner/task/run ledger and frozen bytes checked; no new registry registration, session, or lease is required.",
                   artifact_publication="Upload only already-preserved history/evidence/capture directories; no post-deadline native work or recapture.")
    save(ROOT / "history/OUTER_RESULT.json", CONTROL)
    note("OUTER_TERMINAL", status=CONTROL["status"], worker_returncode=code,
         adopted=False)
    os.close(JOURNAL)
    sys.stdout.flush()
    os._exit(0 if code == 0 else 1)

try:
    main()
except BaseException as error:
    # This remains covered by the outer alarm and the enclosing GitHub job deadline.
    stop_tree(signal.SIGKILL)
    while time.monotonic() < SEAL_AT:
        try:
            pid, _ = os.waitpid(-1, os.WNOHANG)
            if pid == 0:
                if not descendants():
                    break
                stop_tree(signal.SIGKILL)
                time.sleep(0.05)
        except ChildProcessError:
            break
    if OWN_ROOT:
        try:
            preserve_links()
            save(ROOT / "history/OUTER_FAILURE.json",
                 {"status": "OUTER_FAILURE", "error_type": type(error).__name__,
                  "elapsed_seconds": time.monotonic() - START, "adopted": False})
        except BaseException:
            pass
    sys.stdout.write(json.dumps({"task": TASK, "status": "OUTER_FAILURE",
                                 "error_type": type(error).__name__, "adopted": False}) + "\n")
    sys.stdout.flush()
    os._exit(1)
