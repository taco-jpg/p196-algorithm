#!/usr/bin/env python3
"""Read one fixed diagnostic artifact once and preserve complete original bytes."""
import base64
import copy
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import resource
import re
import signal
import stat
import sys
import unittest
import urllib.error
import urllib.parse
import urllib.request
import zipfile

ARTIFACT = 18380923518
RUN = 53088723229
HEAD = "4643d2424e23c3f0ee2c817be468f2b3a68eed9b"
NAME = "p196-continuation144-fixtures-53088723229-1"
EXPECTED_BYTES = 22093
EXPECTED_SHA256 = "88e0f80f010e16ec5292a71fad01f23b0d0cc462ba780dc46ab91a126ca24994"
API = "https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/" + str(ARTIFACT)
OUT = Path(os.environ["RUNNER_TEMP"]) / "p196-continuation144-original-data-recovery"
OUT.mkdir(mode=0o700, exist_ok=False)

for kind, value in ((resource.RLIMIT_AS, 536870912), (resource.RLIMIT_CPU, 90),
                    (resource.RLIMIT_FSIZE, 4194304), (resource.RLIMIT_CORE, 0)):
    resource.setrlimit(kind, (value, value))
signal.alarm(120)

def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def emit(kind, value):
    print("P196_ORIGINAL_" + kind + " " + json.dumps(value, separators=(",", ":")), flush=True)

CHUNK_BYTES = 30720
SELECTED_MEMBER_LIMIT = 2097152
SELECTED_TOTAL_LIMIT = 4194304
# Export every regular diagnostic member under the same per-member and total bounds.
# Any bounded-out payload remains preserved in the complete original ZIP.

def emit_payload(role, raw):
    identity = pin(raw)
    parts = (len(raw) + CHUNK_BYTES - 1) // CHUNK_BYTES
    emit("PAYLOAD_BEGIN", {"role": role, "identity": identity, "parts": parts,
                           "chunk_bytes": CHUNK_BYTES})
    for index in range(parts):
        offset = index * CHUNK_BYTES
        chunk = raw[offset:offset + CHUNK_BYTES]
        emit("PAYLOAD_PART", {"role": role, "index": index, "offset": offset,
                              "identity": pin(chunk),
                              "base64": base64.b64encode(chunk).decode()})
    emit("PAYLOAD_END", {"role": role, "identity": identity, "parts": parts})


TARGET = json.loads("{\"artifact_id\":18380923518,\"run_id\":53088723229,\"job_id\":164395050898,\"head\":\"4643d2424e23c3f0ee2c817be468f2b3a68eed9b\",\"name\":\"p196-continuation144-fixtures-53088723229-1\",\"bytes\":22093,\"sha256\":\"88e0f80f010e16ec5292a71fad01f23b0d0cc462ba780dc46ab91a126ca24994\",\"repository\":\"taco-jpg/p196-algorithm\",\"repository_id\":1417407400,\"regular_members\":21,\"maximum_regular_members\":1024,\"original_status\":\"FAILED\",\"expected_result\":{\"schema\":\"p196.continuation144.synthetic-fixture-result.v1\",\"scope\":\"Exactly36 new wrapper cases for each of four fixed profiles;144 isolated cases, no production input or execution.\",\"source\":{\"bytes\":2643132,\"sha256\":\"343b9796b7235de054135bae19567326fa29ac41adb5031f7632c2bc30142b17\",\"git_blob\":\"b732dbbd34f11af4b2dba09d8c54171a7bb6d5b3\"},\"source_map\":{\"bytes\":33794,\"sha256\":\"46b02cce1f85ce0fc3ad7e27963e9553219daa4afdf304755ddddded9fa208b2\",\"git_blob\":\"ade116fd3ea61fd0526e38a40539d488d9b2e9a0\"},\"controls_before\":{\"runner\":{\"bytes\":19415,\"sha256\":\"73f210ef1ba8f3a47b20428638dd1f845c9989ad923e481eb84e205b398f0e0e\",\"git_blob\":\"d0a2e5d58ea4b2f7853d60ec0bf9144e221a6618\"},\"manifest\":{\"bytes\":40503,\"sha256\":\"98bd8031b9e8fa9e4488a7a2a67cf6d29e51053aa4a7448c41b784ce1fc3f036\",\"git_blob\":\"0fe8253466360b5353b7ad7a4aa70d9e0e4d9bb2\"},\"source_map\":{\"bytes\":33794,\"sha256\":\"46b02cce1f85ce0fc3ad7e27963e9553219daa4afdf304755ddddded9fa208b2\",\"git_blob\":\"ade116fd3ea61fd0526e38a40539d488d9b2e9a0\"}},\"production_authority\":null,\"production_input_admitted\":false,\"native_acceptance\":false,\"original_endpoint_requests\":0,\"publication_from_job\":false,\"status\":\"FAILED\",\"phases\":[{\"name\":\"wrapper-batch\",\"argv\":[\"/usr/bin/python3.12\",\"-I\",\"-B\",\"/home/runner/work/p196-algorithm/p196-algorithm/continuation144/batch/integration_controller.py\",\"--mode\",\"cases\",\"--suite\",\"wrapper\",\"--out\",\"/home/runner/work/_temp/p196-continuation144-fixtures/wrapper-batch-cases.json\"],\"cwd\":\"continuation144/batch\",\"timeout_seconds\":300,\"cpu_seconds\":1200,\"address_space_bytes\":8589934592,\"status\":\"PASSED\",\"cases_passed\":36,\"exit_code\":0,\"cleanup\":{\"killed\":[],\"remaining\":{}},\"duration_seconds\":0.627,\"complete_log\":{\"bytes\":5135,\"sha256\":\"83d73c6d04e68a9c70d3991efce82e33c6ef06873eb149dd20c68abd537f4935\",\"git_blob\":\"5a7b98111c1849c4fb1d2024e42e250ff33762c7\"}},{\"name\":\"wrapper-suffix\",\"argv\":[\"/usr/bin/python3.12\",\"-I\",\"-B\",\"/home/runner/work/p196-algorithm/p196-algorithm/continuation144/suffix/integration_controller.py\",\"--mode\",\"cases\",\"--suite\",\"wrapper\",\"--out\",\"/home/runner/work/_temp/p196-continuation144-fixtures/wrapper-suffix-cases.json\"],\"cwd\":\"continuation144/suffix\",\"timeout_seconds\":300,\"cpu_seconds\":1200,\"address_space_bytes\":8589934592,\"status\":\"PASSED\",\"cases_passed\":36,\"exit_code\":0,\"cleanup\":{\"killed\":[],\"remaining\":{}},\"duration_seconds\":0.466,\"complete_log\":{\"bytes\":5135,\"sha256\":\"4e8f53bd6ceab9e1970552da8f29acf589b4eba8fcd31d6d0639051cb43b8e7f\",\"git_blob\":\"e44acc5852ea3dc19019f65d28c7dcd82e356bb9\"}},{\"name\":\"wrapper-normalized\",\"argv\":[\"/usr/bin/python3.12\",\"-I\",\"-B\",\"/home/runner/work/p196-algorithm/p196-algorithm/continuation144/normalized/integration_controller.py\",\"--mode\",\"cases\",\"--suite\",\"wrapper\",\"--out\",\"/home/runner/work/_temp/p196-continuation144-fixtures/wrapper-normalized-cases.json\"],\"cwd\":\"continuation144/normalized\",\"timeout_seconds\":300,\"cpu_seconds\":1200,\"address_space_bytes\":8589934592,\"status\":\"FAILED\",\"cases_passed\":0,\"failure\":{\"type\":\"FileNotFoundError\",\"message\":\"[Errno 2] No such file or directory: '/home/runner/work/_temp/p196-continuation144-fixtures/wrapper-normalized-temporary/tmpob48_fi3/tree-proof.json'\",\"traceback\":\"Traceback (most recent call last):\\n  File \\\"/home/runner/work/p196-algorithm/p196-algorithm/run_continuation144_fixtures.py\\\", line 279, in run_stage\\n    if log_path.stat().st_size > LOG_CAP or disk_bytes() > DISK_CAP:\\n                                            ^^^^^^^^^^^^\\n  File \\\"/home/runner/work/p196-algorithm/p196-algorithm/run_continuation144_fixtures.py\\\", line 108, in disk_bytes\\n    state = path.lstat()\\n            ^^^^^^^^^^^^\\n  File \\\"/usr/lib/python3.12/pathlib.py\\\", line 849, in lstat\\n    return self.stat(follow_symlinks=False)\\n           ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^\\n  File \\\"/usr/lib/python3.12/pathlib.py\\\", line 842, in stat\\n    return os.stat(self, follow_symlinks=follow_symlinks)\\n           ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^\\nFileNotFoundError: [Errno 2] No such file or directory: '/home/runner/work/_temp/p196-continuation144-fixtures/wrapper-normalized-temporary/tmpob48_fi3/tree-proof.json'\\n\"},\"exit_code\":-9,\"cleanup\":{\"killed\":[],\"remaining\":{}},\"duration_seconds\":0.22,\"complete_log\":{\"bytes\":3680,\"sha256\":\"757dfbd76b996f89b33a8a28ee3b1c943ef0a9519469811318225291fab3dcc1\",\"git_blob\":\"a60213176ee76066c540c149e911ad0810876d32\"}},{\"name\":\"wrapper-archive\",\"argv\":[\"/usr/bin/python3.12\",\"-I\",\"-B\",\"/home/runner/work/p196-algorithm/p196-algorithm/continuation144/archive/integration_controller.py\",\"--mode\",\"cases\",\"--suite\",\"wrapper\",\"--out\",\"/home/runner/work/_temp/p196-continuation144-fixtures/wrapper-archive-cases.json\"],\"cwd\":\"continuation144/archive\",\"timeout_seconds\":300,\"cpu_seconds\":1200,\"address_space_bytes\":8589934592,\"status\":\"PASSED\",\"cases_passed\":36,\"exit_code\":0,\"cleanup\":{\"killed\":[],\"remaining\":{}},\"duration_seconds\":0.492,\"complete_log\":{\"bytes\":5135,\"sha256\":\"3b8b5bdde107ded24f8e18a6c06b1f8d4408831f6074d1d289c1f2156315d831\",\"git_blob\":\"19424014a2ab694c20ffee189c2f80ef2668560c\"}}],\"provider\":{\"GITHUB_REPOSITORY\":\"taco-jpg/p196-algorithm\",\"GITHUB_SHA\":\"4643d2424e23c3f0ee2c817be468f2b3a68eed9b\",\"GITHUB_REF\":\"refs/heads/organization/synthetic-migration-fixtures-01\",\"GITHUB_RUN_ID\":\"53088723229\",\"GITHUB_RUN_ATTEMPT\":\"1\",\"GITHUB_JOB\":\"owned-fixtures\"},\"expected_cases\":144,\"passed_cases\":108,\"elapsed_seconds\":1.845,\"controls_after\":{\"runner\":{\"bytes\":19415,\"sha256\":\"73f210ef1ba8f3a47b20428638dd1f845c9989ad923e481eb84e205b398f0e0e\",\"git_blob\":\"d0a2e5d58ea4b2f7853d60ec0bf9144e221a6618\"},\"manifest\":{\"bytes\":40503,\"sha256\":\"98bd8031b9e8fa9e4488a7a2a67cf6d29e51053aa4a7448c41b784ce1fc3f036\",\"git_blob\":\"0fe8253466360b5353b7ad7a4aa70d9e0e4d9bb2\"},\"source_map\":{\"bytes\":33794,\"sha256\":\"46b02cce1f85ce0fc3ad7e27963e9553219daa4afdf304755ddddded9fa208b2\",\"git_blob\":\"ade116fd3ea61fd0526e38a40539d488d9b2e9a0\"}}},\"printed_result\":{\"bytes\":7348,\"sha256\":\"6826f1cfb7b03dfbaca6390e5290193efdfc35b050bafae733a2bae73c8b2e62\",\"git_blob\":\"e0ae830e5415dfc9ee15d464908464a98676de32\"},\"source_log\":{\"bytes\":23023,\"sha256\":\"46d4e2509e765b2e596792a9e553f45006683c5e92cdf07eeac7177d92249240\",\"git_blob\":\"e79835e1d9b7973e853c48b42763d064a2eac89c\"},\"runner\":{\"bytes\":19415,\"sha256\":\"73f210ef1ba8f3a47b20428638dd1f845c9989ad923e481eb84e205b398f0e0e\",\"git_blob\":\"d0a2e5d58ea4b2f7853d60ec0bf9144e221a6618\"},\"manifest\":{\"bytes\":40503,\"sha256\":\"98bd8031b9e8fa9e4488a7a2a67cf6d29e51053aa4a7448c41b784ce1fc3f036\",\"git_blob\":\"0fe8253466360b5353b7ad7a4aa70d9e0e4d9bb2\"},\"expected_files\":[{\"path\":\"continuation144/batch/batch_ledger.py\",\"identity\":{\"bytes\":132932,\"sha256\":\"ae70b17ab070a0e6310ce8199d07b5470b3abff5351fc019d9cdd176000e3b89\",\"git_blob\":\"802b8e72376a138350c21e15dd0ef2e3c14c72f1\"}},{\"path\":\"continuation144/batch/test_batch_ledger.py\",\"identity\":{\"bytes\":52952,\"sha256\":\"c4b6d3376db08c5b2b0ff964384e8a0108d418987c1a2bdf6a75f9b62c3a5d78\",\"git_blob\":\"8ea8846259502949c472ab3751d53c1db0c4f0a5\"}},{\"path\":\"continuation144/batch/selection.json\",\"identity\":{\"bytes\":65508,\"sha256\":\"b4def6e943b9ea62998645015a779c25c559ae2081c5eb6d2e22c8b9e54d42f2\",\"git_blob\":\"f06d3a01b71b528df91fbbad4a2784e9206f25e9\"}},{\"path\":\"continuation144/batch/selection-template.json\",\"identity\":{\"bytes\":64267,\"sha256\":\"7b3e747e47eea5ef21174731278dddfffcd6cb2b3201c25468782d3c24287080\",\"git_blob\":\"9a518d13c90bbe0d62100fdc517e92b773a59388\"}},{\"path\":\"continuation144/batch/append_accepted_ledger.py\",\"identity\":{\"bytes\":43045,\"sha256\":\"efa9d82b65312c437a71c06a4b3d932d0a9183074c3457965530c01b7e2ac321\",\"git_blob\":\"6e3fdb3f2a1ee1879db56a8ef9f1a1394b6b6949\"}},{\"path\":\"continuation144/batch/compose_metadata_owners.py\",\"identity\":{\"bytes\":50953,\"sha256\":\"b24c32febc7c6a0e9287e2f858c160db2ed940d9bc1af747dc728b8f7205abd4\",\"git_blob\":\"a8321bd112a7336c59ccef10ee405f2daf864141\"}},{\"path\":\"continuation144/batch/append_metadata_input.py\",\"identity\":{\"bytes\":117180,\"sha256\":\"73205a898e04bc88a7a9c83e7be2e35c35f899c55262153a85f7e8001f2c387a\",\"git_blob\":\"0ab675d1866a86b8438aa09bb9fd3612eaeb0ff7\"}},{\"path\":\"continuation144/batch/restore_metadata_custody.py\",\"identity\":{\"bytes\":14042,\"sha256\":\"dd7450f381e576b922ceb25d964edf0f09ab213d83c26fece491b38d7ff3e393\",\"git_blob\":\"bb10cdf3d0faea563ec49a5043917fa13a1c4d28\"}},{\"path\":\"continuation144/batch/integrate_post14d.py\",\"identity\":{\"bytes\":39434,\"sha256\":\"7b4cb9238f281c644059b891e69ab4d8409a0a71631d6868f989d61ee5f21590\",\"git_blob\":\"361213ef7e94d79133d5d69d871386477c1135b8\"}},{\"path\":\"continuation144/batch/repair_physical_ledger.py\",\"identity\":{\"bytes\":41370,\"sha256\":\"f028dd1f555cd2f43bc8ecc9f333cdaf7491823b61e000125f3761edb50fe4bc\",\"git_blob\":\"0418c21fcee6b6d5909ae4c807c8e2c9819ea919\"}},{\"path\":\"continuation144/batch/physical_migration.py\",\"identity\":{\"bytes\":18001,\"sha256\":\"a154415cb5a9f024c39d5958f7a5fc900eabafb36416daa16e8874cb49a68ece\",\"git_blob\":\"a4087535605e2566318d0efec5c68f14705d8e4e\"}},{\"path\":\"continuation144/batch/test_append_accepted_ledger.py\",\"identity\":{\"bytes\":25248,\"sha256\":\"7d7d9728624c2396e27cc46227dc914222093a840ad2d7ee130639ffa6bc101c\",\"git_blob\":\"233ea6fb64e9d11225edb062300f967bedbee13e\"}},{\"path\":\"continuation144/batch/source-contract.json\",\"identity\":{\"bytes\":11861,\"sha256\":\"afc81c8522eeb1f0c95df91d24c5e07de9ce91b64809c8c237f3b6556c6d4094\",\"git_blob\":\"9a60b923c34cd98346699fb60f8e477204342143\"}},{\"path\":\"continuation144/batch/materialize_batch_inputs.py\",\"identity\":{\"bytes\":8790,\"sha256\":\"2d7bae3a0f3a8f0565f4b71f8732dbd73d6329621b494d0f833bc1daa78f9dbe\",\"git_blob\":\"1ddcb911e29e5619f96a7bd750369fac2b268d12\"}},{\"path\":\"continuation144/batch/test_materialize_batch_inputs.py\",\"identity\":{\"bytes\":8131,\"sha256\":\"9c9bc256dfc4fdc59e66ac1e2c1bfc28a96ba56b5893d30f7cec4c69d03b722d\",\"git_blob\":\"b782b642f4bd3126601c878f2561c8565172b726\"}},{\"path\":\"continuation144/batch/generation_runner.py\",\"identity\":{\"bytes\":39997,\"sha256\":\"9ed81e236f74261ddb934bfdac2ee152fffeb0b5859f3178b8aefbe3fe7a3da3\",\"git_blob\":\"ac3fd6311a084c049cef0809f43d7c03a2eec355\"}},{\"path\":\"continuation144/batch/outercatalog_driver.py\",\"identity\":{\"bytes\":51755,\"sha256\":\"e8c62a91f2fbb27c6c932895de57dee43a21797e79523d173dbca0323ada2a28\",\"git_blob\":\"cce6969b18d8f4926751d9afee9deb9bb56573f1\"}},{\"path\":\"continuation144/batch/original_recovery_reader.py\",\"identity\":{\"bytes\":67514,\"sha256\":\"a077346309deb24ed0ab8723da04d251a80e5f9b7546b67351fbabf850766c6b\",\"git_blob\":\"d3c50eb7bd07233659655c95393070f5ccb80fe4\"}},{\"path\":\"continuation144/batch/continuation_runtime.py\",\"identity\":{\"bytes\":25521,\"sha256\":\"8cf50c018d68c10c88d6f3232173019e3d4dde1011209aee239d2b4fe1f8b159\",\"git_blob\":\"57340dcecdc2a0ac8fc65cb3da56e1c39f319291\"}},{\"path\":\"continuation144/batch/fixed-stage-plans.json\",\"identity\":{\"bytes\":149104,\"sha256\":\"b6d562e2aad2780427d24c75d10824afbac5d2cd9efef373d08b41256bf92c3a\",\"git_blob\":\"a628793f10c78b3af6829cb0a25fad0cb4399033\"}},{\"path\":\"continuation144/batch/runtime-spec.json\",\"identity\":{\"bytes\":39759,\"sha256\":\"dc2007e6098d5ac112155eb50ea40aaae3a91240672ebe9cc659e108801e4789\",\"git_blob\":\"4453f2e6ebc728c1cf14d2f89566f8061a438720\"}},{\"path\":\"continuation144/batch/integration_controller.py\",\"identity\":{\"bytes\":99306,\"sha256\":\"a8d86acbadb77f784bed7e3e40bb321d01153bd0c7a9c279564411a4766681dd\",\"git_blob\":\"969da2692c8acf97a509b738e1acbeabb6a867be\"}},{\"path\":\"continuation144/batch/test_integration_controller.py\",\"identity\":{\"bytes\":19377,\"sha256\":\"f291067c4c4791e62c1cb300dae69b996254171cabfc6b95160d7ff15a11bacd\",\"git_blob\":\"bc2c66ef784897b3d2c8d75e407b3ddd2cf4a863\"}},{\"path\":\"continuation144/suffix/continue_fixed_suffix.py\",\"identity\":{\"bytes\":71310,\"sha256\":\"7dafc522694ef120e648fe44b1909894b97b3ffaddc59748a8bedf605805221f\",\"git_blob\":\"b16146104a14e64896b6bd0b36d704e1b77baae1\"}},{\"path\":\"continuation144/suffix/test_fixed_suffix.py\",\"identity\":{\"bytes\":50987,\"sha256\":\"ddeca7b7a18f90ab177ab749c23248b0c103f7961d72197e06ecb00e0fa6f1f2\",\"git_blob\":\"ef585c43cc5a1f44e1ef81028159cddca59a0566\"}},{\"path\":\"continuation144/suffix/suffix-selection.json\",\"identity\":{\"bytes\":29574,\"sha256\":\"eea353b49c763242e1ed3952816dcbac9b3e81387002687a27cdad0ef03c474a\",\"git_blob\":\"1851a160da6599d38cb04d872c20c63794d1c938\"}},{\"path\":\"continuation144/suffix/append_accepted_ledger.py\",\"identity\":{\"bytes\":43045,\"sha256\":\"efa9d82b65312c437a71c06a4b3d932d0a9183074c3457965530c01b7e2ac321\",\"git_blob\":\"6e3fdb3f2a1ee1879db56a8ef9f1a1394b6b6949\"}},{\"path\":\"continuation144/suffix/integrate_post14d.py\",\"identity\":{\"bytes\":39434,\"sha256\":\"7b4cb9238f281c644059b891e69ab4d8409a0a71631d6868f989d61ee5f21590\",\"git_blob\":\"361213ef7e94d79133d5d69d871386477c1135b8\"}},{\"path\":\"continuation144/suffix/repair_physical_ledger.py\",\"identity\":{\"bytes\":41370,\"sha256\":\"f028dd1f555cd2f43bc8ecc9f333cdaf7491823b61e000125f3761edb50fe4bc\",\"git_blob\":\"0418c21fcee6b6d5909ae4c807c8e2c9819ea919\"}},{\"path\":\"continuation144/suffix/physical_migration.py\",\"identity\":{\"bytes\":18001,\"sha256\":\"a154415cb5a9f024c39d5958f7a5fc900eabafb36416daa16e8874cb49a68ece\",\"git_blob\":\"a4087535605e2566318d0efec5c68f14705d8e4e\"}},{\"path\":\"continuation144/suffix/compose_metadata_owners.py\",\"identity\":{\"bytes\":50953,\"sha256\":\"b24c32febc7c6a0e9287e2f858c160db2ed940d9bc1af747dc728b8f7205abd4\",\"git_blob\":\"a8321bd112a7336c59ccef10ee405f2daf864141\"}},{\"path\":\"continuation144/suffix/restore_metadata_custody.py\",\"identity\":{\"bytes\":14042,\"sha256\":\"dd7450f381e576b922ceb25d964edf0f09ab213d83c26fece491b38d7ff3e393\",\"git_blob\":\"bb10cdf3d0faea563ec49a5043917fa13a1c4d28\"}},{\"path\":\"continuation144/suffix/batch_ledger.py\",\"identity\":{\"bytes\":132932,\"sha256\":\"ae70b17ab070a0e6310ce8199d07b5470b3abff5351fc019d9cdd176000e3b89\",\"git_blob\":\"802b8e72376a138350c21e15dd0ef2e3c14c72f1\"}},{\"path\":\"continuation144/suffix/append_metadata_input.py\",\"identity\":{\"bytes\":117348,\"sha256\":\"2b80e061eed98ba61e7f0bf59d69fe4acf6d1a75363b7ead2ad30efff4d057a1\",\"git_blob\":\"9cd091ce4a4c47e8302160b9466841fa2d31d48d\"}},{\"path\":\"continuation144/suffix/test_append_accepted_ledger.py\",\"identity\":{\"bytes\":25248,\"sha256\":\"7d7d9728624c2396e27cc46227dc914222093a840ad2d7ee130639ffa6bc101c\",\"git_blob\":\"233ea6fb64e9d11225edb062300f967bedbee13e\"}},{\"path\":\"continuation144/suffix/source-contract.json\",\"identity\":{\"bytes\":11861,\"sha256\":\"afc81c8522eeb1f0c95df91d24c5e07de9ce91b64809c8c237f3b6556c6d4094\",\"git_blob\":\"9a60b923c34cd98346699fb60f8e477204342143\"}},{\"path\":\"continuation144/suffix/generation_runner.py\",\"identity\":{\"bytes\":39997,\"sha256\":\"9ed81e236f74261ddb934bfdac2ee152fffeb0b5859f3178b8aefbe3fe7a3da3\",\"git_blob\":\"ac3fd6311a084c049cef0809f43d7c03a2eec355\"}},{\"path\":\"continuation144/suffix/outercatalog_driver.py\",\"identity\":{\"bytes\":51755,\"sha256\":\"e8c62a91f2fbb27c6c932895de57dee43a21797e79523d173dbca0323ada2a28\",\"git_blob\":\"cce6969b18d8f4926751d9afee9deb9bb56573f1\"}},{\"path\":\"continuation144/suffix/original_recovery_reader.py\",\"identity\":{\"bytes\":67514,\"sha256\":\"a077346309deb24ed0ab8723da04d251a80e5f9b7546b67351fbabf850766c6b\",\"git_blob\":\"d3c50eb7bd07233659655c95393070f5ccb80fe4\"}},{\"path\":\"continuation144/suffix/continuation_runtime.py\",\"identity\":{\"bytes\":25521,\"sha256\":\"8cf50c018d68c10c88d6f3232173019e3d4dde1011209aee239d2b4fe1f8b159\",\"git_blob\":\"57340dcecdc2a0ac8fc65cb3da56e1c39f319291\"}},{\"path\":\"continuation144/suffix/fixed-stage-plans.json\",\"identity\":{\"bytes\":149104,\"sha256\":\"b6d562e2aad2780427d24c75d10824afbac5d2cd9efef373d08b41256bf92c3a\",\"git_blob\":\"a628793f10c78b3af6829cb0a25fad0cb4399033\"}},{\"path\":\"continuation144/suffix/runtime-spec.json\",\"identity\":{\"bytes\":36801,\"sha256\":\"ac3a07aab047b1fa7aceb818692a8a9e4921eecb6b00ef6bcbd10484016a76a3\",\"git_blob\":\"5cd18bb89ec616a672f8860329a04b6615070f3c\"}},{\"path\":\"continuation144/suffix/integration_controller.py\",\"identity\":{\"bytes\":99306,\"sha256\":\"372d069e720c7694c6ced276f2fffb4a805840f56d6227ff4f052fae15156987\",\"git_blob\":\"1b4941962bf771e3709d3c4d06c5bf454efb535c\"}},{\"path\":\"continuation144/suffix/test_integration_controller.py\",\"identity\":{\"bytes\":19377,\"sha256\":\"f291067c4c4791e62c1cb300dae69b996254171cabfc6b95160d7ff15a11bacd\",\"git_blob\":\"bc2c66ef784897b3d2c8d75e407b3ddd2cf4a863\"}},{\"path\":\"continuation144/normalized/continue_fixed_suffix.py\",\"identity\":{\"bytes\":71310,\"sha256\":\"7dafc522694ef120e648fe44b1909894b97b3ffaddc59748a8bedf605805221f\",\"git_blob\":\"b16146104a14e64896b6bd0b36d704e1b77baae1\"}},{\"path\":\"continuation144/normalized/test_fixed_suffix.py\",\"identity\":{\"bytes\":50987,\"sha256\":\"ddeca7b7a18f90ab177ab749c23248b0c103f7961d72197e06ecb00e0fa6f1f2\",\"git_blob\":\"ef585c43cc5a1f44e1ef81028159cddca59a0566\"}},{\"path\":\"continuation144/normalized/suffix-selection.json\",\"identity\":{\"bytes\":29574,\"sha256\":\"eea353b49c763242e1ed3952816dcbac9b3e81387002687a27cdad0ef03c474a\",\"git_blob\":\"1851a160da6599d38cb04d872c20c63794d1c938\"}},{\"path\":\"continuation144/normalized/append_accepted_ledger.py\",\"identity\":{\"bytes\":43045,\"sha256\":\"efa9d82b65312c437a71c06a4b3d932d0a9183074c3457965530c01b7e2ac321\",\"git_blob\":\"6e3fdb3f2a1ee1879db56a8ef9f1a1394b6b6949\"}},{\"path\":\"continuation144/normalized/integrate_post14d.py\",\"identity\":{\"bytes\":39434,\"sha256\":\"7b4cb9238f281c644059b891e69ab4d8409a0a71631d6868f989d61ee5f21590\",\"git_blob\":\"361213ef7e94d79133d5d69d871386477c1135b8\"}},{\"path\":\"continuation144/normalized/repair_physical_ledger.py\",\"identity\":{\"bytes\":41370,\"sha256\":\"f028dd1f555cd2f43bc8ecc9f333cdaf7491823b61e000125f3761edb50fe4bc\",\"git_blob\":\"0418c21fcee6b6d5909ae4c807c8e2c9819ea919\"}},{\"path\":\"continuation144/normalized/physical_migration.py\",\"identity\":{\"bytes\":18001,\"sha256\":\"a154415cb5a9f024c39d5958f7a5fc900eabafb36416daa16e8874cb49a68ece\",\"git_blob\":\"a4087535605e2566318d0efec5c68f14705d8e4e\"}},{\"path\":\"continuation144/normalized/compose_metadata_owners.py\",\"identity\":{\"bytes\":50953,\"sha256\":\"b24c32febc7c6a0e9287e2f858c160db2ed940d9bc1af747dc728b8f7205abd4\",\"git_blob\":\"a8321bd112a7336c59ccef10ee405f2daf864141\"}},{\"path\":\"continuation144/normalized/restore_metadata_custody.py\",\"identity\":{\"bytes\":14042,\"sha256\":\"dd7450f381e576b922ceb25d964edf0f09ab213d83c26fece491b38d7ff3e393\",\"git_blob\":\"bb10cdf3d0faea563ec49a5043917fa13a1c4d28\"}},{\"path\":\"continuation144/normalized/batch_ledger.py\",\"identity\":{\"bytes\":132932,\"sha256\":\"ae70b17ab070a0e6310ce8199d07b5470b3abff5351fc019d9cdd176000e3b89\",\"git_blob\":\"802b8e72376a138350c21e15dd0ef2e3c14c72f1\"}},{\"path\":\"continuation144/normalized/append_metadata_input.py\",\"identity\":{\"bytes\":117348,\"sha256\":\"2b80e061eed98ba61e7f0bf59d69fe4acf6d1a75363b7ead2ad30efff4d057a1\",\"git_blob\":\"9cd091ce4a4c47e8302160b9466841fa2d31d48d\"}},{\"path\":\"continuation144/normalized/continue_normalized_suffix.py\",\"identity\":{\"bytes\":99536,\"sha256\":\"edb6d307565b72c4c35989dbcad7210161733ae70603731351a3ac283635d551\",\"git_blob\":\"980f60dfc828b86d79cc6ee918bfe5642a187e50\"}},{\"path\":\"continuation144/normalized/test_normalized_suffix.py\",\"identity\":{\"bytes\":54543,\"sha256\":\"cf78f7748b634d92cce1bcc1a83849ec818928b563400bc50acbfa3812e2cf18\",\"git_blob\":\"8888a8d593d88da87495b51b35f532c7b8b6fad4\"}},{\"path\":\"continuation144/normalized/normalized-selection.json\",\"identity\":{\"bytes\":28770,\"sha256\":\"d8ad82f98815a5a58b59b3d9beb0c99c5a0e92a57f4895253f718dfa5095ba7c\",\"git_blob\":\"76dd0a4d915ecfec028d75ca94cb14e83d4511d8\"}},{\"path\":\"continuation144/normalized/owned-input-parts.json\",\"identity\":{\"bytes\":14720,\"sha256\":\"8c90f32fa5751f7085e0cd1e13f4e7140d4b609e58472e4820b63f76ee42e760\",\"git_blob\":\"7258d6e2ad23ab5a29b32a211af47ac3115877fa\"}},{\"path\":\"continuation144/normalized/test_append_accepted_ledger.py\",\"identity\":{\"bytes\":25248,\"sha256\":\"7d7d9728624c2396e27cc46227dc914222093a840ad2d7ee130639ffa6bc101c\",\"git_blob\":\"233ea6fb64e9d11225edb062300f967bedbee13e\"}},{\"path\":\"continuation144/normalized/source-contract.json\",\"identity\":{\"bytes\":11861,\"sha256\":\"afc81c8522eeb1f0c95df91d24c5e07de9ce91b64809c8c237f3b6556c6d4094\",\"git_blob\":\"9a60b923c34cd98346699fb60f8e477204342143\"}},{\"path\":\"continuation144/normalized/generation_runner.py\",\"identity\":{\"bytes\":39997,\"sha256\":\"9ed81e236f74261ddb934bfdac2ee152fffeb0b5859f3178b8aefbe3fe7a3da3\",\"git_blob\":\"ac3fd6311a084c049cef0809f43d7c03a2eec355\"}},{\"path\":\"continuation144/normalized/outercatalog_driver.py\",\"identity\":{\"bytes\":51755,\"sha256\":\"e8c62a91f2fbb27c6c932895de57dee43a21797e79523d173dbca0323ada2a28\",\"git_blob\":\"cce6969b18d8f4926751d9afee9deb9bb56573f1\"}},{\"path\":\"continuation144/normalized/original_recovery_reader.py\",\"identity\":{\"bytes\":67514,\"sha256\":\"a077346309deb24ed0ab8723da04d251a80e5f9b7546b67351fbabf850766c6b\",\"git_blob\":\"d3c50eb7bd07233659655c95393070f5ccb80fe4\"}},{\"path\":\"continuation144/normalized/continuation_runtime.py\",\"identity\":{\"bytes\":25521,\"sha256\":\"8cf50c018d68c10c88d6f3232173019e3d4dde1011209aee239d2b4fe1f8b159\",\"git_blob\":\"57340dcecdc2a0ac8fc65cb3da56e1c39f319291\"}},{\"path\":\"continuation144/normalized/fixed-stage-plans.json\",\"identity\":{\"bytes\":149104,\"sha256\":\"b6d562e2aad2780427d24c75d10824afbac5d2cd9efef373d08b41256bf92c3a\",\"git_blob\":\"a628793f10c78b3af6829cb0a25fad0cb4399033\"}},{\"path\":\"continuation144/normalized/runtime-spec.json\",\"identity\":{\"bytes\":52171,\"sha256\":\"d5ecb1ce84e657892f59720f27a288aff2723f320e225a66dc7d80601d78c665\",\"git_blob\":\"dfd37898ea11e753a5a0f39725a50d159870f362\"}},{\"path\":\"continuation144/normalized/integration_controller.py\",\"identity\":{\"bytes\":99306,\"sha256\":\"2706235940b236b9bc837d38bd57285ecca3c0d831be9e7029d085777b0dfe0b\",\"git_blob\":\"c525342bc0a70ca48c63d5c43e8e6f5b807957ef\"}},{\"path\":\"continuation144/normalized/test_integration_controller.py\",\"identity\":{\"bytes\":19377,\"sha256\":\"f291067c4c4791e62c1cb300dae69b996254171cabfc6b95160d7ff15a11bacd\",\"git_blob\":\"bc2c66ef784897b3d2c8d75e407b3ddd2cf4a863\"}},{\"path\":\"continuation144/archive/continue_archive_paths.py\",\"identity\":{\"bytes\":114886,\"sha256\":\"534d933715ab6c7124b4276bfefa51292188de1c2df004cc3a576f8b4ac92d21\",\"git_blob\":\"23617d9655d83498098815ad8327e801d97bebe8\"}},{\"path\":\"continuation144/archive/test_archive_paths.py\",\"identity\":{\"bytes\":54933,\"sha256\":\"926175d708585c052f05446906507e8f37edca223fa0339f611970ae45dfa995\",\"git_blob\":\"9a3be3a14b621a5c8cbfdce3a88919ba823f2324\"}},{\"path\":\"continuation144/archive/archive-path-selection.json\",\"identity\":{\"bytes\":20480,\"sha256\":\"e0e91a7bec8c96ea7ff23ac7ccd96eb2670e12bdbd6ae986e5babec547cc29f5\",\"git_blob\":\"7805db739f5cc0606f36ec0b4fee3808b12cc314\"}},{\"path\":\"continuation144/archive/append_accepted_ledger.py\",\"identity\":{\"bytes\":43045,\"sha256\":\"efa9d82b65312c437a71c06a4b3d932d0a9183074c3457965530c01b7e2ac321\",\"git_blob\":\"6e3fdb3f2a1ee1879db56a8ef9f1a1394b6b6949\"}},{\"path\":\"continuation144/archive/integrate_post14d.py\",\"identity\":{\"bytes\":39434,\"sha256\":\"7b4cb9238f281c644059b891e69ab4d8409a0a71631d6868f989d61ee5f21590\",\"git_blob\":\"361213ef7e94d79133d5d69d871386477c1135b8\"}},{\"path\":\"continuation144/archive/repair_physical_ledger.py\",\"identity\":{\"bytes\":41370,\"sha256\":\"f028dd1f555cd2f43bc8ecc9f333cdaf7491823b61e000125f3761edb50fe4bc\",\"git_blob\":\"0418c21fcee6b6d5909ae4c807c8e2c9819ea919\"}},{\"path\":\"continuation144/archive/physical_migration.py\",\"identity\":{\"bytes\":18001,\"sha256\":\"a154415cb5a9f024c39d5958f7a5fc900eabafb36416daa16e8874cb49a68ece\",\"git_blob\":\"a4087535605e2566318d0efec5c68f14705d8e4e\"}},{\"path\":\"continuation144/archive/compose_metadata_owners.py\",\"identity\":{\"bytes\":50953,\"sha256\":\"b24c32febc7c6a0e9287e2f858c160db2ed940d9bc1af747dc728b8f7205abd4\",\"git_blob\":\"a8321bd112a7336c59ccef10ee405f2daf864141\"}},{\"path\":\"continuation144/archive/restore_metadata_custody.py\",\"identity\":{\"bytes\":14042,\"sha256\":\"dd7450f381e576b922ceb25d964edf0f09ab213d83c26fece491b38d7ff3e393\",\"git_blob\":\"bb10cdf3d0faea563ec49a5043917fa13a1c4d28\"}},{\"path\":\"continuation144/archive/batch_ledger.py\",\"identity\":{\"bytes\":132932,\"sha256\":\"ae70b17ab070a0e6310ce8199d07b5470b3abff5351fc019d9cdd176000e3b89\",\"git_blob\":\"802b8e72376a138350c21e15dd0ef2e3c14c72f1\"}},{\"path\":\"continuation144/archive/append_metadata_input.py\",\"identity\":{\"bytes\":117348,\"sha256\":\"2b80e061eed98ba61e7f0bf59d69fe4acf6d1a75363b7ead2ad30efff4d057a1\",\"git_blob\":\"9cd091ce4a4c47e8302160b9466841fa2d31d48d\"}},{\"path\":\"continuation144/archive/continue_normalized_suffix.py\",\"identity\":{\"bytes\":99536,\"sha256\":\"edb6d307565b72c4c35989dbcad7210161733ae70603731351a3ac283635d551\",\"git_blob\":\"980f60dfc828b86d79cc6ee918bfe5642a187e50\"}},{\"path\":\"continuation144/archive/source-contract.json\",\"identity\":{\"bytes\":11861,\"sha256\":\"afc81c8522eeb1f0c95df91d24c5e07de9ce91b64809c8c237f3b6556c6d4094\",\"git_blob\":\"9a60b923c34cd98346699fb60f8e477204342143\"}},{\"path\":\"continuation144/archive/test_append_accepted_ledger.py\",\"identity\":{\"bytes\":25248,\"sha256\":\"7d7d9728624c2396e27cc46227dc914222093a840ad2d7ee130639ffa6bc101c\",\"git_blob\":\"233ea6fb64e9d11225edb062300f967bedbee13e\"}},{\"path\":\"continuation144/archive/generation_runner.py\",\"identity\":{\"bytes\":39997,\"sha256\":\"9ed81e236f74261ddb934bfdac2ee152fffeb0b5859f3178b8aefbe3fe7a3da3\",\"git_blob\":\"ac3fd6311a084c049cef0809f43d7c03a2eec355\"}},{\"path\":\"continuation144/archive/outercatalog_driver.py\",\"identity\":{\"bytes\":51755,\"sha256\":\"e8c62a91f2fbb27c6c932895de57dee43a21797e79523d173dbca0323ada2a28\",\"git_blob\":\"cce6969b18d8f4926751d9afee9deb9bb56573f1\"}},{\"path\":\"continuation144/archive/original_recovery_reader.py\",\"identity\":{\"bytes\":67514,\"sha256\":\"a077346309deb24ed0ab8723da04d251a80e5f9b7546b67351fbabf850766c6b\",\"git_blob\":\"d3c50eb7bd07233659655c95393070f5ccb80fe4\"}},{\"path\":\"continuation144/archive/continuation_runtime.py\",\"identity\":{\"bytes\":25521,\"sha256\":\"8cf50c018d68c10c88d6f3232173019e3d4dde1011209aee239d2b4fe1f8b159\",\"git_blob\":\"57340dcecdc2a0ac8fc65cb3da56e1c39f319291\"}},{\"path\":\"continuation144/archive/fixed-stage-plans.json\",\"identity\":{\"bytes\":149104,\"sha256\":\"b6d562e2aad2780427d24c75d10824afbac5d2cd9efef373d08b41256bf92c3a\",\"git_blob\":\"a628793f10c78b3af6829cb0a25fad0cb4399033\"}},{\"path\":\"continuation144/archive/runtime-spec.json\",\"identity\":{\"bytes\":34894,\"sha256\":\"79c65eab6502b52cee4da3de635d3b0e61e68184509e90db1cc3d220635c0765\",\"git_blob\":\"90adb38fc4807e613c0d56d0b8c7ca8578d7bfd9\"}},{\"path\":\"continuation144/archive/integration_controller.py\",\"identity\":{\"bytes\":99306,\"sha256\":\"9996c3a7c86649dc97c60c663ba4124d6fa6ab4a0e802dbeae1574e21ce38903\",\"git_blob\":\"6d5955379a113081d512bbc4154000ae96aa707b\"}},{\"path\":\"continuation144/archive/test_integration_controller.py\",\"identity\":{\"bytes\":19377,\"sha256\":\"f291067c4c4791e62c1cb300dae69b996254171cabfc6b95160d7ff15a11bacd\",\"git_blob\":\"bc2c66ef784897b3d2c8d75e407b3ddd2cf4a863\"}}],\"suites\":[{\"name\":\"wrapper-batch\",\"report\":\"wrapper-batch-cases.json\",\"report_schema\":\"p196.ledger-append.runtime.v1.owned-cases\",\"expected_methods\":[\"test01_exact_four_fixed_profiles\",\"test02_all_future_bindings_are_explicitly_null\",\"test03_unknown_stage_and_extra_output_refuse\",\"test04_pin_bytes_require_an_integer\",\"test05_pin_digest_and_field_domain_are_exact\",\"test06_paths_refuse_traversal_absolute_and_git\",\"test07_whole_file_missing_or_wrong_size_refuses\",\"test08_equal_length_corruption_is_rejected\",\"test09_complete_owned_bundle_copy\",\"test10_complete_owned_blob_delivery\",\"test11_complete_two_part_inverse\",\"test12_noncontiguous_or_boolean_parts_refuse\",\"test13_complete_part_sum_and_whole_hash_are_required\",\"test14_existing_destination_never_overwritten\",\"test15_extra_or_symlink_stage_leaf_refuses\",\"test16_static_file_count_is_bounded\",\"test17_existing_request_and_response_budgets_remain\",\"test18_selected_bundle_copy_cannot_retarget\",\"test19_batch_command_selects_exact_selection_SHA\",\"test20_later_commands_require_source_and_contract\",\"test21_restore_and_compose_input_domains_do_not_mix\",\"test22_complete_owned_case_receipts_keep_schemas\",\"test23_boolean_float_or_nonzero_case_counts_refuse\",\"test24_missing_duplicate_skipped_or_foreign_case_refuses\",\"test25_complete_owned_nine_output_join\",\"test26_missing_or_extra_output_refuses\",\"test27_native_or_incomplete_report_is_not_an_admission\",\"test28_actual_manifest_bound_is_checked_before_candidate\",\"test29_missing_DATA_or_input_contract_refuses\",\"test30_authority_cannot_select_a_different_predecessor\",\"test31_owned_control_requires_positive_exact_fences\",\"test32_expired_or_repeat_authority_refuses\",\"test33_nonexact_or_forced_push_is_not_authorized\",\"test34_existing_ref_or_main_write_is_never_selected\",\"test35_all_fixed_maps_fit_without_raising_caps\",\"test36_prior_library_variants_and_final_obligations_are_literal\"]},{\"name\":\"wrapper-suffix\",\"report\":\"wrapper-suffix-cases.json\",\"report_schema\":\"p196.ledger-append.runtime.v1.owned-cases\",\"expected_methods\":[\"test01_exact_four_fixed_profiles\",\"test02_all_future_bindings_are_explicitly_null\",\"test03_unknown_stage_and_extra_output_refuse\",\"test04_pin_bytes_require_an_integer\",\"test05_pin_digest_and_field_domain_are_exact\",\"test06_paths_refuse_traversal_absolute_and_git\",\"test07_whole_file_missing_or_wrong_size_refuses\",\"test08_equal_length_corruption_is_rejected\",\"test09_complete_owned_bundle_copy\",\"test10_complete_owned_blob_delivery\",\"test11_complete_two_part_inverse\",\"test12_noncontiguous_or_boolean_parts_refuse\",\"test13_complete_part_sum_and_whole_hash_are_required\",\"test14_existing_destination_never_overwritten\",\"test15_extra_or_symlink_stage_leaf_refuses\",\"test16_static_file_count_is_bounded\",\"test17_existing_request_and_response_budgets_remain\",\"test18_selected_bundle_copy_cannot_retarget\",\"test19_batch_command_selects_exact_selection_SHA\",\"test20_later_commands_require_source_and_contract\",\"test21_restore_and_compose_input_domains_do_not_mix\",\"test22_complete_owned_case_receipts_keep_schemas\",\"test23_boolean_float_or_nonzero_case_counts_refuse\",\"test24_missing_duplicate_skipped_or_foreign_case_refuses\",\"test25_complete_owned_nine_output_join\",\"test26_missing_or_extra_output_refuses\",\"test27_native_or_incomplete_report_is_not_an_admission\",\"test28_actual_manifest_bound_is_checked_before_candidate\",\"test29_missing_DATA_or_input_contract_refuses\",\"test30_authority_cannot_select_a_different_predecessor\",\"test31_owned_control_requires_positive_exact_fences\",\"test32_expired_or_repeat_authority_refuses\",\"test33_nonexact_or_forced_push_is_not_authorized\",\"test34_existing_ref_or_main_write_is_never_selected\",\"test35_all_fixed_maps_fit_without_raising_caps\",\"test36_prior_library_variants_and_final_obligations_are_literal\"]},{\"name\":\"wrapper-normalized\",\"report\":\"wrapper-normalized-cases.json\",\"report_schema\":\"p196.ledger-append.runtime.v1.owned-cases\",\"expected_methods\":[\"test01_exact_four_fixed_profiles\",\"test02_all_future_bindings_are_explicitly_null\",\"test03_unknown_stage_and_extra_output_refuse\",\"test04_pin_bytes_require_an_integer\",\"test05_pin_digest_and_field_domain_are_exact\",\"test06_paths_refuse_traversal_absolute_and_git\",\"test07_whole_file_missing_or_wrong_size_refuses\",\"test08_equal_length_corruption_is_rejected\",\"test09_complete_owned_bundle_copy\",\"test10_complete_owned_blob_delivery\",\"test11_complete_two_part_inverse\",\"test12_noncontiguous_or_boolean_parts_refuse\",\"test13_complete_part_sum_and_whole_hash_are_required\",\"test14_existing_destination_never_overwritten\",\"test15_extra_or_symlink_stage_leaf_refuses\",\"test16_static_file_count_is_bounded\",\"test17_existing_request_and_response_budgets_remain\",\"test18_selected_bundle_copy_cannot_retarget\",\"test19_batch_command_selects_exact_selection_SHA\",\"test20_later_commands_require_source_and_contract\",\"test21_restore_and_compose_input_domains_do_not_mix\",\"test22_complete_owned_case_receipts_keep_schemas\",\"test23_boolean_float_or_nonzero_case_counts_refuse\",\"test24_missing_duplicate_skipped_or_foreign_case_refuses\",\"test25_complete_owned_nine_output_join\",\"test26_missing_or_extra_output_refuses\",\"test27_native_or_incomplete_report_is_not_an_admission\",\"test28_actual_manifest_bound_is_checked_before_candidate\",\"test29_missing_DATA_or_input_contract_refuses\",\"test30_authority_cannot_select_a_different_predecessor\",\"test31_owned_control_requires_positive_exact_fences\",\"test32_expired_or_repeat_authority_refuses\",\"test33_nonexact_or_forced_push_is_not_authorized\",\"test34_existing_ref_or_main_write_is_never_selected\",\"test35_all_fixed_maps_fit_without_raising_caps\",\"test36_prior_library_variants_and_final_obligations_are_literal\"]},{\"name\":\"wrapper-archive\",\"report\":\"wrapper-archive-cases.json\",\"report_schema\":\"p196.ledger-append.runtime.v1.owned-cases\",\"expected_methods\":[\"test01_exact_four_fixed_profiles\",\"test02_all_future_bindings_are_explicitly_null\",\"test03_unknown_stage_and_extra_output_refuse\",\"test04_pin_bytes_require_an_integer\",\"test05_pin_digest_and_field_domain_are_exact\",\"test06_paths_refuse_traversal_absolute_and_git\",\"test07_whole_file_missing_or_wrong_size_refuses\",\"test08_equal_length_corruption_is_rejected\",\"test09_complete_owned_bundle_copy\",\"test10_complete_owned_blob_delivery\",\"test11_complete_two_part_inverse\",\"test12_noncontiguous_or_boolean_parts_refuse\",\"test13_complete_part_sum_and_whole_hash_are_required\",\"test14_existing_destination_never_overwritten\",\"test15_extra_or_symlink_stage_leaf_refuses\",\"test16_static_file_count_is_bounded\",\"test17_existing_request_and_response_budgets_remain\",\"test18_selected_bundle_copy_cannot_retarget\",\"test19_batch_command_selects_exact_selection_SHA\",\"test20_later_commands_require_source_and_contract\",\"test21_restore_and_compose_input_domains_do_not_mix\",\"test22_complete_owned_case_receipts_keep_schemas\",\"test23_boolean_float_or_nonzero_case_counts_refuse\",\"test24_missing_duplicate_skipped_or_foreign_case_refuses\",\"test25_complete_owned_nine_output_join\",\"test26_missing_or_extra_output_refuses\",\"test27_native_or_incomplete_report_is_not_an_admission\",\"test28_actual_manifest_bound_is_checked_before_candidate\",\"test29_missing_DATA_or_input_contract_refuses\",\"test30_authority_cannot_select_a_different_predecessor\",\"test31_owned_control_requires_positive_exact_fences\",\"test32_expired_or_repeat_authority_refuses\",\"test33_nonexact_or_forced_push_is_not_authorized\",\"test34_existing_ref_or_main_write_is_never_selected\",\"test35_all_fixed_maps_fit_without_raising_caps\",\"test36_prior_library_variants_and_final_obligations_are_literal\"]}],\"original_request_state\":\"Root owns closed original LOG1 and one prospective original ZIP acquisition; ZIP0 before Root-reviewed activation.\",\"authority\":null,\"native_execution\":false}")
def exact_json(raw):
    def pairs(items):
        out = {}
        for key, value in items:
            if key in out:
                raise ValueError("duplicate original JSON key")
            out[key] = value
        return out
    def no_constant(_):
        raise ValueError("nonfinite original JSON")
    return json.loads(raw.decode("utf-8"), object_pairs_hook=pairs, parse_constant=no_constant)

def display_body(name, raw):
    limit = 65536
    take = raw[:limit]
    emit("FAILURE_BODY", {"path": name, "whole": pin(raw), "displayed_bytes": len(take),
                         "complete_display": len(take) == len(raw),
                         "utf8": take.decode("utf-8", "replace"),
                         "qualification": "The exact whole body is preserved in PAYLOAD frames and the original ZIP; this human display is bounded."})


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False)

def original_json(value):
    return (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n").encode("utf-8")

def need(ok, message):
    if not ok:
        raise ValueError(message)

def want_member(name):
    return True

def order_member(info):
    first = ("result.json", "wrapper-normalized-phase.json", "wrapper-normalized.log",
             "input-authentication.json", "unchanged-inputs.json")
    return (0, first.index(info.filename)) if info.filename in first else (1, info.filename)

def safe_member(entry, seen, total):
    path = PurePosixPath(entry.filename)
    if (entry.filename in seen or not entry.filename or path.is_absolute()
            or ".." in path.parts or "\\" in entry.filename or "\0" in entry.filename or entry.flag_bits & 1
            or entry.compress_type not in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED)):
        raise ValueError("invalid archive member")
    seen.add(entry.filename)
    mode = entry.external_attr >> 16
    if stat.S_ISLNK(mode) or (stat.S_IFMT(mode) not in (0, stat.S_IFREG, stat.S_IFDIR)):
        raise ValueError("archive special file")
    total += entry.file_size
    if entry.file_size > 67108864 or total > 268435456:
        raise ValueError("uncompressed original bound")
    return mode, total

def read_member(archive, entry):
    member = archive.read(entry)
    if len(member) != entry.file_size:
        raise ValueError("complete member length")
    return member

def check_cases(raw, suite):
    value = exact_json(raw)
    need(value.get("schema") == suite["report_schema"] and value.get("suite") == "wrapper",
         "exact original wrapper report schema")
    for key, expected in (("count", 36), ("failures", 0), ("errors", 0), ("skips", 0), ("native_commands", 0)):
        need(type(value.get(key)) is int and value[key] == expected, "strict original case count: " + key)
    need(value.get("methods") == ["owned_wrapper_cases.ContinuationTests." + name
                                  for name in suite["expected_methods"]]
         and value.get("complete") is True and value.get("successful") is True,
         "complete original successful36 method domain")
    return {"identity": pin(raw), "count": 36, "methods": value["methods"], "status": "PASSED"}

def inspect_members(payloads, rows, target):
    regular = [row for row in rows if not row["directory"]]
    by_path = {row["path"]: row for row in regular}
    need(len(regular) == len(by_path) == target["regular_members"] == 21,
         "exact21 original upload files")
    need(set(payloads) == set(by_path), "complete original member export")
    for name, raw in payloads.items():
        need(pin(raw) == by_path[name]["identity"], "complete member identity: " + name)
    need("result.json" in payloads, "complete original result")
    raw = payloads["result.json"]
    result = exact_json(raw)
    need(raw == original_json(target["expected_result"])
         and canonical(result) == canonical(target["expected_result"]),
         "exact original writer bytes and typed failed result")
    need(result["status"] == "FAILED" and result["passed_cases"] == 108 and result["expected_cases"] == 144,
         "original failure and108 validated cases retained")
    need(canonical(result["controls_before"]) == canonical(result["controls_after"]),
         "original controls stayed exact")
    original_files = {"files": target["expected_files"], "count": 91}
    for name, value in (("input-authentication.json", original_files),
                        ("unchanged-inputs.json", dict(original_files, unchanged=True))):
        need(name in payloads and payloads[name] == original_json(value),
             "complete original91 input authentication: " + name)
    phase_reports = []
    for phase, suite in zip(result["phases"], target["suites"], strict=True):
        name = phase["name"]
        need(name == suite["name"], "exact ordered profile")
        phase_path = name + "-phase.json"
        log_path = name + ".log"
        need(phase_path in payloads and payloads[phase_path] == original_json(phase),
             "whole original phase record: " + name)
        need(log_path in payloads and pin(payloads[log_path]) == phase["complete_log"],
             "whole original combined child stream: " + name)
        report = None
        if name != "wrapper-normalized":
            need(suite["report"] in payloads, "whole original successful case report")
            report = check_cases(payloads[suite["report"]], suite)
        phase_reports.append({"name": name, "status": phase["status"],
                              "validated_cases": phase["cases_passed"], "exit_code": phase["exit_code"],
                              "phase": pin(payloads[phase_path]), "combined_stdout_stderr": pin(payloads[log_path]),
                              "case_report": report, "cleanup": phase["cleanup"]})
    failure = result["phases"][2]
    need(failure["name"] == "wrapper-normalized" and failure["failure"]["type"] == "FileNotFoundError"
         and failure["exit_code"] == -9 and failure["cases_passed"] == 0,
         "exact parent observer exception retained")
    return {"schema": "p196.continuation144.original-diagnostic.v1",
            "original_result": pin(raw), "printed_result_antecedent": target["printed_result"],
            "original_status": result["status"], "original_validated_cases": result["passed_cases"],
            "original_expected_cases": result["expected_cases"], "phases": phase_reports,
            "original_parent_failure": failure["failure"],
            "normalized_report_present": "wrapper-normalized-cases.json" in payloads,
            "combined_streams_not_separate_stderr": True,
            "qualification": "Parent disk_bytes lstat FileNotFoundError is recorded; the explicit cleanup branch may kill a live child. Zero validated normalized cases does not mean no child test started. No OOM or intrinsic test failure is inferred.",
            "original_failure_preserved": True, "original_test_rerun": False,
            "recovery_native_execution": False, "native_acceptance": False, "production_authority": None,
            "ref_writes": 0}

def diagnostic_scope(payloads, rows):
    result = inspect_members(payloads, rows, TARGET)
    display_body("wrapper-normalized-phase.json", payloads["wrapper-normalized-phase.json"])
    display_body("wrapper-normalized.log", payloads["wrapper-normalized.log"])
    (OUT / "diagnostic.json").write_text(json.dumps(result, indent=2) + "\n")
    emit("DIAGNOSTIC", result)
    return result

def model_fixture():
    target = copy.deepcopy(TARGET)
    payloads = {}
    for index, phase in enumerate(target["expected_result"]["phases"]):
        raw = ("Synthetic bounded combined stream " + str(index) + "\n").encode()
        phase["complete_log"] = pin(raw)
        payloads[phase["name"] + ".log"] = raw
        payloads[phase["name"] + "-phase.json"] = original_json(phase)
        suite = target["suites"][index]
        if phase["name"] != "wrapper-normalized":
            payloads[suite["report"]] = original_json({
                "schema": suite["report_schema"], "suite": "wrapper", "count": 36,
                "failures": 0, "errors": 0, "skips": 0, "native_commands": 0,
                "methods": ["owned_wrapper_cases.ContinuationTests." + name for name in suite["expected_methods"]],
                "complete": True, "successful": True})
    payloads["result.json"] = original_json(target["expected_result"])
    files = {"files": target["expected_files"], "count": 91}
    payloads["input-authentication.json"] = original_json(files)
    payloads["unchanged-inputs.json"] = original_json(dict(files, unchanged=True))
    while len(payloads) < 21:
        payloads["synthetic-extra-" + str(len(payloads)) + ".txt"] = b"retained synthetic bytes\n"
    return target, payloads

def model_rows(payloads):
    return [{"path": name, "identity": pin(raw), "directory": False} for name, raw in payloads.items()]

class DiagnosticCases(unittest.TestCase):
    def test01_complete_model_keeps_failure_and_all_streams(self):
        target, payloads = model_fixture()
        result = inspect_members(payloads, model_rows(payloads), target)
        self.assertEqual(result["original_validated_cases"], 108)
        self.assertEqual([p["validated_cases"] for p in result["phases"]], [36, 36, 0, 36])
        self.assertTrue(result["original_failure_preserved"])
        self.assertFalse(result["original_test_rerun"])
        self.assertFalse(result["native_acceptance"])
        self.assertEqual(result["ref_writes"], 0)

    def test02_changed_original_result_bytes_refuse(self):
        target, payloads = model_fixture()
        payloads["result.json"] += b"\n"
        with self.assertRaises(ValueError):
            inspect_members(payloads, model_rows(payloads), target)

    def test03_changed_normalized_stream_refuses(self):
        target, payloads = model_fixture()
        payloads["wrapper-normalized.log"] += b"substitution"
        with self.assertRaises(ValueError):
            inspect_members(payloads, model_rows(payloads), target)

    def test04_missing_phase_or_child_stream_refuses(self):
        for name in ("wrapper-normalized.log", "wrapper-normalized-phase.json"):
            with self.subTest(name=name):
                target, payloads = model_fixture()
                del payloads[name]
                payloads["substitute.txt"] = b"not the required member"
                with self.assertRaises(ValueError):
                    inspect_members(payloads, model_rows(payloads), target)

    def test05_boolean_float_or_nonzero_case_counts_refuse(self):
        for key, value in (("count", True), ("count", 36.0), ("errors", 1), ("native_commands", True)):
            with self.subTest(key=key, value=value):
                target, payloads = model_fixture()
                name = "wrapper-batch-cases.json"
                body = exact_json(payloads[name]); body[key] = value
                payloads[name] = original_json(body)
                with self.assertRaises(ValueError):
                    inspect_members(payloads, model_rows(payloads), target)

    def test06_omitted_or_duplicate_method_refuses(self):
        for duplicate in (False, True):
            target, payloads = model_fixture()
            name = "wrapper-archive-cases.json"; body = exact_json(payloads[name])
            if duplicate:
                body["methods"][-1] = body["methods"][0]
            else:
                body["methods"].pop()
            payloads[name] = original_json(body)
            with self.assertRaises(ValueError):
                inspect_members(payloads, model_rows(payloads), target)

    def test07_changed_source_authentication_refuses(self):
        target, payloads = model_fixture()
        body = exact_json(payloads["unchanged-inputs.json"]); body["files"].pop()
        payloads["unchanged-inputs.json"] = original_json(body)
        with self.assertRaises(ValueError):
            inspect_members(payloads, model_rows(payloads), target)

    def test08_incomplete_duplicate_or_wrong_inventory_refuses(self):
        target, payloads = model_fixture()
        rows = model_rows(payloads)
        alternatives = [rows[:-1], rows + [rows[0]], copy.deepcopy(rows)]
        alternatives[-1][0]["identity"]["bytes"] += 1
        for altered in alternatives:
            with self.assertRaises(ValueError):
                inspect_members(payloads, altered, target)

    def test09_duplicate_json_or_nonfinite_refuses(self):
        for raw in (b'{"a":1,"a":2}', b'{"a":NaN}', b'{"a":Infinity}'):
            with self.assertRaises(ValueError):
                exact_json(raw)

    def test10_failure_promotion_or_wrong_provider_refuses(self):
        for key, value in (("status", "PASS_SYNTHETIC_ONLY"), ("passed_cases", 144),
                           ("native_acceptance", True), ("provider", {})):
            target, payloads = model_fixture()
            body = exact_json(payloads["result.json"]); body[key] = value
            payloads["result.json"] = original_json(body)
            with self.assertRaises(ValueError):
                inspect_members(payloads, model_rows(payloads), target)

    def test11_unsafe_archive_paths_modes_and_bounds_refuse(self):
        for name in ("../escape", "/absolute", "folder\\escape"):
            with self.subTest(name=name):
                with self.assertRaises(ValueError):
                    safe_member(zipfile.ZipInfo(name), set(), 0)
        entry = zipfile.ZipInfo("x")
        with self.assertRaises(ValueError):
            safe_member(entry, {"x"}, 0)
        for attr, value in (("external_attr", (stat.S_IFLNK | 0o777) << 16),
                            ("flag_bits", 1), ("compress_type", zipfile.ZIP_BZIP2),
                            ("file_size", 67108865)):
            bad = zipfile.ZipInfo("x"); setattr(bad, attr, value)
            with self.assertRaises(ValueError):
                safe_member(bad, set(), 0)
        entry.file_size = 1
        with self.assertRaises(ValueError):
            safe_member(entry, set(), 268435456)

    def test12_real_stored_zip_crc_corruption_refuses(self):
        buffer = io.BytesIO()
        payload = b"synthetic exact CRC payload"
        with zipfile.ZipFile(buffer, "w", compression=zipfile.ZIP_STORED) as archive:
            archive.writestr("x", payload)
        good = buffer.getvalue()
        with zipfile.ZipFile(io.BytesIO(good)) as archive:
            self.assertEqual(read_member(archive, archive.getinfo("x")), payload)
        altered = bytearray(good); offset = good.index(payload); altered[offset] ^= 1
        with zipfile.ZipFile(io.BytesIO(altered)) as archive:
            with self.assertRaises(zipfile.BadZipFile):
                read_member(archive, archive.getinfo("x"))

def run_offline_cases():
    names = sorted(name for name in DiagnosticCases.__dict__ if name.startswith("test"))
    need(len(names) == 12, "exact12 diagnostic case domain")
    suite = unittest.TestSuite(DiagnosticCases(name) for name in names)
    result = unittest.TextTestRunner(stream=sys.stdout, verbosity=2).run(suite)
    report = {"schema": "p196.continuation144.diagnostic-owned-cases.v1",
              "expected": 12, "ran": result.testsRun, "methods": names,
              "failures": len(result.failures), "errors": len(result.errors), "skips": len(result.skipped),
              "expected_failures": len(result.expectedFailures), "unexpected_successes": len(result.unexpectedSuccesses),
              "original_requests": 0, "native_execution": False, "production_authority": None}
    report["status"] = "PASSED" if (result.wasSuccessful() and result.testsRun == 12 and not result.skipped
                                   and not result.expectedFailures and not result.unexpectedSuccesses) else "FAILED"
    raw = original_json(report)
    (OUT / "owned-cases.json").write_bytes(raw)
    emit("OWNED_CASES", {"identity": pin(raw), "report": report})
    need(report["status"] == "PASSED", "all12 offline cases before original acquisition")

run_offline_cases()

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

opener = urllib.request.build_opener(NoRedirect)
headers = {"Authorization": "Bearer " + os.environ["P196_GITHUB_TOKEN"],
           "Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28",
           "User-Agent": "p196-fixed-diagnostic-artifact-reader"}
state = {"schema": "p196.organization.continuation144-original-data-recovery.v1", "status": "FAILED",
         "artifact_id": ARTIFACT, "run_id": RUN, "head_sha": HEAD,
         "metadata_requests": 0, "original_archive_requests": 0, "storage_requests": 0,
         "native_execution": False, "production_authority": None, "ref_writes": 0}
try:
    state["metadata_requests"] += 1
    with opener.open(urllib.request.Request(API, headers=headers), timeout=30) as response:
        metadata_raw = response.read(65537)
    if len(metadata_raw) > 65536:
        raise ValueError("metadata size bound")
    metadata = json.loads(metadata_raw)
    if not (metadata["id"] == ARTIFACT and metadata["name"] == NAME
            and metadata["size_in_bytes"] == EXPECTED_BYTES and metadata["expired"] is False
            and metadata["digest"] == "sha256:" + EXPECTED_SHA256
            and metadata["workflow_run"]["id"] == RUN
            and metadata["workflow_run"]["head_sha"] == HEAD
            and metadata["workflow_run"]["repository_id"] == 1417407400):
        raise ValueError("original artifact metadata mismatch")
    emit("METADATA", {"identity": pin(metadata_raw), "base64": base64.b64encode(metadata_raw).decode()})
    state["original_archive_requests"] += 1
    try:
        response = opener.open(urllib.request.Request(API + "/zip", headers=headers), timeout=30)
    except urllib.error.HTTPError as redirect:
        if redirect.code not in (301, 302, 303, 307, 308):
            raise
        location = redirect.headers.get("Location", "")
        target = urllib.parse.urlsplit(location)
        host = target.hostname or ""
        if (target.scheme != "https" or target.username or target.password or target.port not in (None, 443)
                or not (host.endswith(".blob.core.windows.net") or host.endswith(".githubusercontent.com")
                        or host.endswith(".actions.githubusercontent.com"))):
            raise ValueError("unexpected artifact storage host")
        state["storage_requests"] += 1
        response = opener.open(urllib.request.Request(location, headers={"User-Agent": headers["User-Agent"]}), timeout=30)
    with response:
        raw = response.read(EXPECTED_BYTES + 1)
    if len(raw) != EXPECTED_BYTES or hashlib.sha256(raw).hexdigest() != EXPECTED_SHA256:
        raise ValueError("complete original ZIP identity mismatch")
    (OUT / "original.zip").write_bytes(raw)
    emit_payload("original-zip", raw)
    state.update(archive=pin(raw), whole_archive_emitted=True)
    rows = []
    total = 0
    selected_bytes = 0
    selected_payloads = []
    payloads = {}
    archive_only_selected = []
    seen = set()
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        entries = archive.infolist()
        if len(entries) > 1024:
            raise ValueError("archive member count bound")
        for entry in sorted(entries, key=order_member):
            mode, total = safe_member(entry, seen, total)
            member = read_member(archive, entry)
            row = {"path": entry.filename, "identity": pin(member), "crc32": entry.CRC,
                   "compressed_bytes": entry.compress_size, "compression": entry.compress_type,
                   "header_offset": entry.header_offset, "mode": mode, "directory": entry.is_dir()}
            rows.append(row)
            emit("MEMBER_DESCRIPTOR", row)
            if not entry.is_dir():
                if want_member(entry.filename) and len(member) <= SELECTED_MEMBER_LIMIT and selected_bytes + len(member) <= SELECTED_TOTAL_LIMIT:
                    emit_payload("member:" + entry.filename, member)
                    payloads[entry.filename] = member
                    selected_payloads.append({"path": entry.filename, "identity": pin(member)})
                    selected_bytes += len(member)
                else:
                    archive_only_selected.append({"path": entry.filename, "identity": pin(member),
                                                  "reason": "Whole payload retained in the complete original archive; bounded diagnostic export omitted."})
    state.update(complete_member_CRC_reads=len(rows), members=len(rows), uncompressed_bytes=total,
                 selected_payloads=selected_payloads, selected_payload_bytes=selected_bytes,
                 selected_members_only_in_archive=archive_only_selected,
                 member_identities=[{"path": row["path"], "identity": row["identity"], "crc32": row["crc32"], "directory": row["directory"]} for row in rows])
    diagnostic = diagnostic_scope(payloads, rows)
    state["diagnostic"] = pin((OUT / "diagnostic.json").read_bytes())
    state.update(status="RECOVERED_COMPLETE_ORIGINAL_DATA_ONLY", archive=pin(raw),
                 whole_archive_emitted=True, complete_member_CRC_reads=len(rows),
                 selected_payloads=selected_payloads, selected_payload_bytes=selected_bytes,
                 selected_members_only_in_archive=archive_only_selected,
                 native_acceptance=False, original_attempt_status="FAILED",
                 members=len(rows), uncompressed_bytes=total,
                 member_identities=[{"path": row["path"], "identity": row["identity"], "crc32": row["crc32"], "directory": row["directory"]} for row in rows])
except BaseException as exc:
    state["failure"] = {"type": type(exc).__name__, "message": str(exc)}
finally:
    (OUT / "receipt.json").write_text(json.dumps(state, indent=2) + "\n")
    emit("RECEIPT", state)
signal.alarm(0)
raise SystemExit(0 if state["status"] == "RECOVERED_COMPLETE_ORIGINAL_DATA_ONLY" else 1)
