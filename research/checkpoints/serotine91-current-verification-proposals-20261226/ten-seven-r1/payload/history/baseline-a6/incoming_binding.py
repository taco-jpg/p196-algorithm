"""Pure-data original Incoming full2 batch-context validator.

Original index 1 follows the accepted CenterGap prefix. The original two old
imports and every prior-stage receipt remain bound. Only Foundation, RepeatZero
and Incoming are restored for the new pair. This module performs no process,
network, ref, provider-archive or acceptance action.
"""
import hashlib
import json
import math
from pathlib import PurePosixPath

FOUNDATION = "P196.Foundations.LychrelDigitSums"
REPEAT_ZERO = "P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero"
INCOMING = "P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming"
ORIGINAL_MODULES = ["P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroCenterGap","P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming","P196.Direct196Nongrowth.ElevenFiveFourZeroPreviousQColumnFilter"]
ORIGINAL_COUNTS = [1, 2, 1]
ORIGINAL_INDEX = 1
ORIGINAL_CANDIDATE = "4dae1f189b95a90eada5f9ec0b7fde9a31fca584"
ORIGINAL_CARRIER = "644911635ebfe5ce873e90a3e272bb16eeab30a6"
ORIGINAL_RUN = "51917488653"
ORIGINAL_JOB = 160516686019
ORIGINAL_CONTROLLER = "6d542bfa9d222725fd1b067e7be208839810b94a"
ORIGINAL_CONTROLLER_REVIEW = "4bd00fafb0d40c26b6e3671d4883fc457908ee57"
ORIGINAL_FILES = json.loads(r'''{"source":{"path":"reports/research/Direct196Nongrowth/ZeroFollowingThreeR1/51917488653_1/original/r91-zero-following-three-r1-run/work/P196/Direct196Nongrowth/ElevenFiveFourFiveRepeatZeroIncoming.lean","bytes":16252,"sha256":"40a78086405f3f0d80e7c087516952581d2e48245968023e38bbe524c7efab86","git_blob":"3e01f1fd7cb5d71150385b7d5a8d64ba5dfe2c87","commit":"644911635ebfe5ce873e90a3e272bb16eeab30a6","original_path":"r91-zero-following-three-r1-run/work/P196/Direct196Nongrowth/ElevenFiveFourFiveRepeatZeroIncoming.lean"},"audit":{"path":"reports/research/Direct196Nongrowth/ZeroFollowingThreeR1/51917488653_1/original/r91-zero-following-three-r1-run/modules/01-ElevenFiveFourFiveRepeatZeroIncoming/ImportedAudit.lean","bytes":4598,"sha256":"c6b7530d7f57e9b02233f9c18b96b95d3534cd8e385b5acdaa34a2c8bc995423","git_blob":"13bd89202917c050b11127810dea99386421af04","commit":"644911635ebfe5ce873e90a3e272bb16eeab30a6","original_path":"r91-zero-following-three-r1-run/modules/01-ElevenFiveFourFiveRepeatZeroIncoming/ImportedAudit.lean"},"module_result":{"path":"reports/research/Direct196Nongrowth/ZeroFollowingThreeR1/51917488653_1/original/r91-zero-following-three-r1-run/modules/01-ElevenFiveFourFiveRepeatZeroIncoming/result.json","bytes":10329,"sha256":"da2a25c94cb706b882d2c3945d066dd1fee7eb275543568f4e636dddbc527563","git_blob":"0aa4b31b355e07069b44f1f8bc235031684095ae","commit":"644911635ebfe5ce873e90a3e272bb16eeab30a6","original_path":"r91-zero-following-three-r1-run/modules/01-ElevenFiveFourFiveRepeatZeroIncoming/result.json"},"root_result":{"path":"reports/research/Direct196Nongrowth/ZeroFollowingThreeR1/51917488653_1/original/r91-zero-following-three-r1-run/result.json","bytes":26801,"sha256":"61305b08b7ee0fc19fc1fa5d4c6dca00c3e4e2c1f8657eda45686af10c052750","git_blob":"6f36404e5c4e7178c18f07f4f3cce665c8a1b220","commit":"644911635ebfe5ce873e90a3e272bb16eeab30a6","original_path":"r91-zero-following-three-r1-run/result.json"},"module_control":{"path":"reports/research/Direct196Nongrowth/ZeroFollowingThreeR1/51917488653_1/original/r91-zero-following-three-r1-run/modules/01-ElevenFiveFourFiveRepeatZeroIncoming/evidence/control.json","bytes":6420,"sha256":"9ebe3c7ca4f603e3462ef2020718c58797a07ca70c9023132ff55bc823edcfca","git_blob":"f88a4b6f9953bf87c7fb1908dd6ec01980719720","commit":"644911635ebfe5ce873e90a3e272bb16eeab30a6","original_path":"r91-zero-following-three-r1-run/modules/01-ElevenFiveFourFiveRepeatZeroIncoming/evidence/control.json"},"prepared_control":{"path":"reports/research/Direct196Nongrowth/ZeroFollowingThreeR1/51917488653_1/original/r91-zero-following-three-r1-prepare/packet/control.json","bytes":47223,"sha256":"d5f2905042223b73ab724bbbe6785e21cc87264e92fd1ceae87b617229d7b172","git_blob":"02f223011c2fe3748a02185cb7c4770249d791b8","commit":"644911635ebfe5ce873e90a3e272bb16eeab30a6","original_path":"r91-zero-following-three-r1-prepare/packet/control.json"},"run_control":{"path":"reports/research/Direct196Nongrowth/ZeroFollowingThreeR1/51917488653_1/original/r91-zero-following-three-r1-run/control.json","bytes":47700,"sha256":"98e0b62f16b7164b75c1da9288eac07188458241c57cbfe42a8bcf2428ee7a93","git_blob":"9ada847d00900c91a2cf39964b1e5e9dfff170ee","commit":"644911635ebfe5ce873e90a3e272bb16eeab30a6","original_path":"r91-zero-following-three-r1-run/control.json"},"dependency_reuse":{"path":"reports/research/Direct196Nongrowth/ZeroFollowingThreeR1/51917488653_1/original/r91-zero-following-three-r1-run/modules/01-ElevenFiveFourFiveRepeatZeroIncoming/evidence/dependency-reuse.json","bytes":1223,"sha256":"e8996ad7a969ff027f719e3153e946397f940fef476287cd582a2e70d2b71690","git_blob":"5aa6228259cadd25c8bfa4d9d9eca26c8209e1da","commit":"644911635ebfe5ce873e90a3e272bb16eeab30a6","original_path":"r91-zero-following-three-r1-run/modules/01-ElevenFiveFourFiveRepeatZeroIncoming/evidence/dependency-reuse.json"},"compile":{"path":"reports/research/Direct196Nongrowth/ZeroFollowingThreeR1/51917488653_1/original/r91-zero-following-three-r1-run/modules/01-ElevenFiveFourFiveRepeatZeroIncoming/evidence/compile.json","bytes":1269,"sha256":"feddad8e2560fff516631be698b951a42ea8be3680c68340fdb44f91ef29a567","git_blob":"2509fe2c571d4f363be0cb68e593f7364b05d7bc","commit":"644911635ebfe5ce873e90a3e272bb16eeab30a6","original_path":"r91-zero-following-three-r1-run/modules/01-ElevenFiveFourFiveRepeatZeroIncoming/evidence/compile.json"},"compile_log":{"path":"reports/research/Direct196Nongrowth/ZeroFollowingThreeR1/51917488653_1/original/r91-zero-following-three-r1-run/modules/01-ElevenFiveFourFiveRepeatZeroIncoming/evidence/compile.log","bytes":304,"sha256":"a3ebc8af083d336ea632069a1e2f9da573b7e7968c55ca48337ecedd452eccad","git_blob":"009080c1d72e37406b014f95a4b7b5e8350bf4e3","commit":"644911635ebfe5ce873e90a3e272bb16eeab30a6","original_path":"r91-zero-following-three-r1-run/modules/01-ElevenFiveFourFiveRepeatZeroIncoming/evidence/compile.log"},"replay":{"path":"reports/research/Direct196Nongrowth/ZeroFollowingThreeR1/51917488653_1/original/r91-zero-following-three-r1-run/modules/01-ElevenFiveFourFiveRepeatZeroIncoming/evidence/replay.json","bytes":1139,"sha256":"2b552416541a31b30fb446f3d6aaf37ca9a4d2badfdd93dba261995c3bd3c60a","git_blob":"9f4c37e2dc310f45622bf50425e45cd0a779c9f8","commit":"644911635ebfe5ce873e90a3e272bb16eeab30a6","original_path":"r91-zero-following-three-r1-run/modules/01-ElevenFiveFourFiveRepeatZeroIncoming/evidence/replay.json"},"replay_log":{"path":"reports/research/Direct196Nongrowth/ZeroFollowingThreeR1/51917488653_1/original/r91-zero-following-three-r1-run/modules/01-ElevenFiveFourFiveRepeatZeroIncoming/evidence/replay.log","bytes":71,"sha256":"a189f9e842cf77e5f98e91cd743acbe8a730720579996b4f89aa573177a7693c","git_blob":"34a6fb8e9a5cb16df49b4c70696dd9a948200e24","commit":"644911635ebfe5ce873e90a3e272bb16eeab30a6","original_path":"r91-zero-following-three-r1-run/modules/01-ElevenFiveFourFiveRepeatZeroIncoming/evidence/replay.log"},"audit_record":{"path":"reports/research/Direct196Nongrowth/ZeroFollowingThreeR1/51917488653_1/original/r91-zero-following-three-r1-run/modules/01-ElevenFiveFourFiveRepeatZeroIncoming/evidence/audit.json","bytes":1212,"sha256":"7b0ff4101e08e0ca3bbfc1ab2c6ff6a6802ed321e9b4cbd2c7cce1694440dd86","git_blob":"3098021d8ef311190df40acf6ed3e33b7f91af9f","commit":"644911635ebfe5ce873e90a3e272bb16eeab30a6","original_path":"r91-zero-following-three-r1-run/modules/01-ElevenFiveFourFiveRepeatZeroIncoming/evidence/audit.json"},"audit_log":{"path":"reports/research/Direct196Nongrowth/ZeroFollowingThreeR1/51917488653_1/original/r91-zero-following-three-r1-run/modules/01-ElevenFiveFourFiveRepeatZeroIncoming/evidence/audit.log","bytes":304,"sha256":"a3ebc8af083d336ea632069a1e2f9da573b7e7968c55ca48337ecedd452eccad","git_blob":"009080c1d72e37406b014f95a4b7b5e8350bf4e3","commit":"644911635ebfe5ce873e90a3e272bb16eeab30a6","original_path":"r91-zero-following-three-r1-run/modules/01-ElevenFiveFourFiveRepeatZeroIncoming/evidence/audit.log"},"runtime_receipt":{"path":"reports/research/Direct196Nongrowth/ZeroFollowingThreeR1/51917488653_1/original/r91-zero-following-three-r1-runtime-receipt.json","bytes":1324,"sha256":"424e7aab4123849ffb260cfcbf6d7933504b8c0ecdb76401e21b20e0401cc739","git_blob":"9f78bc53ebd0d7df1b3eda16a5f27a239632cae2","commit":"644911635ebfe5ce873e90a3e272bb16eeab30a6","original_path":"r91-zero-following-three-r1-runtime-receipt.json"},"original_input":{"path":"reports/research/Direct196Nongrowth/ZeroFollowingThreeR1/51917488653_1/original/r91-zero-following-three-r1-prepare/packet/provenance/input.json","bytes":39999,"sha256":"7bb9d2de79e26f0d06443214487de098a4293fe90438509d7b260e7d18b735c1","git_blob":"541297834aec4e19bc74f06338c586dadedc363e","commit":"644911635ebfe5ce873e90a3e272bb16eeab30a6","original_path":"r91-zero-following-three-r1-prepare/packet/provenance/input.json"},"foundation_copy":{"path":"reports/research/Direct196Nongrowth/ZeroFollowingThreeR1/51917488653_1/original/r91-zero-following-three-r1-prepare/packet/provenance/FOUNDATION_COPY_RECEIPT.json","bytes":893,"sha256":"ebb7eb2d63778dde327894a322eab5d7daea7a1cf4ef1a38ec37f9a37e3c6b14","git_blob":"3ed43053bd1da4b9903b50079c32074d65c5f60b","commit":"644911635ebfe5ce873e90a3e272bb16eeab30a6","original_path":"r91-zero-following-three-r1-prepare/packet/provenance/FOUNDATION_COPY_RECEIPT.json"},"repeat_zero_copy":{"path":"reports/research/Direct196Nongrowth/ZeroFollowingThreeR1/51917488653_1/original/r91-zero-following-three-r1-prepare/packet/provenance/REPEAT_ZERO_COPY_RECEIPT.json","bytes":5455,"sha256":"0b650c8daf1cfb36a2da480174af52cc58b9dfe577b236dcdc9412b77bafadab","git_blob":"bbaad2cabe7f87986f307133b333c6d32d2be415","commit":"644911635ebfe5ce873e90a3e272bb16eeab30a6","original_path":"r91-zero-following-three-r1-prepare/packet/provenance/REPEAT_ZERO_COPY_RECEIPT.json"},"prefix_source":{"path":"reports/research/Direct196Nongrowth/ZeroFollowingThreeR1/51917488653_1/original/r91-zero-following-three-r1-run/work/P196/Direct196Nongrowth/ElevenFiveFourFiveRepeatZeroCenterGap.lean","bytes":4057,"sha256":"427a2e16ebe2828385cb4e200730be13750a171dc2f1b692f4a1f5eaf1ca9871","git_blob":"e31d9bb8da5879d75f5a837fc339760360292f34","commit":"644911635ebfe5ce873e90a3e272bb16eeab30a6","original_path":"r91-zero-following-three-r1-run/work/P196/Direct196Nongrowth/ElevenFiveFourFiveRepeatZeroCenterGap.lean"},"prefix_audit":{"path":"reports/research/Direct196Nongrowth/ZeroFollowingThreeR1/51917488653_1/original/r91-zero-following-three-r1-run/modules/00-ElevenFiveFourFiveRepeatZeroCenterGap/ImportedAudit.lean","bytes":1291,"sha256":"ba31643021b2622e6ffc6537e62b4adfda5eff9f5efe290704454c9d1e8971b8","git_blob":"d616bea146e6116ad19612d0fa3bc8622cde4ed1","commit":"644911635ebfe5ce873e90a3e272bb16eeab30a6","original_path":"r91-zero-following-three-r1-run/modules/00-ElevenFiveFourFiveRepeatZeroCenterGap/ImportedAudit.lean"},"prefix_result":{"path":"reports/research/Direct196Nongrowth/ZeroFollowingThreeR1/51917488653_1/original/r91-zero-following-three-r1-run/modules/00-ElevenFiveFourFiveRepeatZeroCenterGap/result.json","bytes":6483,"sha256":"9b363b41e2cda9fb29e163b99f2d73741e91366a2ed5512ff69a5f22fe32b0c2","git_blob":"a3c1313a120bafe5f195818ee96e8ee387c8ee99","commit":"644911635ebfe5ce873e90a3e272bb16eeab30a6","original_path":"r91-zero-following-three-r1-run/modules/00-ElevenFiveFourFiveRepeatZeroCenterGap/result.json"},"prefix_module_control":{"path":"reports/research/Direct196Nongrowth/ZeroFollowingThreeR1/51917488653_1/original/r91-zero-following-three-r1-run/modules/00-ElevenFiveFourFiveRepeatZeroCenterGap/evidence/control.json","bytes":2782,"sha256":"7b53e51ecfe5279f1ee9123dbd466b34d620990087ae30fc486ecd9a9c362abe","git_blob":"249caf418cd51566dabf72d26fa1536523e5ead8","commit":"644911635ebfe5ce873e90a3e272bb16eeab30a6","original_path":"r91-zero-following-three-r1-run/modules/00-ElevenFiveFourFiveRepeatZeroCenterGap/evidence/control.json"},"prefix_dependency_reuse":{"path":"reports/research/Direct196Nongrowth/ZeroFollowingThreeR1/51917488653_1/original/r91-zero-following-three-r1-run/modules/00-ElevenFiveFourFiveRepeatZeroCenterGap/evidence/dependency-reuse.json","bytes":855,"sha256":"f949eede954d5b9a84cfcaf964fa907f570e75882a01a8440b7206ba78401e55","git_blob":"0726e253c83fad41310c8e81edd9ca12e60ad135","commit":"644911635ebfe5ce873e90a3e272bb16eeab30a6","original_path":"r91-zero-following-three-r1-run/modules/00-ElevenFiveFourFiveRepeatZeroCenterGap/evidence/dependency-reuse.json"},"prefix_compile":{"path":"reports/research/Direct196Nongrowth/ZeroFollowingThreeR1/51917488653_1/original/r91-zero-following-three-r1-run/modules/00-ElevenFiveFourFiveRepeatZeroCenterGap/evidence/compile.json","bytes":1271,"sha256":"3d260a8883e8b4b4c4349c4627930d99b7fb915b694761dc03348e3642746fc6","git_blob":"2be31273248be619b53d64638675da2348ef2a9c","commit":"644911635ebfe5ce873e90a3e272bb16eeab30a6","original_path":"r91-zero-following-three-r1-run/modules/00-ElevenFiveFourFiveRepeatZeroCenterGap/evidence/compile.json"},"prefix_compile_log":{"path":"reports/research/Direct196Nongrowth/ZeroFollowingThreeR1/51917488653_1/original/r91-zero-following-three-r1-run/modules/00-ElevenFiveFourFiveRepeatZeroCenterGap/evidence/compile.log","bytes":157,"sha256":"b0472689965b190d8e94db12c63016650206c897d1959cd4f4f048ed736457d7","git_blob":"4d7fd1164b7e1aa2262dc2eacf8efcb545d91204","commit":"644911635ebfe5ce873e90a3e272bb16eeab30a6","original_path":"r91-zero-following-three-r1-run/modules/00-ElevenFiveFourFiveRepeatZeroCenterGap/evidence/compile.log"},"prefix_replay":{"path":"reports/research/Direct196Nongrowth/ZeroFollowingThreeR1/51917488653_1/original/r91-zero-following-three-r1-run/modules/00-ElevenFiveFourFiveRepeatZeroCenterGap/evidence/replay.json","bytes":1139,"sha256":"0f79466dea4aa99747ef83355f27d2e882303068210bd7506f66aa00437e6df1","git_blob":"22564637d7712910221bb636ea075a8cbea6ea3e","commit":"644911635ebfe5ce873e90a3e272bb16eeab30a6","original_path":"r91-zero-following-three-r1-run/modules/00-ElevenFiveFourFiveRepeatZeroCenterGap/evidence/replay.json"},"prefix_replay_log":{"path":"reports/research/Direct196Nongrowth/ZeroFollowingThreeR1/51917488653_1/original/r91-zero-following-three-r1-run/modules/00-ElevenFiveFourFiveRepeatZeroCenterGap/evidence/replay.log","bytes":72,"sha256":"ff3af61e71fbf53f6d1ff5d4824fb3a2a7ef432ae59da7a5b74a6bd74af25732","git_blob":"e8f10e03bb45a7857611f7c66ab31716c9690320","commit":"644911635ebfe5ce873e90a3e272bb16eeab30a6","original_path":"r91-zero-following-three-r1-run/modules/00-ElevenFiveFourFiveRepeatZeroCenterGap/evidence/replay.log"},"prefix_audit_record":{"path":"reports/research/Direct196Nongrowth/ZeroFollowingThreeR1/51917488653_1/original/r91-zero-following-three-r1-run/modules/00-ElevenFiveFourFiveRepeatZeroCenterGap/evidence/audit.json","bytes":1213,"sha256":"112dc8d77e4a60bac20094d33e990016b177da9428b13941db67981917e82350","git_blob":"6e182e3091263063075a2f054068fc02e6949123","commit":"644911635ebfe5ce873e90a3e272bb16eeab30a6","original_path":"r91-zero-following-three-r1-run/modules/00-ElevenFiveFourFiveRepeatZeroCenterGap/evidence/audit.json"},"prefix_audit_log":{"path":"reports/research/Direct196Nongrowth/ZeroFollowingThreeR1/51917488653_1/original/r91-zero-following-three-r1-run/modules/00-ElevenFiveFourFiveRepeatZeroCenterGap/evidence/audit.log","bytes":157,"sha256":"b0472689965b190d8e94db12c63016650206c897d1959cd4f4f048ed736457d7","git_blob":"4d7fd1164b7e1aa2262dc2eacf8efcb545d91204","commit":"644911635ebfe5ce873e90a3e272bb16eeab30a6","original_path":"r91-zero-following-three-r1-run/modules/00-ElevenFiveFourFiveRepeatZeroCenterGap/evidence/audit.log"},"root_acceptance":{"bytes":59063,"sha256":"35868e8168695c2aa9a1625ae618a7913618218787a9ffdf9d257aafe15a4bf2","git_blob":"0a40b5f7847186e5184d78b9165679d085c8363b","commit":"644911635ebfe5ce873e90a3e272bb16eeab30a6","path":"reports/research/Direct196Nongrowth/ZeroFollowingThreeR1/51917488653_1/ROOT_ACCEPTANCE.json"},"object":{"bytes":2093992,"sha256":"9f522fbafcfa3ea445bba997222497adc872d30c41eeb35401131b29afbcb22c","git_blob":"bb98768f61e780f184d91aee4ee35113ebfc369e","commit":"644911635ebfe5ce873e90a3e272bb16eeab30a6","path":"reports/research/Direct196Nongrowth/ZeroFollowingThreeR1/51917488653_1/original/r91-zero-following-three-r1-run/work/P196/Direct196Nongrowth/ElevenFiveFourFiveRepeatZeroIncoming.olean","original_path":"r91-zero-following-three-r1-run/work/P196/Direct196Nongrowth/ElevenFiveFourFiveRepeatZeroIncoming.olean"}}''')
REQUIRED = tuple(ORIGINAL_FILES)
SOURCE_PIN = {"bytes":16252,"sha256":"40a78086405f3f0d80e7c087516952581d2e48245968023e38bbe524c7efab86","git_blob":"3e01f1fd7cb5d71150385b7d5a8d64ba5dfe2c87"}
OBJECT_PIN = {"bytes":2093992,"sha256":"9f522fbafcfa3ea445bba997222497adc872d30c41eeb35401131b29afbcb22c","git_blob":"bb98768f61e780f184d91aee4ee35113ebfc369e"}
AUDIT_PIN = {"bytes":4598,"sha256":"c6b7530d7f57e9b02233f9c18b96b95d3534cd8e385b5acdaa34a2c8bc995423","git_blob":"13bd89202917c050b11127810dea99386421af04"}
APPROVAL_PIN = {"bytes":59063,"sha256":"35868e8168695c2aa9a1625ae618a7913618218787a9ffdf9d257aafe15a4bf2","git_blob":"0a40b5f7847186e5184d78b9165679d085c8363b"}
CONTROL_PIN = {"bytes":47223,"sha256":"d5f2905042223b73ab724bbbe6785e21cc87264e92fd1ceae87b617229d7b172","git_blob":"02f223011c2fe3748a02185cb7c4770249d791b8"}
ROOT_PIN = {"bytes":26801,"sha256":"61305b08b7ee0fc19fc1fa5d4c6dca00c3e4e2c1f8657eda45686af10c052750","git_blob":"6f36404e5c4e7178c18f07f4f3cce665c8a1b220"}
DRIVER_SHA = "23ab4c0c9e160d29cba16877eaa579ab1afd45f957980b20622ee8d7bad20b49"
LIMITS = {"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200}
COMPILER = "/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"
CHECKER = "/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker"

def require(ok, message):
    if not ok:
        raise ValueError(message)

def pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}

def identity(descriptor):
    return {key:descriptor[key] for key in ("bytes","sha256","git_blob")}

def require_ready(spec):
    require(spec.get("status") == "READY_WITH_GENUINE_REPEAT_ZERO_AND_INCOMING_FULL2",
            "Genuine Incoming and RepeatZero must both be bound")
    bound = spec.get("accepted_incoming")
    require(isinstance(bound,dict) and bound.get("status") == "ROOT_ACCEPTED_ORIGINAL_INCOMING_FULL2",
            "Exact original Incoming acceptance is absent")
    require(bound.get("module") == INCOMING and bound.get("native_reruns") == 0,
            "Selected original module or zero-rerun scope differs")
    require(bound.get("source_candidate") == ORIGINAL_CANDIDATE
            and bound.get("carrier") == ORIGINAL_CARRIER
            and str(bound.get("workflow_run")) == ORIGINAL_RUN
            and bound.get("original_job") == ORIGINAL_JOB and bound.get("original_attempt") == 1,
            "Original candidate, custody carrier or run differs")
    require(bound.get("original_imports") == [REPEAT_ZERO]
            and bound.get("original_endpoint_count") == 2
            and bound.get("original_native_processes") == 3,
            "Original Incoming full2 source scope differs")
    require(bound.get("original_batch_index") == ORIGINAL_INDEX
            and bound.get("original_batch_modules") == ORIGINAL_MODULES
            and bound.get("original_endpoint_counts") == ORIGINAL_COUNTS
            and bound.get("original_batch_native_processes") == 9,
            "Whole original three-module context differs")
    require(bound.get("files") == ORIGINAL_FILES, "Exact original custody descriptors differ")
    expected_identity = {"status":"ACCEPTED_NATIVE_COMPILE_REPLAY_TYPE_AXIOM_AUDIT",
                         "source_sha256":SOURCE_PIN["sha256"],"object_sha256":OBJECT_PIN["sha256"]}
    require(bound.get("identity") == expected_identity and bound.get("object_bytes") == OBJECT_PIN["bytes"],
            "Accepted Incoming object or source identity differs")
    require(spec["dependencies"].get(INCOMING) == expected_identity,
            "Current copied Incoming identity differs")
    require(bound.get("original_dependencies") ==
            {name:spec["dependencies"][name] for name in (FOUNDATION,REPEAT_ZERO)},
            "Complete original two-old context differs")
    require(len(bound.get("original_accepted_prefix",[])) == 1
            and bound["original_accepted_prefix"][0]["module"] == ORIGINAL_MODULES[0],
            "Genuine original CenterGap prefix is required")
    approval = bound.get("root_approval",{})
    require(approval.get("decision") == "ACCEPTED_ORIGINAL_FULL2"
            and approval.get("module") == INCOMING
            and approval.get("artifact") == ORIGINAL_FILES["root_acceptance"],
            "Explicit Root original full2 approval differs")
    restoration = bound.get("restoration_scope",{})
    require(restoration.get("semantic_source_imports") == [REPEAT_ZERO]
            and restoration.get("restored_modules") == [FOUNDATION,REPEAT_ZERO,INCOMING]
            and restoration.get("original_prefix_modules") == [ORIGINAL_MODULES[0]]
            and restoration.get("original_prefix_objects_restored") is False,
            "Original-prefix validation must remain distinct from staged imports")
    return bound

def repeat_zero_view(spec):
    require_ready(spec)
    view = dict(spec)
    view["status"] = "READY_WITH_GENUINE_REPEAT_ZERO_FULL2"
    return view

def expected_audit(row):
    require(row["audit_layout"] == "batched", "Original audit layout differs")
    return row["audit_header"] + "\n".join(row["type_examples"]) + "\n" + "".join(
        "#print axioms " + endpoint + "\n" for endpoint in row["endpoints"])

def validate_incoming(spec, material, expected_row, parse_axioms):
    bound = require_ready(spec)
    require(set(material) == set(REQUIRED), "Complete original raw member set differs")
    for role, raw in material.items():
        descriptor = bound["files"][role]
        require(pin(raw) == identity(descriptor), "Exact original bytes differ: "+role)
        path = PurePosixPath(descriptor["path"])
        require(not path.is_absolute() and ".." not in path.parts and "\\" not in descriptor["path"]
                and path.as_posix() == descriptor["path"] and descriptor["commit"] == ORIGINAL_CARRIER,
                "Unsafe or mixed original custody location")
    require(pin(material["source"]) == SOURCE_PIN and pin(material["object"]) == OBJECT_PIN
            and pin(material["audit"]) == AUDIT_PIN
            and pin(material["root_acceptance"]) == APPROVAL_PIN
            and pin(material["prepared_control"]) == CONTROL_PIN
            and pin(material["root_result"]) == ROOT_PIN,
            "Selected original immutable authority differs")
    approval = json.loads(material["root_acceptance"])
    control = json.loads(material["prepared_control"])
    root = json.loads(material["root_result"])
    require(approval["schema"] == "p196-root-corrected-three-r1-original-acceptance-v1"
            and approval["status"] == "PASS_ROOT_ORIGINAL_NINE_STAGES_FULL4_SOURCE_TYPES_OBJECTS_AND_RUNTIME"
            and approval["candidate"] == ORIGINAL_CANDIDATE and str(approval["run"]) == ORIGINAL_RUN
            and approval["job"] == ORIGINAL_JOB and approval["attempt"] == 1
            and approval["controller"] == ORIGINAL_CONTROLLER
            and approval["controller_review"] == ORIGINAL_CONTROLLER_REVIEW,
            "Root approval is not this exact original run")
    require(approval["new_native_processes"] == 9 and approval["old_native_processes"] == 0
            and approval["root_check_count"] == 176 and approval["decoder_checks"] == 924
            and len(approval["checks"]) == 176 and all(check["passed"] for check in approval["checks"])
            and approval["owned_groups_after"] == approval["owned_groups_before"]+3
            and approval["original_log_acquisitions"] == 1
            and approval["original_archive_acquisitions"] == 0,
            "Published original decision scope differs")
    require(control["schema"] == "p196-r91-zero-following-three-control-v1"
            and control["status"] == "READY_WITH_GENUINE_REPEAT_ZERO_FULL2"
            and [row["module"] for row in control["modules"]] == ORIGINAL_MODULES
            and [len(row["endpoints"]) for row in control["modules"]] == ORIGINAL_COUNTS
            and control["modules"][1] == expected_row
            and expected_row["imports"] == [REPEAT_ZERO],
            "Original complete module order or selected full2 row differs")
    require(control["dependencies"] == bound["original_dependencies"]
            and control["accepted_repeat_zero"] == spec["accepted_repeat_zero"]
            and control["dependency_compilations"] == control["dependency_replays"] == 0,
            "Original accepted import context differs")
    require(control["runtime"] == spec["runtime"] and control["toolchain"] == spec["toolchain"]
            and control["checker_commit"] == spec["checker_commit"]
            and control["files"]["zero_following_three_gate.py"]["sha256"] == DRIVER_SHA,
            "Original driver/runtime identity differs")
    require(json.loads(material["run_control"]) == control,
            "Original prepare/run control JSON values differ")
    original_input = json.loads(material["original_input"])
    require(original_input["modules"] == control["modules"]
            and original_input["dependencies"] == control["dependencies"]
            and original_input["accepted_repeat_zero"] == control["accepted_repeat_zero"],
            "Original prepared-input context differs")
    require(json.loads(material["module_control"]) == expected_row
            and material["audit"].decode() == expected_audit(expected_row),
            "Whole original full2 audit or module row differs")
    reuse = json.loads(material["dependency_reuse"])
    require(reuse["original_dependencies"] == control["dependencies"]
            and reuse["accepted_prior_targets"] == bound["original_accepted_prefix"]
            and reuse["dependency_compilations"] == reuse["dependency_replays"] == 0,
            "Original Incoming dependency/prefix receipt differs")
    inventory = {item["path"]:item for item in approval["text_inventory"]}
    require(len(inventory) == len(approval["text_inventory"]), "Repeated original text path")
    for role, descriptor in bound["files"].items():
        if role not in ("object","root_acceptance"):
            require(identity(inventory[descriptor["original_path"]]) == identity(descriptor),
                    "Published original text inventory differs: "+role)
    require(root["status"] == "THREE_MODULES_FOUR_ENDPOINTS_PASS"
            and root["source_commit"] == ORIGINAL_CANDIDATE and str(root["workflow_run"]) == ORIGINAL_RUN
            and root["native_processes"] == 9
            and root["dependency_compilations"] == root["dependency_replays"] == 0
            and len(root["accepted_modules"]) == len(approval["modules"]) == 3
            and root["endpoints"] == [endpoint for row in control["modules"] for endpoint in row["endpoints"]]
            and len(root["endpoints"]) == 4 and len(approval["records"]) == 9,
            "Original complete result is not the exact full4 pass")
    work = PurePosixPath(json.loads(material["compile"])["cwd"])
    require(work.is_absolute() and str(work).endswith("/r91-zero-following-three-r1-run/work"),
            "Original work directory differs")
    for index,(entry,row,item) in enumerate(zip(approval["modules"],control["modules"],root["accepted_modules"])):
        require(entry["module"] == row["module"] == item["module"]
                and entry["endpoints"] == row["endpoints"] == item["endpoints"]
                and entry["full_types"] == row["type_examples"] == item["explicit_type_examples"]
                and entry["source"]["bytes"] == row["source_bytes"]
                and entry["source"]["sha256"] == row["source_sha256"] == item["source_sha256"]
                and entry["audit"]["bytes"] == row["audit_bytes"]
                and entry["audit"]["sha256"] == row["audit_sha256"] == item["audit_sha256"],
                "Original source, full intended types or audit differs")
        require(item["status"] == "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"
                and item["object_sha256"] == entry["object"]["sha256"]
                and item["object_bytes"] == entry["object"]["bytes"]
                and item["result_sha256"] == entry["result"]["sha256"]
                and item["full_type_examples"] == ORIGINAL_COUNTS[index]
                and item["control_sha256"] == CONTROL_PIN["sha256"] and item["driver_sha256"] == DRIVER_SHA
                and item["source_commit"] == ORIGINAL_CANDIDATE and str(item["workflow_run"]) == ORIGINAL_RUN
                and item["native_processes"] == 3
                and item["dependency_compilations"] == item["dependency_replays"] == 0,
                "Original accepted module result differs")
        require(entry["original_source_packet"] == item["original_source_packet_blob"] == row["source_origin"]["packet_blob"]
                and entry["independent_source_review"] == item["independent_source_review_blob"] == row["source_origin"]["review_blob"]
                and item["axioms"] == entry["axioms"],
                "Original source/review/axiom authority differs")
        short = row["module"].split(".")[-1]
        relative = "modules/%02d-" % index + short
        require(item["result_path"] == relative+"/result.json"
                and entry["source_path"] == "r91-zero-following-three-r1-run/work/"+row["module"].replace(".","/")+".lean"
                and entry["object_path"] == entry["source_path"][:-5]+".olean"
                and entry["audit_path"] == "r91-zero-following-three-r1-run/"+relative+"/ImportedAudit.lean"
                and entry["result_path"] == "r91-zero-following-three-r1-run/"+relative+"/result.json",
                "Original module paths differ")
        src = work/(row["module"].replace(".","/")+".lean")
        obj = src.with_suffix(".olean")
        audit = work.parent/relative/"ImportedAudit.lean"
        commands = [[COMPILER,"-DwarningAsError=true","-j1","-o",str(obj),str(src)],
                    [CHECKER,"-v",row["module"]],
                    [COMPILER,"-DwarningAsError=true","-j1",str(audit)]]
        require(len(item["records"]) == 3, "Original module stage count differs")
        for stage_index,stage in enumerate(("compile","replay","audit")):
            record = item["records"][stage_index]
            summary = approval["records"][3*index+stage_index]
            log_path = "r91-zero-following-three-r1-run/"+relative+"/evidence/"+stage+".log"
            require(record["stage"] == stage and record["status"] == "PASS" and record["exit_code"] == 0
                    and record["command"] == commands[stage_index] and record["cwd"] == str(work)
                    and record["LEAN_PATH"] == str(work) and record["LEAN_NUM_THREADS"] == "1"
                    and record["limits"] == LIMITS,
                    "Original stage, command or resource limits differ")
            require(record["source_sha256"] == row["source_sha256"]
                    and record["audit_source_sha256"] == row["audit_sha256"]
                    and record["object_sha256"] == entry["object"]["sha256"]
                    and record["object_bytes"] == entry["object"]["bytes"]
                    and record["log_sha256"] == inventory[log_path]["sha256"],
                    "Original stage source, audit, object or log differs")
            require(isinstance(record["seconds"],(int,float)) and math.isfinite(record["seconds"])
                    and record["seconds"] >= 0, "Invalid original duration")
            if stage == "compile":
                require("input_object_sha256" not in record, "Original compile reused a target object")
            else:
                require(record["input_object_sha256"] == record["object_sha256"],
                        "Original replay/audit changed the target object")
            require(summary["module"] == row["module"] and summary["stage"] == stage
                    and summary["command"] == record["command"]
                    and summary["seconds"] == record["seconds"]
                    and summary["source_sha256"] == record["source_sha256"]
                    and summary["object"] == entry["object"]
                    and summary["log"] == identity(inventory[log_path]),
                    "Root original stage summary differs")
    expected_prefix = [{"module":entry["module"],"source_sha256":entry["source"]["sha256"],
                        "object_sha256":entry["object"]["sha256"],"result_sha256":entry["result"]["sha256"]}
                       for entry in approval["modules"][:ORIGINAL_INDEX]]
    require(bound["original_accepted_prefix"] == expected_prefix,
            "Selected original accepted prefix differs")
    for index,prefix in ((0,"prefix_"),(1,"")):
        row = control["modules"][index]
        entry = approval["modules"][index]
        module_result_role = "prefix_result" if prefix else "module_result"
        records = [json.loads(material[prefix+role]) for role in ("compile","replay","audit_record")]
        result = json.loads(material[module_result_role])
        accepted = root["accepted_modules"][index]
        require(all(accepted[key] == value for key,value in result.items())
                and accepted["result_sha256"] == pin(material[module_result_role])["sha256"]
                and result["records"] == records,
                "Original raw module result or stages differ")
        require(pin(material[prefix+"source"]) == entry["source"]
                and pin(material[prefix+"audit"]) == entry["audit"]
                and material[prefix+"audit"].decode() == expected_audit(row)
                and json.loads(material[prefix+"module_control"]) == row,
                "Original prefix/selected source or full audit differs")
        dependency = json.loads(material[prefix+"dependency_reuse"])
        wanted_prefix = [{"module":prior["module"],"source_sha256":prior["source"]["sha256"],
                          "object_sha256":prior["object"]["sha256"],"result_sha256":prior["result"]["sha256"]}
                         for prior in approval["modules"][:index]]
        require(dependency["original_dependencies"] == control["dependencies"]
                and dependency["accepted_prior_targets"] == wanted_prefix
                and dependency["dependency_compilations"] == dependency["dependency_replays"] == 0,
                "Original raw accepted-prefix dependency receipt differs")
        for record,log_role in zip(records,("compile_log","replay_log","audit_log")):
            require(record["log_sha256"] == pin(material[prefix+log_role])["sha256"]
                    and record["dependency_reuse_sha256"] == pin(material[prefix+"dependency_reuse"])["sha256"],
                    "Original raw log or context receipt differs")
        axioms = parse_axioms(material[prefix+"audit_log"].decode(),row["endpoints"])
        require(result["axioms"] == entry["axioms"] == axioms,
                "Original complete prefix/selected axiom audit differs")
    require(approval["modules"][1] == bound["original_accepted_import"]
            and approval["modules"][1]["source"] == pin(material["source"])
            and approval["modules"][1]["object"] == pin(material["object"])
            and approval["modules"][1]["audit"] == pin(material["audit"])
            and approval["modules"][1]["result"] == pin(material["module_result"]),
            "Selected exact Root original acceptance differs")
    runtime = json.loads(material["runtime_receipt"])
    require(runtime["status"] == "EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH"
            and runtime["artifact_id"] == 17786433755
            and runtime["manifest_sha256"] == spec["runtime"]["manifest_sha256"]
            and runtime["export_receipt_sha256"] == spec["runtime"]["export_receipt_sha256"]
            and runtime["destination"] == "/workspace/scratch/ffba608bf883/native_runtime"
            and runtime["native_processes_launched"] == runtime["runtime_builds"]
            == runtime["p196_compilations"] == runtime["p196_replays"] == runtime["proof_acceptance_credit"] == 0,
            "Original runtime custody differs")
    foundation_copy = json.loads(material["foundation_copy"])
    repeat_copy = json.loads(material["repeat_zero_copy"])
    require(foundation_copy["native_processes"] == foundation_copy["dependency_compilations"]
            == foundation_copy["dependency_replays"] == foundation_copy["provider_proof_archives_downloaded"] == 0
            and foundation_copy["status"] == "EXACT_ORIGINAL_FOUNDATION_GIT_BLOBS_COPIED_NO_NATIVE",
            "Original Foundation copy receipt differs")
    require(repeat_copy["status"] == "EXACT_ORIGINAL_REPEAT_ZERO_FULL2_BATCH_CONTEXT_VALIDATED_COPY_ONLY"
            and repeat_copy["module"] == REPEAT_ZERO and repeat_copy["identity"] == spec["dependencies"][REPEAT_ZERO]
            and repeat_copy["original_accepted_prefix"] == spec["accepted_repeat_zero"]["original_accepted_prefix"]
            and repeat_copy["native_processes"] == repeat_copy["dependency_compilations"] == repeat_copy["dependency_replays"] == 0,
            "Original RepeatZero copy-only context differs")
    require(approval["absent"] == [{"path":"r91-zero-following-three-r1-run/work/"+name.replace(".","/")+".trace",
                                   "status":"ABSENT"} for name in ORIGINAL_MODULES],
            "Original absent traces were not preserved")
    return {"status":"EXACT_ORIGINAL_INCOMING_FULL2_BATCH_PREFIX_VALIDATED_COPY_ONLY",
            "module":INCOMING,"identity":bound["identity"],"source_candidate":ORIGINAL_CANDIDATE,
            "workflow_run":ORIGINAL_RUN,"original_batch_index":ORIGINAL_INDEX,
            "original_batch_modules":ORIGINAL_MODULES,"original_endpoint_counts":ORIGINAL_COUNTS,
            "original_dependencies":bound["original_dependencies"],
            "original_accepted_prefix":bound["original_accepted_prefix"],
            "restored_modules":[FOUNDATION,REPEAT_ZERO,INCOMING],
            "prefix_objects_restored":False,"original_files":{key:pin(value) for key,value in material.items()},
            "native_processes":0,"dependency_compilations":0,"dependency_replays":0}
