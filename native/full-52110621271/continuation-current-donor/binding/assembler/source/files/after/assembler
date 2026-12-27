#!/usr/bin/env python3
"""Exact bindingcb325 Git-object assembly. No binding parsing or source execution."""
import argparse
import base64
import binascii
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import signal
import stat
import sys
import time
import urllib.error
import urllib.request

FIXED = json.loads(r'''{"repository":"taco-jpg/p196-algorithm","workflow_branch":"maintenance/full521106-bindingcb325-materialize301-f19-r1","custody_branch":"maintenance/full521106-bindingcb325-custody301-f19-r1","index":{"bytes":11944,"sha256":"8f957beba53f87e0c2b3031e285d734e01fe23bc7dc468e655ec90040f78351f","git_blob":"f264e4621fe37e85a1e3e7c0d0df2fc0db0ebe26"},"whole":{"bytes":10619398,"sha256":"cfdb04fd46faf58dae9817969962168e790346b629579e178c5d8f112a27b376","git_blob":"cb325866c7745569c4b0fb77c677d68b76205de9"},"parts":[{"part":1,"byte_offset":0,"identity":{"bytes":262144,"sha256":"0b63347e001859d837ad24aa7da4f387593d7fb58c0f6390171e068e4c0e6c39","git_blob":"1f898efbbff0d0af9ffe3c1a943b1ccee1c290ec"}},{"part":2,"byte_offset":262144,"identity":{"bytes":5,"sha256":"48090583678eea5dde76d79c06db869dc723e293cd6f90ac54e53f726e9eb2f5","git_blob":"e80a47f3d500d34c09967234cc38c24356c3516b"}},{"part":3,"byte_offset":262149,"identity":{"bytes":262144,"sha256":"c790f1e511529912598243b5909a8c8367a680887625438a279aaadc02b2e1d6","git_blob":"576ba6436283e355531c42c888f608cd0c91cd8a"}},{"part":4,"byte_offset":524293,"identity":{"bytes":262144,"sha256":"1604453883c5a67d356bae5b94173193860c3980590fb21135c4c9a9f2847426","git_blob":"e46c232f6564b464bf988cf8331c77359d93fb96"}},{"part":5,"byte_offset":786437,"identity":{"bytes":262144,"sha256":"962cbdbcd4507a7aec3c368f472a8d46c9cee36d9dc7298b4b2115600b8d81c8","git_blob":"858287a9d2987cbc51c86724a72326daf7a3160a"}},{"part":6,"byte_offset":1048581,"identity":{"bytes":262144,"sha256":"f900ba285784688a3336970c05c72da9a52bd129b07e6626a3c1476e39423956","git_blob":"b8c1900a3588f5e678e8d24d3bf263303676c621"}},{"part":7,"byte_offset":1310725,"identity":{"bytes":262144,"sha256":"05ee876746dcece5f686ddb008ea72da1644be785987c1760e66d2c70d278e6f","git_blob":"c84a309fe8a5d3943300759ea6cf358935f34bcc"}},{"part":8,"byte_offset":1572869,"identity":{"bytes":262144,"sha256":"20ef6f3e6ff78336548f4939ac8e86c4e5d695f1dc4dcbead1591e837a6f4bae","git_blob":"92550274e192e8b76cc94b4e7139df078ef7c4b3"}},{"part":9,"byte_offset":1835013,"identity":{"bytes":262144,"sha256":"484ba23b2df2e68befa342c933937c675fd89362af97637b8ecfea36faa7551e","git_blob":"b718ce821c71f9d5e30850ee62352f2779afcd0d"}},{"part":10,"byte_offset":2097157,"identity":{"bytes":262144,"sha256":"b16361ee7a92fe6475a58977cd89c518de7ceeee0899caeaf0343b4787d35d85","git_blob":"2ca43f6deb686aa152d8f741720decb9112381da"}},{"part":11,"byte_offset":2359301,"identity":{"bytes":262144,"sha256":"7e7f69acaecebfb1d0d48439d2d19271418ad75ab1f6ad0232e9ffab900c485c","git_blob":"178fc18153d7b43953e37920932616c0e06e9b4b"}},{"part":12,"byte_offset":2621445,"identity":{"bytes":262144,"sha256":"21bca399ff0b92c11940455e7ad55cccf5d414e41177b05102f8e398a18c99f0","git_blob":"3b55a1c1ee23250d75e58583ea8d3e8fa8b83d85"}},{"part":13,"byte_offset":2883589,"identity":{"bytes":262144,"sha256":"915018d794ceffb7aeb624ddb65cdac0ff1f92ba2a48cc7a0d4c90fe46df2b14","git_blob":"561b837c387501b3914e979c3d901fc28cd46596"}},{"part":14,"byte_offset":3145733,"identity":{"bytes":262144,"sha256":"40ecbfd1401f2d4c746208ff2d77b0cfc8689cce12861f4c343039a3fa55dc09","git_blob":"6c3deb4ce504451afa904c7b0dbe5fb885155aee"}},{"part":15,"byte_offset":3407877,"identity":{"bytes":262144,"sha256":"51ee16640373286a95208a164b36d7387f2a927fbaf536ade034a5ff5418a555","git_blob":"cd434f274a19ef1dcccfedf8f70fbd28584f4f85"}},{"part":16,"byte_offset":3670021,"identity":{"bytes":262144,"sha256":"4b971d4e3530511886078c99e30b35cf5487a13e76a54e98807361ab750e62b1","git_blob":"9fda02b3f32198a13e8c64deee433f0434175dc1"}},{"part":17,"byte_offset":3932165,"identity":{"bytes":262144,"sha256":"bf9ecdbbe054fe5091a83d6409b301470c3cb92aa53a305efc3b96b7992578da","git_blob":"6803caed9e58d675a916d19c6c946cd758cb463b"}},{"part":18,"byte_offset":4194309,"identity":{"bytes":262144,"sha256":"2967254c4ccdf099e6d841083a6e65fae0c296204e9ada0f21f5ede8c3ac53dc","git_blob":"9e352136c2042dda1ccb2767c2e81d739d4ad686"}},{"part":19,"byte_offset":4456453,"identity":{"bytes":262144,"sha256":"1b9305175ec0d62c49c0463742e6ac7d9470d065815a3dba847ed0b6763c335e","git_blob":"428f41fb1c78cc60c6fce5d1e3d4e5a6826126c0"}},{"part":20,"byte_offset":4718597,"identity":{"bytes":262144,"sha256":"a3ddae45e0a8ef01eae9bfa9448cdaf1ea03e36518ff25aa4245a48dd323889c","git_blob":"ee868adc56153cda790bb8131d4461fd662fec41"}},{"part":21,"byte_offset":4980741,"identity":{"bytes":262144,"sha256":"7a023832765886d5d5e9c39ccba1b361c0ac2f721bbdeed6d662bde7afa1e535","git_blob":"70a5b44c4854b0eb5f347ff6098b7ec4f7ca48c0"}},{"part":22,"byte_offset":5242885,"identity":{"bytes":262144,"sha256":"5fd6a85d10278af12f7615a4f5de4afb7a2436c68dc095d45d4c8fa079f2da30","git_blob":"7bd4ad6a713794c481e51dbca5b196eb9f8e14cb"}},{"part":23,"byte_offset":5505029,"identity":{"bytes":262144,"sha256":"78c26e7908cb1bb8860028e94d971573e1fbad6d7deb465a43a10b3c919390f3","git_blob":"0393085bf99a858d534da3f3684fe6da89f3a207"}},{"part":24,"byte_offset":5767173,"identity":{"bytes":262144,"sha256":"d2ae85512c39eb5485193ac03745b3c7e5cc17765a6edcbc882c2d093bd40e85","git_blob":"e1badf475abb0d31a73e1cb2345340986073e3f0"}},{"part":25,"byte_offset":6029317,"identity":{"bytes":262144,"sha256":"d6592d3ee46f80a6d3d750e62c9d9189cccf0d0c0a5f0952fc398434c19839c4","git_blob":"aa7a220c2548b3fb963fb7cc2afd81cfe3f711da"}},{"part":26,"byte_offset":6291461,"identity":{"bytes":262144,"sha256":"6f728ef273522a17a02971682837f82f995c7cc1a505d1300159965c2e04a0e4","git_blob":"372f5d793d87d07bfe7e4300c33303ca1c76e1a8"}},{"part":27,"byte_offset":6553605,"identity":{"bytes":262144,"sha256":"04606d97d270275267ca621dc64e22febdc1cb24ea279871e5a33b21e22dfc66","git_blob":"c0fd6c1459ee7786325ff14661a2989a07dd266d"}},{"part":28,"byte_offset":6815749,"identity":{"bytes":262144,"sha256":"e7c1ee9378f22e6c9515ebc3f6831940e2c263b17755f309e8d7420a4e150916","git_blob":"af85e362d6a641e8557c87322acbe53655d30df1"}},{"part":29,"byte_offset":7077893,"identity":{"bytes":262144,"sha256":"4a24a87155777e16a7e298d398b4d8715a69648c694488fab4d969b7e46c67ed","git_blob":"e49e73696c660c2b1d227195b9d7829fbbead2a5"}},{"part":30,"byte_offset":7340037,"identity":{"bytes":262144,"sha256":"7043795878ca7308848c84846dfe974feff8e4e619884e7192be1d9483990374","git_blob":"2e95479372fdda075b7c2fccf99157f8ebee39b8"}},{"part":31,"byte_offset":7602181,"identity":{"bytes":262144,"sha256":"9a3a6ceb6aab467340c7c0509208eceee34df1931a2a3b7e82735537dcee30bf","git_blob":"b15089dde0968a69e8176f7658196eec9dd390a0"}},{"part":32,"byte_offset":7864325,"identity":{"bytes":262144,"sha256":"e74543def97ddf97c0dcb4dc906c37bacb11eb98f439134657e93eb01e24a14f","git_blob":"f2dcb1807bf70396efb7cf31d7707a14c1db1402"}},{"part":33,"byte_offset":8126469,"identity":{"bytes":262144,"sha256":"0d594642a589b5bbafe5129e13b9b01e6376a15c19f0dcbf1a396c312c60b718","git_blob":"952164547b2dfd105eba2a089be82295a8e1aac4"}},{"part":34,"byte_offset":8388613,"identity":{"bytes":262144,"sha256":"2e065e4dbed72e7eb05f4c79aa7a38dbbd8c2aab0be02418a4b3db2aa1e19cec","git_blob":"9c8ec1986e6afb47b518176dd47052a4e7836d42"}},{"part":35,"byte_offset":8650757,"identity":{"bytes":262144,"sha256":"69e030967a365734010c234b7602432b596642152fe8e6b71bd949ed65c3c201","git_blob":"52c28699b2b518c260ba89c1e4f961ba67a07334"}},{"part":36,"byte_offset":8912901,"identity":{"bytes":262144,"sha256":"a69081c800a918e2e22acb310b89adc1e7734e719fb3d439dd42a3f690d6b1ce","git_blob":"8a80c50627934def7e1136392338b741a691b47b"}},{"part":37,"byte_offset":9175045,"identity":{"bytes":262144,"sha256":"9e8413648fada85fb542ed124d9d5161ecf36473a0c7522ad23e979f64e21914","git_blob":"bd9b4fccff761d63dc12c117e402420f1cb47e29"}},{"part":38,"byte_offset":9437189,"identity":{"bytes":262144,"sha256":"fb52d256b0791a13126e1ba50901ae766e1a915410c7b8dfd8dcc3fdc6cb8d85","git_blob":"bf14c72e89ccafbd2c1e01bbe3d94fea5c08812e"}},{"part":39,"byte_offset":9699333,"identity":{"bytes":262144,"sha256":"c966d54f4d89b456fdb111378f54ec2225841ed34c82e0af2ab51b2b560f75e9","git_blob":"98553a3de6b62453941938bb49abeec09abef06e"}},{"part":40,"byte_offset":9961477,"identity":{"bytes":262144,"sha256":"fa715472448b6d4f1897e24aacea058aaf9d59723d5d224989a89f84389239e4","git_blob":"9256974755115e37dafacdc21e45523607fe3835"}},{"part":41,"byte_offset":10223621,"identity":{"bytes":262144,"sha256":"89e3afa71e092065463ddf1113344567dc03737487da7e40d22f0ea761b92dce","git_blob":"82c4f47eb21958c74622aaa3ee9bc3ea7939ce63"}},{"part":42,"byte_offset":10485765,"identity":{"bytes":133633,"sha256":"12c4259308dda07d79a48a0bc955f51e1bb9d03f9d318424e9f6aef6136517d5","git_blob":"3a861271b3511bc7afab6a5e6e8d1cd51e65edd8"}}],"decoded_part_limit":1572864,"decoded_whole_limit":16777216,"json_response_limit":25165824}''')
API_BASE = "https://api.github.com/repos/" + FIXED["repository"]
CONTROL_NAME = ".bindingcb325-assembler"
OUTPUT_NAME = "p196-full521106-bindingcb325"
INDEX_PIN = FIXED["index"]
WHOLE_PIN = FIXED["whole"]
PARTS = FIXED["parts"]
PART_LIMIT = 1_572_864
WHOLE_LIMIT = 16_777_216
PART_JSON_LIMIT = 3_145_728
JSON_LIMIT = 25_165_824
SMALL_LIMIT = 262_144
EVIDENCE_LIMIT = 134_217_728
MEMORY_LIMIT = 1_073_741_824
ASSEMBLY_SECONDS = 480
PUBLICATION_SECONDS = 180
TEST_COUNT = 26
INTERRUPTED = None
DEADLINE = None

class Stop(Exception):
    pass

def require(condition, message):
    if not condition:
        raise Stop(message)

def identity(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()}

def exact_identity(data, expected):
    actual = identity(data)
    require(actual == {k: expected[k] for k in ("bytes", "sha256", "git_blob")}, "body identity mismatch")
    return actual

def no_duplicates(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "duplicate JSON key")
        result[key] = value
    return result

def parse_json(raw):
    return json.loads(raw.decode("utf-8"), object_pairs_hook=no_duplicates)

def canonical(value):
    return (json.dumps(value, sort_keys=True, ensure_ascii=True, separators=(",", ":")) + "\n").encode("ascii")

def now_text():
    return dt.datetime.now(dt.timezone.utc).isoformat().replace("+00:00", "Z")

def instant(value):
    require(isinstance(value, str) and value.endswith("Z"), "UTC timestamp required")
    return dt.datetime.fromisoformat(value[:-1] + "+00:00").timestamp()

def signal_stop(signum, frame):
    global INTERRUPTED
    INTERRUPTED = signum
    raise Stop("interrupted by signal " + str(signum))

def begin_limits(seconds):
    global DEADLINE
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY_LIMIT, MEMORY_LIMIT))
    resource.setrlimit(resource.RLIMIT_CPU, (120, 120))
    resource.setrlimit(resource.RLIMIT_FSIZE, (JSON_LIMIT + 1, JSON_LIMIT + 1))
    signal.signal(signal.SIGTERM, signal_stop)
    signal.signal(signal.SIGINT, signal_stop)
    signal.signal(signal.SIGALRM, signal_stop)
    DEADLINE = time.monotonic() + seconds
    signal.setitimer(signal.ITIMER_REAL, seconds)

def remaining(limit):
    require(DEADLINE is not None, "deadline absent")
    value = min(float(limit), DEADLINE - time.monotonic())
    require(value > 0 and INTERRUPTED is None, "deadline or interruption")
    return value

def no_symlink_path(path):
    path = Path(path)
    for current in [path, *path.parents]:
        if current.exists() or current.is_symlink():
            require(not current.is_symlink(), "symlink path rejected")
    return path

def read_file(path, limit):
    path = no_symlink_path(path)
    require(path.is_file(), "required regular file absent")
    require(stat.S_ISREG(path.stat().st_mode), "nonregular file rejected")
    require(path.stat().st_size <= limit, "file exceeds bound")
    with path.open("rb") as handle:
        raw = handle.read(limit + 1)
    require(len(raw) <= limit, "file grew beyond bound")
    return raw

def output_bytes(root):
    total = 0
    for path in root.rglob("*"):
        require(not path.is_symlink(), "output symlink rejected")
        if path.is_file():
            total += path.stat().st_size
    require(total <= EVIDENCE_LIMIT, "aggregate evidence exceeds bound")
    return total

def write_new(root, name, raw, limit=SMALL_LIMIT):
    require(re.fullmatch(r"[a-z0-9][a-z0-9_.-]*", name) is not None, "unsafe output name")
    require(len(raw) <= limit, "output exceeds bound")
    root = no_symlink_path(root)
    root.mkdir(mode=0o700, parents=True, exist_ok=True)
    require(output_bytes(root) + len(raw) <= EVIDENCE_LIMIT, "aggregate evidence exceeds bound")
    path = root / name
    descriptor = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    with os.fdopen(descriptor, "wb") as handle:
        handle.write(raw)
        handle.flush()
        os.fsync(handle.fileno())
    return identity(raw)

def append_journal(root, event, token=""):
    raw = canonical(event)
    require(not token or token.encode() not in raw, "credential in journal rejected")
    require(len(raw) <= 16_384, "journal event exceeds bound")
    path = no_symlink_path(root / "http-ledger.jsonl")
    require(output_bytes(root) + len(raw) <= EVIDENCE_LIMIT, "aggregate evidence exceeds bound")
    descriptor = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_APPEND | os.O_NOFOLLOW, 0o600)
    with os.fdopen(descriptor, "ab") as handle:
        handle.write(raw)
        handle.flush()
        os.fsync(handle.fileno())

def fixed_index(index):
    require(index["whole"] == WHOLE_PIN, "wrong whole carrier")
    observed = [{"part": p["part"], "byte_offset": p["byte_offset"], "identity": p["identity"]}
                for p in index["parts"]]
    require(observed == PARTS, "part list differs from fixed source")
    offset = 0
    for number, part in enumerate(observed, 1):
        require(part["part"] == number and part["byte_offset"] == offset, "part sequence or offset")
        require(0 < part["identity"]["bytes"] <= PART_LIMIT, "part decoded bound")
        offset += part["identity"]["bytes"]
    require(len(observed) == 42 and offset == WHOLE_PIN["bytes"] <= WHOLE_LIMIT, "whole size or part count")
    return observed

def validate_context(env, event):
    require(env.get("GITHUB_REPOSITORY") == FIXED["repository"], "wrong repository")
    require(env.get("GITHUB_EVENT_NAME") == "push", "push only")
    require(env.get("GITHUB_REF") == "refs/heads/" + FIXED["workflow_branch"], "wrong controller branch")
    require(env.get("GITHUB_RUN_ATTEMPT") == "1", "first attempt only")
    require(re.fullmatch(r"[1-9][0-9]*", env.get("GITHUB_RUN_ID", "")) is not None, "run id")
    require(re.fullmatch(r"[0-9a-f]{40}", env.get("GITHUB_SHA", "")) is not None, "controller commit")
    require(event.get("ref") == env["GITHUB_REF"] and event.get("after") == env["GITHUB_SHA"], "event identity")
    require(event.get("before") == "0" * 40 and event.get("created") is True, "first branch push only")
    require(event.get("deleted") is False and event.get("forced") is False, "forced or deleted push")
    return {k: env[k] for k in ("GITHUB_REPOSITORY", "GITHUB_REF", "GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT")}

def fixed_subject(manifest_pin, source_pin):
    return {"source_manifest": manifest_pin, "source_approval": source_pin,
            "repository": FIXED["repository"], "workflow_branch": FIXED["workflow_branch"],
            "custody_branch": FIXED["custody_branch"], "parts_index": INDEX_PIN,
            "whole": WHOLE_PIN, "ordered_parts": PARTS,
            "scope": "EXACT_DATA_ONLY_GIT_OBJECT_ASSEMBLY"}

def validate_approvals(docs, pins, manifest_pin, actor_id, timestamp):
    source, approved, authority, lease = (docs[x] for x in ("source", "input", "authority", "lease"))
    require(source["schema"] == "p196.archive139.carrier-assembler.source-approval.v1"
            and source["status"] == "APPROVED_SOURCE_ONLY" and source["issuer_agent"] == 301, "SOURCE approval")
    require(source["subject"] == {"source_manifest": manifest_pin, "scope": "EXACT_DATA_ONLY_GIT_OBJECT_ASSEMBLY"}, "SOURCE subject")
    require(approved["schema"] == "p196.archive139.carrier-assembler.input-approval.v1"
            and approved["status"] == "APPROVED_EXACT_DATA_ASSEMBLY_INPUT"
            and approved["issuer_agent"] == 301, "INPUT approval")
    require(approved["subject"] == fixed_subject(manifest_pin, pins["source"]), "INPUT subject")
    require(str(approved["github_actor_id"]) == actor_id and actor_id.isdigit(), "approved actor")
    require(authority["schema"] == "p196.archive139.carrier-assembler.authority.v1"
            and authority["status"] == "AUTHORIZED_SINGLE_ATTEMPT"
            and authority["issuer_agent"] == 301 and authority["transport_fence"] == 19, "authority identity")
    require(authority["source_approval"] == pins["source"] and authority["input_approval"] == pins["input"]
            and authority["lease"] == pins["lease"], "authority pins")
    require(authority["subject"] == fixed_subject(manifest_pin, pins["source"]), "authority subject")
    require(authority["max_runs"] == 1 and authority["max_attempt"] == 1, "one-run authority")
    require(lease["schema"] == "p196.root.transport-lease-evidence.v1"
            and lease["agent_id"] == 301 and lease["fence"] == 19
            and lease["task"] == authority["transport_task"], "genuine lease binding")
    issued, expires = instant(authority["issued_at"]), instant(authority["expires_at"])
    require(0 < expires - issued <= 7200 and issued <= timestamp < expires, "authority time window")
    require(instant(lease["observed_at"]) <= issued < instant(lease["expires_at"]), "lease valid at authority issue")
    require(lease["original_evidence"] and isinstance(lease["original_evidence"], dict), "original lease evidence required")
    return {"authority": pins["authority"], "lease": pins["lease"], "expires_at": authority["expires_at"]}

def paths():
    workspace = no_symlink_path(Path(os.environ["GITHUB_WORKSPACE"]))
    temp = no_symlink_path(Path(os.environ["RUNNER_TEMP"]))
    require(workspace.is_absolute() and temp.is_absolute(), "absolute runner paths required")
    return workspace / CONTROL_NAME, temp / OUTPUT_NAME

def controls(control, root):
    expected_manifest = parse_json(os.environ["P196_SOURCE_MANIFEST"].encode("ascii"))
    expected_binding = parse_json(os.environ["P196_BINDING"].encode("ascii"))
    manifest_raw = read_file(control / "source-manifest.json", SMALL_LIMIT)
    binding_raw = read_file(control / "binding.json", SMALL_LIMIT)
    exact_identity(manifest_raw, expected_manifest)
    exact_identity(binding_raw, expected_binding)
    manifest, binding = parse_json(manifest_raw), parse_json(binding_raw)
    require(manifest["schema"] == "p196.archive139.carrier-assembler.source-manifest.v1", "manifest schema")
    require(binding["schema"] == "p196.archive139.carrier-assembler.binding.v1", "binding schema")
    require(binding["source_manifest"] == expected_manifest, "bound manifest")
    expected_names = {"assembler.py", "test_assembler.py", "parts-index.json"}
    require(set(manifest["files"]) == expected_names, "exact source file set")
    for name, pin in manifest["files"].items():
        exact_identity(read_file(control / name, SMALL_LIMIT), pin)
    require(manifest["files"]["parts-index.json"] == INDEX_PIN, "source index pin")
    fixed_index(parse_json(read_file(control / "parts-index.json", SMALL_LIMIT)))
    pins = {name: binding[name] for name in ("source", "input", "authority", "lease")}
    docs = {}
    for name, pin in pins.items():
        raw = read_file(control / (name + ".json"), SMALL_LIMIT)
        exact_identity(raw, pin)
        docs[name] = parse_json(raw)
    event = parse_json(read_file(Path(os.environ["GITHUB_EVENT_PATH"]), 1_048_576))
    context = validate_context(os.environ, event)
    approval = validate_approvals(docs, pins, expected_manifest, os.environ.get("GITHUB_ACTOR_ID", ""), time.time())
    return {"schema": "p196.archive139.carrier-assembler.source-validation.v1",
            "status": "APPROVED_CONTROLS_AND_FIRST_PUSH", "manifest": expected_manifest,
            "binding": expected_binding, "controls": manifest["files"], "approvals": pins,
            "context": context, "authority": approval, "validated_at": now_text()}

def tests_passed(root):
    summary = parse_json(read_file(root / "tests.json", SMALL_LIMIT))
    exit_record = parse_json(read_file(root / "test-exit.json", SMALL_LIMIT))
    require(summary["schema"] == "p196.archive139.carrier-assembler.tests.v1"
            and summary["tests_run"] == TEST_COUNT and summary["successful"] is True
            and summary["failures"] == 0 and summary["errors"] == 0
            and summary["skipped"] == 0 and len(summary["test_names"]) == TEST_COUNT, "synthetic tests not passed")
    require(exit_record["command"] == "tests" and exit_record["returncode"] == 0
            and exit_record.get("syntax_returncode") == 0, "actual test exit")
    here = Path(__file__).resolve().parent
    require(summary.get("assembler_source") == identity(read_file(here / "assembler.py", SMALL_LIMIT))
            and summary.get("test_source") == identity(read_file(here / "test_assembler.py", SMALL_LIMIT)), "tested source identity")
    require(len(set(summary["test_names"])) == TEST_COUNT, "unique synthetic tests")
    return identity(read_file(root / "tests.json", SMALL_LIMIT))

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def decode_blob(response, expected, decoded_limit):
    require(isinstance(response, dict) and response.get("encoding") == "base64", "blob encoding")
    require(response.get("sha") == expected["git_blob"] and response.get("size") == expected["bytes"], "blob metadata")
    require(response.get("truncated", False) is False, "truncated blob")
    content = response.get("content")
    require(isinstance(content, str) and content.isascii(), "base64 text required")
    compact = content.replace("\n", "").replace("\r", "")
    require(expected["bytes"] <= decoded_limit and len(compact) == 4 * ((expected["bytes"] + 2) // 3), "encoded size")
    try:
        raw = base64.b64decode(compact, validate=True)
    except (binascii.Error, ValueError):
        raise Stop("invalid base64")
    require(len(raw) <= decoded_limit, "decoded size")
    exact_identity(raw, expected)
    return raw

class API:
    def __init__(self, root, token, authorize, opener=None):
        require(bool(token) and "\n" not in token and "\r" not in token, "API credential absent or malformed")
        self.root, self.token, self.authorize = root, token, authorize
        self.opener = opener or urllib.request.build_opener(urllib.request.ProxyHandler({}), NoRedirect())
        self.sequence = 0

    def request(self, role, method, suffix, payload=None, cap=SMALL_LIMIT, seconds=15):
        require(re.fullmatch(r"[a-z0-9-]+", role) is not None, "HTTP role")
        require(method in ("GET", "POST"), "HTTP method")
        require(suffix.startswith("/git/") and "?" not in suffix and "#" not in suffix and "://" not in suffix, "Git API only")
        require(not any(x in suffix for x in ("/../", "//", "%")), "unsafe API suffix")
        allowed = (method == "GET" and re.fullmatch(r"/git/(?:blobs|trees|commits)/[0-9a-f]{40}", suffix)) or (
            method == "GET" and suffix == "/git/ref/heads/" + FIXED["custody_branch"]) or (
            method == "POST" and suffix in ("/git/blobs", "/git/trees", "/git/commits", "/git/refs"))
        require(bool(allowed), "unlisted Git API route")
        if method == "POST":
            self.authorize()
        encoded = None if payload is None else canonical(payload)
        require(encoded is None or len(encoded) <= JSON_LIMIT, "request JSON exceeds bound")
        self.sequence += 1
        require(self.sequence <= 48, "HTTP call count exceeds bound")
        prefix = "http-" + str(self.sequence).zfill(2) + "-" + role
        request = urllib.request.Request(API_BASE + suffix, data=encoded, method=method,
            headers={"Authorization": "Bearer " + self.token, "Accept": "application/vnd.github+json",
                     "X-GitHub-Api-Version": "2022-11-28", "Accept-Encoding": "identity",
                     "Content-Type": "application/json", "User-Agent": "p196-exact-bindingcb325"})
        event = {"role": role, "method": method, "url": API_BASE + suffix, "started": now_text(),
                 "request_identity": None if encoded is None else identity(encoded), "response_status": None,
                 "response_complete": False, "response_identity": None, "error_type": None}
        response = None
        body = bytearray()
        try:
            try:
                response = self.opener.open(request, timeout=remaining(seconds))
            except urllib.error.HTTPError as exc:
                response = exc
            event["response_status"] = response.status
            require(response.headers.get("Content-Encoding", "identity").lower() == "identity", "encoded HTTP response")
            while True:
                remaining(seconds)
                block = response.read(min(65_536, cap + 1 - len(body)))
                if not block:
                    event["response_complete"] = True
                    break
                body.extend(block)
                require(len(body) <= cap, "HTTP response bound exceeded; retained prefix is incomplete")
            raw = bytes(body)
            require(self.token.encode() not in raw, "credential unexpectedly echoed in response")
            require(response.status == (201 if method == "POST" else 200), "unexpected HTTP status " + str(response.status))
            value = parse_json(raw)
            require(isinstance(value, dict), "HTTP JSON object required")
            return value
        except BaseException as exc:
            event["error_type"] = type(exc).__name__
            raise
        finally:
            if response is not None:
                response.close()
            raw = bytes(body)
            event["response_identity"] = identity(raw)
            event["finished"] = now_text()
            if self.token.encode() in raw:
                event["response_withheld"] = "credential echoed; no body persisted"
            else:
                event["response_file"] = prefix + ".json"
                write_new(self.root, prefix + ".json", raw, cap + 1)
            append_journal(self.root, event, self.token)

def receipt_error(exc, token=""):
    message = str(exc)
    if token:
        message = message.replace(token, "[credential withheld]")
    return {"type": type(exc).__name__, "message": message[:2048]}

def git_tree_identity(entries):
    records = []
    for entry in sorted(entries, key=lambda x: x["path"].encode("utf-8")):
        require(entry["mode"] == "100644" and entry["type"] == "blob", "flat blob tree only")
        require(re.fullmatch(r"[a-z0-9][a-z0-9_.-]*", entry["path"]) is not None, "flat custody filename")
        records.append(b"100644 " + entry["path"].encode("ascii") + b"\0" + bytes.fromhex(entry["sha"]))
    data = b"".join(records)
    return hashlib.sha1(b"tree " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()

def assemble(control, root, source):
    receipt = {"schema": "p196.archive139.carrier-assembler.assembly.v1", "status": "FAILED",
               "source": source, "whole_expected": WHOLE_PIN, "parts": [], "whole_local": None,
               "whole_post_response": None, "whole_server_readback": None,
               "started": now_text(), "error": None, "native_execution": False}
    token = os.environ.pop("GITHUB_TOKEN", "")
    try:
        tests_passed(root)
        api = API(root, token, lambda: controls(control, root))
        target = root / "whole-incomplete.bin"
        descriptor = os.open(no_symlink_path(target), os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        with os.fdopen(descriptor, "wb") as handle:
            offset = 0
            for item in PARTS:
                require(offset == item["byte_offset"], "stream offset")
                response = api.request("part-" + str(item["part"]).zfill(2), "GET",
                    "/git/blobs/" + item["identity"]["git_blob"], cap=PART_JSON_LIMIT)
                raw = decode_blob(response, item["identity"], PART_LIMIT)
                write_new(root, "part-" + str(item["part"]).zfill(2) + ".bin", raw, PART_LIMIT)
                handle.write(raw)
                handle.flush()
                os.fsync(handle.fileno())
                receipt["parts"].append({"part": item["part"], "byte_offset": offset, "identity": identity(raw)})
                offset += len(raw)
                output_bytes(root)
        raw = read_file(target, WHOLE_LIMIT)
        receipt["whole_local"] = exact_identity(raw, WHOLE_PIN)
        require(receipt["parts"] == PARTS, "complete ordered parts differ")
        final_path = root / "whole-verified.json"
        require(not final_path.exists() and not final_path.is_symlink(), "whole output already exists")
        target.rename(final_path)
        response = api.request("whole-post", "POST", "/git/blobs",
            {"encoding": "base64", "content": base64.b64encode(raw).decode("ascii")}, cap=SMALL_LIMIT, seconds=60)
        require(response.get("sha") == WHOLE_PIN["git_blob"], "whole POST identity")
        receipt["whole_post_response"] = response
        returned = api.request("whole-readback", "GET", "/git/blobs/" + WHOLE_PIN["git_blob"], cap=JSON_LIMIT, seconds=60)
        complete = decode_blob(returned, WHOLE_PIN, WHOLE_LIMIT)
        require(complete == raw, "whole literal server readback differs")
        receipt["whole_server_readback"] = identity(complete)
        require(INTERRUPTED is None, "interrupted")
        receipt["status"] = "WHOLE_OBJECT_VERIFIED"
    except BaseException as exc:
        receipt["status"] = "FAILED"
        receipt["error"] = receipt_error(exc, token)
    finally:
        if INTERRUPTED is not None:
            receipt["status"] = "FAILED"
        receipt["interruption_signal"] = INTERRUPTED
        receipt["finished"] = now_text()
        write_new(root, "assembly.json", canonical(receipt))
    return 0 if receipt["status"] == "WHOLE_OBJECT_VERIFIED" else 1

def publish(control, root, source):
    final = {"schema": "p196.archive139.carrier-assembler.publication.v1", "status": "FAILED",
             "source": source, "created_commit": None, "created_tree": None, "created_ref": None,
             "actual_ref_readback": None, "started": now_text(), "error": None,
             "workflow_terminal": None, "final_artifact_upload": None}
    token = os.environ.pop("GITHUB_TOKEN", "")
    try:
        tests_passed(root)
        assembly = parse_json(read_file(root / "assembly.json", SMALL_LIMIT))
        assembly_exit = parse_json(read_file(root / "assembly-exit.json", SMALL_LIMIT))
        require(assembly["source"]["binding"] == source["binding"], "assembly binding changed")
        require(assembly_exit.get("command") == "assemble", "actual assembly exit role")
        verified = assembly["status"] == "WHOLE_OBJECT_VERIFIED" and assembly_exit["returncode"] == 0
        if verified:
            require(assembly["whole_server_readback"] == WHOLE_PIN, "whole readback receipt")
            exact_identity(read_file(root / "whole-verified.json", WHOLE_LIMIT), WHOLE_PIN)
        names = ["source-validation.json", "tests.json", "tests.stdout", "tests.stderr", "test-exit.json",
                 "assembly.json", "assembly.stdout", "assembly.stderr", "assembly-exit.json"]
        bodies = {name: read_file(root / name, SMALL_LIMIT) for name in names}
        bodies["assembly-http-ledger.jsonl"] = read_file(root / "http-ledger.jsonl", SMALL_LIMIT)
        request = {"schema": "p196.archive139.carrier-assembler.publication-request.v1",
                   "source": source, "whole_verified": verified, "whole": WHOLE_PIN if verified else None,
                   "custody_branch": FIXED["custody_branch"], "fresh_ref_create_only": True,
                   "commit_parents": [], "assembly_exit": assembly_exit,
                   "final_publication": None, "final_upload": None, "final_provider_job": None,
                   "external_closure_required": "Root must read actual terminal provider status, final upload outcome and exact fresh ref/commit/tree. No receipt claims its own later publication or upload.",
                   "expected_artifact_name": "full521106-bindingcb325-" + os.environ["GITHUB_RUN_ID"] + "-1"}
        bodies["publication-request.json"] = canonical(request)
        api = API(root, token, lambda: controls(control, root))
        entries = []
        if verified:
            entries.append({"path": "full-source-binding.json", "mode": "100644", "type": "blob", "sha": WHOLE_PIN["git_blob"]})
        for number, (name, body) in enumerate(sorted(bodies.items()), 1):
            require(len(body) <= SMALL_LIMIT and token.encode() not in body, "custody body bound or credential")
            pin = identity(body)
            posted = api.request("receipt-" + str(number).zfill(2), "POST", "/git/blobs",
                {"encoding": "base64", "content": base64.b64encode(body).decode("ascii")})
            require(posted.get("sha") == pin["git_blob"], "receipt POST identity")
            got = api.request("receipt-read-" + str(number).zfill(2), "GET", "/git/blobs/" + pin["git_blob"], cap=524_288)
            require(decode_blob(got, pin, SMALL_LIMIT) == body, "receipt server readback")
            entries.append({"path": name, "mode": "100644", "type": "blob", "sha": pin["git_blob"]})
        expected_tree = git_tree_identity(entries)
        tree = api.request("tree-post", "POST", "/git/trees", {"tree": entries})
        require(tree.get("sha") == expected_tree, "created tree identity")
        actual_tree = api.request("tree-read", "GET", "/git/trees/" + expected_tree)
        require(actual_tree.get("truncated") is False and git_tree_identity(actual_tree["tree"]) == expected_tree, "tree raw readback")
        norm = lambda values: sorted(({k: x[k] for k in ("path", "mode", "type", "sha")} for x in values), key=lambda x: x["path"])
        require(norm(actual_tree["tree"]) == norm(entries), "tree entries")
        final["created_tree"] = expected_tree
        commit = api.request("commit-post", "POST", "/git/commits",
            {"message": "Retain exact full521106 bindingcb325 assembly " + os.environ["GITHUB_RUN_ID"] + "/1",
             "tree": expected_tree, "parents": []})
        commit_sha = commit.get("sha", "")
        require(re.fullmatch(r"[0-9a-f]{40}", commit_sha) is not None, "created commit identity")
        actual_commit = api.request("commit-read", "GET", "/git/commits/" + commit_sha)
        require(actual_commit.get("sha") == commit_sha and actual_commit["tree"]["sha"] == expected_tree
                and actual_commit.get("parents") == [], "orphan custody commit")
        final["created_commit"] = commit_sha
        reference = "refs/heads/" + FIXED["custody_branch"]
        posted_ref = api.request("ref-post", "POST", "/git/refs", {"ref": reference, "sha": commit_sha})
        require(posted_ref.get("ref") == reference and posted_ref["object"]["sha"] == commit_sha, "fresh ref creation")
        final["created_ref"] = posted_ref
        actual_ref = api.request("ref-read", "GET", "/git/ref/heads/" + FIXED["custody_branch"])
        require(actual_ref.get("ref") == reference and actual_ref["object"]["sha"] == commit_sha, "fresh ref readback")
        final["actual_ref_readback"] = actual_ref
        require(INTERRUPTED is None, "interrupted")
        final["status"] = "CUSTODY_REF_VERIFIED" if verified else "FAILURE_CUSTODY_REF_VERIFIED"
    except BaseException as exc:
        final["status"] = "FAILED"
        final["error"] = receipt_error(exc, token)
    finally:
        if INTERRUPTED is not None:
            final["status"] = "FAILED"
        final["interruption_signal"] = INTERRUPTED
        final["finished"] = now_text()
        write_new(root, "publication.json", canonical(final))
        print(json.dumps({"status": final["status"], "commit": final["created_commit"],
                          "tree": final["created_tree"], "branch": FIXED["custody_branch"]}, sort_keys=True))
    return 0 if final["status"] == "CUSTODY_REF_VERIFIED" else 1

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("authorize", "assemble", "publish"))
    args = parser.parse_args()
    begin_limits(30 if args.command == "authorize" else ASSEMBLY_SECONDS if args.command == "assemble" else PUBLICATION_SECONDS)
    control, root = paths()
    root.mkdir(mode=0o700, parents=True, exist_ok=True)
    try:
        source = controls(control, root)
        if args.command == "authorize":
            require(INTERRUPTED is None, "interrupted")
            write_new(root, "source-validation.json", canonical(source))
            return 0
        return assemble(control, root, source) if args.command == "assemble" else publish(control, root, source)
    except BaseException as exc:
        error = {"schema": "p196.archive139.carrier-assembler.control-failure.v1", "status": "FAILED",
                 "command": args.command, "error": receipt_error(exc, os.environ.get("GITHUB_TOKEN", "")),
                 "interruption_signal": INTERRUPTED, "recorded_at": now_text()}
        try:
            write_new(root, args.command + "-control-failure.json", canonical(error))
        except BaseException:
            pass
        print(json.dumps({"status": "FAILED", "command": args.command, "error_type": type(exc).__name__}), file=sys.stderr)
        return 1

if __name__ == "__main__":
    raise SystemExit(main())
