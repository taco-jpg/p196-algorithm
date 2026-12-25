import ast, base64, hashlib, json, os, pathlib, re, time
import urllib.request
SOURCES = [
  {
    "path": "core_delta.json",
    "git_blob": "049aaddffd6c099fa46c427afcd465b07fc52e9b",
    "bytes": 377791,
    "sha256": "bb90ace13cba2cf4f38e3ab483e140f3c3c52608ea4b90fa0a74ea1e677b5b31"
  },
  {
    "path": "prepare_host_inputs.py",
    "git_blob": "7230da82d4e54e87c22b4fa377186ae2ca68717e",
    "bytes": 8615,
    "sha256": "764b562b58edd05154b74394183b1a67c2ec21ab66b5e51f4ddaabbbf3187396"
  },
  {
    "path": "prefix83_transport_common.py",
    "git_blob": "d8202ed60206ce3189ba346ebb6624ce06b74e36",
    "bytes": 27914,
    "sha256": "ae6d0c2c05480c348af2c817c2f73bc69b868a5119f4b1436397159148684fe5"
  },
  {
    "path": "prefix83_materializer.py",
    "git_blob": "bed1f2bb7f1019118ba20bb0a9f10d9c36c42bd8",
    "bytes": 7018,
    "sha256": "2f67996420d0d9b854e8a562fe4ccb966e85d4d9ac8072d050bd568724c3aa73"
  },
  {
    "path": "prefix83_guard_checks.py",
    "git_blob": "484724af9ac8fa2a4e44fa7350f0354d2aa6269d",
    "bytes": 7843,
    "sha256": "fe095c6a1a5d21825756da9468a753dfcdeedfc5abe029fbf0c848a12a6223bb"
  },
  {
    "path": "prefix83_preflight.py",
    "git_blob": "14ed79130d700a3794d0dee8f0afed741bcfa73d",
    "bytes": 8231,
    "sha256": "244ebfa86dd9c8a2bf8dad6297304b36e352fb157954856a360fa68f19b0abda"
  },
  {
    "path": "prefix83_grant_bridge.py",
    "git_blob": "a507df46b140d52bada8b3f0dfb9596e1dd3c28c",
    "bytes": 32962,
    "sha256": "457bdafb00cabff51f7b1d64204e55b62c9d83c1f8c0cd505e0b121900d4f459"
  },
  {
    "path": "prefix83_native_outer.py",
    "git_blob": "2fbe744cfb21df71a7a531b3b185054414ffc98b",
    "bytes": 9597,
    "sha256": "7fe3d922414a1ee85e61e9c37f5a8614eaae3a1408965bda11f4174fe54cfcdb"
  },
  {
    "path": "prefix83_terminal_export.py",
    "git_blob": "12ea49b3c0140734c8bbe1120a212ce71b5b946b",
    "bytes": 11459,
    "sha256": "5d1c04fa57f1aa5007792e983126c3dd9f7822ed7e939b5e2177cbf7e96da706"
  },
  {
    "path": "independent_source_review.json",
    "git_blob": "63a22b89fe53352832f8423244d48133dfb7baad",
    "bytes": 24781,
    "sha256": "c661fa1d2dabff60690c468b88a508d5cf1b43d2630cb2f1bc27c4d2697d5d59"
  },
  {
    "path": "prefix83_config.template.json",
    "git_blob": "1b1fc021a5b3019265840b12b3a4ce5cca58c640",
    "bytes": 2682,
    "sha256": "eee86a3fe16a3e0922b12e69ccfd15d3a0a39af9fc419d6aa1ff2da34fd021b2"
  },
  {
    "path": "prefix83_protocol.json",
    "git_blob": "fb3a280defd6aec46054b61fe4e2cebd6d08f493",
    "bytes": 3955,
    "sha256": "73df9411b890353f1dd3c94320d1391b7ae93c7a4defe4f99af2570e1448efd3"
  },
  {
    "path": "original_core.json",
    "git_blob": "d5dbc4e3fc307b1eca27becf64d00107e13e5361",
    "bytes": 2623355,
    "sha256": "5a91f1679a02ba2dd860b268e55372232e7b4886ef086100fd7d330a9885b089"
  },
  {
    "path": "delta6_carrier.json",
    "git_blob": "62693f24f02aff0e67ca72e744197ee39599546b",
    "bytes": 1319441,
    "sha256": "19876ac33078f41a88fa736a25b3c0bf9eeb57d81a5072618f71abdde177d81c"
  }
]
REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/manager85-isolated-data-recovery"
def need(ok, message):
    if not ok:
        raise ValueError(message)
def write(path, raw):
    with open(path, "xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
def encoded(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode("utf-8")
def no_duplicates(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "Duplicate JSON field")
        result[key] = value
    return result
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, response, code, message, headers, newurl):
        return None
rid, attempt = os.environ["GITHUB_RUN_ID"], os.environ["GITHUB_RUN_ATTEMPT"]
need(re.fullmatch(r"[1-9][0-9]*", rid) and re.fullmatch(r"[1-9][0-9]*", attempt),
     "Invalid actual run identity")
need(os.environ["GITHUB_REPOSITORY"] == REPO
     and os.environ["GITHUB_REF_NAME"] == BRANCH, "Wrong source route")
root = pathlib.Path(os.environ["RUNNER_TEMP"]) / ("manager181-hosted-prefix83-" + rid + "-" + attempt)
need(root.is_absolute(), "Nonabsolute bridge destination")
root.mkdir(mode=0o700)
evidence = root / "workflow"
evidence.mkdir(mode=0o700)
receipt = {"schema": "manager181-hosted-prefix83-source-acquisition-v1",
           "status": "STARTED_NOT_EXECUTED", "source_expected": SOURCES,
           "repository": REPO, "branch": BRANCH, "run_id": rid,
           "run_attempt": attempt, "source_commit": os.environ["GITHUB_SHA"],
           "bridge_root": str(root), "started_unix_time": time.time(),
           "requests": [], "native_invocations": 0}
write(evidence / "source-acquisition-started.json", encoded(receipt))
code = 1
try:
    token = os.environ.pop("GITHUB_TOKEN")
    opener = urllib.request.build_opener(NoRedirect())
    for expected in SOURCES:
        url = "https://api.github.com/repos/" + REPO + "/git/blobs/" + expected["git_blob"]
        request = urllib.request.Request(url, headers={
            "Accept": "application/vnd.github+json",
            "X-GitHub-Api-Version": "2022-11-28",
            "User-Agent": "manager85-reviewed-hosted-prefix83-acquisition",
            "Authorization": "Bearer " + token}, method="GET")
        row = {"url": url, "expected": expected, "status": "REQUESTED"}
        receipt["requests"].append(row)
        with opener.open(request, timeout=60) as response:
            need(response.status == 200 and response.geturl() == url,
                 "Unexpected immutable-source API response")
            bound = expected["bytes"] * 3 + 16384
            raw = response.read(bound + 1)
            need(len(raw) <= bound, "Immutable-source response exceeds fixed bound")
        write(evidence / (expected["path"] + ".api-body.json"), raw)
        body = json.loads(raw.decode("utf-8"), object_pairs_hook=no_duplicates)
        need(body["sha"] == expected["git_blob"] and body["size"] == expected["bytes"]
             and body["encoding"] == "base64", "API identity differs")
        source = base64.b64decode(body["content"].replace("\n", "").encode("ascii"), validate=True)
        need(len(source) == expected["bytes"]
             and hashlib.sha256(source).hexdigest() == expected["sha256"]
             and hashlib.sha1(b"blob " + str(len(source)).encode("ascii") + b"\0" + source).hexdigest()
                 == expected["git_blob"], "Immutable source bytes differ")
        write(root / expected["path"], source)
        if expected["path"].endswith(".py"):
            ast.parse(source.decode("utf-8"), filename=expected["path"], mode="exec")
        row.update(status="EXACT_BYTES_VERIFIED", api_body_bytes=len(raw),
                   api_body_sha256=hashlib.sha256(raw).hexdigest())
    del token, request, opener
    template_raw = (root / "prefix83_config.template.json").read_bytes()
    template = json.loads(template_raw)
    need(template["transport_enabled"] is False
         and template["future"]["workflow_source_head"] is None
         and template["native_grant"] is None
         and template["actual_executable_review"] is None,
         "Only the disabled exact config template may be bound")
    actual = json.loads(template_raw)
    actual["transport_enabled"] = True
    actual["future"]["workflow_source_head"] = os.environ["GITHUB_SHA"]
    inverse = json.loads(json.dumps(actual))
    inverse["transport_enabled"] = False
    inverse["future"]["workflow_source_head"] = None
    need(encoded(inverse) == template_raw, "Operational config changed beyond two explicit fields")
    actual_raw = encoded(actual)
    write(root / "prefix83_config.json", actual_raw)
    import importlib.util,sys
    sys.dont_write_bytecode=True
    spec=importlib.util.spec_from_file_location("actual_prefix83_factory",root/"prefix83_transport_common.py")
    common=importlib.util.module_from_spec(spec);spec.loader.exec_module(common)
    common.load_config(root/"prefix83_config.json",hashlib.sha256(actual_raw).hexdigest(),True)
    receipt["actual_configuration_factory"]={"status":"PASS_EXACT_CURRENT_SOURCE_FACTORY",
        "config_sha256":hashlib.sha256(actual_raw).hexdigest(),"native_calls":0}

    receipt["configuration_template"] = {
        "body": template_raw.decode("utf-8"), "bytes": len(template_raw),
        "sha256": hashlib.sha256(template_raw).hexdigest()}
    receipt["operational_configuration"] = {
        "body": actual_raw.decode("utf-8"), "bytes": len(actual_raw),
        "sha256": hashlib.sha256(actual_raw).hexdigest()}
    receipt["configuration_delta"] = ["transport_enabled", "future.workflow_source_head"]
    receipt["native_authorization_granted"] = False
    with open(os.environ["GITHUB_OUTPUT"], "a") as output:
        output.write("config_sha256=" + hashlib.sha256(actual_raw).hexdigest() + "\n")
    receipt["status"] = "PASS_EXACT_SOURCE_PARSED_NOT_EXECUTED"
    code = 0
except BaseException as error:
    receipt.update(status="FAILED_NOT_EXECUTED", error_type=type(error).__name__,
                   error=str(error)[:2048])
finally:
    receipt["finished_unix_time"] = time.time()
    write(evidence / "source-acquisition-result.json", encoded(receipt))
print(json.dumps(receipt, sort_keys=True))
raise SystemExit(code)
