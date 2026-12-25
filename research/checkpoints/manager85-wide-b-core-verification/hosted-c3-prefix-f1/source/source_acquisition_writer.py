import ast, base64, hashlib, json, os, pathlib, re, time
import urllib.request
SOURCES = [
  {
    "path": "prefix83_resource_observer.py",
    "git_blob": "c4f8763a036fd576fee6ccf39a63297182bedbb2",
    "bytes": 16678,
    "sha256": "9e01b5ad5f68628268594d86dadc9bcb956a289ee878b87724566543dc189833"
  },
  {
    "path": "core_delta.json",
    "git_blob": "0539decea6a1b1472adead149d5e0ea13061f464",
    "bytes": 770779,
    "sha256": "281e652a2da36555cb42405fbf87fa1753ea207f991f29c2b262c0dbd6b06e23"
  },
  {
    "path": "prepare_host_inputs.py",
    "git_blob": "7230da82d4e54e87c22b4fa377186ae2ca68717e",
    "bytes": 8615,
    "sha256": "764b562b58edd05154b74394183b1a67c2ec21ab66b5e51f4ddaabbbf3187396"
  },
  {
    "path": "prefix83_transport_common.py",
    "git_blob": "f22ecb0d08029e5b4fabe878ad91b787fa120d1f",
    "bytes": 27914,
    "sha256": "91dbf47c7c3e598c5749579c2cb4ec4900b218da87a0fdce9e863b7cbf6e11e1"
  },
  {
    "path": "prefix83_materializer.py",
    "git_blob": "1065bb46177cd97a3d3e263c7ae47a0c36032419",
    "bytes": 7018,
    "sha256": "9b02e25d3bacd81ff685271b23ce73bbe081edf1766df7330e8df6ccdea93c4f"
  },
  {
    "path": "prefix83_guard_checks.py",
    "git_blob": "6113e11391331778bb19b48cdc74c5b3a9d8b6fd",
    "bytes": 7843,
    "sha256": "6203d2c183fc58cadefcb420ecfce78d2cfca7eac522a2405c3a330c388d6f5c"
  },
  {
    "path": "prefix83_preflight.py",
    "git_blob": "59834a6018506e43ba24cdbeef453a46cca26171",
    "bytes": 8231,
    "sha256": "4bb4a26908e4afcfa74e65b2b1cdf993dd1d7e29036f2a136739560af669ea87"
  },
  {
    "path": "prefix83_grant_bridge.py",
    "git_blob": "572fe29b5618ea954100b59077ccf6ef06c92a86",
    "bytes": 34071,
    "sha256": "de6809962f1cbe75f7bca4ae38f1e2a7f0b6bbb9b087e523d7baf6101b14cf8c"
  },
  {
    "path": "prefix83_native_outer.py",
    "git_blob": "0a96cf425d70702e6bb58242d50b2eebd317c718",
    "bytes": 9597,
    "sha256": "26d7686c3fcb1fdc7dca3a5727527aa3ae5f6d548c3e9173dd53e91704513eb0"
  },
  {
    "path": "prefix83_terminal_export.py",
    "git_blob": "12ea49b3c0140734c8bbe1120a212ce71b5b946b",
    "bytes": 11459,
    "sha256": "5d1c04fa57f1aa5007792e983126c3dd9f7822ed7e939b5e2177cbf7e96da706"
  },
  {
    "path": "independent_source_review.json",
    "git_blob": "c4b407bc581b9a102aa615baaae8d4018c38c2fb",
    "bytes": 5508,
    "sha256": "91f90792edccd954aaa07797344a1829849644ef28afdc5ff43cdba0b93133ac"
  },
  {
    "path": "prefix83_config.template.json",
    "git_blob": "30f8f92456a6acb6534cf34efcb3c971f9e28b6b",
    "bytes": 2682,
    "sha256": "c1627e07a8df0f30464c039add0021cfdadf45bd196d69e874c81a8f2749be06"
  },
  {
    "path": "prefix83_protocol.json",
    "git_blob": "7ee32025d206a7b8d54cedbc2594879f055afaa4",
    "bytes": 6583,
    "sha256": "82d9f469f7abd6b380c054e1abab6b8219024057bd5c95582b7f9ab1a0550cd7"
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
