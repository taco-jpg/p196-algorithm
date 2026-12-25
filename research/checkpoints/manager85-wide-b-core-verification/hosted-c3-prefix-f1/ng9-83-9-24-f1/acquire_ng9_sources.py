import ast, base64, hashlib, json, os, pathlib, re, time
import urllib.request
SOURCES = [{'path': 'prefix83_resource_observer.py', 'bytes': 16678, 'sha256': '9e01b5ad5f68628268594d86dadc9bcb956a289ee878b87724566543dc189833', 'git_blob': 'c4f8763a036fd576fee6ccf39a63297182bedbb2'}, {'path': 'core_delta.json', 'bytes': 1447322, 'sha256': '3e23cb2809991f0ba7d4abaa3336a31b4c094d3c9c5727b1cc9c1e5bca897350', 'git_blob': '33ebbba1c831f621fa5ab0349cbb4814bf1c4b35'}, {'path': 'prepare_host_inputs.py', 'bytes': 8615, 'sha256': '764b562b58edd05154b74394183b1a67c2ec21ab66b5e51f4ddaabbbf3187396', 'git_blob': '7230da82d4e54e87c22b4fa377186ae2ca68717e'}, {'path': 'prefix83_transport_common.py', 'bytes': 27930, 'sha256': 'bcf97921b69eef85df8624a32d8357d34240b60cead767a18382ac05d146c9ba', 'git_blob': 'fdbea6abefb4fb0c19ad595010193a13414d46de'}, {'path': 'prefix83_materializer.py', 'bytes': 7474, 'sha256': '4770d1c1c5238580d5089c4c3d1777766a50ae0666f4686e5bd849c2d4e0611a', 'git_blob': 'e41377b465dbd1e2bf53f22cef008c32951890be'}, {'path': 'prefix83_guard_checks.py', 'bytes': 8029, 'sha256': 'fda4711a98e2a30a49a2c7b782c68f46c9cb4d9a36d1aa3f003666dc64e8adde', 'git_blob': 'b1d4e6838a49fa5313437255be0b71e898281098'}, {'path': 'prefix83_preflight.py', 'bytes': 8235, 'sha256': '9682f237036c2d4bdb1ce7877649c0397c2ae6d240103e866197b87256a16be7', 'git_blob': 'eef7c61c4e8c4e95c7cf85ea31aafe17e9413af9'}, {'path': 'prefix83_grant_bridge.py', 'bytes': 34371, 'sha256': 'ddc1552de1045fc3d9afd32317854bc49a5921dc8a24984c1eafcb2ac7270aaf', 'git_blob': 'd033bd16032ca6fe58414fe63a9beca9a62a35bd'}, {'path': 'prefix83_native_outer.py', 'bytes': 9597, 'sha256': '64cce9220cadac77a3436d00c7d5c751b20d85b1a2aae95406b7734009514263', 'git_blob': '36e001db3bafbc85b3a060f4717c5df8c1672e19'}, {'path': 'prefix83_terminal_export.py', 'bytes': 12354, 'sha256': '147984847b900ce7c9acb1721e12ec3e9f628e576f145d4ddd06a3c7ca8e7022', 'git_blob': '055c229a625518411363c7386a59d1966895e1e4'}, {'path': 'independent_source_review.json', 'bytes': 6437, 'sha256': 'bad425a24b93c9277d15eb84e4eb5352dbe0b363e4c63db6bf3c9bf8ccb21628', 'git_blob': 'd25f2a8c2ca4b53c01e73c9e62489df372e10170'}, {'path': 'prefix83_config.template.json', 'bytes': 2747, 'sha256': '2508e224f3095752bdc5a6b43a2dd82e5406e314f2071b248778d1547a581918', 'git_blob': 'f0bc969719f4864e48a18d2cb6a7523bbfb697bd'}, {'path': 'prefix83_protocol.json', 'bytes': 2510, 'sha256': 'c8366312154b7d4bbb7b64aefd60160c6ea560145bac023a399b40224e9add4f', 'git_blob': 'e287df76672f9c56e9eec1d619dee26661072cd6'}, {'path': 'original_core.json', 'bytes': 2623355, 'sha256': '5a91f1679a02ba2dd860b268e55372232e7b4886ef086100fd7d330a9885b089', 'git_blob': 'd5dbc4e3fc307b1eca27becf64d00107e13e5361'}, {'path': 'delta6_carrier.json', 'bytes': 1319441, 'sha256': '19876ac33078f41a88fa736a25b3c0bf9eeb57d81a5072618f71abdde177d81c', 'git_blob': '62693f24f02aff0e67ca72e744197ee39599546b'}]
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
