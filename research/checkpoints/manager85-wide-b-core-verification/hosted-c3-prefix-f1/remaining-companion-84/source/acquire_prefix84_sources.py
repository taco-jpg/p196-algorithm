import ast, base64, hashlib, json, os, pathlib, re, time
import urllib.request
SOURCES = [{"path":"prefix83_resource_observer.py","bytes":16678,"sha256":"9e01b5ad5f68628268594d86dadc9bcb956a289ee878b87724566543dc189833","git_blob":"c4f8763a036fd576fee6ccf39a63297182bedbb2"},{"path":"core_delta.json","bytes":2257567,"sha256":"5a17b350bdbd7dceded9d8217b44ea634d01dbdda3af7d44140adf0213dc26ca","git_blob":"c703ba2cf62f8a73eb0850dea8c109266119139e"},{"bytes":8615,"git_blob":"7230da82d4e54e87c22b4fa377186ae2ca68717e","path":"prepare_host_inputs.py","sha256":"764b562b58edd05154b74394183b1a67c2ec21ab66b5e51f4ddaabbbf3187396"},{"path":"prefix83_transport_common.py","bytes":27911,"sha256":"c8dc96c5c6666024c83c577131b7b58b3e38a98b07b594fe53759bc0dc15f19d","git_blob":"1b0e5db04b4b025285b3273a54997fd75b696b64"},{"path":"prefix83_materializer.py","bytes":7017,"sha256":"5bfdf3588cb3656264f680a2b052b911f247cf09f978db5896032bc275fbb89a","git_blob":"f0ab1699128a6c045ffdb0228b0a1ca74c848255"},{"path":"prefix83_guard_checks.py","bytes":8053,"sha256":"f78142542596a71f7dc53b0d7441129380454ee477dc27ae920ca667b0c9c11d","git_blob":"f7ffdd4102e39259472ba46be7539cdce5edbb74"},{"path":"prefix83_preflight.py","bytes":8231,"sha256":"b0041ef82c733523bed85e069ccb91aa7648558b25a43fcd9d09a3d14dd581b8","git_blob":"f96b111926d6d802bbe21eca16cde4160c5d633a"},{"path":"prefix83_grant_bridge.py","bytes":36418,"sha256":"0506b21c4eb41820ea100b2ae28d6369977d8f2a7eb58d1c524348bd712a2c4b","git_blob":"71738c58c47e5be3a5a4b51957dcb675a572cab4"},{"path":"prefix83_native_outer.py","bytes":9597,"sha256":"f62abf8f4459ed6980a4b5246a22074db5e07dce7d6971c83181ea3bdf181a11","git_blob":"c81309587483c30e140dcb7f4c67410c9e34d387"},{"path":"prefix83_terminal_export.py","bytes":12603,"sha256":"b0c05a5e8f3f85e925f103c9161a494ffe0c2eba434613c35dc701ef7a7b7b03","git_blob":"82b7fcf8136315686264bf59f906f9d242d5c3ed"},{"path":"independent_source_review.json","bytes":13098,"sha256":"3a52dcc3456fdf46d141f5882e06c5752a7025207a31c7856e81706666893b69","git_blob":"e8389841324e9b849edd656046e23039b98897d1"},{"path":"prefix83_config.template.json","bytes":2723,"sha256":"d47f0e0123949ba79c4b633d870ae0cea8e82cb9a297851d01e33a859609b0b9","git_blob":"4d995f76e3f57bc8891b97280ade59d82c5b5baf"},{"path":"prefix83_protocol.json","bytes":7858,"sha256":"ffb138feb7d6d4dcf7b0cac7af96f4e9f04366e6b2bf6af26480345fcf648cfa","git_blob":"50e8574057e2e7eaca25b52bc98594c7d9af2b7f"},{"bytes":2623355,"git_blob":"d5dbc4e3fc307b1eca27becf64d00107e13e5361","path":"original_core.json","sha256":"5a91f1679a02ba2dd860b268e55372232e7b4886ef086100fd7d330a9885b089"},{"bytes":1319441,"git_blob":"62693f24f02aff0e67ca72e744197ee39599546b","path":"delta6_carrier.json","sha256":"19876ac33078f41a88fa736a25b3c0bf9eeb57d81a5072618f71abdde177d81c"},{"path":"prepare_remaining_host_inputs.py","bytes":5275,"sha256":"22dcf75b05a72a3d5395a6fc4e2a00830927cf66f0799f7d806833d777e0cd68","git_blob":"bc549f88a947f006f8b0087217f6bc21c00c7ed4"},{"path":"materialize_accepted_first_pair.py","bytes":3351,"sha256":"808dbd2d9976f0549c1c2491a4b822b21a828a490f21fe059d631cdaebd9d2a4","git_blob":"7fc5cc3698cd0f403206415d027813e20daf4ee4"},{"path":"accepted_first_carrier.json","bytes":3670956,"sha256":"9745effe8a37603b948caccfa17566aca1f73ceef6ad1a95c26462e489dafc35","git_blob":"96081f066fce83733b018d94c9e086adbb929d69"}]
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
