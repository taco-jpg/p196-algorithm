import ast, base64, hashlib, json, os, pathlib, re, time
import urllib.request
SOURCES = [{"path":"core_tuple.json","bytes":2544608,"sha256":"bb51cfbb2dd8b0713b2b384f2aaac17893b51800cee2ca9f6a680b56f3a16c90","git_blob":"d16ee57957a903e0bf32dc307bf1a9389a3a85ce"},{"path":"delta6_carrier.json","bytes":1319441,"sha256":"19876ac33078f41a88fa736a25b3c0bf9eeb57d81a5072618f71abdde177d81c","git_blob":"62693f24f02aff0e67ca72e744197ee39599546b"},{"path":"independent_source_review.json","bytes":4715,"sha256":"f79f06d55b1a832987fce56986c1ade7857936bc009b423301a9a4f43db60416","git_blob":"3ab8c224f8e0ef58d8cc95d4e1455df70c175c3c"},{"path":"prefix83_config.template.json","bytes":2935,"sha256":"77f52d6f8ddc5937bddfcaaf65f091fac7311e1c5bad1c7d670906f161699b55","git_blob":"6c41af049fb7a737137d6cfa976a2007ad6f0ea5"},{"path":"prefix83_grant_bridge.py","bytes":35475,"sha256":"57615d9c6fdf9be896c3002f6af80fc6516a4b308c05f2c6f4ac274e57dc74b3","git_blob":"a114c906b426032eacee82985819d522072e21a6"},{"path":"prefix83_guard_checks.py","bytes":10777,"sha256":"47fcc0ffedb9cfdb8bc9dbd4e157bfb5fcf892cadfdd42871db98a13a84bc92a","git_blob":"d3e7d076b4fdbe84c8767dc5599f21d1bfad161e"},{"path":"prefix83_materializer.py","bytes":6416,"sha256":"052d9ddd1a0722be9a2cda0be72b7352bcfde5b74edf1a7d8514e78ab5979959","git_blob":"e6bc20753430f563cd4b468eddd5f56ecfc2b0f8"},{"path":"prefix83_native_outer.py","bytes":9597,"sha256":"817cb6b8ee528520843e53517da5bcca54b568817ea2118d2967b94e14c7f8ca","git_blob":"bd22e2a88caa1a339ac1c8a7d4a57aeb17392635"},{"path":"prefix83_preflight.py","bytes":8384,"sha256":"2c07fc8902d502405767109524ce920e5a9397098d6a36f4dcbee179588fb02a","git_blob":"eabeecef0752122efe7f11caa49d70023b53710b"},{"path":"prefix83_protocol.json","bytes":7240,"sha256":"9331fbfe63445f42c576d7a15315532be7d25222f8c4545cb0e003a763767765","git_blob":"a8a4b4512d4881c0bf23f771fd7faa69d2513a02"},{"path":"prefix83_resource_observer.py","bytes":16678,"sha256":"9e01b5ad5f68628268594d86dadc9bcb956a289ee878b87724566543dc189833","git_blob":"c4f8763a036fd576fee6ccf39a63297182bedbb2"},{"path":"prefix83_terminal_export.py","bytes":12443,"sha256":"e92ac01bb12b4da92e372442696d63317e691e39a9489d6a6da77ddc39ce9248","git_blob":"d80f58745afd4e9e93b359737a720ca83cf3223f"},{"path":"prefix83_transport_common.py","bytes":33491,"sha256":"bd55ec974d1d37bf364bd3272c80da5cf0a2905a1d8f92ae8a649f17113d03ff","git_blob":"83815a7a7d12e2590975d0bc79dd5c214cd759cd"},{"path":"prepare_host_inputs.py","bytes":8615,"sha256":"764b562b58edd05154b74394183b1a67c2ec21ab66b5e51f4ddaabbbf3187396","git_blob":"7230da82d4e54e87c22b4fa377186ae2ca68717e"}]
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
    exact000_source_allocation = 9413
    need(type(exact000_source_allocation) is int and exact000_source_allocation > 9333,
         "Exact000 requires a genuine later native source allocation before source acquisition")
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
