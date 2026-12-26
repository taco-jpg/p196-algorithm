import ast, base64, hashlib, json, os, pathlib, re, time
import urllib.request
SOURCES = [{'path': 'prefix83_resource_observer.py', 'bytes': 16678, 'sha256': '9e01b5ad5f68628268594d86dadc9bcb956a289ee878b87724566543dc189833', 'git_blob': 'c4f8763a036fd576fee6ccf39a63297182bedbb2'}, {'path': 'core_delta.json', 'bytes': 5018790, 'sha256': '831b346366f4d84172bae69e9b7bed7d0cf6f2b5edff2d4cab610d67eb71a157', 'git_blob': '2efa94b4fcc49701be953652dc05a367bc31424f'}, {'path': 'prepare_host_inputs.py', 'bytes': 8615, 'sha256': '764b562b58edd05154b74394183b1a67c2ec21ab66b5e51f4ddaabbbf3187396', 'git_blob': '7230da82d4e54e87c22b4fa377186ae2ca68717e'}, {'path': 'prefix83_transport_common.py', 'bytes': 28059, 'sha256': '476b122e27a3e8798ecd63de0b5d755caf792efd91c513b941a08210e5799a54', 'git_blob': '2d8d7204f4718fdb4aeb4f05a3cb107366902219'}, {'path': 'prefix83_materializer.py', 'bytes': 8878, 'sha256': 'c007c98e6c97f38cd2615a0a8575c9140de6f658ec6999113fffeffbcbdae79e', 'git_blob': 'bea0f83b1e640d5633cba25a2de448f2ac68e05f'}, {'path': 'prefix83_guard_checks.py', 'bytes': 9367, 'sha256': '0243eeda7ff2f99012c520dd35a40466dd247dcedbdb2783539128953a2f780c', 'git_blob': 'dba3bb3f40f136de5f34270487925ee494cd5e65'}, {'path': 'prefix83_preflight.py', 'bytes': 8407, 'sha256': 'd2f25fab27150f14ebee4be96112673efbd462f112aa151b4b2705d97553ec06', 'git_blob': '91ee0debd05ad1332226f94a5403da1819e4de5d'}, {'path': 'prefix83_grant_bridge.py', 'bytes': 36531, 'sha256': '7d312cd11457c3dd117d0ffe5631248fde42fc96fd7872453c7b4d7027be9755', 'git_blob': 'c4e83f0a766f8f1fd2e6ab183363a4ced3eb1802'}, {'path': 'prefix83_native_outer.py', 'bytes': 9597, 'sha256': 'f64efce65fb239fdd33ecb913a059105ef109cbeb04022a3cb556bf9374303db', 'git_blob': '452315ea5d51c9b02a196a686a47593123dc6f89'}, {'path': 'prefix83_terminal_export.py', 'bytes': 12231, 'sha256': '2654afcb2e60b1328e11b8f24c76f523a399387b9738592bf461bae5ad68aba7', 'git_blob': 'e75db30c77ac677b9eafb17f1d7d1e0bf263e74d'}, {'path': 'independent_source_review.json', 'bytes': 31835, 'sha256': '0de2a4eace6564c3f832faa516cd2e4f6f16cc64878479f690e5e71822366b30', 'git_blob': 'd2eb71693e9b4e25aad46c84288655a2b2ef6f89'}, {'path': 'prefix83_config.template.json', 'bytes': 2801, 'sha256': '5fb4275c818555ab31e2a4175581f1de28e7904c2a2ff7da1401fa16a6e1f538', 'git_blob': '03f124b8a74d9569527f3d1c73c72cab8b53a965'}, {'path': 'prefix83_protocol.json', 'bytes': 2544, 'sha256': 'db5a53a114205c6a157d52cb28593797c801e863c9321c156427d7c0786874c3', 'git_blob': 'a79120c70d6e27a2f1581796a4390dfdc48d93a8'}, {'path': 'original_core.json', 'bytes': 2623355, 'sha256': '5a91f1679a02ba2dd860b268e55372232e7b4886ef086100fd7d330a9885b089', 'git_blob': 'd5dbc4e3fc307b1eca27becf64d00107e13e5361'}, {'path': 'delta6_carrier.json', 'bytes': 1319441, 'sha256': '19876ac33078f41a88fa736a25b3c0bf9eeb57d81a5072618f71abdde177d81c', 'git_blob': '62693f24f02aff0e67ca72e744197ee39599546b'}, {'path': 'carrier.part-0000.utf8', 'bytes': 2000000, 'sha256': '1ff1a657e8b890d654f53d82ff25292cf40fd3c316823333de11e4739a3d92c3', 'git_blob': '71bbc61d0bc0422366a670ef2657fc101748ccaf'}, {'path': 'carrier.part-0001.utf8', 'bytes': 2000000, 'sha256': '50357895e613c40e6dd913eeed1e741cc5ecb38cc0066cf4d421f55c95ff9038', 'git_blob': 'b32666e01725a79561416491a373878a383d3fc5'}, {'path': 'carrier.part-0002.utf8', 'bytes': 2000000, 'sha256': 'ca15e41fb69f395fb4cd783ca1eef1aed007e84e5c79b9bf8e3b530c93920e63', 'git_blob': '8dc336f1d7d05a552384701063937f311ffc428b'}, {'path': 'carrier.part-0003.utf8', 'bytes': 951335, 'sha256': '266b3fec84a98fefa2764ea705eddff1bedb13c8b06de7e8a5f2b4c69e02b180', 'git_blob': 'fb32800420bcb2b5aea7e8aabd606375be5beda7'}, {'path': 'materialize_original_pairs.py', 'bytes': 7810, 'sha256': 'bde0399add633b248252f354712a01fc68f861f2b3a101bfbb18b38ff7c73571', 'git_blob': 'f315e042179eaacb2b8304d74f10dd3a6545505b'}, {'path': 'prepare_remaining3_host_inputs.py', 'bytes': 5857, 'sha256': '12ae46ace93dc6d773c789e8664bac2bfe4bad9e449277f29a3de7711ca40c9c', 'git_blob': 'a0a7deb4f41f17f23d8a6a1c4290bdbdd22d19fd'}, {'path': 'previous_ng9_delta.json', 'bytes': 1447322, 'sha256': '3e23cb2809991f0ba7d4abaa3336a31b4c094d3c9c5727b1cc9c1e5bca897350', 'git_blob': '33ebbba1c831f621fa5ab0349cbb4814bf1c4b35'}, {'path': 'reassemble_carrier_from_parts.py', 'bytes': 2814, 'sha256': '36577f3fdc081e66cadb9e788ae1b3175cda557a9c1008ed46d9516254013a1f', 'git_blob': 'e4605a49b3448f5fa5e78b6b5e8db9488779c949'}, {'path': 'six_pair_index.json', 'bytes': 3034, 'sha256': 'b357a70ec3400b56e64f39999d8d06e95648f5e9d293aff9e0b5cc5770d075d5', 'git_blob': '51471eec90a8f7f63c6d0cba6ec4a62db5cd8a33'}]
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
