import ast, base64, hashlib, json, os, pathlib, re, time
import urllib.request
SOURCES = [
  {
    "path": "uniform_transport_common.py",
    "git_blob": "c2f70b016bc39b56c5c71a6e74ecaec290c09e45",
    "bytes": 27553,
    "sha256": "e441087d0da5a033072234b979dd742ce3c335145d158a944af24db10256349c"
  },
  {
    "path": "uniform_materializer.py",
    "git_blob": "869a84148363d5a741cd3b4f5d44c3182c81c948",
    "bytes": 9817,
    "sha256": "f02cade2d22e7bca08ee7ee4318733536d2fa55261c186f595bcb563118d9b1a"
  },
  {
    "path": "uniform_guard_checks.py",
    "git_blob": "3326b81f96bb840ab7ac93139e62612292331e2c",
    "bytes": 6839,
    "sha256": "b5e93ad1e7313c9c6248aa8b3e36eb3cca692e918aba198f0d3c922f7eeafe8d"
  },
  {
    "path": "uniform_preflight.py",
    "git_blob": "f9187f4b26146986817ac4aa2f750b21d306482f",
    "bytes": 7773,
    "sha256": "4f103bce0c3c92ba6b76e640ef37178112c90a0f020546bc733addf7cc5a294e"
  },
  {
    "path": "uniform_grant_bridge.py",
    "git_blob": "b969996476a05468970bf2301e196cf2ef605c68",
    "bytes": 38507,
    "sha256": "8bb1587ddf0bb084b104fb375b852e6850550feb3520590d83f48a4782672f46"
  },
  {
    "path": "uniform_terminal_export.py",
    "git_blob": "7588ca49660354d677a2b9ab83dfa4a2e622f646",
    "bytes": 11514,
    "sha256": "b536c37bd2c36e57d39eeab9302ba844b152d12b0b8b79a1ef588802d7971a89"
  },
  {
    "path": "uniform_native_outer.py",
    "git_blob": "96a6e22e87c562200ff859b77aa1f6d0ce573996",
    "bytes": 8475,
    "sha256": "6dfd641e8d73e8156c859e3d70ea01b1b59d0b28c5e41b9c84a54a80093e33d9"
  },
  {
    "path": "uniform_config.template.json",
    "git_blob": "7841c8c17476b1e5a4111f7657f461691c119821",
    "bytes": 2958,
    "sha256": "66b193eda14e6c59e8cb8752f0ea9c6be5672859565aff6dad4be57ff52368f5"
  },
  {
    "path": "uniform_protocol.json",
    "git_blob": "08b7829819b29f83f35ef19854cf24648cc73b44",
    "bytes": 18191,
    "sha256": "ca5cd957e4afa2af4a164382e3b6502a11eec1dd53dacc1afb0e43a193de7703"
  },
  {
    "path": "assemble_uniform_successor.py",
    "git_blob": "01000788458d97af263bcfce5d3d729236ebf256",
    "bytes": 15761,
    "sha256": "3655ac4bb062c8d5910874705d3aa3f4307d556cc733fcba9aa4d6793d21f859"
  },
  {
    "path": "assembly_bundle.json",
    "git_blob": "c9bf07f6652c928991587057ede195ef0074dcd4",
    "bytes": 1634199,
    "sha256": "89ce19bd6345952d0709879586767319c72dc8b81b27a06eaf993278716adb9c"
  },
  {
    "path": "companion_carrier.json",
    "git_blob": "105a2dff95b535b9a80d7cfcce8dbfd9a6ee70d0",
    "bytes": 3955249,
    "sha256": "a92f731b200a5f64d576df32732032206a5d992c9f7e5cc4aaedac2114e335b3"
  },
  {
    "path": "allocation7239.json",
    "git_blob": "9b963aece76afca39b1eaa5cc16684804d4fb8ce",
    "bytes": 6402,
    "sha256": "2c52cf51e7fd99754ab5c6f206df93e8d820593068cf35f3c43cb6ea999fedf4"
  },
  {
    "path": "independent_source_review.json",
    "git_blob": "d7cfb310b008247d65740e13dbb1cb006414673d",
    "bytes": 20569,
    "sha256": "59368eb660ea25256ab09b8110122a7a84aa0859622e5fe37f544173c52a87aa"
  },
  {
    "path": "independent_status_delta_review.json",
    "git_blob": "b36b6f9a56d4bb891061871449ce7800d4f83754",
    "bytes": 12220,
    "sha256": "9079e08951239df53f463d5b1a0ce696c46cb70790718bbd5c7960da2b3de024"
  },
  {
    "path": "independent_carrier_status_delta_review.json",
    "git_blob": "4069e8499ee35d807f4cd4792d5df5228bcb6cbf",
    "bytes": 12586,
    "sha256": "15def571f2b7883a7f974a8425d5e67ce4dfed88e77f90e9295d7586b4d65f13"
  },
  {
    "path": "uniform_gate181.py",
    "git_blob": "ff1c15334de3be99300d63a06a5cd76076136e00",
    "bytes": 30691,
    "sha256": "9d00afd5b97ec133ecdb437507cee82625444fd157cbafca094748d6ac222e91"
  },
  {
    "path": "native_authority_adapter181.py",
    "git_blob": "7490d68397cb3f235f3f7469355b3ff0e7996767",
    "bytes": 10992,
    "sha256": "a6ec5f39053caeef661934a74edd7aa4d38ca020b576d1f373fb56c0a06f9e67"
  },
  {
    "path": "uniform_successor_authority_overlay.py",
    "git_blob": "09139450ccb49947a130f3b258502a68ba65c3c2",
    "bytes": 36852,
    "sha256": "3b46b4bd5157357315d71038c9fbbbd1bde921971fe3ab8feb32ed60d2fef10b"
  },
  {
    "path": "allocation_current.json",
    "git_blob": "c5ec7104affba1b324f5648939cdc63dcf7b7596",
    "bytes": 36206,
    "sha256": "824b699a012b90d9ec433c289eae278089412b3fe6f39a446b7e3a303fd29c15"
  },
  {
    "path": "independent_successor_authority_review.json",
    "git_blob": "4bfe3d522b2216d14348c230cd36ed1785daeb1f",
    "bytes": 37384,
    "sha256": "336061fe36fa8f6e55c8ac7fd0c7afd99ff221168c824544a5d2f2352b9064a8"
  },
  {
    "path": "independent_proof_repair_review.json",
    "git_blob": "ef139670a104802949f3ada64fecc9b79e63a523",
    "bytes": 31099,
    "sha256": "c340ba4eac72c9d6a0dc1cd6239f57b7dff3fbf05dadd2a0487d390899979efc"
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
root = pathlib.Path(os.environ["RUNNER_TEMP"]) / ("manager85-hosted-uniform-" + rid + "-" + attempt)
need(root.is_absolute(), "Nonabsolute bridge destination")
root.mkdir(mode=0o700)
evidence = root / "workflow"
evidence.mkdir(mode=0o700)
receipt = {"schema": "manager85-hosted-uniform-source-acquisition-v1",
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
            "User-Agent": "manager85-reviewed-hosted-uniform-acquisition",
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
    template_raw = (root / "uniform_config.template.json").read_bytes()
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
    write(root / "uniform_config.json", actual_raw)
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
