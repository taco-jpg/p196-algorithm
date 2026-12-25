import ast, base64, hashlib, json, os, pathlib, re, time
import urllib.request
SOURCES = [
  {
    "path": "uniform_transport_common.py",
    "git_blob": "3b63ee8aeda47a2814cc0a99d5c7f998546c45cc",
    "bytes": 26964,
    "sha256": "0f0bd440061f66d991fbdaa38801c844940b99c98c0f4dc0f823e8a196b0d144"
  },
  {
    "path": "uniform_materializer.py",
    "git_blob": "36d7a57fb3fef292094c70cfbdcdfbec45aae148",
    "bytes": 9817,
    "sha256": "eda45878401cbc7dab1b1ff93016dfa192451c6811ae6537cb4c91d081f7aeca"
  },
  {
    "path": "uniform_guard_checks.py",
    "git_blob": "23a7b0f421c7c80b2eac7886b1fd2712f523447a",
    "bytes": 6839,
    "sha256": "6ddf8f0fe6cb634b2cd1bdb53cf0c4aba4c1c53a85db99b484b2c36772cd8681"
  },
  {
    "path": "uniform_preflight.py",
    "git_blob": "7c249c79eeaaba7ddc4cb404c189bf04d9db0d82",
    "bytes": 7773,
    "sha256": "ecc50691dd86b73cebd018d8a13c0a31dc9bd7afe04045a666358e2cbc934a29"
  },
  {
    "path": "uniform_grant_bridge.py",
    "git_blob": "842dee5de226934b7f100488e4f1d242913dbded",
    "bytes": 34744,
    "sha256": "9194c815d2778c4a73b25e598648c23879062759b69320bdbd117cb8949f1e9a"
  },
  {
    "path": "uniform_terminal_export.py",
    "git_blob": "2de6b70f72246974bc1f039d49960bc5af82658e",
    "bytes": 11456,
    "sha256": "4d8ea49c47e978872aa7bfb4aa0fb1f6a2316457b582f5e0beb171d742abcc9c"
  },
  {
    "path": "uniform_native_outer.py",
    "git_blob": "96901d7bf5708fb02971dd4de65ccde8dc2dd05e",
    "bytes": 8475,
    "sha256": "4d51267ee4727c8fd206b34a06c7fae66faade956e61d9764044bc40fdca7c91"
  },
  {
    "path": "uniform_config.template.json",
    "git_blob": "a3323dc589dc8ac239dbf7fa84ec67149a6a206b",
    "bytes": 2804,
    "sha256": "abc91bf3cff7d6f5229f24044382140e1395d7f3cffbeef1c72ce2bed2af103e"
  },
  {
    "path": "uniform_protocol.json",
    "git_blob": "27e793126f4036bfd4ef56b57e1ecb3be934a188",
    "bytes": 12415,
    "sha256": "7622346fe656f435d8d72f13386b4f3a0a2c2f44fa6958b97cbacfcd4fa27eb9"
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
    "git_blob": "b38a0175088740aec98f390e3e0a096611736800",
    "bytes": 30691,
    "sha256": "b2a1a7d3cebd65659be407be1f039f71d5605d8cbcb4b5c17ac3f2621f0d04c6"
  },
  {
    "path": "native_authority_adapter181.py",
    "git_blob": "7490d68397cb3f235f3f7469355b3ff0e7996767",
    "bytes": 10992,
    "sha256": "a6ec5f39053caeef661934a74edd7aa4d38ca020b576d1f373fb56c0a06f9e67"
  },
  {
    "path": "uniform_successor_authority_overlay.py",
    "git_blob": "49315770bb7a6fff15d986b119f85883ee7fa0e8",
    "bytes": 11171,
    "sha256": "28690e5e623e1ce978f163e2b532de84d03b87f88e9fc05d190276714d11adb5"
  },
  {
    "path": "allocation7322.json",
    "git_blob": "ed16e8cd3627079c435cc4c68bbab8efdde54d2d",
    "bytes": 7647,
    "sha256": "4c442f23d1641f14584af59303ba3c560610738e7ce114e39f72a0b253f54389"
  },
  {
    "path": "independent_successor_authority_review.json",
    "git_blob": "4b0f7fbb401775b20dd7385198a4dd68dbf05f7a",
    "bytes": 32534,
    "sha256": "13034d825e662e07b440250fc1e622e6d636f1adebda55db2527b55307573723"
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
