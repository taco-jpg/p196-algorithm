import ast, base64, hashlib, json, os, pathlib, re, time
import urllib.request
SOURCES = [
  {
    "path": "uniform_transport_common.py",
    "git_blob": "aab260985695155d547e87d01940e51bf02a2978",
    "bytes": 26964,
    "sha256": "2b1d326d71a8b945d849e7e02417867d8518c8d47fc586434d3c4a6efbec50f1"
  },
  {
    "path": "uniform_materializer.py",
    "git_blob": "4ff1fb4dd2b0de18025b063e8707c7588a02a6d8",
    "bytes": 9817,
    "sha256": "5b59ed83831b6e9c52288b67d66853a775eea51916a9cf24c6c797a068f1105a"
  },
  {
    "path": "uniform_guard_checks.py",
    "git_blob": "3b388c9a31738ad080e46afcea817802e3ad7be8",
    "bytes": 6839,
    "sha256": "b4180106c2c054724cd7c72d70f38e735f9faf2e71eef28478824d7cef34c1b1"
  },
  {
    "path": "uniform_preflight.py",
    "git_blob": "7ebd3fee9f14b67873f69298fd02066b34f5e798",
    "bytes": 7773,
    "sha256": "d490a5e567e43759ecdff9138c1854007e026be16854d47f846cdef75897a6ba"
  },
  {
    "path": "uniform_grant_bridge.py",
    "git_blob": "0db299c353bb8375eb04a2db6543bba649d62fce",
    "bytes": 34756,
    "sha256": "2d8b3e614eaa3a2dd0d2f98f8038c8067d2944d4b40d52f9ff716df48fe36cea"
  },
  {
    "path": "uniform_terminal_export.py",
    "git_blob": "2de6b70f72246974bc1f039d49960bc5af82658e",
    "bytes": 11456,
    "sha256": "4d8ea49c47e978872aa7bfb4aa0fb1f6a2316457b582f5e0beb171d742abcc9c"
  },
  {
    "path": "uniform_native_outer.py",
    "git_blob": "8489e27751f7c67052198b0f7afa3aeccd768537",
    "bytes": 8475,
    "sha256": "dda3bbf6c87e15f7d6b49160a1642049590fecc8fe3a2bbb0ee6dc22d37def1a"
  },
  {
    "path": "uniform_config.template.json",
    "git_blob": "d64a2481638fe3f9aaaa3fc9f3f032c059262838",
    "bytes": 2805,
    "sha256": "8ed93222bcbe74bd7f2c23cc9c9335d89f16a60e559437e09d0fe0354a6cead4"
  },
  {
    "path": "uniform_protocol.json",
    "git_blob": "44a5d15a8e2a3b49a2e78814b4fda21f141f2c9b",
    "bytes": 13717,
    "sha256": "c95f54e18a17a28317cc965c110bc61b101948e335175a2a5b7f5970c9782e98"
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
    "git_blob": "6119121007a63570eb6fef3cb91a5d7edce22a30",
    "bytes": 11171,
    "sha256": "a9c97608fbe5e4b17884055b54ac9da165d8f7dc927ff9f4ee07b65a11194ae4"
  },
  {
    "path": "allocation_current.json",
    "git_blob": "3ada10353335c53ca3c171085b92c4274e242caa",
    "bytes": 16382,
    "sha256": "1d2a193cda679c25fad460534061cda7491b68be758138216acd811207ffcaf2"
  },
  {
    "path": "independent_successor_authority_review.json",
    "git_blob": "4bfe3d522b2216d14348c230cd36ed1785daeb1f",
    "bytes": 37384,
    "sha256": "336061fe36fa8f6e55c8ac7fd0c7afd99ff221168c824544a5d2f2352b9064a8"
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
