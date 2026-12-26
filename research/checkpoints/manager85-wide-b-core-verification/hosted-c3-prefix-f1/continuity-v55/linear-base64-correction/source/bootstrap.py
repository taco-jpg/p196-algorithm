import base64, hashlib, json, os, pathlib, resource, shutil, time, urllib.request
repo = "taco-jpg/p196-algorithm"
branch = "research/manager85-isolated-data-recovery"
workflow = ".github/workflows/manager257-cli2-519087-terminal-data-audit.yml"
if os.environ.get("GITHUB_REPOSITORY") != repo or os.environ.get("GITHUB_REF") != "refs/heads/" + branch:
    raise SystemExit("Exact owned DATA branch required")
if os.environ.get("GITHUB_RUN_ATTEMPT") != "1" or not os.environ.get("GITHUB_RUN_ID", "").isdigit():
    raise SystemExit("Exactly one hosted DATA attempt")
if os.environ.get("GITHUB_WORKFLOW_REF") != repo + "/" + workflow + "@refs/heads/" + branch:
    raise SystemExit("Exact one-path DATA workflow required")
token = os.environ.get("GITHUB_TOKEN")
if not token:
    raise SystemExit("Parent Git publication token required")
started = time.monotonic()
request_count = 0
response_total = 0
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *args, **kwargs):
        raise RuntimeError("No bootstrap redirect")
opener = urllib.request.build_opener(NoRedirect)
registry_pin = {"path":"controls.json","bytes":1572,"sha256":"6bff28c5733914a19d185400113317b8753b9bd86f95f58118c7b4f44930c662","git_blob":"f35a7c65aee46c3124c56bf8a1bbedc3330a7597"}
root = pathlib.Path(os.environ["RUNNER_TEMP"]) / ("manager257_terminal_data_adapter_" + os.environ["GITHUB_RUN_ID"] + "_1")
root.mkdir(mode=0o700, exist_ok=False)
def get_blob(pin):
    global request_count, response_total
    request_count += 1
    remaining = 90 - (time.monotonic() - started)
    if request_count > 8 or remaining <= 0 or pin["bytes"] > 1024 * 1024:
        raise RuntimeError("Finite bootstrap source/count/wall bound")
    req = urllib.request.Request("https://api.github.com/repos/" + repo + "/git/blobs/" + pin["git_blob"],
        headers={"Authorization":"Bearer " + token,"Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28","User-Agent":"manager257-terminal-data-bootstrap"})
    with opener.open(req, timeout=min(20, remaining)) as response:
        raw = response.read(2 * 1024 * 1024 + 1)
    response_total += len(raw)
    if len(raw) > 2 * 1024 * 1024 or response_total > 4 * 1024 * 1024:
        raise RuntimeError("Finite complete bootstrap response bound")
    obj = json.loads(raw)
    if obj.get("sha") != pin["git_blob"] or obj.get("size") != pin["bytes"] or obj.get("encoding") != "base64":
        raise RuntimeError("Exact immutable bootstrap envelope")
    encoded = obj["content"].replace("\n", "")
    body = base64.b64decode(encoded, validate=True)
    if base64.b64encode(body).decode() != encoded or len(body) != pin["bytes"] or hashlib.sha256(body).hexdigest() != pin["sha256"]:
        raise RuntimeError("Exact complete bootstrap bytes")
    if hashlib.sha1(b"blob " + str(len(body)).encode() + b"\0" + body).hexdigest() != pin["git_blob"]:
        raise RuntimeError("Bootstrap Git object identity")
    body.decode("utf-8", errors="strict")
    return body
def save(name, body):
    with (root / name).open("xb") as stream:
        stream.write(body)
    (root / name).chmod(0o600)
registry_raw = get_blob(registry_pin)
save("controls.json", registry_raw)
rows = json.loads(registry_raw)["files"]
if len(rows) != 7 or len({r["path"] for r in rows}) != 7:
    raise RuntimeError("Exact seven source bodies")
expected = {"contract.json","hash_library.js","pure_contract.js","auditor_adapter.js","audit_worker.mjs","launch_child.py","supervisor.mjs"}
if {r["path"] for r in rows} != expected:
    raise RuntimeError("Exact source inventory")
for row in rows:
    save(row["path"], get_blob(row))
save("bootstrap-receipt.json", (json.dumps({"schema":"manager257-hosted-data-bootstrap-receipt-v1","requests":request_count,"response_bytes":response_total,"elapsed_seconds":time.monotonic()-started,"source_registry":registry_pin,"complete_source_rows":rows,"native_calls":0,"original_provider_calls":0},sort_keys=True,indent=2)+"\n").encode())
allowed = os.sched_getaffinity(0)
if not allowed:
    raise SystemExit("Available DATA CPU required")
os.sched_setaffinity(0, {min(allowed)})
resource.setrlimit(resource.RLIMIT_CPU, (900, 905))
resource.setrlimit(resource.RLIMIT_NOFILE, (64, 64))
resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
resource.setrlimit(resource.RLIMIT_FSIZE, (128 * 1024 * 1024, 128 * 1024 * 1024))
node = shutil.which("node")
if not node or not pathlib.Path(node).is_absolute():
    raise SystemExit("Existing Node runtime required")
os.environ.pop("NODE_OPTIONS", None)
os.environ.pop("NODE_PATH", None)
os.chdir(root)
os.execv(node, [node, "--max-old-space-size=768", str(root / "supervisor.mjs"), "6f1a4fe765a861cb12a7021a9adad7037adcd975af5bb291e74c4f2262a11b49", "6bff28c5733914a19d185400113317b8753b9bd86f95f58118c7b4f44930c662"])
