#!/usr/bin/env python3
"""Read-only reproduction of the failed historical-registry load; no proof gate."""
import hashlib, json, os, platform, subprocess, sys, traceback
from pathlib import Path

ROOT = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
CONTROL = ROOT / "research/checkpoints/d64b-head1816-registry-diagnostic"
OUT = Path(os.environ["RUNNER_TEMP"]) / "d64b-head1816-registry-diagnostic"
OUT.mkdir(parents=True, exist_ok=False)
CONTEXT = json.loads((CONTROL / "context.json").read_text(encoding="utf-8"))

def identity(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}

def save(name, data):
    with (OUT / name).open("xb") as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())
    return identity(data)

def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()

COMMANDS = []
GIT_MAPPING_ARGS = ["-c", "core.packedGitWindowSize=16m", "-c", "core.packedGitLimit=128m"]
def git(*args, input_bytes=None):
    p = subprocess.run(["git", *GIT_MAPPING_ARGS, "-C", str(ROOT), *args], input=input_bytes,
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=90)
    COMMANDS.append({"argv": ["git", *GIT_MAPPING_ARGS, "-C", "GITHUB_WORKSPACE", *args],
                     "returncode": p.returncode, "stdout": identity(p.stdout),
                     "stderr": identity(p.stderr)})
    return p

def required_text(*args):
    p = git(*args)
    assert p.returncode == 0, {"command": args, "stderr": p.stderr.decode("utf-8", "replace")}
    return p.stdout.decode("utf-8").strip()

fail = []
def load_fragments(read_text, names):
    out = {}
    for n in names:
        stem = os.path.basename(n)[:-5]
        try:
            frag = json.loads(read_text(n))
        except Exception as e:
            fail.append(f"{n}: not valid JSON ({e})"); continue
        if list(frag) != [stem]:
            fail.append(f"{n}: must contain exactly one project named {stem!r}"); continue
        out[stem] = frag[stem]
    return out

def main():
    assert os.environ["GITHUB_REPOSITORY"] == CONTEXT["repository"]
    assert os.environ["GITHUB_REF_NAME"] == CONTEXT["branch"]
    assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"
    assert CONTEXT["git_mapping_settings"] == {
        "core.packedGitWindowSize": 16777216, "core.packedGitLimit": 134217728}
    for key, value in CONTEXT["git_mapping_settings"].items():
        assert required_text("config", "--type=int", "--get", key) == str(value), key
    head = required_text("rev-parse", "HEAD")
    assert head == os.environ["GITHUB_SHA"]
    assert required_text("rev-parse", "HEAD^") == CONTEXT["expected_parent"]
    assert required_text("rev-parse", CONTEXT["expected_parent"] + "^") == CONTEXT["failed_commit"]
    assert required_text("rev-list", "--count", "HEAD^..HEAD") == "1"
    assert required_text("rev-parse", CONTEXT["failed_commit"] + "^{tree}") == CONTEXT["failed_tree"]
    assert required_text("rev-parse", CONTEXT["base_commit"] + "^{tree}") == CONTEXT["base_tree"]
    assert identity(Path(__file__).read_bytes()) == CONTEXT["script"]
    assert git("diff", "--exit-code").returncode == 0
    for row in CONTEXT["unchanged_paths"]:
        path = ROOT / row["path"]
        assert identity(path.read_bytes()) == row["identity"], row["path"]
        assert required_text("rev-parse", CONTEXT["failed_commit"] + ":" + row["path"]) == row["identity"]["git_blob"]
    for row in CONTEXT["retained_evidence"]:
        assert identity((ROOT / row["path"]).read_bytes()) == row["identity"], row["path"]
    base = CONTEXT["base_commit"]
    assert required_text("rev-parse", base + ":lean/registry.d") == CONTEXT["baseline_registry_tree"]
    assert required_text("rev-parse", CONTEXT["failed_commit"] + ":lean/registry.d") == CONTEXT["failed_registry_tree"]
    before = {"schema": "p196-head1816-registry-read-intent-v1",
              "status": "STARTED_READ_ONLY_DIAGNOSTIC", "source_commit": head,
              "run_id": int(os.environ["GITHUB_RUN_ID"]), "run_attempt": 1,
              "failed_commit": CONTEXT["failed_commit"], "base_commit": base,
              "diagnostic_predecessor": CONTEXT["expected_parent"],
              "git_mapping_settings": CONTEXT["git_mapping_settings"],
              "compiler_invocations": 0, "validator_invocations": 0, "artifact_downloads": 0,
              "predicate_evaluations": 0, "original_queries": 0}
    intent_pin = save("intent.json", json_bytes(before))
    report = dict(before, schema="p196-head1816-registry-read-result-v1",
                  status="READ_ONLY_DIAGNOSTIC_COMPLETED", intent=intent_pin,
                  python=sys.version, platform=platform.platform(),
                  git_version=required_text("--version"), events=[])
    current_registry = json.loads((ROOT / "lean/registry.json").read_text(encoding="utf-8"))
    historical = git("show", base + ":lean/registry.json")
    save("baseline_registry.json", historical.stdout)
    assert historical.returncode == 0
    old_registry = json.loads(historical.stdout)
    assert {k:v for k,v in old_registry.items() if k != "projects"} == {
        k:v for k,v in current_registry.items() if k != "projects"}
    old_reg = old_registry["projects"]
    old_tree = git("ls-tree", "-r", "--name-only", "-z", base, "lean/registry.d")
    save("baseline_names.bin", old_tree.stdout)
    names = [x for x in old_tree.stdout.decode("utf-8").split("\0") if x.endswith(".json")]
    assert names == ["lean/registry.d/" + x["path"] for x in CONTEXT["baseline_fragments"]]
    report["listed_fragment_count"] = len(names)
    parsed = []
    batch = None
    current_name = None
    try:
        if old_tree.returncode:
            raise ValueError("cannot list baseline registry fragments")
        contents = {}
        if names:
            batch = git("cat-file", "--batch",
                        input_bytes="".join(base + ":" + n + "\n" for n in names).encode())
            save("cat_file_batch.stdout", batch.stdout)
            save("cat_file_batch.stderr", batch.stderr)
            if batch.returncode:
                raise subprocess.CalledProcessError(batch.returncode, batch.args,
                                                    output=batch.stdout, stderr=batch.stderr)
            pos = 0
            for n in names:
                current_name = n
                end = batch.stdout.index(b"\n", pos)
                header = batch.stdout[pos:end].split()
                if len(header) != 3 or header[1] != b"blob":
                    raise ValueError("missing baseline registry fragment: " + n)
                size = int(header[2])
                pos = end + 1
                body = batch.stdout[pos:pos + size]
                contents[n] = body.decode("utf-8")
                parsed.append({"path": n, "header": batch.stdout[end-len(b" ".join(header)):end].decode("ascii", "replace"),
                               "identity": identity(body)})
                pos += size + 1
            report["batch_consumed_bytes"] = pos
            report["batch_total_bytes"] = len(batch.stdout)
        fail_before = len(fail)
        old_reg.update(load_fragments(contents.__getitem__, names))
        if len(fail) != fail_before:
            report["fragment_errors_before_suppression"] = fail[fail_before:]
            del fail[fail_before:]
            raise ValueError("invalid baseline registry fragments")
        report["baseline_load"] = "PASSED"
    except Exception as exc:
        report["baseline_load"] = "FAILED"
        report["exception_type"] = type(exc).__name__
        report["exception_message"] = str(exc)
        report["traceback"] = traceback.format_exc()
        report["current_fragment"] = current_name
    report["parsed_headers"] = parsed
    # Independent individual reads only diagnose a failed batch; no source evaluation.
    report["individual_reads"] = []
    if report["baseline_load"] == "FAILED":
        for row in CONTEXT["baseline_fragments"]:
            name = "lean/registry.d/" + row["path"]
            p = git("show", base + ":" + name)
            result = {"path": name, "returncode": p.returncode, "identity": identity(p.stdout),
                      "expected_git_blob": row["sha"]}
            try:
                assert p.returncode == 0
                value = json.loads(p.stdout)
                assert list(value) == [Path(name).stem]
                assert identity(p.stdout)["git_blob"] == row["sha"]
                result["status"] = "READABLE_EXACT_FRAGMENT"
            except Exception as exc:
                result.update(status="FAILED", exception_type=type(exc).__name__,
                              exception_message=str(exc), stderr=p.stderr.decode("utf-8", "replace"))
            report["individual_reads"].append(result)
    assert git("diff", "--exit-code").returncode == 0
    assert git("status", "--porcelain", "--untracked-files=all").stdout == b""
    report["commands"] = COMMANDS
    report["qualification"] = ("This reproduces only historical Git/JSON reads. A successful reproduction does not "
                               "erase the original failure or establish its transient cause. No Lean, canonical "
                               "verifier, artifact reader, solver, candidate evaluator, or original query is invoked.")
    body = json_bytes(report)
    pin = save("result.json", body)
    print("HEAD1816_REGISTRY_DIAGNOSTIC_JSON_BEGIN", flush=True)
    print(body.decode(), end="", flush=True)
    print("HEAD1816_REGISTRY_DIAGNOSTIC_JSON_END", flush=True)
    print("HEAD1816_REGISTRY_DIAGNOSTIC_SHA256 " + pin["sha256"], flush=True)

try:
    main()
except BaseException as exc:
    failure = {"status": "DIAGNOSTIC_INPUT_OR_RUNTIME_FAILURE",
               "exception_type": type(exc).__name__, "exception_message": str(exc),
               "traceback": traceback.format_exc(), "commands": COMMANDS,
               "compiler_invocations": 0, "validator_invocations": 0,
               "predicate_evaluations": 0, "original_queries": 0}
    data = json_bytes(failure)
    save("failure.json", data)
    print(data.decode(), end="", flush=True)
    raise
