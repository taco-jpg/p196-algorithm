#!/usr/bin/env python3
"""Control-only synthetic tests. No Lean, provider, owner claim, or Serotine execution."""
import ast, copy, hashlib, io, json, pathlib, sys, tempfile, time, types
import urllib.error, urllib.request

source = pathlib.Path(sys.argv[1]).read_bytes()
tree = ast.parse(source.decode("utf-8"), filename="reviewed_owner_runner.py")
compile(tree, "reviewed_owner_runner.py", "exec")
assignment = next(n for n in tree.body if isinstance(n, ast.Assign) and
                  any(isinstance(t, ast.Name) and t.id == "TARGETS" for t in n.targets))
targets = ast.literal_eval(assignment.value)
packet_assignment = next(n for n in tree.body if isinstance(n, ast.Assign) and
                         any(isinstance(t, ast.Name) and t.id == "PACKET" for t in n.targets))
packet = ast.literal_eval(packet_assignment.value)
guard = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and
             n.name == "validate_owner_authorization")
guard_code = compile(ast.fix_missing_locations(ast.Module(body=[guard], type_ignores=[])),
                     "isolated_owner_authority_guard.py", "exec")
target = targets[0]
assert len(targets) == 1
HEAD, PREP, NOW = "2" * 40, "1" * 40, 2000000000000
claim_path = "research/checkpoints/owner-native-verification/claims/" + target["source_pin"][1] + ".json"
act_path = packet + "/activations/" + target["source_pin"][1] + ".json"
sha = lambda raw: hashlib.sha256(raw).hexdigest()
git = lambda raw: hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
encode = lambda obj: (json.dumps(obj, indent=2) + "\n").encode()

class Rejected(Exception):
    pass

def require(condition, message):
    if not condition:
        raise Rejected(message)

def unique_json(raw):
    def pairs(items):
        out = {}
        for key, value in items:
            require(key not in out, "Duplicate JSON key")
            out[key] = value
        return out
    return json.loads(raw, object_pairs_hook=pairs)

def fixture():
    env = {"GITHUB_ACTOR": "sodium-qed", "GITHUB_ACTOR_ID": "128518157",
           "GITHUB_TRIGGERING_ACTOR": "sodium-qed", "GITHUB_REPOSITORY_ID": "1417407400",
           "GITHUB_WORKFLOW_SHA": HEAD, "GITHUB_SHA": HEAD, "GITHUB_REF": "refs/heads/main",
           "GITHUB_WORKFLOW_REF": "taco-jpg/p196-algorithm/.github/workflows/p196-owner-zero-nine-low100-six-exit-exclusion.yml@refs/heads/main",
           "GITHUB_JOB": "verify"}
    owner = {"kind": "AUTHENTICATED_GITHUB_WRITER_SINGLE_SOURCE_ATTEMPT",
             "writer": {"login": "sodium-qed", "id": 128518157},
             "issued_at_ms": NOW - 1000, "expires_at_ms": NOW + 1800000,
             "claim_path": claim_path}
    act = {"owner_authorization": owner, "activation_id": "synthetic-control-only-fixture",
           "approved_preparation_commit": PREP,
           "approved_runner_sha256": sha(source), "approved_workflow_sha256": "5" * 64,
           "current_control_review_pin": [2000, "6" * 64],
           "closed_manifest_pin": [3000, "7" * 64],
           "physical_custody_sha256": "8" * 64, "standard_pins_sha256": "9" * 64,
           "target_order": [target["module"]], "maximum_new_targets": 1,
           "limits": {"cpu_count": 1, "cpu_seconds": 600, "wall_seconds": 600,
                      "memory_bytes": 8589934592, "stack_bytes": 67108864,
                      "output_file_bytes": 67108864, "tooling_file_bytes": 536870912},
           "runner_budget_seconds": 750,
           "legacy_preflight": {"same_source_active_runs": [],
                                "same_source_admission_observed": False}}
    contract = {"module": target["module"], "source_pin": target["source_pin"],
                "source_git_sha1": target["source_git_sha1"],
                "audit_pin": target["audit_pin"], "audit_git_sha1": target["audit_git_sha1"],
                "source_review_blob": target["source_review_blob"],
                "runner_sha256": act["approved_runner_sha256"],
                "workflow_sha256": act["approved_workflow_sha256"],
                "current_control_review_pin": act["current_control_review_pin"],
                "closed_manifest_pin": act["closed_manifest_pin"],
                "physical_custody_sha256": act["physical_custody_sha256"],
                "standard_pins_sha256": act["standard_pins_sha256"],
                "target_order": act["target_order"], "maximum_new_targets": 1,
                "limits": copy.deepcopy(act["limits"]), "runner_budget_seconds": 750,
                "required_leaf_actions": ["compile", "default_replay", "full_literal_audit"]}
    claim = {"schema": "p196-github-owner-consumed-source-attempt-v1",
             "status": "CONSUMED_FOR_ONE_NATIVE_ATTEMPT",
             "activation_id": act["activation_id"], "preparation_commit": PREP,
             "writer": copy.deepcopy(owner["writer"]), "issued_at_ms": owner["issued_at_ms"],
             "expires_at_ms": owner["expires_at_ms"], "contract": contract,
             "serotine_identity_or_fence_claimed": False,
             "existing_serotine_workflows_modified": False,
             "bootstrap_failure_refunds_attempt": False}
    event = {"ref": "refs/heads/main", "before": PREP, "after": HEAD,
             "forced": False, "deleted": False, "created": False,
             "repository": {"full_name": "taco-jpg/p196-algorithm", "id": 1417407400},
             "sender": {"login": "sodium-qed", "id": 128518157},
             "commits": [{"id": HEAD}], "head_commit": {"id": HEAD}}
    commit = {"sha": HEAD, "parents": [{"sha": PREP}],
              "files": [{"filename": act_path, "status": "added"},
                        {"filename": claim_path, "status": "added"}]}
    return {"env": env, "act": act, "claim": claim, "event": event, "commit": commit,
            "history": [{"sha": HEAD}], "preexisting": False, "pagination": False,
            "outage": False, "bad_act_pin": False}

class Response:
    status = 200
    def __init__(self, raw, headers=None):
        self.raw = raw
        self.headers = headers or {}
    def __enter__(self):
        return self
    def __exit__(self, *args):
        return False
    def read(self, n):
        return self.raw[:n]

def run_case(name, mutate=None, expected_error=None):
    f = fixture()
    if mutate:
        mutate(f)
    act_raw = encode(f["act"])
    f["claim"]["activation"] = {"bytes": len(act_raw), "sha256": sha(act_raw),
                                "git_blob_sha1": git(act_raw)}
    if f["bad_act_pin"]:
        f["claim"]["activation"]["sha256"] = "0" * 64
    writes = {}
    calls = []
    with tempfile.TemporaryDirectory(prefix="p196-control-only-") as td:
        root = pathlib.Path(td)
        control = root / "control"
        control.mkdir()
        (control / "ACTIVATION.json").write_bytes(act_raw)
        event_path = root / "event.json"
        event_path.write_bytes(encode(f["event"]))
        f["env"]["GITHUB_EVENT_PATH"] = str(event_path)
        def open_response(request, timeout):
            url = request.full_url
            calls.append(url)
            if f["outage"]:
                raise urllib.error.HTTPError(url, 503, "synthetic outage", {}, io.BytesIO(b""))
            if "/commits/" + HEAD + "?per_page=100" in url:
                return Response(encode(f["commit"]), {"Link": "synthetic-next"} if f["pagination"] else {})
            if "?sha=" + HEAD + "&path=" in url:
                return Response(encode(f["history"]))
            if "/" + HEAD + "/" + claim_path in url:
                return Response(encode(f["claim"]))
            if "/" + PREP + "/" + claim_path in url:
                if f["preexisting"]:
                    return Response(encode(f["claim"]))
                raise urllib.error.HTTPError(url, 404, "synthetic absent", {}, io.BytesIO(b""))
            raise AssertionError("Unexpected control-only URL: " + url)
        ns = {"require": require, "os": types.SimpleNamespace(environ=f["env"]),
              "time": types.SimpleNamespace(time=lambda: NOW / 1000,
                                            time_ns=lambda: NOW * 1000000,
                                            monotonic=time.monotonic),
              "Path": pathlib.Path, "TARGETS": targets, "PACKET": packet,
              "CHUNK": 1048576, "REPOSITORY": "taco-jpg/p196-algorithm",
              "unique_json": unique_json, "sha_bytes": sha, "git_blob_sha1": git,
              "json": json,
              "urllib": types.SimpleNamespace(
                  request=types.SimpleNamespace(Request=urllib.request.Request, urlopen=open_response),
                  error=urllib.error),
              "exact_write": lambda path, raw: writes.__setitem__(path.name, raw)}
        exec(guard_code, ns)
        error = None
        try:
            ns["validate_owner_authorization"](f["act"], control / "HOSTED_RUNNER.py")
        except Exception as exc:
            error = str(exc)
        if expected_error is None:
            assert error is None, (name, error)
            assert list(writes) == ["OWNER_AUTHORITY.json"]
            assert unique_json(writes["OWNER_AUTHORITY.json"])["status"] == \
                "PASS_ACTUAL_OWNER_PUSH_AND_DURABLE_NEW_CLAIM"
        else:
            assert error is not None and expected_error in error, (name, error, expected_error)
            assert not writes, (name, "authority evidence emitted for a rejected fixture")
    return {"name": name, "pass": True, "expected": "accept_synthetic" if expected_error is None else "reject",
            "observed_error": error, "synthetic_requests": len(calls)}

cases = [
("valid_platform_shape_without_changed_file_arrays", None, None),
("wrong_actor", lambda f: f["env"].update(GITHUB_ACTOR="unapproved"), "Wrong authenticated"),
("wrong_actor_id", lambda f: f["env"].update(GITHUB_ACTOR_ID="1"), "Wrong authenticated"),
("wrong_workflow_commit", lambda f: f["env"].update(GITHUB_WORKFLOW_SHA=PREP), "Wrong authenticated"),
("wrong_executing_workflow", lambda f: f["env"].update(GITHUB_WORKFLOW_REF="other.yml@refs/heads/main"), "Wrong authenticated"),
("wrong_executing_job", lambda f: f["env"].update(GITHUB_JOB="other"), "Wrong authenticated"),
("wrong_ref", lambda f: f["env"].update(GITHUB_REF="refs/heads/unapproved"), "Wrong authenticated"),
("substituted_task", lambda f: f["act"].update(task={}), "substituted Serotine"),
("wrong_authority_kind", lambda f: f["act"]["owner_authorization"].update(kind="lease"), "Missing explicit"),
("expired_authorization", lambda f: f["act"]["owner_authorization"].update(expires_at_ms=NOW - 1), "stale"),
("unbounded_authorization", lambda f: f["act"]["owner_authorization"].update(expires_at_ms=NOW + 7200000), "stale"),
("wrong_consumption_key", lambda f: f["act"]["owner_authorization"].update(claim_path="by-uuid.json"), "canonical"),
("circular_claim_pin", lambda f: f["act"]["owner_authorization"].update(claim_pin=[1, "0"*64]), "circular"),
("forced_push", lambda f: f["event"].update(forced=True), "does not extend"),
("wrong_push_before", lambda f: f["event"].update(before="3"*40), "does not extend"),
("wrong_sender", lambda f: f["event"]["sender"].update(id=1), "sender"),
("multiple_pushed_commits", lambda f: f["event"]["commits"].append({"id": PREP}), "one exact commit"),
("wrong_actual_parent", lambda f: f["commit"].update(parents=[{"sha": "3"*40}]), "wrong preparation"),
("extra_changed_path", lambda f: f["commit"]["files"].append({"filename":"extra","status":"added"}), "two permitted additions"),
("modified_ACT", lambda f: f["commit"]["files"][0].update(status="modified"), "two permitted additions"),
("wrong_claim_path_in_diff", lambda f: f["commit"]["files"][1].update(filename="wrong"), "two permitted additions"),
("preexisting_claim", lambda f: f.update(preexisting=True), "already has a consumed"),
("recreated_claim_history", lambda f: f["history"].append({"sha": PREP}), "earlier attempt"),
("empty_history", lambda f: f.update(history=[]), "earlier attempt"),
("mismatched_complete_ACT", lambda f: f.update(bad_act_pin=True), "complete actual ACT"),
("changed_source_contract", lambda f: f["claim"]["contract"].update(source_git_sha1="0"*40), "exact reviewed proof"),
("unconsumed_record", lambda f: f["claim"].update(status="RESERVED"), "exact reviewed proof"),
("false_serotine_identity", lambda f: f["claim"].update(serotine_identity_or_fence_claimed=True), "impersonate Serotine"),
("attempt_refund", lambda f: f["claim"].update(bootstrap_failure_refunds_attempt=True), "refund"),
("active_legacy_run", lambda f: f["act"]["legacy_preflight"].update(same_source_active_runs=[1]), "legacy-route exclusion"),
("already_admitted_source", lambda f: f["act"]["legacy_preflight"].update(same_source_admission_observed=True), "legacy-route exclusion"),
("paginated_commit_response", lambda f: f.update(pagination=True), "paginated"),
("authority_API_outage", lambda f: f.update(outage=True), "503")
]
results = [run_case(*case) for case in cases]
report = {"schema":"p196-owner-control-only-preflight-v1",
          "status":"PASS_PYTHON_SYNTAX_AND_SYNTHETIC_AUTHORITY_FIXTURES",
          "runner":{"bytes":len(source),"sha256":sha(source),"git_blob_sha1":git(source)},
          "syntax":"complete runner compiled to Python code without execution",
          "tests":results,"count":len(results),"native_Lean_started":0,
          "provider_acquired_or_executed":0,"real_owner_claim_created":False,
          "qualification":"Synthetic authority fixtures only. No source theorem admission or real native authorization."}
pathlib.Path(sys.argv[2]).write_bytes(encode(report))
print(json.dumps(report, separators=(",",":")))
