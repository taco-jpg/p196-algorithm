#!/usr/bin/env python3
"""Pinned, bounded GitHub transport verification. No controller module execution."""
import ast, base64, copy, hashlib, io, json, os, re, sys, traceback
import urllib.error, urllib.parse, urllib.request
from pathlib import Path

REPO = "taco-jpg/p196-algorithm"
FUNCTIONS = ("require", "sha", "blobsha", "check", "identity", "request", "api_json", "content_at")
CHECKS = []
FINDINGS = []
NETWORK = []
EVENTS = []
EXTRACTED_CALLS = 0

def identity(raw):
    return {"git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
            "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}

def verify(value, label):
    CHECKS.append({"check": label, "pass": bool(value)})
    if not value:
        raise AssertionError(label)

def read_document(folder, pin, label):
    raw = (folder / pin["git_blob"]).read_bytes()
    verify(identity(raw) == pin, label + " whole identity")
    return raw

def function_text(text, node):
    return ast.get_source_segment(text, node).rstrip() + "\n"

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        raise RuntimeError("Transport verification forbids redirects")

class BoundedOpener:
    def __init__(self, allowed, token, evidence):
        self.allowed, self.token, self.evidence = allowed, token, evidence
        self.cache, self.overrides = {}, {}
        self.live = True
        self.opener = urllib.request.build_opener(NoRedirect())
    def open(self, req, timeout):
        url = req.full_url
        verify(url in self.allowed, "Exact allowed transport URL")
        verify(req.get_method() == "GET" and req.data is None, "Transport read only")
        verify(timeout == 60, "Exact transport timeout")
        verify(urllib.parse.urlsplit(url).hostname == "api.github.com", "Exact authenticated host")
        verify(req.get_header("Authorization") == "Bearer " + self.token, "Authenticated read header")
        if url in self.overrides:
            verify(not self.live, "Negative control has no live transport")
            return io.BytesIO(self.overrides[url])
        if url in self.cache:
            return io.BytesIO(self.cache[url])
        verify(self.live, "No uncached request during offline comparison")
        row = self.allowed[url]
        with self.opener.open(req, timeout=timeout) as response:
            verify(response.geturl() == url and response.status == 200, "Exact successful transport response")
            body = response.read(row["maximum"] + 1)
        verify(len(body) <= row["maximum"], "Bounded whole transport response")
        self.cache[url] = body
        path = self.evidence / row["filename"]
        path.write_bytes(body)
        NETWORK.append({"url": url, "method": "GET", "response": identity(body),
                        "maximum_bytes": row["maximum"], "evidence_file": path.name})
        return io.BytesIO(body)

def extract_environment(raw, function_pins, opener, token, label):
    text = raw.decode("utf-8")
    tree = ast.parse(text, filename=label + ".py", mode="exec")
    compile(tree, label + ".py", "exec", dont_inherit=True)
    verify(True, label + " complete AST and compile without module execution")
    top = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
    verify(all(name in top for name in FUNCTIONS), label + " all selected functions exist")
    nodes = []
    for name in FUNCTIONS:
        node = top[name]
        verify(not node.decorator_list, label + " undecorated " + name)
        verify(identity(function_text(text, node).encode("utf-8")) == function_pins[name],
               label + " exact selected function " + name)
        nodes.append(node)
    verify(all(n.name in FUNCTIONS for n in nodes), label + " selected-only AST")
    env = {"__builtins__": __builtins__, "base64": base64, "hashlib": hashlib,
           "json": json, "re": re, "urllib": urllib, "REPO": REPO, "TOKEN": token,
           "OPENER": opener, "transport_event": lambda kind, fields: EVENTS.append({"kind": kind, **fields})}
    exec(compile(ast.Module(body=nodes, type_ignores=[]), label + "-selected.py", "exec",
                 dont_inherit=True), env)
    verify(all(name not in env for name in ("main", "validate_inputs", "activation_guard",
        "install_runtime", "restore_qualified", "invoke_original_guard", "import_type_audit")),
        label + " no native entry function installed")
    return env, top, text

def call_content(env, fixture):
    global EXTRACTED_CALLS
    EXTRACTED_CALLS += 1
    return env["content_at"](fixture["path"], fixture["commit"])

def run(spec, folder, evidence):
    verify(spec["schema"] == "P196_NATIVE42_EXACT_TRANSPORT_SPEC_V1", "Exact input schema")
    verify(spec["repository"] == REPO, "Exact repository")
    verify(spec["automatic_retry_allowed"] is False, "No automatic retry")
    token = os.environ.get("GITHUB_TOKEN", "")
    verify(bool(token), "Authenticated job token exists")
    documents = {r["role"]: read_document(folder, r["pin"], r["role"]) for r in spec["documents"]}
    verify(len(documents) == len(spec["documents"]) == 7, "Seven exact immutable input documents")
    old, new = documents["old_controller"], documents["corrected_controller"]
    verify(identity(old) == spec["old_controller"] and identity(new) == spec["corrected_controller"],
           "Exact original and corrected controller roles")
    verify(identity(documents["frozen_manifest"]) == spec["manifest"] and
           identity(documents["original_activation"]) == spec["original_activation"], "Exact frozen manifest and activation roles")
    manifest = json.loads(documents["frozen_manifest"])
    failure = json.loads(documents["original_failure"])
    activation = json.loads(documents["original_activation"])
    verify(failure["message"] == "Prepared stage file" and failure["consumed_markers"] == [],
           "Measured failure before source consumption")
    verify(activation["controller"] == spec["old_controller"] and
           activation["manifest"] == spec["manifest"], "Original activation subjects")
    verify(manifest["counts"] == spec["frozen_counts"], "Six frozen subjects and all counts")
    fixtures = spec["fixtures"]
    verify([f["name"] for f in fixtures] == ["small_activation", "large_stage_controller"],
           "Exact two transport fixtures")
    small, large = fixtures
    verify(small["pin"] == spec["original_activation"] and large["pin"] == spec["old_controller"],
           "Fixture complete identities")
    verify(small["pin"]["bytes"] < 1024**2 < large["pin"]["bytes"], "Small and greater-than-one-MiB coverage")
    verify(activation["stage_commit"] == large["commit"], "Actual stage-bound large fixture")
    base = "https://api.github.com/repos/" + REPO
    urls = {f["name"]: base + "/contents/" + urllib.parse.quote(f["path"], safe="/") + "?ref=" + f["commit"]
            for f in fixtures}
    blob_url = base + "/git/blobs/" + large["pin"]["git_blob"]
    allowed = {
        urls[small["name"]]: {"maximum": 16 * 1024**2, "filename": "NETWORK_CONTENTS_ACTIVATE.json"},
        urls[large["name"]]: {"maximum": 16 * 1024**2, "filename": "NETWORK_CONTENTS_CONTROLLER.json"},
        blob_url: {"maximum": 4 * ((large["pin"]["bytes"] + 2) // 3) + 1024 * 1024,
                   "filename": "NETWORK_GIT_BLOB_CONTROLLER.json"}}
    opener = BoundedOpener(allowed, token, evidence)
    old_env, old_ast, old_text = extract_environment(old, spec["functions"]["old"], opener, token, "original41")
    new_env, new_ast, new_text = extract_environment(new, spec["functions"]["current"], opener, token, "corrected42")
    old_validation = function_text(old_text, old_ast["validate_inputs"]).encode("utf-8")
    new_validation = function_text(new_text, new_ast["validate_inputs"]).encode("utf-8")
    verify(old_validation == new_validation and identity(new_validation) == spec["canonical_validate_inputs"],
           "Complete validate_inputs text unchanged, never invoked")
    verify(old_text.count("native311-runtime-") == new_text.count("native311-runtime-") == spec["numeric_runtime_mentions"],
           "Literal numeric runtime protocol retained")
    for f in fixtures:
        actual = call_content(new_env, f)
        new_env["check"](actual, f["pin"], "Transport fixture")
        verify(actual == documents["original_activation" if f is small else "old_controller"],
               f["name"] + " whole fetched bytes equal original pinned bytes")
        (evidence / ("ACTIVATE_EXACT.json" if f is small else "CONTROLLER_EXACT.py")).write_bytes(actual)
    verify(len(NETWORK) == 3 and set(opener.cache) == set(allowed), "Exactly three actual bounded GET reads")
    small_doc = json.loads(opener.cache[urls[small["name"]]])
    large_doc = json.loads(opener.cache[urls[large["name"]]])
    blob_doc = json.loads(opener.cache[blob_url])
    verify(small_doc["encoding"] == "base64", "Actual small Contents response base64")
    verify(large_doc["encoding"] == "none" and large_doc["content"] == "", "Actual large Contents response omitted bytes")
    verify(blob_doc["encoding"] == "base64" and blob_doc["sha"] == large["pin"]["git_blob"],
           "Actual bounded Git-blob response exact large object")
    opener.live = False
    prior_small = call_content(old_env, small)
    old_env["check"](prior_small, small["pin"], "Original small transport")
    verify(prior_small == documents["original_activation"], "Original small reader still passes")
    observed_error = None
    try:
        call_content(old_env, large)
    except RuntimeError as exc:
        observed_error = str(exc)
    verify(observed_error == failure["message"], "Exact original large-file failure reproduced from captured actual metadata")
    verify(len(NETWORK) == 3, "Old comparison makes no additional network call")
    negatives = [
        ("wrong_path", "contents", {"path": large["path"] + ".wrong"}, "Prepared stage file metadata"),
        ("wrong_type", "contents", {"type": "dir"}, "Prepared stage file metadata"),
        ("invalid_blob_sha", "contents", {"sha": "not-a-git-sha"}, "Prepared stage file metadata"),
        ("noninteger_size", "contents", {"size": str(large["pin"]["bytes"])}, "Prepared stage file metadata"),
        ("oversized_metadata", "contents", {"size": 64 * 1024**2 + 1}, "Prepared stage file metadata"),
        ("unsupported_encoding", "contents", {"encoding": "utf-8"}, "Prepared stage encoding"),
        ("unexpected_omitted_content", "contents", {"content": "unexpected"}, "Prepared stage omitted large content"),
        ("blob_sha_mismatch", "blob", {"sha": "0" * 40}, "Prepared stage Git metadata"),
        ("blob_size_mismatch", "blob", {"size": large["pin"]["bytes"] + 1}, "Prepared stage Git metadata"),
        ("decoded_size_mismatch", "blob", {"content": base64.b64encode(b"wrong").decode()}, "Stage file identity")]
    for name, target, changes, expected in negatives:
        altered = copy.deepcopy(large_doc if target == "contents" else blob_doc)
        altered.update(changes)
        url = urls[large["name"]] if target == "contents" else blob_url
        opener.overrides = {url: json.dumps(altered).encode("utf-8")}
        caught = None
        try:
            call_content(new_env, large)
        except RuntimeError as exc:
            caught = str(exc)
        verify(caught == expected, "Reject " + name + " at exact identity gate")
        verify(len(NETWORK) == 3, name + " has zero additional network calls")
    opener.overrides = {}
    wrong_pin = dict(large["pin"], sha256="0" * 64)
    caught = None
    try:
        new_env["check"](documents["old_controller"], wrong_pin, "Full pin")
    except RuntimeError as exc:
        caught = str(exc)
    verify(caught == "Full pin: size/SHA256", "Unchanged downstream SHA256 guard rejects wrong full pin")
    verify(EVENTS == [], "No actual transport error or retry")
    return {"original_large_error": observed_error, "new_small": small["pin"], "new_large": large["pin"],
            "manifest": spec["manifest"], "corrected_controller": spec["corrected_controller"],
            "validation_function": spec["canonical_validate_inputs"],
            "negative_identity_controls": len(negatives) + 1,
            "complete_controller_AST_and_compile_without_execution": True,
            "selected_function_names": list(FUNCTIONS)}

def main():
    spec_path, folder, evidence, result_path = map(Path, sys.argv[1:])
    evidence.mkdir(exist_ok=False)
    spec = json.loads(spec_path.read_bytes())
    details = None
    try:
        details = run(spec, folder, evidence)
    except Exception as exc:
        FINDINGS.append({"type": type(exc).__name__, "message": str(exc)})
        traceback.print_exc()
    execution = {"checker_invocations": 1, "extracted_content_at_calls": EXTRACTED_CALLS,
                 "actual_transport_GET_calls": len(NETWORK), "automatic_retries": 0,
                 "controller_module_execution": 0, "controller_main": 0, "activation_guard": 0,
                 "validate_inputs": 0, "provider_restore": 0, "runtime_install": 0,
                 "Lean_source": 0, "Lean_type": 0, "observer": 0, "adopter": 0, "git_ref_changes": 0}
    result = {"schema": "P196_NATIVE42_EXACT_TRANSPORT_RESULT_V1",
              "status": "PASS_EXACT_BOUNDED_CONTENTS_AND_GIT_BLOB_TRANSPORT" if not FINDINGS else "FAIL_TRANSPORT_VERIFICATION",
              "input": identity(spec_path.read_bytes()), "comparisons": len(CHECKS), "checks": CHECKS,
              "findings": FINDINGS, "network_reads": NETWORK, "transport_events": EVENTS,
              "details": details, "execution": execution,
              "evidence": [{"path": p.name, "pin": identity(p.read_bytes())} for p in sorted(evidence.iterdir()) if p.is_file()]}
    result_path.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"status": result["status"], "comparisons": len(CHECKS),
                      "findings": len(FINDINGS), "execution": execution}, sort_keys=True))
    return 0 if not FINDINGS else 1

if __name__ == "__main__":
    sys.exit(main())
