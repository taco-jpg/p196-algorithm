#!/usr/bin/env python3
"""Inert actual-Python fixture. UNEXECUTED during authoring.
Exact AST-selected pure controller paths and synthetic records only.
No network, subprocess, Lean, repository write, ref or claim.
"""
import ast, copy, hashlib, json, pathlib, re, sys

def identity(raw):
    if isinstance(raw, str):
        raw = raw.encode("utf-8")
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def checked(raw, pin, label):
    actual = identity(raw)
    if any(actual.get(k) != v for k, v in pin.items()):
        raise RuntimeError(label + ": exact byte identity differs")
    return raw

fixture = json.loads(pathlib.Path(sys.argv[1]).read_text())
if fixture["schema"] != "HISTORY_FOUR_PYTHON_FIXTURE_INPUT_V1" or fixture["synthetic_only"] is not True:
    raise RuntimeError("Only explicit inert synthetic fixture inputs are allowed")
fixture["catalog"] = json.loads(fixture["catalog_utf8"])
fixture["providers"] = json.loads(fixture["provider_catalog_utf8"])
fixture["render_input"]["catalog"] = fixture["catalog"]
fixture["render_input"]["providers"] = fixture["providers"]
fixture["render_input"]["catalog_utf8"] = fixture["catalog_utf8"]
fixture["render_input"]["provider_catalog_utf8"] = fixture["provider_catalog_utf8"]
code = fixture["controller_utf8"]
checked(code, fixture["controller_identity"], "actual complete controller")
tree = ast.parse(code)
definitions = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
wanted = ["module_path", "build_imported_audit", "direct_dependency_plan",
          "current_entry_path", "root_binding_expected", "root_file_creation_authority"]
assignment_names = {
    "TARGET_SPECS", "TYPED_DRIVER_SPECS", "SOURCE_DIAGNOSTICS", "SELECTED_DEPENDENCY_EDGES",
    "TARGET_SOURCES", "CONTINUED_SOURCES", "ZERO_ENTRY_POLICY", "EXCLUDED_PRIOR_SOURCES",
    "GLOBAL_ENTRY_PREFIX", "CONTINUATION_PREFIX", "OWNER_ANCHOR", "CLAIM_MARKER",
    "ROOT_ADMISSION_BEGIN", "ROOT_ADMISSION_END"}
assignments = [n for n in tree.body if isinstance(n, ast.Assign) and len(n.targets) == 1
               and isinstance(n.targets[0], ast.Name) and n.targets[0].id in assignment_names]
assert {n.targets[0].id for n in assignments} == assignment_names
env0 = {"json": json, "re": re, "Path": pathlib.Path,
        "CONTEXT": pathlib.Path("/synthetic/no-files-created"),
        "checked": checked, "ident": identity, "REPO": "taco-jpg/p196-algorithm", "BRANCH": "main"}
exec(compile(ast.fix_missing_locations(ast.Module(
    body=assignments + [definitions[n] for n in wanted], type_ignores=[])),
    "<exact-controller-pure-paths>", "exec"), env0)
pure_functions = compile(ast.fix_missing_locations(ast.Module(body=[definitions[n] for n in wanted], type_ignores=[])), "<exact-controller-function-globals>", "exec")
pre = definitions["preflight"]
loop_index = next(i for i,n in enumerate(pre.body) if isinstance(n, ast.For)
    and isinstance(n.iter, ast.Call) and isinstance(n.iter.func, ast.Name)
    and n.iter.func.id == "enumerate" and n.iter.args and isinstance(n.iter.args[0], ast.Call)
    and isinstance(n.iter.args[0].func, ast.Name) and n.iter.args[0].func.id == "zip")
source_nodes = []
for n in pre.body[loop_index:]:
    if isinstance(n, ast.If) and "os.environ.get" in ast.unparse(n.test):
        break
    source_nodes.append(n)
pure_loop = compile(ast.fix_missing_locations(ast.Module(body=source_nodes, type_ignores=[])),
                    "<exact-controller-source-loop>", "exec")
catalog, providers = fixture["catalog"], fixture["providers"]
manifest = fixture["render_input"]["manifest"]
copied = providers["accepted_pairs"] + providers["compiled_proof_providers"]

def strings(x):
    if isinstance(x, str):
        return [x]
    if isinstance(x, list):
        return [s for y in x for s in strings(y)]
    if isinstance(x, dict):
        return [s for y in x.values() for s in strings(y)]
    return []

def source_loop(value):
    e = dict(env0)
    e.update(CATALOG=copy.deepcopy(value), PROVIDERS=providers, M=manifest,
        SOURCE_BYTES={}, seen_modules={p["module"] for p in copied}, seen_sources=set(),
        protected=set(manifest["never_enter_source_ids"]) | set(manifest["legacy_unknown_source_ids"])
            | set(env0["EXCLUDED_PRIOR_SOURCES"]) | {p["source"]["git_blob"] for p in copied},
        snapshot_values={k:set(strings(v)) for k,v in fixture["snapshots"].items()})
    e["TARGETS"] = e["CATALOG"]["sources"]
    exec(pure_functions, e)
    exec(pure_loop, e)
    return e

positive = source_loop(catalog)
assert len(positive["TARGETS"]) == 4
assert [len(t["audits"]) for t in positive["TARGETS"]] == [1,10,7,2]
assert [len(t["diagnostics"]["lines"]) for t in positive["TARGETS"]] == [0,0,163,6]
assert len(copied) == 23
source_negative_count = 0
def rejects_source(label, mutate):
    global source_negative_count
    c = copy.deepcopy(catalog)
    mutate(c)
    try:
        source_loop(c)
    except Exception:
        source_negative_count += 1
        return
    raise AssertionError("Source negative accepted: " + label)

rejects_source("last audit LF", lambda c: c["sources"][1]["literal_audit_directives"].__setitem__(
    -1,c["sources"][1]["literal_audit_directives"][-1]+"\n"))
rejects_source("driver text", lambda c: c["sources"][2].__setitem__(
    "imported_audit_source_utf8",c["sources"][2]["imported_audit_source_utf8"]+"\n"))
rejects_source("missing diagnostic", lambda c: c["sources"][2]["diagnostics"]["lines"].pop())
rejects_source("wrong parent", lambda c: c["sources"][3]["imports"].reverse())
rejects_source("private binding", lambda c: c["sources"][3]["audit_bindings"][0].__setitem__(
    "declaration_visibility","private"))
rejects_source("wrong audit vector", lambda c: c.__setitem__("audit_vector",[1,10,7,1]))
rejects_source("wrong selected edge", lambda c: c["selected_target_dependencies"][0].__setitem__(
    "provider_index",4))
rejects_source("wrong source order", lambda c: c["sources"].reverse())

class ExactBytes:
    def __init__(self, raw):
        self.raw = raw
    def read_bytes(self):
        return self.raw

ri, rendered = fixture["render_input"], fixture["render_output"]
checked(ri["manifest_utf8"], ri["manifest_identity"], "synthetic frozen manifest")
e = positive
e.update(RUN=str(ri["run"]["id"]), HEAD=ri["run"]["head_sha"], RUN_METADATA=ri["run"],
    ACTUAL_JOB=ri["jobs"]["jobs"][0], MANIFEST_PATH=ExactBytes(ri["manifest_utf8"].encode()),
    SUMMARY={"audit_probe":{"carrier":{"artifact_id":ri["probe"]["id"]}},
             "initial_context_carrier":{"artifact_id":ri["context"]["id"]}},
    LIVE_ANCHOR_BODY=rendered["raw_admission"])
commits = {s["full_creation_commit"]["sha"]:s["full_creation_commit"] for s in ri["original_successes"]}
def api(path, timeout=None):
    if not path.startswith("/commits/") or path.removeprefix("/commits/") not in commits:
        raise AssertionError("Unplanned fixture request: "+path)
    return commits[path.removeprefix("/commits/")]
e["api"] = api
for t,f in zip(e["TARGETS"], rendered["files"]):
    assert e["root_binding_expected"](t) == f["binding"]
    assert len(f["binding"]) == 31
    assert e["root_file_creation_authority"](t,f["content_identity"])["single_added_file_commit_verified"] is True
plans = e["direct_dependency_plan"](e["TARGETS"][3])
assert [p["target_index"] for p in plans] == [3,2]
assert all(p["required_status"] == "REQUIRE_FULL_PASS" for p in plans)
assert all(p["object_resolution"] == "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY" for p in plans)
base_admission = rendered["admission"]
admission_negative_count = 0
def rejects_admission(label, mutate):
    global admission_negative_count
    block = copy.deepcopy(base_admission)
    mutate(block)
    e["LIVE_ANCHOR_BODY"] = e["ROOT_ADMISSION_BEGIN"]+"\n"+json.dumps(block)+"\n"+e["ROOT_ADMISSION_END"]
    try:
        e["root_file_creation_authority"](e["TARGETS"][0],rendered["files"][0]["content_identity"])
    except Exception:
        admission_negative_count += 1
        return
    raise AssertionError("Admission negative accepted: "+label)

rejects_admission("numeric run id", lambda b: b.__setitem__("run_id",int(b["run_id"])))
rejects_admission("five entries", lambda b: b["entries"].append(copy.deepcopy(b["entries"][0])))
rejects_admission("wrong source", lambda b: b["entries"][0].__setitem__("source_git_blob","0"*40))
rejects_admission("extra admission field", lambda b: b.__setitem__("extra",True))
rejects_admission("wrong manifest", lambda b: b["manifest"].__setitem__("git_blob","0"*40))
rejects_admission("wrong tool", lambda b: b["entries"][0].__setitem__("tool","other"))
rejects_admission("replacement request", lambda b: b["entries"][0]["request"].__setitem__("sha_argument_supplied",True))
rejects_admission("missing original success", lambda b: b["entries"][0].__setitem__("response_disposition","UNKNOWN"))
print(json.dumps({"schema":"HISTORY_FOUR_PYTHON_FIXTURE_RESULT_V1","synthetic_only":True,
    "source_targets":4,"copied_context":23,"full_type_vector":[1,10,7,2],
    "binding_field_counts":[31,31,31,31],"parent_indices":[3,2],
    "source_negatives":source_negative_count,"admission_negatives":admission_negative_count,
    "native_processes":0,"network_requests":0,"repository_mutations":0,"source_claims":0},indent=2))
