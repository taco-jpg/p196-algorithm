import ast, hashlib, json
from pathlib import Path
root = Path("/tmp/p196_d13_free_inlet_eight_prepare")
sha = lambda b: hashlib.sha256(b).hexdigest()
sources = {p.name:p.read_text() for p in root.glob("*.py")}
trees = {name:ast.parse(raw, filename=name) for name,raw in sources.items()}
def functions(name):
    return {n.name:ast.get_source_segment(sources[name],n) for n in trees[name].body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
old,new = functions("gate.baseline.py"),functions("gate.py")
preserved = ["sha","utc","atomic","query","imports","run","audit_axioms","download_pinned_artifact","verify_input_files","run_targets"]
for name in preserved: assert old[name] == new[name], name
assert old["validate_plan"] == new["validate_plan"]
for text in ("assert sha(compiler) == COMPILER_SHA and sha(checker) == CHECKER_SHA",
             "subprocess.run(['git', 'diff', '--exit-code', 'HEAD', '--'], cwd=checker_root, check=True); check_inputs()",
             "env.pop('GH_TOKEN', None)",
             "compiler_version=subprocess.check_output([str(compiler), '--version'], cwd=REPO, env=env, text=True).strip()",
             "assert os.environ['GITHUB_RUN_ATTEMPT'] == '1'"):
    assert text in sources["gate.py"], text
pins = json.loads((root/"source_pins.json").read_text())
constants = {n.targets[0].id:ast.literal_eval(n.value) for n in trees["gate.py"].body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id in ("TARGET_SOURCE_PINS","TARGET_ENDPOINTS","LANE_TARGETS")}
assert pins["target_order"] == constants["LANE_TARGETS"]["chain"]
assert len(pins["modules"]) == 175 and len(pins["files"]) == 531
assert len(pins["target_order"]) == 1 and sum(len(v["endpoints"]) for v in pins["targets"].values()) == 2
for name,row in pins["targets"].items():
    assert row["source_sha256"] == constants["TARGET_SOURCE_PINS"][name]
    assert row["endpoints"] == constants["TARGET_ENDPOINTS"][name]
    assert name not in pins["modules"]
gatehash = sha((root/"gate.py").read_bytes())
assert pins["controller_sha256"] == pins["public_files"]["research/ci/d13_free_inlet_eight/gate.py"]["sha256"] == gatehash
receipt = {"schema":"p196-free-inlet-eight-python-syntax-and-function-identity.v1","status":"PASS_STATIC_ONLY",
    "python_files_parsed":len(trees),"ten_functions":{n:sha(new[n].encode()) for n in preserved},
    "validate_plan_byte_identical":True,"final_runtime_postchecks_preserved":True,
    "target_count":1,"audits":2,"accepted_modules":175,"input_files":531,
    "controller_triple_hash":gatehash,"gate_execution":0,"helper_execution":0,
    "Lean_compiler_invocations":0,"checker_invocations":0,"query_invocations":0}
raw=json.dumps(receipt,indent=2)+"\n"
(root/"SYNTAX_CHECKS.json").write_text(raw)
print(raw)
