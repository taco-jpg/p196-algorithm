import hashlib, json, os, runpy, sys, time
from pathlib import Path

ROOT = Path("/workspace/scratch/494839441414/cp99_root")
OWN = Path("/workspace/scratch/494839441414/frontier_good_n12_phase27_30")
EXPECTED = {
    27: "9e11c6a0d669a72864dfd8783c0d91bf464551561bb4c83593b0abf7df0d563a",
    28: "da47170ab7a1c09ac02d038d14261eb3b276a813c800b4732081d998db02591e",
    29: "4e8775a73815e2fe053e184557f02fead626bd968ad6bf4030862778b507a9ce",
    30: "4017c424851e137328e9bfa99f0d81cc3b2232185027390953aeeed91fa6a10f",
}
phase = int(sys.argv[1])
if phase not in EXPECTED:
    raise RuntimeError("Only the four assigned new phases are allowed")
name = f"Terminal22N12GoodElevenStep{phase}"
source = ROOT / "src/P196/W20ScalarT240" / (name + ".lean")
output = ROOT / "lib/lean/P196/W20ScalarT240" / (name + ".olean")
runner = ROOT / "run_new_module_diagnostic.py"
raw = source.read_bytes()
if hashlib.sha256(raw).hexdigest() != EXPECTED[phase]:
    raise RuntimeError("Frozen new source differs")
if output.exists() or list(ROOT.glob(name + ".attempt*")):
    raise RuntimeError("Existing target result prevents a repeated invocation")
if not (ROOT / "lib/lean/P196/W20ScalarT240/Terminal22N12GoodElevenTrees.olean").is_file():
    raise RuntimeError("Original tree object is unavailable")
start = {
    "schema": "p196-owned-first-invocation-guard-v1",
    "module": "P196.W20ScalarT240." + name,
    "phase": phase,
    "source_sha256": EXPECTED[phase],
    "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
    "status": "STARTED_OUTCOME_PENDING",
    "started_monotonic_seconds": time.monotonic(),
    "original_tree_object_git_blob": "0f93685e82d13da968ceb29b09279df9f8df5854",
    "subject_invocations_before_this_start": 0,
    "dependency_compile_permitted": False,
    "replay_permitted": False,
}
with (OWN / (name + ".started.json")).open("x") as stream:
    json.dump(start, stream, indent=2)
    stream.write("\n")
with (OWN / "history" / (name + ".first-source.lean.txt")).open("xb") as stream:
    stream.write(raw)
os.environ["P196_DIAGNOSTIC_TARGET"] = name
os.environ["P196_DIAGNOSTIC_TRACE"] = "0"
runpy.run_path(str(runner), run_name="__main__")
