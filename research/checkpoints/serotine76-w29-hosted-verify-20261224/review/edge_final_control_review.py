"""Read-only exact-delta review; emits only a separate review receipt.

No Lean, checker, Git, runtime restoration, controller import, or gate invocation.
"""
from pathlib import Path
import ast
import hashlib
import json
import re
import zipfile

BASE = Path(__file__).resolve().parent
REVIEW = BASE / "review"
BASE_CONTROLLER = "00905947d267a42f88eb3d334599d67b5d7fff94e2d6a9d3df60a1959763baf7"
BASE_WORKFLOW = "899e63df011ff84c20850b93cf8cf8a9e0975ec754bd810c775b5f827a3f6bd3"
CONFIG_PIN = "fa99dd938acc394f01511fabe73f270ca59a4732dc0025c5dc7e6323390c36fc"
MANIFEST_PIN = "e1b084d57d49f09286ffa345833782d54231fb6d9d8859e4af324f8719f59694"
SEALED_PIN = "0d84c365bc6b60397dc2cb4d083088470d918343e346b3de49ca17140a672247"


def sha(data):
    return hashlib.sha256(data).hexdigest()


controller_path = REVIEW / "hosted_predecessor_w29.py"
workflow_path = REVIEW / "research-serotine76-w29-verify-20261224.yml"
controller = controller_path.read_text()
workflow = workflow_path.read_text()
controller_pin = sha(controller.encode())
workflow_pin = sha(workflow.encode())
tree = ast.parse(controller)
constants = {
    item.targets[0].id: ast.literal_eval(item.value)
    for item in tree.body
    if isinstance(item, ast.Assign)
    and len(item.targets) == 1
    and isinstance(item.targets[0], ast.Name)
    and item.targets[0].id == "FLAGS"
}
assert constants["FLAGS"] == [
    "-j1", "-s65536", "-DwarningAsError=true", "-DautoImplicit=false", "-DElab.async=false"
]
assert controller.count("FLAGS = ") == 1

start = controller.index("        overlay = materialize_sealed(config, checkout, work, export)\n")
end = controller.index(
    "        inputs = Inputs(config, checkout, work / 'downloads', os.environ['GITHUB_TOKEN'])", start
)
prior_block = '''        # The W29 source provenance is accessible in the sole immediate parent.
        # Original33 source provenance is retained verbatim in sealed intake records.
        for module in TARGET_ORDER[1:]:
            spec = config['targets'][module]
            require(spec['source_commit'] == config['ordered_parents'][0], 'W29 source parent changed')
            data = subprocess.check_output(['git', 'show', spec['source_commit'] + ':' + spec['source_repo_path']],
                                           cwd=checkout)
            require(hashlib.sha256(data).hexdigest() == spec['source_sha256'],
                    'W29 source checkpoint pin changed')
        overlay = materialize_sealed(config, checkout, work, export)
'''
reconstructed_controller = (controller[:start] + prior_block + controller[end:]).replace(
    "'-j1', '-s65536', ", "'-j1', "
)
assert sha(reconstructed_controller.encode()) == BASE_CONTROLLER
delta = controller[start:end]
assert "['git', 'hash-object', '--stdin']" in delta
assert "['git', 'ls-tree', '-z', spec['source_commit'], '--'," in delta
assert "'100644 blob ' + blob + '\\t' + spec['source_repo_path'] + '\\0'" in delta
assert "hashlib.sha256(data).hexdigest() == spec['source_sha256']" in delta
assert "'-w'" not in delta

sparse = '''          sparse-checkout-cone-mode: false
          sparse-checkout: |
            research/checkpoints/serotine76-w29-hosted-verify-20261224/
            .github/workflows/research-serotine76-w29-verify-20261224.yml
'''
assert workflow.count(sparse) == 1
assert "          fetch-depth: 2\n" in workflow
assert not re.search(r"^\s+filter:", workflow, re.MULTILINE)
reconstructed_workflow = workflow.replace(sparse, "").replace(controller_pin, BASE_CONTROLLER)
assert sha(reconstructed_workflow.encode()) == BASE_WORKFLOW

config_path = REVIEW / "hosted-config.json.txt"
manifest_path = REVIEW / "input-manifest.json.txt"
assert sha(config_path.read_bytes()) == CONFIG_PIN
assert sha(manifest_path.read_bytes()) == MANIFEST_PIN
config = json.loads(config_path.read_text())
preparation = json.loads((BASE / "PREPARATION_RECORD.json").read_text())
sealed_path = Path(preparation["sealed_zip"]["path"])
assert sha(sealed_path.read_bytes()) == SEALED_PIN == config["sealed_input"]["sha256"]
with zipfile.ZipFile(sealed_path) as archive:
    expected = config["sealed_input"]["files"]
    assert len(archive.namelist()) == len(expected) == 42
    assert set(archive.namelist()) == set(expected)
    for name, spec in expected.items():
        data = archive.read(name)
        assert len(data) == spec["bytes"] and sha(data) == spec["sha256"]

for path in [controller_path, workflow_path, config_path, manifest_path]:
    matches = [spec for name, spec in preparation["files"].items() if Path(name).name == path.name]
    assert len(matches) == 1
    assert matches[0] == {"bytes": path.stat().st_size, "sha256": sha(path.read_bytes())}

receipt = {
    "status": "FINAL_SPARSE_STACK_DELTA_REVIEW_PASSED_NO_PROOF_ACCEPTANCE",
    "reviewer": "/root/edge_words",
    "controller_sha256": controller_pin,
    "workflow_sha256": workflow_pin,
    "config_sha256": CONFIG_PIN,
    "input_manifest_sha256": MANIFEST_PIN,
    "sealed_zip_sha256": SEALED_PIN,
    "baseline_controller_sha256": BASE_CONTROLLER,
    "baseline_workflow_sha256": BASE_WORKFLOW,
    "exact_delta_reconstruction": "Reversing only the reviewed sparse checkout, parent tree/blob binding, and -s65536 flag reproduces both prior accepted-review hashes.",
    "source_binding_review": "Materialize pinned sealed source bytes before validating exact immediate-parent 100644 blob/path tree entries using read-only hash-object --stdin plus the retained independent SHA256 pin. No excluded source blob fetch or object/ref write is introduced.",
    "stack_review": "Both Lean compile and imported audit commands use -s65536 through the common FLAGS list; the existing 64 MiB RLIMIT_STACK remains unchanged.",
    "unchanged_scope": {"targets": 5, "stages": 15, "endpoint_audits": 37,
                        "dependency_pairs": 11, "sealed_members": 42,
                        "cpu_count": 1, "address_space_bytes": 2147483648,
                        "cpu_and_wall_seconds_per_stage": 1200},
    "native_processes_started": 0,
    "runtime_restorations": 0,
    "controller_imports_or_invocations": 0,
    "source_or_control_mutations": 0,
    "proof_acceptance": False,
    "execution_authorization_inferred": False,
    "review_script_sha256": sha(Path(__file__).read_bytes()),
    "remaining_control_blockers": []
}
receipt_path = BASE / "EDGE_FINAL_CONTROL_REVIEW.json"
with receipt_path.open("x") as stream:
    json.dump(receipt, stream, indent=2, sort_keys=True)
    stream.write("\n")
print(json.dumps({"receipt": str(receipt_path), "sha256": sha(receipt_path.read_bytes()),
                  "controller": controller_pin, "workflow": workflow_pin}, indent=2))
