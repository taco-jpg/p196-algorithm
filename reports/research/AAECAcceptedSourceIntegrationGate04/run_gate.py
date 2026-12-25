#!/usr/bin/env python3
"""Bound the unchanged canonical gate against one detached publication tree."""
import hashlib
import json
import os
from pathlib import Path
import resource
import shutil
import signal
import subprocess
import sys
import time

ROOT = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
CONTROL_REL = "reports/research/AAECAcceptedSourceIntegrationGate04"
WORKFLOW_REL = ".github/workflows/research-aaec-accepted-source-integration.yml"
CONTROL = Path(os.environ["RUNNER_TEMP"]) / "aaec-accepted-source-integration04-controls"
MANIFEST = CONTROL / "input_manifest.json"
WORKFLOW = CONTROL / "workflow.yml"
OUT = Path(os.environ["RUNNER_TEMP"]) / "aaec-accepted-source-integration04" / (
    "run_" + os.environ["GITHUB_RUN_ID"] + "_attempt_" + os.environ["GITHUB_RUN_ATTEMPT"])
MEMORY = 8 * 1024**3
SECONDS = 1200
FLOOR = 180 * 1024**2
CHECKER_COMMIT = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
TARGET = "ec0abb61ca2bb1fc9c37549f88929ea64bd571b1"
TARGET_TREE = "eb21046d9ff153b292fbf37920aaf07d714d2bac"
BASELINE = "eb05d8e9a8c829c026de09023bfa7bdd470744d3"
CACHE_SOURCE_CONTROL = "fd3a146d94d4ffce75d2106334b1b3d97852c36f"
CACHE_SOURCE_TARGET = "d64dc9fc295cc68a9482b40c84eb2b5787e2cdc1"
EXPECTED_CACHE_KEY = "lake-86fb0afe31431406bdc5b1691b843128a5731c4792d5e6c1bbcd745af8097b7d-fd3a146d94d4ffce75d2106334b1b3d97852c36f-51843409441-1"
MODULES = [
    "P196.UniformCapGluing.RightPhaseEightEightCut",
    "P196.UniformCapGluing.RightPhaseEightEightExclusion",
    "P196.UniformCapGluing.RightPhaseEightFourteenDerived",
    "P196.UniformCapGluing.RightPhaseEightFourteenFifth",
    "P196.UniformCapGluing.RightPhaseEightFourteenForward",
    "P196.UniformCapGluing.RightPhaseEightFourteenSecond3",
    "P196.UniformCapGluing.RightPhaseEightFourteenStructure",
    "P196.UniformCapGluing.RightPhaseEightPair172",
    "P196.UniformCapGluing.RightPhaseEightPair173To20",
    "P196.UniformCapGluing.RightPhaseEightPair179",
    "P196.UniformCapGluing.RightPhaseEightResidualCuts",
    "P196.UniformCapGluing.RightPhaseEightSixClosingCut",
    "P196.UniformCapGluing.RightPhaseEighteenPrefix21111",
    "P196.UniformCapGluing.RightPhaseTwentyThreePair1014",
    "P196.UniformCapGluing.RightPhaseTwentyThreePair129",
    "P196.UniformCapGluing.RightPhaseTwentyThreePrefix1013",
    "P196.UniformCapGluing.RightPhaseTwentyThreePrefix1013Small",
    "P196.UniformCapGluing.RightPhaseTwentyThreeSmallToThirty",
    "P196.UniformCapGluing.RightPhaseTwentyThreeToThirty",
    "P196.UniformCapGluing.RightPrefixFour",
    "P196.UniformCapGluing.RightPrefixFourApplication",
    "P196.UniformCapGluing.RightPrefixFourLocalCutCover000",
    "P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q00",
    "P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q01",
    "P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q02",
    "P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q03",
    "P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q04",
    "P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q05",
    "P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q06",
    "P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q07",
    "P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q08",
    "P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q09",
    "P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q10",
    "P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q11",
    "P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q12",
    "P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q13",
    "P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q14",
    "P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q15",
    "P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q16",
    "P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q17",
    "P196.UniformCapGluing.RightPrefixFourLocalCutCover000Q18",
    "P196.UniformCapGluing.RightPrefixFourLocalCutData",
    "P196.UniformCapGluing.RightPrefixThree",
    "P196.UniformCapGluing.RightPrefixThreeApplication",
    "P196.UniformCapGluing.RightPrefixThreeArithmetic",
    "P196.UniformCapGluing.RightPrefixThreeBoolReflection",
    "P196.UniformCapGluing.RightPrefixThreeCheck000",
    "P196.UniformCapGluing.RightPrefixThreeCheck000Q00",
    "P196.UniformCapGluing.RightPrefixThreeCheck001",
    "P196.UniformCapGluing.RightPrefixThreeCheck002",
    "P196.UniformCapGluing.RightPrefixThreeCheck003",
    "P196.UniformCapGluing.RightPrefixThreeCheck004",
    "P196.UniformCapGluing.RightPrefixThreeCheck005",
    "P196.UniformCapGluing.RightPrefixThreeCheck006",
    "P196.UniformCapGluing.RightPrefixThreeCheck007",
    "P196.UniformCapGluing.RightPrefixThreeCheck007Q00",
    "P196.UniformCapGluing.RightPrefixThreeCheck008",
    "P196.UniformCapGluing.RightPrefixThreeCheck009",
    "P196.UniformCapGluing.RightPrefixThreeCheck010",
    "P196.UniformCapGluing.RightPrefixThreeCheck011",
    "P196.UniformCapGluing.RightPrefixThreeCheck012",
    "P196.UniformCapGluing.RightPrefixThreeCheck013",
    "P196.UniformCapGluing.RightPrefixThreeCheck014",
    "P196.UniformCapGluing.RightPrefixThreeCheck015",
    "P196.UniformCapGluing.RightPrefixThreeCheck076",
    "P196.UniformCapGluing.RightPrefixThreeCheck092",
    "P196.UniformCapGluing.RightPrefixThreeCheck092Q00To06",
    "P196.UniformCapGluing.RightPrefixThreeCheck092Q07To12",
    "P196.UniformCapGluing.RightPrefixThreeCheck092Q13To18",
    "P196.UniformCapGluing.RightPrefixThreeCheck093",
    "P196.UniformCapGluing.RightPrefixThreeCheck093Q00To06",
    "P196.UniformCapGluing.RightPrefixThreeCheck093Q07To12",
    "P196.UniformCapGluing.RightPrefixThreeCheck093Q13To18",
    "P196.UniformCapGluing.RightPrefixThreeCheck094",
    "P196.UniformCapGluing.RightPrefixThreeCheck094Q00To06",
    "P196.UniformCapGluing.RightPrefixThreeCheck094Q07To12",
    "P196.UniformCapGluing.RightPrefixThreeCheck094Q13To18",
    "P196.UniformCapGluing.RightPrefixThreeCheck095",
    "P196.UniformCapGluing.RightPrefixThreeCheck095Q00To06",
    "P196.UniformCapGluing.RightPrefixThreeCheck095Q07To12",
    "P196.UniformCapGluing.RightPrefixThreeCheck095Q13To18",
    "P196.UniformCapGluing.RightPrefixThreeCheck096",
    "P196.UniformCapGluing.RightPrefixThreeCheck096Q00To06",
    "P196.UniformCapGluing.RightPrefixThreeCheck096Q07To12",
    "P196.UniformCapGluing.RightPrefixThreeCheck096Q13To18",
    "P196.UniformCapGluing.RightPrefixThreeCheck097",
    "P196.UniformCapGluing.RightPrefixThreeCheck097Q00To06",
    "P196.UniformCapGluing.RightPrefixThreeCheck097Q07To12",
    "P196.UniformCapGluing.RightPrefixThreeCheck097Q13To18",
    "P196.UniformCapGluing.RightPrefixThreeCheck098",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A05",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A05Q00To00",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A05Q01To01",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A05Q02To02",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A05Q03To03",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A05Q04To04",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A05Q05To05",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A05Q06To06",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A05Q07To07",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A05Q08To08",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A05Q09To09",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A05Q10To10",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A05Q11To11",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A05Q12To12",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A05Q13To13",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A05Q14To14",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A05Q15To15",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A05Q16To16",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A05Q17To17",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A05Q18To18",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A14",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A14Q00To00",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A14Q01To01",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A14Q02To02",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A14Q03To03",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A14Q04To04",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A14Q05To05",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A14Q06To06",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A14Q07To07",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A14Q08To08",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A14Q09To09",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A14Q10To10",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A14Q11To11",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A14Q12To12",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A14Q13To13",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A14Q14To14",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A14Q15To15",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A14Q16To16",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A14Q17To17",
    "P196.UniformCapGluing.RightPrefixThreeCheck098A14Q18To18",
    "P196.UniformCapGluing.RightPrefixThreeCheck099",
    "P196.UniformCapGluing.RightPrefixThreeCheck099Q00To06",
    "P196.UniformCapGluing.RightPrefixThreeCheck099Q07To12",
    "P196.UniformCapGluing.RightPrefixThreeCheck099Q13To18",
    "P196.UniformCapGluing.RightPrefixThreeCheck100",
    "P196.UniformCapGluing.RightPrefixThreeCheck100Q00To06",
    "P196.UniformCapGluing.RightPrefixThreeCheck100Q07To12",
    "P196.UniformCapGluing.RightPrefixThreeCheck100Q13To18",
    "P196.UniformCapGluing.RightPrefixThreeCheck101",
    "P196.UniformCapGluing.RightPrefixThreeCheck101Q00To06",
    "P196.UniformCapGluing.RightPrefixThreeCheck101Q07To12",
    "P196.UniformCapGluing.RightPrefixThreeCheck101Q13To18",
    "P196.UniformCapGluing.RightPrefixThreeCheck102",
    "P196.UniformCapGluing.RightPrefixThreeCheck102Q00To06",
    "P196.UniformCapGluing.RightPrefixThreeCheck102Q07To12",
    "P196.UniformCapGluing.RightPrefixThreeCheck102Q13To18",
    "P196.UniformCapGluing.RightPrefixThreeCheck103",
    "P196.UniformCapGluing.RightPrefixThreeCheck103Q00To06",
    "P196.UniformCapGluing.RightPrefixThreeCheck103Q07To12",
    "P196.UniformCapGluing.RightPrefixThreeCheck103Q13To18",
    "P196.UniformCapGluing.RightPrefixThreeCheck104",
    "P196.UniformCapGluing.RightPrefixThreeCheck104Q00To06",
    "P196.UniformCapGluing.RightPrefixThreeCheck104Q07To12",
    "P196.UniformCapGluing.RightPrefixThreeCheck104Q13To13",
    "P196.UniformCapGluing.RightPrefixThreeCheck104Q14To14",
    "P196.UniformCapGluing.RightPrefixThreeCheck104Q15To15",
    "P196.UniformCapGluing.RightPrefixThreeCheck104Q16To16",
    "P196.UniformCapGluing.RightPrefixThreeCheck104Q17To17",
    "P196.UniformCapGluing.RightPrefixThreeCheck104Q18To18",
    "P196.UniformCapGluing.RightPrefixThreeChunkArithmetic",
    "P196.UniformCapGluing.RightPrefixThreeChunkDataProposal",
    "P196.UniformCapGluing.RightPrefixThreeChunkLookup",
    "P196.UniformCapGluing.RightPrefixThreeData",
    "P196.UniformCapGluing.RightPrefixThreeDivision",
    "P196.UniformCapGluing.RightPrefixThreeLocalBound000",
    "P196.UniformCapGluing.RightPrefixThreeLocalChecked",
    "P196.UniformCapGluing.RightPrefixThreeLocalRank",
    "P196.UniformCapGluing.RightPrefixThreeLocalWindow",
    "P196.UniformCapGluing.RightPrefixThreeMovingHead",
    "P196.UniformCapGluing.RightPrefixThreeRank",
    "P196.UniformCapGluing.RightPrefixThreeRowReflection",
    "P196.UniformCapGluing.RightPrefixThreeSmallReflection",
    "P196.UniformCapGluing.RightPrefixThreeStepBounds",
    "P196.UniformCapGluing.RightUniformHeadGuards",
    "P196.UniformCapGluing.RightWidthFive",
    "P196.UniformCapGluing.RightWidthFiveLiteral",
    "P196.UniformCapGluing.RightWidthFour",
    "P196.UniformCapGluing.RightWidthThree"
]
PROJECTS = [
    "UniformCapRightPhaseEightContinuations",
    "UniformCapRightPhaseEightPair179",
    "UniformCapRightPhaseEightResidualCuts",
    "UniformCapRightPhaseEightSixClosingCut",
    "UniformCapRightPhaseTwentyThreeActualSmallBundle",
    "UniformCapRightPhaseTwentyThreeTraceExclusions",
    "UniformCapRightUniformHeadGuards",
    "UniformCapRightWidthFive",
    "UniformCapRightWidthFiveAcceptedContext",
    "UniformCapRightWidthFour"
]
BRANCH = "research/aaec-accepted-source-integration-gate-04"

def digest(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def command(argv, cwd=ROOT):
    return subprocess.check_output(argv, cwd=cwd, text=True).strip()

def write_json(name, value):
    path = OUT / name
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_name(path.name + ".tmp")
    temp.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    os.replace(temp, path)

def pin(path, row):
    require(path.is_file() and not path.is_symlink(), "Missing regular pinned file: " + str(path))
    require(digest(path) == row["sha256"], "Pinned bytes changed: " + str(path))
    require(path.stat().st_size == row["bytes"], "Pinned size changed: " + str(path))

def control_manifest(package, workflow, helper):
    raw = (package / "input_manifest.json").read_bytes()
    require(hashlib.sha256(raw).hexdigest() == os.environ["EXPECTED_MANIFEST_SHA256"],
            "Manifest does not match workflow pin")
    m = json.loads(raw)
    require(m["schema"] == "p196-accepted-source-integration-gate-v1", "Manifest schema")
    require(m["target_commit"] == TARGET and m["target_tree"] == TARGET_TREE
            and m["baseline_commit"] == BASELINE, "Publication target or comparison base changed")
    require(m["modules"] == MODULES and sorted(m["projects"]) == PROJECTS
            and m["branch"] == BRANCH, "Scope drift")
    require(m["resources"] == {"one_cpu": True, "address_space_bytes": MEMORY,
            "cpu_seconds": SECONDS, "invocation_wall_seconds": SECONDS,
            "prelaunch_free_bytes": FLOOR}, "Resource drift")
    require(digest(helper) == os.environ["EXPECTED_HELPER_SHA256"] == m["helper_sha256"],
            "Supervisor pin changed")
    yaml = workflow.read_text()
    for value, token in [(os.environ["EXPECTED_MANIFEST_SHA256"], "@MANIFEST_SHA256@"),
                         (os.environ["EXPECTED_HELPER_SHA256"], "@HELPER_SHA256@")]:
        require(yaml.count(value) == 1, "Workflow control pin must occur once")
        yaml = yaml.replace(value, token)
    require(hashlib.sha256(yaml.encode()).hexdigest() == m["workflow_template_sha256"],
            "Workflow template changed")
    require(yaml == (package / "workflow_template.yml").read_text(), "Rendered workflow mismatch")
    require(set(m["control_files"]) == {"run_gate.py", "workflow_template.yml"}, "Control inventory")
    for rel, row in m["control_files"].items():
        pin(package / rel, row)
    require(os.environ["GITHUB_REF_NAME"] == BRANCH and os.environ["GITHUB_EVENT_NAME"] == "push",
            "Wrong activation event or branch")
    return m


def stage():
    require(not CONTROL.exists() and not OUT.exists(), "Fresh staging paths already exist")
    CONTROL.mkdir(parents=True)
    source = ROOT / CONTROL_REL
    for name in ("run_gate.py", "workflow_template.yml", "input_manifest.json"):
        shutil.copyfile(source / name, CONTROL / name)
    shutil.copyfile(ROOT / WORKFLOW_REL, WORKFLOW)
    m = control_manifest(CONTROL, WORKFLOW, CONTROL / "run_gate.py")
    head = command(["git", "rev-parse", "HEAD"])
    require(head == os.environ["GITHUB_SHA"], "Control checkout/head mismatch")
    require(command(["git", "show", "-s", "--format=%P", "HEAD"]).split() == [TARGET],
            "Control commit must have the exact publication target as sole parent")
    require(command(["git", "show", "-s", "--format=%P", TARGET]).split() == [BASELINE, CACHE_SOURCE_CONTROL, "e1156932217fbc1e9444a213d8f000ddba4cd345"],
            "Reconciled source target must preserve current main, original cache control and reviewed continuation")
    require(command(["git", "show", "-s", "--format=%P", CACHE_SOURCE_CONTROL]).split() == [CACHE_SOURCE_TARGET],
            "Original cache control ancestry changed")
    require(command(["git", "rev-parse", TARGET + "^{tree}"]) == TARGET_TREE, "Target tree changed")
    require(command(["git", "status", "--porcelain", "--untracked-files=all"]) == "",
            "Control checkout is not clean")
    expected = {CONTROL_REL + "/" + name for name in
                ("run_gate.py", "workflow_template.yml", "input_manifest.json")} | {WORKFLOW_REL}
    observed = {}
    for line in command(["git", "diff", "--name-status", "--no-renames", TARGET, "HEAD"]).splitlines():
        fields = line.split("\t")
        require(len(fields) == 2 and fields[0] == "A", "Unreviewed control mutation")
        observed[fields[1]] = fields[0]
    require(set(observed) == expected, "Control delta differs")
    receipt = {"status": "CONTROLS_VALIDATED_BEFORE_DETACH", "control_commit": head,
               "target_commit": TARGET, "target_tree": TARGET_TREE,
               "baseline_commit": BASELINE, "control_paths": sorted(expected),
               "helper_sha256": digest(CONTROL / "run_gate.py"),
               "manifest_sha256": digest(MANIFEST), "workflow_sha256": digest(WORKFLOW),
               "proof_or_metadata_invocations": 0}
    (CONTROL / "STAGING_RECEIPT.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    subprocess.run(["git", "-c", "advice.detachedHead=false", "checkout", "--detach", TARGET],
                   cwd=ROOT, check=True)
    require(command(["git", "rev-parse", "HEAD"]) == TARGET, "Detach failed")
    require(command(["git", "rev-parse", "HEAD^{tree}"]) == TARGET_TREE, "Detached tree mismatch")
    require(command(["git", "status", "--porcelain", "--untracked-files=all"]) == "",
            "Detached publication tree is not clean")
    for rel, row in {**m["baseline_files"], **m["payload_files"]}.items():
        pin(ROOT / rel, row)
    receipt["status"] = "EXACT_PUBLICATION_TREE_DETACHED"
    receipt["post_detach_head"] = TARGET
    (CONTROL / "STAGING_RECEIPT.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps(receipt, sort_keys=True), flush=True)
    return 0


def inputs():
    m = control_manifest(CONTROL, WORKFLOW, Path(__file__))
    receipt = json.loads((CONTROL / "STAGING_RECEIPT.json").read_bytes())
    require(receipt["status"] == "EXACT_PUBLICATION_TREE_DETACHED"
            and receipt["control_commit"] == os.environ["GITHUB_SHA"]
            and receipt["target_commit"] == TARGET, "Staging receipt mismatch")
    require(command(["git", "rev-parse", "HEAD"]) == TARGET, "Detached publication head changed")
    require(command(["git", "rev-parse", "HEAD^{tree}"]) == TARGET_TREE, "Publication tree changed")
    require(set(m["baseline_files"]).isdisjoint(m["payload_files"]), "Input path overlap")
    require(len(m["baseline_files"]) == 160 and len(m["payload_files"]) == 304, "Target pin counts")
    for rel, row in {**m["baseline_files"], **m["payload_files"]}.items():
        pin(ROOT / rel, row)
    require(command(["git", "status", "--porcelain", "--untracked-files=no", "--",
                     "lean", "tools", ".github"]) == "", "Protected working tree changed")
    return m

def floor():
    observed = {str(p): shutil.disk_usage(p).free for p in (ROOT, OUT.parent)}
    require(all(v >= FLOOR for v in observed.values()), "Insufficient existing disk headroom")
    return observed

def catalog_outputs():
    sys.path.insert(0, str(ROOT / "tools"))
    from research_catalog import OUTPUTS
    return [str(x) for x in OUTPUTS]

def working_tree_catalog_only():
    allowed = set(catalog_outputs())
    changed = set(command(["git", "diff", "--name-only"]).splitlines())
    added = set(command(["git", "ls-files", "--others", "--exclude-standard"]).splitlines())
    require((changed | added) <= allowed, "Unexpected working tree output: " + repr(sorted((changed | added) - allowed)))

def runtime_identity():
    compiler = Path(command(["elan", "which", "lean"], ROOT / "lean")).resolve()
    lake = Path(command(["elan", "which", "lake"], ROOT / "lean")).resolve()
    checker = ROOT / "lean/.lake/lean4checker"
    require(command(["git", "rev-parse", "HEAD"], checker) == CHECKER_COMMIT, "Official checker commit")
    require(command(["git", "status", "--porcelain", "--untracked-files=no"], checker) == "",
            "Official checker tracked sources changed")
    files = command(["git", "ls-files"], checker).splitlines()
    tracked = {rel: digest(checker / rel) for rel in files if (checker / rel).is_file()}
    binary = checker / ".lake/build/bin/lean4checker"
    ledger_path = ROOT / "lean/.lake/kernel-replay-ok.json"
    ledger_entries = {module: None for module in MODULES}
    if ledger_path.is_file():
        try:
            ledger_data = json.loads(ledger_path.read_bytes())
            ledger_entries = {module: ledger_data.get(module) for module in MODULES}
        except (OSError, ValueError, AttributeError):
            pass
    return {"kernel_replay_ledger_sha256": digest(ledger_path) if ledger_path.is_file() else None,
            "selected_ledger_entries": ledger_entries,
            "compiler_path": str(compiler), "compiler_sha256": digest(compiler),
            "lake_path": str(lake), "lake_sha256": digest(lake),
            "checker_commit": CHECKER_COMMIT, "checker_tracked_files": tracked,
            "checker_binary_path": str(binary),
            "checker_binary_sha256": digest(binary) if binary.is_file() else None}

def selection_preflight(m):
    sys.path.insert(0, str(ROOT / "tools"))
    from lean_source import imports as source_imports, strip
    sources = set()
    importers = {}
    for path in sorted((ROOT / "lean/P196").rglob("*.lean")):
        module = str(path.relative_to(ROOT / "lean"))[:-5].replace(os.sep, ".")
        sources.add(module)
        for dependency in source_imports(strip(path.read_text())):
            importers.setdefault(dependency, set()).add(module)
    affected = set()
    todo = list(MODULES)
    while todo:
        module = todo.pop()
        if module not in affected:
            affected.add(module)
            todo.extend(importers.get(module, ()))
    registry = json.loads((ROOT / "lean/registry.json").read_bytes())
    projects = dict(registry["projects"])
    for path in sorted((ROOT / "lean/registry.d").glob("*.json")):
        fragment = json.loads(path.read_bytes())
        require(list(fragment) == [path.stem], "Invalid ordinary registry fragment")
        require(path.stem not in projects, "Duplicate registry project")
        projects[path.stem] = fragment[path.stem]
    targets = affected & sources
    selected_projects = {name for name, entry in projects.items()
                         if set(entry["modules"]) & targets or name in PROJECTS}
    for name in selected_projects:
        entry = projects[name]
        if entry.get("endpoint_modules"):
            targets.update(entry["endpoint_modules"][endpoint] for endpoint in entry["endpoints"])
        elif entry["endpoints"]:
            targets.update(entry["roots"])
    require(sorted(targets) == MODULES, "Canonical affected build selection exceeds the reviewed modules")
    require(sorted(selected_projects) == PROJECTS, "Canonical affected audit selection differs")
    require(sorted(registry["allowed_axioms"]) == m["allowed_axioms"], "Axiom policy changed")
    endpoint_count = 0
    for name in PROJECTS:
        expected = m["projects"][name]
        require(projects[name] == expected["entry"], "Project entry changed: " + name)
        require(json.loads((ROOT / expected["registry_path"]).read_bytes()) == {name: expected["entry"]},
                "Selected ordinary fragment changed: " + name)
        endpoint_count += len(expected["entry"]["endpoints"])
    require(endpoint_count == 414, "Endpoint inventory count differs")
    require(set(m["source_sha256"]) == set(MODULES), "Selected source map differs")
    require(len(m["context_sha256"]) == 115
            and set(m["context_sha256"]).isdisjoint(MODULES), "Existing source context differs")
    require(len(m["source_closure"]) == 293, "Closed source inventory count differs")
    for module, row in m["source_closure"].items():
        path = ROOT / "lean" / (module.replace(".", "/") + ".lean")
        require(digest(path) == row["sha256"], "Closure source changed: " + module)
        require(source_imports(strip(path.read_text())) == row["imports"],
                "Source import list changed: " + module)
    write_json("SELECTION_PREFLIGHT.json", {"status": "PASS", "source_files_read": len(sources),
        "requested_build_modules": MODULES, "requested_audit_projects": PROJECTS,
        "closed_source_count": 293, "existing_context_count": 115,
        "endpoint_entries": endpoint_count, "proof_or_replay_calls": 0})


def require_saved_cache(m, ledger, ledger_data, cached_objects):
    c = m["cache_continuation"]
    require(c["schema"] == "p196-original-cache-continuation-v1", "Cache continuation schema")
    require(c["source_control_commit"] == CACHE_SOURCE_CONTROL
            and c["source_target"] == CACHE_SOURCE_TARGET
            and c["continuation_target"] == TARGET and c["continuation_tree"] == TARGET_TREE
            and c["comparison_baseline"] == BASELINE and c["same_branch"] == BRANCH,
            "Original cache source, current target or branch changed")
    require(os.environ.get("AAEC_CACHE_MATCHED_KEY", "") == c["exact_cache_key"] == EXPECTED_CACHE_KEY,
            "The exact original same-branch cache was not restored")
    require(ledger.is_file() and not ledger.is_symlink()
            and digest(ledger) == c["ledger_sha256"]
            and ledger.stat().st_size == c["ledger_bytes"], "Original replay ledger bytes changed")
    require(len(ledger_data) == c["ledger_entry_count"] == 150
            and set(ledger_data).isdisjoint(MODULES), "Original replay ledger scope changed")
    expected = c["selected_cached_objects"]
    require(sorted(expected) == MODULES and c["selected_module_count"] == 178,
            "Cache continuation selected module inventory changed")
    present = sum(bool(row) for row in expected.values())
    require(present == c["expected_present_triples"] == 111
            and len(expected) - present == c["expected_absent_triples"] == 67,
            "Original cache progress counts changed")
    require(all(not row or set(row) == {".olean", ".ilean", ".trace"}
                for row in expected.values()), "Incomplete expected object triple")
    require(cached_objects == expected, "Restored selected cache bytes differ from the original outputs")
    for module, row in expected.items():
        base = ROOT / "lean/.lake/build/lib/lean" / module.replace(".", "/")
        for suffix in (".olean", ".ilean", ".trace"):
            path = Path(str(base) + suffix)
            require(not path.is_symlink() and (path.is_file() if suffix in row else not path.exists()),
                    "Restored cache file type or absence differs: " + module + suffix)
    write_json("CACHE_CONTINUATION_PREFLIGHT.json", {
        "status": "EXACT_ORIGINAL_CACHE_PROGRESS_RESTORED",
        "source_control_commit": CACHE_SOURCE_CONTROL, "source_target": CACHE_SOURCE_TARGET,
        "continuation_target": TARGET, "same_branch": BRANCH,
        "cache_matched_key": EXPECTED_CACHE_KEY,
        "original_failure_review": c["original_failure_review"],
        "ledger_sha256": digest(ledger), "ledger_entry_count": 150,
        "selected_cached_triples": present, "selected_absent_triples": 67,
        "original_acceptance_credit": 0, "artifact_object_transplantation": False,
        "synthetic_ledger_entries": False, "proof_or_replay_calls": 0})


def preflight(m):
    require(not OUT.exists(), "Fresh output directory already exists")
    OUT.mkdir(parents=True)
    require(command(["git", "status", "--porcelain", "--untracked-files=all"]) == "", "Input checkout is not clean")
    subprocess.run(["git", "merge-base", "--is-ancestor", BASELINE, TARGET], cwd=ROOT, check=True)
    expected = set(m["payload_files"])
    delta = command(["git", "diff", "--name-status", "--no-renames", BASELINE, TARGET]).splitlines()
    observed = {}
    for line in delta:
        fields = line.split("\t")
        require(len(fields) == 2 and fields[0] == "A", "Only reviewed publication additions may differ")
        observed[fields[1]] = fields[0]
    require(set(observed) == expected, "Publication addition inventory differs")
    for rel in sorted(set(m["baseline_files"]) | expected):
        target = OUT / "input" / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / rel, target)
    for name in ("run_gate.py", "workflow_template.yml", "input_manifest.json", "workflow.yml",
                 "STAGING_RECEIPT.json"):
        target = OUT / "control" / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(CONTROL / name, target)
    selection_preflight(m)
    actual_runtime = runtime_identity()
    require(actual_runtime["compiler_sha256"] == m["compiler_binary_sha256"], "Official compiler binary changed")
    ledger = ROOT / "lean/.lake/kernel-replay-ok.json"
    ledger_data = {}
    if ledger.is_file():
        ledger_data = json.loads(ledger.read_bytes())
        require(isinstance(ledger_data, dict) and all(isinstance(k, str) and isinstance(v, str)
                for k, v in ledger_data.items()), "Existing genuine cache ledger is malformed")
        shutil.copyfile(ledger, OUT / "kernel-replay-ok.before.json")
    cached_objects = {}
    for module in MODULES:
        base = ROOT / "lean/.lake/build/lib/lean" / module.replace(".", "/")
        cached_objects[module] = {
            suffix: {"sha256": digest(Path(str(base) + suffix)),
                     "bytes": Path(str(base) + suffix).stat().st_size}
            for suffix in (".olean", ".ilean", ".trace") if Path(str(base) + suffix).is_file()}
    write_json("GENUINE_CACHE_BEFORE.json", {"ledger_present": ledger.is_file(),
        "ledger_sha256": digest(ledger) if ledger.is_file() else None,
        "ledger_entry_count": len(ledger_data), "selected_cached_objects": cached_objects,
        "cache_matched_key": os.environ.get("AAEC_CACHE_MATCHED_KEY", ""),
        "historical_object_imports": 0, "synthetic_ledger_entries": 0,
        "source_acceptance_implies_current_cache_reuse": False})
    require_saved_cache(m, ledger, ledger_data, cached_objects)
    write_json("SOURCE_PREFLIGHT.json", {"status": "PASS", "input_commit": TARGET,
        "workflow_control_commit": os.environ["GITHUB_SHA"], "target_tree": TARGET_TREE,
        "baseline_commit": BASELINE, "input_paths": sorted(set(m["baseline_files"]) | expected),
        "manifest_sha256": digest(MANIFEST), "helper_sha256": digest(__file__),
        "workflow_sha256": digest(WORKFLOW), "runtime": actual_runtime,
        "free_bytes": floor(), "actual_build_started": False,
        "cache_matched_key": os.environ.get("AAEC_CACHE_MATCHED_KEY", "")})

def process_group_sample(group):
    ticks = os.sysconf("SC_CLK_TCK")
    page = os.sysconf("SC_PAGE_SIZE")
    live = []
    for item in Path("/proc").iterdir():
        if not item.name.isdigit():
            continue
        try:
            raw = (item / "stat").read_text()
            fields = raw[raw.rfind(")") + 2:].split()
            if int(fields[2]) != group:
                continue
            pid = int(item.name)
            argv = (item / "cmdline").read_bytes().split(b"\0")
            live.append({"pid": pid, "start_ticks": int(fields[19]),
                "cpu_seconds_including_reaped_children": sum(int(fields[j]) for j in (11,12,13,14)) / ticks,
                "rss_bytes": max(0, int(fields[21])) * page,
                "affinity": sorted(os.sched_getaffinity(pid)),
                "argv": [x.decode(errors="replace") for x in argv if x]})
        except (FileNotFoundError, ProcessLookupError, PermissionError, ValueError, IndexError):
            continue
    return live

def bounded(label, argv, env=None):
    work = OUT / label
    work.mkdir(parents=True, exist_ok=False)
    cpu = min(os.sched_getaffinity(0))
    free = floor()
    def limits():
        resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))
        resource.setrlimit(resource.RLIMIT_CPU, (SECONDS, SECONDS))
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        os.sched_setaffinity(0, {cpu})
    start = time.monotonic()
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    child = None
    trigger = None
    seen = {}
    peak_rss = 0
    peak_cpu = 0.0
    write_json(label + "/START.json", {"status": "RUNNING", "argv": argv, "cwd": str(ROOT),
        "resources": {"affinity": [cpu], "address_space_bytes_per_process": MEMORY,
                      "cpu_seconds": SECONDS, "whole_invocation_wall_seconds": SECONDS},
        "free_bytes": free})
    try:
        with (work / "stdout.log").open("xb") as out, (work / "stderr.log").open("xb") as err:
            child = subprocess.Popen(argv, cwd=ROOT, env=env, stdout=out, stderr=err,
                                     preexec_fn=limits, start_new_session=True)
            write_json(label + "/CHILD.json", {"pid": child.pid, "process_group": child.pid})
            while child.poll() is None:
                live = process_group_sample(child.pid)
                rss = sum(x["rss_bytes"] for x in live)
                elapsed_cpu = sum(x["cpu_seconds_including_reaped_children"] for x in live)
                peak_rss = max(peak_rss, rss)
                peak_cpu = max(peak_cpu, elapsed_cpu)
                for row in live:
                    key = str(row["pid"]) + ":" + str(row["start_ticks"]) + ":" + repr(row["argv"])
                    seen[key] = row
                if any(x["affinity"] != [cpu] for x in live):
                    trigger = "CHILD_AFFINITY_CHANGED"
                if rss > MEMORY:
                    trigger = "OBSERVED_PROCESS_GROUP_RSS_LIMIT"
                if elapsed_cpu >= SECONDS:
                    trigger = "OBSERVED_PROCESS_GROUP_CPU_LIMIT"
                if time.monotonic() - start >= SECONDS:
                    trigger = "WHOLE_INVOCATION_WALL_LIMIT"
                if shutil.disk_usage(ROOT).free < FLOOR or shutil.disk_usage(OUT).free < FLOOR:
                    trigger = "EXISTING_DISK_HEADROOM_GUARD"
                if trigger is not None:
                    try:
                        os.killpg(child.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    break
                time.sleep(0.10)
            rc = child.wait()
            remaining = process_group_sample(child.pid)
            if remaining:
                trigger = trigger or "CHILDREN_REMAINED_AFTER_VERIFIER_EXIT"
                try:
                    os.killpg(child.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
    except BaseException as exc:
        if child is not None and child.poll() is None:
            try:
                os.killpg(child.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            child.wait()
        write_json(label + "/CONTROLLER_EXCEPTION.json", {
            "error": str(exc), "native_returncode": child.returncode if child is not None else None,
            "wall_seconds": time.monotonic() - start})
        raise
    elapsed = time.monotonic() - start
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    cpu_used = (after.ru_utime + after.ru_stime) - (before.ru_utime + before.ru_stime)
    if elapsed > SECONDS:
        trigger = trigger or "WHOLE_INVOCATION_WALL_LIMIT"
    if cpu_used > SECONDS:
        trigger = trigger or "REAPED_CHILD_CPU_LIMIT"
    receipt = {"status": "PASS" if rc == 0 and trigger is None else "FAILED_OR_INCOMPLETE",
        "native_returncode": rc, "wall_seconds": elapsed, "reaped_child_cpu_seconds": cpu_used,
        "watchdog_trigger": trigger, "peak_observed_process_group_rss_bytes": peak_rss,
        "peak_observed_process_group_cpu_seconds": peak_cpu, "observed_processes": list(seen.values()),
        "sampling_complete": False, "stdout_sha256": digest(work / "stdout.log"),
        "stderr_sha256": digest(work / "stderr.log")}
    write_json(label + "/receipt.json", receipt)
    print(json.dumps({"record": label + "/receipt.json", "status": receipt["status"],
                      "native_returncode": rc, "wall_seconds": elapsed,
                      "watchdog_trigger": trigger}), flush=True)
    return receipt

def metadata(m):
    require(json.loads((OUT / "SOURCE_PREFLIGHT.json").read_bytes())["status"] == "PASS", "Preflight missing")
    existing = ROOT / ".github/workflows/verify.yml"
    lines = existing.read_text().splitlines()
    starts = [i for i, line in enumerate(lines) if line.strip() == "python3 - <<'PY'"]
    require(len(starts) == 1, "Authoritative history-fetch block changed")
    start = starts[0]
    indent = len(lines[start]) - len(lines[start].lstrip())
    end = next(i for i in range(start + 1, len(lines)) if lines[i].strip() == "PY")
    script = "\n".join(line[indent:] for line in lines[start+1:end]) + "\n"
    history = OUT / "historical_snapshot_fetch.py"
    history.write_text(script)
    plan = [
        ("history_fetch", ["python3", "-B", str(history)]),
        ("metadata_01_tests", ["python3", "-B", "-m", "unittest", "discover", "-s", "tools", "-p", "test_*.py"]),
        ("metadata_02_catalog_write", ["python3", "-B", "tools/research_catalog.py", "--write"]),
        ("metadata_03_catalog_check", ["python3", "-B", "tools/research_catalog.py", "--check"]),
        ("metadata_03b_language", ["python3", "-B", "tools/check_documentation_language.py", "--check"]),
        ("metadata_04_references", ["python3", "-B", "tools/check_references.py", "--check"]),
        ("metadata_05_checkpoints", ["python3", "-B", "tools/audit_checkpoints.py", "--check"]),
        ("metadata_06_preservation", ["python3", "-B", "tools/audit_preservation.py", "--check"]),
        ("metadata_07_alert", ["python3", "-B", "calculation/new_structures/U44/test_alert_check.py"]),
    ]
    steps = []
    write_json("METADATA_PLAN.json", {"commands": plan, "historical_fetch_sha256": digest(history),
               "authoritative_workflow_sha256": digest(existing)})
    for label, argv in plan:
        inputs()
        receipt = bounded(label, argv, dict(os.environ, PYTHONDONTWRITEBYTECODE="1"))
        steps.append({"label": label, "status": receipt["status"], "native_returncode": receipt["native_returncode"]})
        write_json("METADATA_RECEIPT.json", {"status": "INCOMPLETE", "steps": steps})
        if receipt["status"] != "PASS":
            write_json("METADATA_RECEIPT.json", {"status": "FAILED_OR_INCOMPLETE", "steps": steps})
            return 1
    inputs()
    working_tree_catalog_only()
    generated = {}
    for rel in catalog_outputs():
        path = ROOT / rel
        if path.is_file():
            target = OUT / "generated_catalog" / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, target)
            generated[rel] = {"sha256": digest(path), "bytes": path.stat().st_size}
    write_json("GENERATED_CATALOG.json", {"files": generated})
    write_json("METADATA_RECEIPT.json", {"status": "PASS", "steps": steps})
    return 0

def verify(m):
    require(json.loads((OUT / "METADATA_RECEIPT.json").read_bytes())["status"] == "PASS", "Metadata incomplete")
    working_tree_catalog_only()
    catalog = json.loads((OUT / "GENERATED_CATALOG.json").read_bytes())["files"]
    for rel, row in catalog.items():
        pin(ROOT / rel, row)
    runtime_before = runtime_identity()
    require(runtime_before["compiler_sha256"] == m["compiler_binary_sha256"], "Compiler changed")
    write_json("RUNTIME_BEFORE.json", runtime_before)
    before_path = OUT / "kernel-replay-ok.before.json"
    ledger_before = json.loads(before_path.read_bytes()) if before_path.is_file() else {}
    require(isinstance(ledger_before, dict), "Preserved before-ledger is invalid")
    env = dict(os.environ)
    env.pop("LEAN4CHECKER", None)
    env.pop("LEAN_PATH", None)
    env.update(LEAN_NUM_THREADS="1", KERNEL_REPLAY_JOBS="1",
               KERNEL_REPLAY_BATCH_SIZE="1", KERNEL_REPLAY_BUDGET_MIN="20",
               PYTHONDONTWRITEBYTECODE="1", ELAN_TOOLCHAIN=m["toolchain"])
    report_path = OUT / "verification_report.json"
    argv = ["python3", "-B", "tools/verify.py", "--changed", BASELINE,
            "--report-json", str(report_path)]
    native = bounded("canonical_verify", argv, env)
    inputs()
    working_tree_catalog_only()
    for rel, row in catalog.items():
        pin(ROOT / rel, row)
    runtime_after = runtime_identity()
    write_json("RUNTIME_AFTER.json", runtime_after)
    require(runtime_before["compiler_sha256"] == runtime_after["compiler_sha256"], "Compiler identity changed")
    require(runtime_before["checker_tracked_files"] == runtime_after["checker_tracked_files"],
            "Official checker source changed during invocation")
    try:
        report = json.loads(report_path.read_bytes()) if report_path.exists() else {}
    except (OSError, ValueError) as exc:
        report = {}
        write_json("REPORT_PARSE_FAILURE.json", {"error": str(exc), "raw_report_preserved": report_path.exists()})
    ledger_path = ROOT / "lean/.lake/kernel-replay-ok.json"
    try:
        ledger_after = json.loads(ledger_path.read_bytes()) if ledger_path.is_file() else {}
        require(isinstance(ledger_after, dict), "Canonical after-ledger is not a mapping")
    except (OSError, ValueError) as exc:
        ledger_after = {}
        write_json("LEDGER_PARSE_FAILURE.json", {"error": str(exc), "raw_ledger_preserved": ledger_path.is_file()})
    phases = report.get("phases", {})
    replay = phases.get("kernel_replay", {})
    audits = report.get("endpoint_audits", {})
    axioms = {}
    endpoint_owners = {}
    endpoint_scope = set(audits) == set(PROJECTS)
    endpoint_count = 0
    for name in PROJECTS:
        entry = m["projects"][name]["entry"]
        actual = audits.get(name, {})
        observed = actual.get("observed_axioms", {})
        endpoint_scope = endpoint_scope and actual.get("requested") == entry["endpoints"] \
            and set(observed) == set(entry["endpoints"])
        endpoint_count += len(entry["endpoints"])
        for endpoint in entry["endpoints"]:
            if endpoint in axioms and endpoint in observed:
                endpoint_scope = endpoint_scope and axioms[endpoint] == observed[endpoint]
            if endpoint in observed:
                axioms[endpoint] = observed[endpoint]
            owner = entry["endpoint_modules"][endpoint]
            if endpoint in endpoint_owners:
                endpoint_scope = endpoint_scope and endpoint_owners[endpoint] == owner
            endpoint_owners[endpoint] = owner
    module_bindings = {}
    reused = []
    fresh = []
    for module in MODULES:
        object_base = ROOT / "lean/.lake/build/lib/lean" / module.replace(".", "/")
        obj = Path(str(object_base) + ".olean")
        trace = Path(str(object_base) + ".trace")
        key = hashlib.sha256(m["toolchain"].encode())
        if obj.is_file():
            key.update(obj.read_bytes())
            if trace.is_file():
                key.update(trace.read_bytes())
        replay_key = key.hexdigest() if obj.is_file() else None
        unchanged_accepted = bool(replay_key) and ledger_before.get(module) == replay_key
        (reused if unchanged_accepted else fresh).append(module)
        module_bindings[module] = {
            "source_sha256": m["source_sha256"][module],
            "object_sha256": digest(obj) if obj.is_file() else None,
            "trace_sha256": digest(trace) if trace.is_file() else None,
            "replay_key": replay_key,
            "prior_genuine_ledger_key": ledger_before.get(module),
            "canonical_key_classification": "unchanged_accepted" if unchanged_accepted else "fresh_required",
            "exported_replay_key_matches": bool(replay_key)
                and replay.get("accepted_module_keys", {}).get(module) == replay_key
                and ledger_after.get(module) == replay_key,
            "endpoint_axioms": {e: axioms[e] for e in endpoint_owners
                               if endpoint_owners[e] == module and e in axioms}}
    checks = {
        "native_command_and_resources": native["status"] == "PASS",
        "canonical_pass": report.get("status") == "passed" and not report.get("errors"),
        "changed_mode": report.get("mode") == "changed" and report.get("base") == BASELINE,
        "exact_publication_head": report.get("source_commit") == TARGET,
        "exact_selected_modules": report.get("requested_build_modules") == MODULES,
        "exact_selected_projects": report.get("requested_audit_projects") == PROJECTS,
        "exact_selected_sources": set(m["source_sha256"]) == set(MODULES) and all(
            report.get("source_modules_sha256", {}).get(module) == sha
            for module, sha in m["source_sha256"].items()),
        "exact_existing_context_sources": len(m["context_sha256"]) == 115 and all(
            report.get("source_modules_sha256", {}).get(module) == sha
            for module, sha in m["context_sha256"].items()),
        "toolchain": report.get("toolchain") == m["toolchain"],
        "unchanged_verifier": report.get("verification_script_sha256") == m["baseline_files"]["tools/verify.py"]["sha256"],
        "unchanged_parser": report.get("verification_support_sha256", {}).get("lean_source.py") ==
                            m["baseline_files"]["tools/lean_source.py"]["sha256"],
        "all_canonical_phases": all(phases.get(x, {}).get("status") == "passed"
                                   for x in ("rules", "build", "kernel_replay", "axioms")),
        "all_build_selections": phases.get("build", {}).get("selected_module_count") == len(MODULES),
        "complete_canonical_replay": replay.get("module_count") == len(MODULES)
            and replay.get("incomplete_count") == 0
            and replay.get("requested_replay_count") == len(fresh)
            and replay.get("accepted_unchanged_count") == len(reused)
            and len(fresh) + len(reused) == len(MODULES),
        "same_exported_replay_keys": set(replay.get("accepted_module_keys", {})) == set(MODULES)
            and all(row["exported_replay_key_matches"] for row in module_bindings.values()),
        "old_unselected_ledger_entries_preserved": all(
            ledger_after.get(module) == key for module, key in ledger_before.items()
            if module not in set(MODULES)),
        "genuine_reuse_classification": all(ledger_before.get(module) ==
            module_bindings[module]["replay_key"] for module in reused),
        "endpoint_scope": endpoint_scope and endpoint_count == 414
            and phases.get("axioms", {}).get("endpoint_entries_checked") == endpoint_count,
        "allowed_axioms": report.get("allowed_axioms") == m["allowed_axioms"]
            and all(set(v) <= set(m["allowed_axioms"]) for v in axioms.values()),
    }
    accepted = all(checks.values())
    stdout = (OUT / "canonical_verify/stdout.log").read_text(errors="replace")
    if replay.get("requested_replay_count", 0) > 0:
        checker_mode = ("official_interpreter" if "using the interpreter (lean --run)" in stdout
                        else "official_compiled_binary")
    elif replay.get("accepted_unchanged_count") == len(MODULES):
        checker_mode = "canonical_unchanged_accepted_key"
    else:
        checker_mode = "not_established"
    binding = {"status": "PASS" if accepted else "FAILED_OR_INCOMPLETE",
        "scope": "Current-tree integration of already accepted source bytes; no new mathematical credit",
        "input_commit": TARGET, "workflow_control_commit": os.environ["GITHUB_SHA"],
        "baseline_commit": BASELINE, "modules": MODULES, "projects": PROJECTS,
        "module_bindings": module_bindings, "fresh_replays": replay.get("requested_replay_count"),
        "accepted_unchanged_replays": replay.get("accepted_unchanged_count"),
        "fresh_required_modules": fresh, "genuine_unchanged_modules": reused,
        "ledger_before_sha256": digest(before_path) if before_path.is_file() else None,
        "ledger_after_sha256": digest(ledger_path) if ledger_path.is_file() else None,
        "ledger_before_count": len(ledger_before), "ledger_after_count": len(ledger_after),
        "endpoint_axioms": axioms, "checks": checks,
        "raw_report_sha256": digest(report_path) if report_path.exists() else None,
        "native_receipt_sha256": digest(OUT / "canonical_verify/receipt.json"),
        "checker_mode": checker_mode, "checker_commit": runtime_after["checker_commit"],
        "checker_binary_sha256": runtime_after["checker_binary_sha256"],
        "compiler_sha256": runtime_after["compiler_sha256"],
        "canonical_whole_repository_claim": False, "reverse646_restarted": False,
        "historical_objects_transplanted": False, "synthetic_ledger_entries": False}
    write_json("ACCEPTANCE_BINDING.json", binding)
    print(json.dumps({"record": "ACCEPTANCE_BINDING.json", "value": binding}, sort_keys=True), flush=True)
    return 0 if accepted else 1

def finalize():
    OUT.mkdir(parents=True, exist_ok=True)
    final_integrity = True
    try:
        inputs()
    except BaseException as exc:
        final_integrity = False
        write_json("FINAL_INTEGRITY_FAILURE.json", {"error": str(exc),
            "raw_evidence_exported": True, "no_acceptance_inferred": True})
    exports = {}
    for module in MODULES:
        base = ROOT / "lean/.lake/build/lib/lean" / module.replace(".", "/")
        for suffix in (".olean", ".ilean", ".trace"):
            path = Path(str(base) + suffix)
            if path.is_file():
                destination = OUT / "native_output" / (module.replace(".", "/") + suffix)
                destination.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(path, destination)
                exports[str(destination.relative_to(OUT))] = {
                    "sha256": digest(destination), "bytes": destination.stat().st_size}
    ledger = ROOT / "lean/.lake/kernel-replay-ok.json"
    if ledger.is_file():
        shutil.copyfile(ledger, OUT / "kernel-replay-ok.after.json")
    accepted = False
    binding = {}
    if (OUT / "ACCEPTANCE_BINDING.json").is_file():
        try:
            binding = json.loads((OUT / "ACCEPTANCE_BINDING.json").read_bytes())
        except (OSError, ValueError) as exc:
            write_json("BINDING_PARSE_FAILURE.json", {"error": str(exc), "raw_binding_preserved": True})
    final_checks = {
        "all_control_and_source_pins_unchanged": final_integrity,
        "accepted_binding": binding.get("status") == "PASS",
        "exported_objects_match": all(
            exports.get("native_output/" + module.replace(".", "/") + ".olean", {}).get("sha256")
                == binding.get("module_bindings", {}).get(module, {}).get("object_sha256")
                and bool(binding.get("module_bindings", {}).get(module, {}).get("object_sha256"))
            for module in MODULES),
        "exported_traces_match": all(
            exports.get("native_output/" + module.replace(".", "/") + ".trace", {}).get("sha256")
                == binding.get("module_bindings", {}).get(module, {}).get("trace_sha256")
            for module in MODULES),
        "raw_report_unchanged": (OUT / "verification_report.json").is_file() and
            digest(OUT / "verification_report.json") == binding.get("raw_report_sha256"),
        "native_receipt_unchanged": (OUT / "canonical_verify/receipt.json").is_file() and
            digest(OUT / "canonical_verify/receipt.json") == binding.get("native_receipt_sha256"),
        "after_ledger_unchanged": ledger.is_file() and digest(ledger) == binding.get("ledger_after_sha256"),
    }
    accepted = all(final_checks.values())
    write_json("OUTPUT_STATUS.json", {"status": "ACCEPTED_BY_BOUND_CANONICAL_GATE" if accepted else
        "UNACCEPTED_OR_INCOMPLETE", "files": exports, "final_checks": final_checks,
        "scope": "Current-tree integration only; original mathematical acceptances remain separate.",
        "log_scope": "Raw canonical-verifier stdout/stderr; its unchanged internal diagnostic truncation remains."})
    catalogs = {}
    if (OUT / "GENERATED_CATALOG.json").is_file():
        catalogs = json.loads((OUT / "GENERATED_CATALOG.json").read_bytes()).get("files", {})
    write_json("GATE_RESULT.json", {"status": "PASS" if accepted else "FAILED_OR_INCOMPLETE",
        "target_commit": TARGET, "target_tree": TARGET_TREE, "baseline_commit": BASELINE,
        "workflow_control_commit": os.environ["GITHUB_SHA"], "module_count": len(MODULES),
        "project_count": len(PROJECTS), "endpoint_inventory_count": 414,
        "generated_catalog": catalogs, "final_checks": final_checks,
        "original_mathematical_credit_unchanged": True, "remote_ref_actions": 0,
        "composed_tree_pass_requires_all_native_and_metadata_receipts": True})
    for name in ("SOURCE_PREFLIGHT.json", "METADATA_RECEIPT.json", "canonical_verify/receipt.json",
                 "ACCEPTANCE_BINDING.json", "OUTPUT_STATUS.json"):
        path = OUT / name
        if path.is_file():
            try:
                value = json.loads(path.read_bytes())
            except (OSError, ValueError) as exc:
                print(json.dumps({"record": name, "sha256": digest(path),
                                  "parse_error": str(exc), "raw_file_preserved": True}), flush=True)
                continue
            if "observed_processes" in value:
                value["observed_process_count"] = len(value.pop("observed_processes"))
            if "runtime" in value:
                value["runtime"].pop("checker_tracked_files", None)
            print(json.dumps({"record": name, "sha256": digest(path), "value": value}, sort_keys=True), flush=True)
        else:
            print(json.dumps({"record": name, "observed": False}), flush=True)
    for path in sorted(OUT.rglob("*.log")):
        raw = path.read_bytes()
        print(json.dumps({"log": str(path.relative_to(OUT)), "sha256": digest(path),
                          "bytes": len(raw), "tail": raw[-12000:].decode(errors="replace")}), flush=True)
    index = {str(p.relative_to(OUT)): {"sha256": digest(p), "bytes": p.stat().st_size}
             for p in sorted(OUT.rglob("*")) if p.is_file() and p != OUT / "ARTIFACT_INDEX.json"}
    write_json("ARTIFACT_INDEX.json", {"input_commit": TARGET,
        "workflow_control_commit": os.environ["GITHUB_SHA"], "files": index})
    print(json.dumps({"artifact_index_sha256": digest(OUT / "ARTIFACT_INDEX.json"),
                      "file_count": len(index), "output_directory": str(OUT)}), flush=True)
    return 0 if final_integrity else 1

if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) == 2 else ""
    require(mode in ("stage", "preflight", "metadata", "verify", "finalize"), "Expected one lifecycle phase")
    try:
        if mode == "stage":
            result = stage()
        elif mode == "finalize":
            result = finalize()
        else:
            manifest = inputs()
            if mode == "preflight":
                preflight(manifest)
                result = 0
            elif mode == "metadata":
                result = metadata(manifest)
            else:
                result = verify(manifest)
    except BaseException as exc:
        if OUT.exists():
            write_json("CONTROLLER_FAILURE_" + mode + ".json", {"status": "FAILED_OR_INCOMPLETE",
                       "phase": mode, "error": str(exc), "no_acceptance_inferred": True})
        print(json.dumps({"controller_phase": mode, "error": str(exc)}), flush=True)
        raise
    sys.exit(result)
