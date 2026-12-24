#!/usr/bin/env python3
"""Copy exact accepted isolated6 outputs; never run Lean or change a ref."""
import hashlib, importlib.util, json, os, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
REPO = "taco-jpg/p196-algorithm"
SOURCE = "829b9670d99992a40779ffc3b5b6c8a85b88b307"
RUN = 51688613797
JOB = 159781261471
ARTIFACT = 17810475457
NAME = "direct196-bounded-isolated-51688613797-1"
SIZE = 115898404
ZIP_SHA = "33fddbf6d0f139af36b769000582a34abab70de5d2c614db33e0403706dbeb2e"
READER = "calculation/x07_adaptive_collision/restore_accepted_objects.py"
READER_SHA = "b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b"
PREFIX = "bounded-isolated/"
MEMBERS = (
    "policy.json",
    "execution.json",
    "accepted_inputs.json",
    "intake.json",
    "runtime.json",
    "original_pins.json",
    "prior_acceptance_receipt.json",
    "native_resume/receipt.json",
    "complete_resume/receipt.json",
    "targets/00_AZeroSecondHold/execution.json",
    "targets/01_AZeroThirdHold/target-0.json",
    "targets/01_AZeroThirdHold/execution.json",
    "targets/01_AZeroThirdHold/strict-build-0.log",
    "targets/01_AZeroThirdHold/official-same-object-replay-0.log",
    "targets/01_AZeroThirdHold/audit-imported-endpoints-0.log",
    "targets/01_AZeroThirdHold/AuditTarget0.lean",
    "targets/01_AZeroThirdHold/explicit-full-type-and-axiom-audit.log",
    "targets/02_AZeroFiveLayerStrip/target-0.json",
    "targets/02_AZeroFiveLayerStrip/execution.json",
    "targets/02_AZeroFiveLayerStrip/strict-build-0.log",
    "targets/02_AZeroFiveLayerStrip/official-same-object-replay-0.log",
    "targets/02_AZeroFiveLayerStrip/audit-imported-endpoints-0.log",
    "targets/02_AZeroFiveLayerStrip/AuditTarget0.lean",
    "targets/02_AZeroFiveLayerStrip/explicit-full-type-and-axiom-audit.log",
    "targets/03_AZeroBoundedGap/target-0.json",
    "targets/03_AZeroBoundedGap/execution.json",
    "targets/03_AZeroBoundedGap/strict-build-0.log",
    "targets/03_AZeroBoundedGap/official-same-object-replay-0.log",
    "targets/03_AZeroBoundedGap/audit-imported-endpoints-0.log",
    "targets/03_AZeroBoundedGap/AuditTarget0.lean",
    "targets/03_AZeroBoundedGap/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroSecondHold.lean",
    "payload/sources/P196/Direct196Overflow/AZeroSecondHold.lean",
    "audits/AZeroThirdHold.lean",
    "payload/sources/P196/Direct196Overflow/AZeroThirdHold.lean",
    "audits/AZeroFiveLayerStrip.lean",
    "payload/sources/P196/Direct196Overflow/AZeroFiveLayerStrip.lean",
    "audits/AZeroBoundedGap.lean",
    "payload/sources/P196/Direct196Overflow/AZeroBoundedGap.lean",
)
BINARY_MEMBERS = (
    "payload/lib/P196/Direct196Overflow/AZeroSecondHold.olean",
    "payload/lib/P196/Direct196Overflow/AZeroThirdHold.olean",
    "payload/lib/P196/Direct196Overflow/AZeroFiveLayerStrip.olean",
    "payload/lib/P196/Direct196Overflow/AZeroBoundedGap.olean",
    "native_resume/original-diagnostics.zip",
    "complete_resume/original-diagnostics.zip",
)
FIXED_SHA256 = {
    "policy.json": "3e86d440199971154bdb3b53b8a202eaea47579f23e26d63d7581401cdf2c7ee",
    "accepted_inputs.json": "f7eb72a53ab95cd65a3a61bee02beee7d152f9f4e7fe30ff548528dade9b0fec",
    "audits/AZeroSecondHold.lean": "00751fa5b4329dad6f34efe9942217b870687277957e130e79c0e85c07ba18d6",
    "payload/sources/P196/Direct196Overflow/AZeroSecondHold.lean": "48c8ae1df77162f14211423c4cc0db5580937929543e389d5719e4b8d1e0775e",
    "targets/00_AZeroSecondHold/execution.json": "f07b79a7b424832e7b44ddc817a3b33ae695d68203fa391bca82c7e0ba378636",
    "payload/lib/P196/Direct196Overflow/AZeroSecondHold.olean": "b6286ce1687c46f666b025b07c4a8e8ab548e7b9db874a201031666d285b6074",
    "audits/AZeroThirdHold.lean": "30b2adc211f766b4dcfa49e63cf2b8ee8ff2b3677ba0671ce4256e9ea040c2fc",
    "payload/sources/P196/Direct196Overflow/AZeroThirdHold.lean": "13c6a015566df135a5b4680d574ae9ba292d46568be3992dc4f1a91e9668a04a",
    "targets/01_AZeroThirdHold/execution.json": "7c3ab728c473cdce591f6a54aaeb79ef8c1a4954d20e282f304150c6bae6e34d",
    "payload/lib/P196/Direct196Overflow/AZeroThirdHold.olean": "0e9b7d812339b7c34847da704c1d1de829d609ae6ab1cfed593ddcd3404e95d7",
    "audits/AZeroFiveLayerStrip.lean": "039e8311d06c2c27613e73bfd942a624aa6998604f0dda296b827682d716320d",
    "payload/sources/P196/Direct196Overflow/AZeroFiveLayerStrip.lean": "a05990a3053772f6e5e474042be8afc12b4372e8ea0e240f00f213bc4d42bf10",
    "targets/02_AZeroFiveLayerStrip/execution.json": "1dcda6d4bd664a1b262acee12ec74b30ea01e446c51a13242783a9070af6f459",
    "payload/lib/P196/Direct196Overflow/AZeroFiveLayerStrip.olean": "709c1a94b027f8c7f85d611b64c36eb5fb3b769f157e585534b16c71cd56e99a",
    "audits/AZeroBoundedGap.lean": "4d12e247529c0124da94d52b4fab01825aa48773453818177db4bb5182c2f747",
    "payload/sources/P196/Direct196Overflow/AZeroBoundedGap.lean": "2423c35db72db8d93c1282c54a3f688eae8e831ed810c7e50544d6acb9ca7865",
    "targets/03_AZeroBoundedGap/execution.json": "c58a823922705e3fec93274593ee6b1105224d8df7eccf1b7a45fdfe15ba909d",
    "payload/lib/P196/Direct196Overflow/AZeroBoundedGap.olean": "f96329a8811b5998e8ae2c7833a3b8953195e35350af40b4fd791c262957e1fb",
    "native_resume/original-diagnostics.zip": "45c3f76249f6797a9cdb40d1422807838d55ce36411ed4d53f74fb9ddcd5f129",
    "complete_resume/original-diagnostics.zip": "4078364baa71e5f8ccd507d02f362fc0c8f6b88cf21a40453778c371ab93be26"
}
EXPECTED_EXECUTION = "calculation/direct196_odd_overflow_5c8c/verification/bounded_isolated6_execution.stdout.json"
EXPECTED_EXECUTION_SHA = "508cc51dda96fb13cc9be1a5f2d3712bd4cd1112d5aec3fd1f2ed87d0c76bc19"

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def main():
    need(os.environ["GITHUB_REPOSITORY"] == REPO
         and os.environ["GITHUB_REF_NAME"] == "research/direct196-a-strip-outputs1-5c8c105226cc"
         and os.environ["GITHUB_RUN_ATTEMPT"] == "1", "exact original-output workflow")
    path = Path(READER)
    need(path.is_file() and not path.is_symlink() and sha(path.read_bytes()) == READER_SHA,
         "unchanged original reader")
    spec = importlib.util.spec_from_file_location("unchanged_artifact_reader", path)
    reader = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reader)
    out = Path(os.environ["RUNNER_TEMP"]) / "isolated6-original-outputs"
    need(not out.exists(), "fresh bounded output")
    out.mkdir()
    expected_path = Path(EXPECTED_EXECUTION)
    need(expected_path.is_file() and not expected_path.is_symlink()
         and sha(expected_path.read_bytes()) == EXPECTED_EXECUTION_SHA,
         "pinned original successful execution stdout")
    expected_execution = json.loads(expected_path.read_bytes())
    api = "https://api.github.com/repos/" + REPO
    meta = {}
    for label, endpoint in (("artifact", "/actions/artifacts/" + str(ARTIFACT)),
                            ("run", "/actions/runs/" + str(RUN)),
                            ("job", "/actions/jobs/" + str(JOB))):
        raw = reader.get(api + endpoint)
        (out / (label + ".original.json")).write_bytes(raw)
        meta[label] = json.loads(raw)
    a, r, j = meta["artifact"], meta["run"], meta["job"]
    need(a["id"] == ARTIFACT and a["name"] == NAME and a["size_in_bytes"] == SIZE
         and a["digest"] == "sha256:" + ZIP_SHA and not a["expired"]
         and a["workflow_run"]["id"] == RUN and a["workflow_run"]["head_sha"] == SOURCE,
         "exact original successful artifact")
    need(r["id"] == RUN and r["head_sha"] == SOURCE and r["run_attempt"] == 1
         and r["status"] == "completed" and r["conclusion"] == "success",
         "exact original successful run")
    need(j["id"] == JOB and j["run_id"] == RUN and j["status"] == "completed"
         and j["conclusion"] == "success", "exact original successful job")
    raw = reader.get(api + "/actions/artifacts/" + str(ARTIFACT) + "/zip")
    need(len(raw) == SIZE and sha(raw) == ZIP_SHA, "complete original artifact bytes")
    archive = Path(os.environ["RUNNER_TEMP"]) / "isolated6-original-success.zip"
    need(not archive.exists(), "fresh original archive copy")
    archive.write_bytes(raw)
    del raw
    records = []
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        need(len(names) <= 10000 and len(names) == len(set(names)), "bounded unique ZIP paths")
        for member in MEMBERS:
            full = PREFIX + member
            need(z.getinfo(full).file_size <= 1048576, "bounded original diagnostic")
            data = z.read(full)
            if member in FIXED_SHA256:
                need(sha(data) == FIXED_SHA256[member], "pinned original text identity")
            if member == "execution.json":
                need(json.loads(data) == expected_execution, "same original successful execution")
            dest = out / member
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
            record = {"member": full, "bytes": len(data), "sha256": sha(data)}
            records.append(record)
            print("BEGIN_ORIGINAL_DIAGNOSTIC " + json.dumps(record, sort_keys=True), flush=True)
            print(data.decode("utf-8"), end="", flush=True)
            if not data.endswith(b"\n"):
                print(flush=True)
            print("END_ORIGINAL_DIAGNOSTIC " + full, flush=True)
        for member in BINARY_MEMBERS:
            full = PREFIX + member
            info = z.getinfo(full)
            need(0 < info.file_size <= 16 * 1048576, "bounded exact compiled input")
            dest = out / member
            dest.parent.mkdir(parents=True, exist_ok=True)
            h = hashlib.sha256()
            total = 0
            with z.open(full) as source, dest.open("xb") as target:
                while True:
                    data = source.read(1048576)
                    if not data:
                        break
                    total += len(data)
                    need(total <= info.file_size, "declared input size")
                    h.update(data)
                    target.write(data)
            need(total == info.file_size, "complete original input")
            need(h.hexdigest() == FIXED_SHA256[member], "pinned original binary identity")
            record = {"member": full, "bytes": total, "sha256": h.hexdigest()}
            records.append(record)
            print("ORIGINAL_BINARY_INPUT " + json.dumps(record, sort_keys=True), flush=True)
    receipt = {"status": "EXACT_ISOLATED_OUTPUTS_EXTRACTED", "source_commit": SOURCE,
        "run_id": RUN, "job_id": JOB, "artifact_id": ARTIFACT, "artifact_sha256": ZIP_SHA,
        "artifact_bytes": SIZE, "members": records, "Lean_invocations": 0,
        "ledger_writes": 0, "ref_updates": 0, "new_acceptance_claimed": False}
    (out / "receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps(receipt, sort_keys=True), flush=True)

if __name__ == "__main__":
    main()
