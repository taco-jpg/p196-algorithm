#!/usr/bin/env python3
"""Copy and report two exact original Math16 audit files from an existing artifact.
This program performs file validation and copying only. It executes no source,
compiler, checker, encoder, arithmetic predicate, solver, or downloaded program.
"""
import argparse
import base64
import hashlib
import json
from pathlib import Path

SPEC = json.loads(r'''{"schema":"p196.root197.math16.original-audit-copy-spec.v1","repository":"taco-jpg/p196-algorithm","run_id":52844245909,"head":"8f1e08316793937ca362ec1d3377c199a71cfc97","run_attempt":1,"artifact":{"id":18279801986,"name":"root197-compact-math-original16-52844245909-attempt-1","bytes":77450685,"sha256":"a90bf1ceba7f2656ac841a25fefde1cab44792a1c8f768feb46245b945adebf1"},"result":{"bytes":54318,"sha256":"274b76067372d90293b2be811af84144c322732a86c2c27570d16936fc520f76","git_blob":"5932fa4287a44d326562e7f922217992b432055e"},"control":{"bytes":37319,"git_blob":"d7e10a676ff2591f29f5898b73dfc46a4a760c01","sha256":"a90a5958a7147efe46383a2a8b88a47f7f9370116297527c23fb0385d77e8c28"},"source_inputs":{"bytes":38903,"git_blob":"4c2aebb1093a540b4fdfbdb97b54a7f118b5bf12","sha256":"5c9edd4269f3702d4d92015783f5ff9bc405bc728554b7002c3e4a5e088ab999"},"modules":[{"module":"CompactPeriodicExceptionalWindows","source":{"bytes":4245,"git_blob":"40aac605a1e1ae1bdfccc02551be5c0d62f6eb23","sha256":"91b2583a0f04f2338366e8bab7bb218e9c26fd11d28d1e6118d90e8ae80872e6"},"audit":{"bytes":2779,"git_blob":"5b8190d71e07b5016c4baaddc527e5ee9aed08d6","sha256":"ce4eaeedc4750660e5d64def73e358cbaf23b4e6ef0b4b66aaef03781a7c8700"},"object":{"bytes":164264,"git_blob":"dac36758a002fa2ef2e2da5f4a5589ce5a86a187","sha256":"5d821cd52fd065d2b286125589812da45fb733edf088cfd5c63d57ff6efbd1e4"},"endpoint_axioms":{"Rec0Rotation.CompactPeriodicExceptionalWindows.compact_zero_block_window_forty_four":["Classical.choice","Quot.sound","propext"],"Rec0Rotation.CompactPeriodicExceptionalWindows.compact_zero_block_window_twenty_four":["Classical.choice","Quot.sound","propext"]},"member_relative":"evidence/modules/001-CompactPeriodicExceptionalWindows/imported-full-type-axiom-audit.log","output_name":"CompactPeriodicExceptionalWindowsImportedAuditOriginal16.log","log":{"bytes":173860,"git_blob":"6d538bdeb17a3ef14f66b3a5fe7b7b994804c131","sha256":"88a46b77e506ab044b7bc72fbfe8c6e13d2eb09786479939541bc31f16df12ca"}},{"module":"CompactFixedRootCenter","source":{"bytes":2069,"git_blob":"ce8ad3244d834d9297883f162a652d87a7a9156b","sha256":"959800fa8e0a802e71faf2aa7493946bf8551b08aef919f7270d67f598a8f4e0"},"audit":{"bytes":1242,"git_blob":"63023fde81ec8a412c79db8e21eec65d1b93be9c","sha256":"f46b70f707d530bffbd6d3c43f65813c26f1e80bf7e96c1738851d3638d7fa10"},"object":{"bytes":276944,"git_blob":"2e4d5b9a547581d641968468905e8970fad6a044","sha256":"d7a42e2c0561f838cd4a725cc3ebc6ff7058f104e3eedb3eb05bc2b5950df790"},"endpoint_axioms":{"Rec0Rotation.CompactFixedRootCenter.root_center_period":["Quot.sound","propext"],"Rec0Rotation.CompactFixedRootCenter.root_center_step":["Quot.sound","propext"]},"member_relative":"evidence/modules/002-CompactFixedRootCenter/imported-full-type-axiom-audit.log","output_name":"CompactFixedRootCenterImportedAuditOriginal16.log","log":{"bytes":117026,"git_blob":"6c390cdeff57f27ba3ff8f1a598f1dc223870985","sha256":"c2a1abf8635c61b252390978f3b18da302f65b6b3abde7c184c152bb2b65e97f"}}],"failed_module":{"module":"CompactFreeOddRootBridge","source":{"bytes":6022,"git_blob":"c9a5db6a8b3a474c885b818af7939ad9a3e30872","sha256":"6ebc3dacef94121167aa2081c1ae915261bd0004130dae2ad25fa29fdef5dfa1"},"status":"STRICT_BUILD_FAILED_NO_ACCEPTANCE"},"chunk_bytes":8192}''')

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def pin(raw):
    return {"git_blob": hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),
            "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}

def checked_file(path, root, expected):
    require(path.is_file() and not path.is_symlink(), "Missing or symlinked original file")
    require(path.resolve().is_relative_to(root), "Original member escapes the supplied artifact root")
    require(path.stat().st_size == expected["bytes"], "Original member size differs")
    raw = path.read_bytes()
    require(pin(raw) == expected, "Original member whole identity differs")
    raw.decode("utf-8", errors="strict")
    return raw

def save_exact(path, raw, expected):
    with path.open("xb") as stream:
        stream.write(raw)
    require(pin(path.read_bytes()) == expected, "Copied original file differs")
    path.chmod(0o444)

def report_chunks(name, raw, expected):
    size = SPEC["chunk_bytes"]
    count = (len(raw)+size-1)//size
    print("ROOT197_ORIGINAL_AUDIT_BEGIN "+json.dumps(
        {"name":name,"pin":expected,"chunk_bytes":size,"chunk_count":count},
        sort_keys=True,separators=(",",":")),flush=True)
    for index in range(count):
        piece = raw[index*size:(index+1)*size]
        print("ROOT197_ORIGINAL_AUDIT_CHUNK "+json.dumps(
            {"name":name,"index":index,"base64":base64.b64encode(piece).decode("ascii")},
            sort_keys=True,separators=(",",":")),flush=True)
    print("ROOT197_ORIGINAL_AUDIT_END "+name,flush=True)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--source",required=True)
    parser.add_argument("--output",required=True)
    args = parser.parse_args()
    supplied = Path(args.source)
    require(supplied.is_dir() and not supplied.is_symlink(), "Invalid existing artifact directory")
    root = supplied.resolve()
    output = Path(args.output).resolve()
    require(not output.exists() and not output.is_relative_to(root),
            "Fresh output must be separate from the original artifact")
    result_files = sorted(root.rglob("RESULT.json"))
    require(len(result_files) <= 512, "Unexpected number of original result candidates")
    matches = []
    for path in result_files:
        if path.parent.name != "evidence" or not path.is_file() or path.is_symlink():
            continue
        if path.stat().st_size != SPEC["result"]["bytes"]:
            continue
        raw = path.read_bytes()
        if pin(raw) == SPEC["result"]:
            require(path.resolve().is_relative_to(root), "Result escapes original artifact")
            matches.append((path,raw))
    require(len(matches) == 1, "Need exactly one whole-byte original Math16 RESULT")
    result_path,result_raw = matches[0]
    original = json.loads(result_raw)
    require(original["history"]["run_id"] == SPEC["run_id"] and
            original["history"]["head"] == SPEC["head"] and
            original["history"]["run_attempt"] == SPEC["run_attempt"] and
            original["control"] == SPEC["control"] and
            original["source_inputs"] == SPEC["source_inputs"],
            "Wrong original execution identity")
    require(original["status"] == "STOPPED_NO_FURTHER_ENTRY" and
            original["error"] == "Strict compilation failed" and
            original["actual_stage_intents"] ==
                {"strict-build":3,"official-same-object-replay":2,"imported-full-type-axiom-audit":2}
            and len(original["modules"]) == 3,
            "Wrong original partial-success boundary")
    failed = original["modules"][2]
    require(all(failed[k] == SPEC["failed_module"][k] for k in ("module","source","status"))
            and "object" not in failed, "The failed third source cannot gain acceptance")
    prefix = result_path.parent.parent
    selected = []
    for index,expected in enumerate(SPEC["modules"]):
        module = original["modules"][index]
        require(all(module[k] == expected[k] for k in
                    ("module","source","audit","object","endpoint_axioms")) and
                module["status"] == "STRICT_REPLAY_FULL_TYPES_AXIOMS_PASS",
                "Wrong original accepted source/audit/object")
        stages = module["stages"]
        require([s["stage"] for s in stages] ==
                    ["strict-build","official-same-object-replay","imported-full-type-axiom-audit"]
                and all(s["status"] == "PASS" and s["exit_code"] == 0 and
                        s["wall_timeout"] is False for s in stages)
                and stages[2]["log"] == expected["log"],
                "Wrong original three-stage audit authority")
        require(all(set(v) <= {"propext","Classical.choice","Quot.sound"}
                    for v in module["endpoint_axioms"].values()), "Unexpected original axiom set")
        source = prefix / expected["member_relative"]
        raw = checked_file(source,root,expected["log"])
        selected.append((expected,source,raw))
    output.mkdir(parents=True,exist_ok=False)
    save_exact(output/"MATH16_RESULT.json",result_raw,SPEC["result"])
    copied = []
    for expected,source,raw in selected:
        save_exact(output/expected["output_name"],raw,expected["log"])
        copied.append({"module":expected["module"],"original_member":str(source.relative_to(root)),
                       "output_name":expected["output_name"],"pin":expected["log"]})
    receipt = {
        "schema":"p196.root197.math16.original-audit-copy-receipt.v1",
        "status":"EXACT_ORIGINAL_AUDIT_BYTES_COPIED_NO_NATIVE",
        "original_run_id":SPEC["run_id"],"original_head":SPEC["head"],
        "original_artifact":SPEC["artifact"],"original_result":SPEC["result"],
        "discovered_original_prefix":str(prefix.relative_to(root)),
        "copies":copied,"archive_digest_recomputed":False,
        "transport_qualification":"Existing named original artifact supplied by pinned download-artifact action; this utility independently binds every selected file to original whole-byte hashes.",
        "native_calls":0,"provider_calls":0,"encoder_calls":0,"solver_calls":0,
        "source_execution":0,"new_mathematical_acceptances":0
    }
    receipt_raw=(json.dumps(receipt,indent=2,sort_keys=True)+"\n").encode("utf-8")
    save_exact(output/"ORIGINAL_AUDIT_COPY_RECEIPT.json",receipt_raw,pin(receipt_raw))
    for expected,source,raw in selected:
        report_chunks(expected["output_name"],raw,expected["log"])
    print("ROOT197_ORIGINAL_AUDIT_RECEIPT "+json.dumps(receipt,sort_keys=True,separators=(",",":")),flush=True)

if __name__ == "__main__":
    main()
