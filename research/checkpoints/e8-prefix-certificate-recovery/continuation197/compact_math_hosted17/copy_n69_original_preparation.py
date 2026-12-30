#!/usr/bin/env python3
"""Copy one complete original n69 PREPARATION metadata file; no regeneration or native execution."""
import argparse
import base64
import hashlib
import json
from pathlib import Path

SPEC = json.loads(r'''{"schema":"p196.root197.n69.original-preparation-copy-spec01.v1","repository":"taco-jpg/p196-algorithm","run_id":52849487458,"head":"be396edfba2cb61949e52350a2f9bdc4a60228d6","run_attempt":1,"artifact":{"id":18282235943,"name":"p196-root197-n69-rootcap-input01-52849487458-attempt-1","bytes":20732469,"sha256":"0fa055b57fdab63f4acb0cb78ed206b6f4350af4005acaa489d525f2467a71f8"},"result":{"bytes":2294,"sha256":"b16ee0faa0405e805d3f10fd904e756cf69e16753065fe14335460ac32e7333d","git_blob":"4517925ed06ef7c6dcb02a190336ed2cba76a9e1"},"preparation":{"git_blob":"95e24d3015328f55f9335754351c89a7de56554d","bytes":358626,"sha256":"2460cace579b912165047840c5ad2c1e8b555d5fabe37afc436d88dbe8d03d52"},"cnf":{"git_blob":"7f4506efacde8521a117ffeed232c7210a2d4375","bytes":9920196,"sha256":"ddf59bba106b5d7ed7f0a7df465ec6031bdc9de1eb71b0c7b4a4e8f410b3a80e"},"control":{"git_blob":"7466cb87c66b59568fcfe8e22737ba1231156e83","bytes":14175,"sha256":"bcbac9b59503e8a2d1633e0289f338d318af4e97b9d54ec1ac0a768f3a1fac01"},"encoder":{"git_blob":"ac7295800d0c85c22f982ef7e7cef85fac55acbd","bytes":7931,"sha256":"2e6346d988e8f1cc676b720fab3dc2ac352f16b4859f9a1217029f462cb3240b"},"output_name":"PREPARATION_ORIGINAL01.json","selected_call":{"n":69,"u":0,"laps":1,"selectMassThreeCycle":false},"variables":143948,"clauses":496361,"literals":1321333,"chunk_bytes":8192}''')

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
    parser.add_argument("--source", required=True)
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    root = Path(args.source).resolve(strict=True)
    output = Path(args.output).resolve()
    require(root.is_dir() and not output.exists() and
            not output.is_relative_to(root), "Require separate fresh output directory")
    found = []
    for path in root.rglob("RESULT.json"):
        if (path.is_file() and not path.is_symlink() and
                path.stat().st_size == SPEC["result"]["bytes"]):
            raw = path.read_bytes()
            if pin(raw) == SPEC["result"]:
                found.append(path)
    require(len(found) == 1, "Require one exact original n69 RESULT")
    result_path = found[0]
    result_raw = checked_file(result_path, root, SPEC["result"])
    result = json.loads(result_raw)
    require(result["schema"] == "p196.n69-root-cap.preparation-result.v1" and
            result["status"] == "PREPARED_EXACT_INPUTS_NO_SOLVER" and
            result["process_calls"] == 1 and result["encoder_entry_observed"] is True and
            result["returncode"] == 0 and
            result["solver_calls"] == result["native_proof_calls"] == 0,
            "Wrong original generation outcome")
    verified = result["verified"]
    require(verified["preparation_pin"] == SPEC["preparation"] and
            verified["cnf_pin"] == SPEC["cnf"] and
            verified["variables"] == SPEC["variables"] and
            verified["clauses"] == SPEC["clauses"] and
            verified["literals"] == SPEC["literals"],
            "Original exact output binding differs")
    source = result_path.parent / "PREPARATION.json"
    raw = checked_file(source, root, SPEC["preparation"])
    prep = json.loads(raw)
    require(prep["schema"] == "p196.n69-root-cap.preparation01.v1" and
            prep["selected_call"] == SPEC["selected_call"] and
            prep["encoder"] == SPEC["encoder"] and
            prep["encoder_calls"] == 1 and
            prep["solver_calls"] == prep["native_proof_calls"] == 0,
            "Wrong complete original preparation metadata")
    z = prep["generated_instance"]
    require(z["cnf_pin"] == SPEC["cnf"] and z["variables"] == SPEC["variables"] and
            z["clauses"] == SPEC["clauses"] and z["literal_count"] == SPEC["literals"] and
            z["checkpoints"] == [0, 80] and z["hard_final_equality"] is True and
            len(z["root_cap_application"]["observations"]) == 80,
            "Original complete input contract differs")
    output.mkdir(parents=True, exist_ok=False)
    save_exact(output / SPEC["output_name"], raw, SPEC["preparation"])
    save_exact(output / "GENERATION_RESULT_ORIGINAL01.json", result_raw, SPEC["result"])
    receipt = {
        "schema": "p196.root197.n69.original-preparation-copy-receipt01.v1",
        "status": "EXACT_ORIGINAL_PREPARATION_COPIED_NO_EXECUTION",
        "original_run_id": SPEC["run_id"], "original_head": SPEC["head"],
        "original_artifact": SPEC["artifact"], "original_result": SPEC["result"],
        "original_member": str(source.relative_to(root)),
        "output_name": SPEC["output_name"], "preparation": SPEC["preparation"],
        "archive_digest_recomputed": False,
        "transport_qualification": "Pinned named download action supplies the original artifact; selected full files are independently byte-verified. No whole archive digest recomputation.",
        "encoder_calls": 0, "solver_calls": 0, "map_calls": 0,
        "compiler_calls": 0, "checker_calls": 0, "provider_calls": 0
    }
    receipt_raw = (json.dumps(receipt, indent=2, sort_keys=True)+"\n").encode("utf-8")
    save_exact(output / "ORIGINAL_PREPARATION_COPY_RECEIPT.json",
               receipt_raw, pin(receipt_raw))
    report_chunks(SPEC["output_name"], raw, SPEC["preparation"])
    print("ROOT197_ORIGINAL_PREPARATION_COPY_RECEIPT "+
          json.dumps(receipt, sort_keys=True, separators=(",", ":")), flush=True)

if __name__ == "__main__":
    main()
