#!/usr/bin/env python3
"""Install only the reviewed concrete conflict source after exact Sink24 admission."""
import argparse, hashlib, importlib.util, json, os, pathlib, sys
sys.dont_write_bytecode = True
ROOT = pathlib.Path("/tmp/p196_original196_recurrent_product_continuation_conflict_0001_first_compile")
TARGET = pathlib.Path("/tmp/p196_original196_recurrent_product_continuation_conflict_0001_first_compile/project/lean/P196/FoldedDFAMonitor/Original196RecurrentProductContinuationConflict0001.lean")
OUT = pathlib.Path("/home/runner/work/_temp/p196-original196-recurrent-product-continuation-conflict-0001-first-compile-output")
CONTRACT_SHA = "2cb7589d1e9f17ecc35b83d125aaa623518b1b6b93df5822de8cb8ba39219fe0"
GATE_SHA = "bdabae5371d6a48e90e11c63a13695c72becde5d20b34e6d8a972afbb58067cf"

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def checked(path, pin):
    need(path.is_file() and not path.is_symlink(), "Exact regular materialization input")
    need(path.stat().st_size == pin["bytes"] and sha(path) == pin["sha256"],
         "Exact materialization input identity")
    return path

def exclusive(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    need(path.parent.resolve().is_relative_to(ROOT) or path.parent.resolve().is_relative_to(OUT),
         "Owned new materialization path")
    with path.open("xb") as stream:
        stream.write(raw); stream.flush(); os.fsync(stream.fileno())

def main():
    need(__debug__ and sys.flags.optimize == 0, "Assertions enabled")
    parser = argparse.ArgumentParser()
    parser.add_argument("--package", type=pathlib.Path, required=True)
    args = parser.parse_args()
    package = args.package.resolve()
    gate_path = package / "require_dependency_FULL.py"
    need(gate_path.is_file() and not gate_path.is_symlink() and sha(gate_path) == GATE_SHA,
         "Frozen current-context admission helper")
    spec = importlib.util.spec_from_file_location("sparse_gate_install", gate_path)
    gate = importlib.util.module_from_spec(spec); spec.loader.exec_module(gate)
    admission = gate.verify(package, "before_source_installation")
    cp = package / "source_materialization_contract.json"
    need(cp.is_file() and not cp.is_symlink() and sha(cp) == CONTRACT_SHA, "Frozen source installation contract")
    contract = json.loads(cp.read_bytes())
    need(contract["module"] == "P196.FoldedDFAMonitor.Original196RecurrentProductContinuationConflict0001" and contract["target_source_path"] == str(TARGET) and
         contract["old_source_rewrites"] == contract["old_import_builds"] == 0,
         "One new source only")
    need(not TARGET.exists() and not TARGET.is_symlink() and not TARGET.with_suffix(".olean").exists() and
         not TARGET.with_suffix(".olean").is_symlink() and not (ROOT / "first_compile/compile_history").exists(),
         "Fresh new module source, object and compile history")
    inputs = json.loads(checked(package / "compile_inputs/execution_inputs.json",
                               contract["protected_inputs"]).read_bytes())
    rows = inputs["protected_files"]
    need(len(rows) == len({r["path"] for r in rows}) == 52, "Exact52 prior protected inputs")
    before = {}
    for row in rows:
        p = pathlib.Path(row["path"])
        need(p.is_absolute() and p.is_relative_to(ROOT) and ".." not in p.parts, "Owned prior input")
        checked(p, row); before[str(p)] = {"bytes": p.stat().st_size, "sha256": sha(p)}
    source = checked(package / contract["source_package_path"], contract["source"])
    copies = [(source, TARGET)]
    for row in contract["copy_inputs"]:
        copies.append((checked(package / row["package_path"], row), pathlib.Path(row["runtime_path"])))
    installed = []
    for src, dst in copies:
        need(not dst.exists() and not dst.is_symlink(), "Exclusive first installation")
        raw = src.read_bytes(); exclusive(dst, raw)
        need(dst.read_bytes() == raw, "Whole copied source/control bytes")
        installed.append({"path": str(dst), "bytes": len(raw), "sha256": sha(dst)})
    after = {p: {"bytes": pathlib.Path(p).stat().st_size, "sha256": sha(pathlib.Path(p))} for p in before}
    need(before == after, "Prior inputs unchanged by installation")
    for row in rows:
        p = pathlib.Path(row["path"]); p.chmod(p.stat().st_mode & 0o555)
    TARGET.chmod(0o444)
    for _, dst in copies[1:]:
        dst.chmod(0o444)
    receipt = {
      "schema": "p196.original196_recurrent_product_continuation_conflict0001.first_compile0001.source_installation.v1",
      "status": "EXACT_NEW_SOURCE_INSTALLED_NO_COMPILER_CALL",
      "module": contract["module"], "source": contract["source"],
      "source_boundary_commit": contract["source_boundary_commit"],
      "source_API_sha256": contract["source_API"]["sha256"],
      "materialization_contract_sha256": CONTRACT_SHA,
      "dependency_admission": admission, "installed": installed,
      "protected_inputs_before": before, "protected_inputs_after": after,
      "protected_inputs_unchanged": True, "protected_paths": 52,
      "old_source_rewrites": 0, "old_import_builds": 0,
      "source_compiler_calls": 0, "kernel_calls": 0, "axiom_audit_calls": 0
    }
    exclusive(OUT / "source_installation.json", (json.dumps(receipt, indent=2) + "\n").encode())
    print(json.dumps({"status": receipt["status"], "source_sha256": contract["source"]["sha256"]}))

if __name__ == "__main__":
    main()
