"""Execute only exact Python data validators, without native, network, or binary-object reads."""
import ast, hashlib, json, sys, types
from pathlib import Path
sys.dont_write_bytecode = True
data = json.loads(Path(sys.argv[1]).read_bytes())
checks = []
def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}
def module(name):
    text = data["programs"][name]
    ast.parse(text, filename=name)
    obj = types.ModuleType("data_only_" + name.replace(".", "_"))
    obj.__file__ = name
    exec(compile(text, name, "exec"), obj.__dict__)
    if hasattr(obj, "require"):
        original = obj.require
        def require(ok, message):
            original(ok, message)
            checks.append({"adapter": name, "check": message, "pass": True})
        obj.require = require
    return obj
engine = module("successor_gate.py")
base = module("accepted_context_binding.py")
e17 = module("e17_context_binding.py")
adapter = module("accepted_generic_contexts.py")
payload = {name: body.encode("utf-8") for name, body in data["payload"].items()}
validation = adapter.validate_contexts(data["spec"], payload, engine, base, e17)
assert engine.NATIVE_PROCESSES == 0
failed = []
for label, mutate in [
    ("missing evidence", lambda spec, payload: payload.pop("E17_ORIGINAL_CONTEXT.json")),
    ("changed evidence", lambda spec, payload: payload.__setitem__("SUFFIX_ORIGINAL_CONTEXT.json", payload["SUFFIX_ORIGINAL_CONTEXT.json"] + b" ")),
    ("wrong current scope", lambda spec, payload: spec["semantic_order"].append(adapter.QNINE)),
    ("wrong supplier object", lambda spec, payload: spec["dependencies"][adapter.FOUR].__setitem__("object_sha256", "0" * 64)),
    ("extra validation object", lambda spec, payload: spec["materials"].__setitem__(adapter.NEXT, {})),
]:
    spec = json.loads(json.dumps(data["spec"]))
    material = dict(payload)
    mutate(spec, material)
    try:
        adapter.validate_contexts(spec, material, engine, base, e17)
    except (ValueError, KeyError, AssertionError) as error:
        failed.append({"case": label, "rejected": True, "error": str(error)})
    else:
        raise AssertionError("Invalid context accepted: " + label)
try:
    adapter.make_copy_receipt(data["spec"], validation, {})
except (ValueError, KeyError, AssertionError) as error:
    failed.append({"case": "missing actual old bytes", "rejected": True, "error": str(error)})
else:
    raise AssertionError("Missing actual copied bytes accepted")
report = {"schema": "p196-generic-three-python-context-check-v1",
          "status": "PASS_ACTUAL_PYTHON_DATA_VALIDATION",
          "input": pin(Path(sys.argv[1]).read_bytes()), "program": pin(Path(__file__).read_bytes()),
          "positive_validation": validation,
          "unique_checks": list({item["adapter"] + ":" + item["check"]: item for item in checks}.values()),
          "executed_guard_count_including_negative_tests": len(checks),
          "rejection_cases": failed, "negative_case_count": len(failed),
          "native_processes": engine.NATIVE_PROCESSES, "provider_original_requests": 0,
          "binary_body_reads": 0, "ref_mutations": 0,
          "copy_receipt_scope": "Only missing-material rejection executed. No positive binary-copy test or object fabrication claimed."}
Path(sys.argv[2]).write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n")
print(json.dumps({"status": report["status"], "unique_checks": len(report["unique_checks"]), "negative_cases": len(failed)}))
