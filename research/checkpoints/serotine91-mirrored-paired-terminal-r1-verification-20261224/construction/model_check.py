"""Data-only exact controller validation and prepared-control model.
No binary material is read or fabricated. Descriptor fixtures model only the expected
future copy receipt; unchanged hosted pin() must validate the actual copied bytes.
"""
import ast, hashlib, json, sys, types
from pathlib import Path, PurePosixPath
sys.dont_write_bytecode = True
data = json.loads(Path(sys.argv[1]).read_bytes())
files = {name: text.encode("utf-8") for name, text in data["active_files"].items()}
checks = []
def require(ok, label):
    if not ok:
        raise AssertionError(label)
    checks.append({"check": label, "pass": True})
def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}
def dump(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()
def load(name):
    text = files[name].decode()
    ast.parse(text, filename=name)
    module = types.ModuleType("data_only_" + name.replace(".", "_"))
    module.__file__ = name
    exec(compile(text, name, "exec"), module.__dict__)
    return module
def spans(text):
    tree = ast.parse(text)
    lines = text.splitlines(keepends=True)
    return {node.name: "".join(lines[node.lineno-1:node.end_lineno])
            for node in tree.body if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))}
def tree_hash(entries):
    root = {}
    for path, item in entries.items():
        cursor = root
        parts = path.split("/")
        for part in parts[:-1]:
            cursor = cursor.setdefault(part, {})
        cursor[parts[-1]] = item["git_blob"]
    count = 0
    def walk(directory):
        nonlocal count
        items = []
        for name, value in directory.items():
            is_tree = isinstance(value, dict)
            digest = walk(value) if is_tree else value
            items.append((name + ("/" if is_tree else ""), ("40000" if is_tree else "100644"), name, digest))
        body = b"".join((mode + " " + name).encode() + b"\0" + bytes.fromhex(digest)
                        for _, mode, name, digest in sorted(items))
        count += 1
        return hashlib.sha1(b"tree " + str(len(body)).encode() + b"\0" + body).hexdigest()
    return {"sha": walk(root), "tree_count": count, "leaf_count": len(entries)}
for path, body in files.items():
    require(PurePosixPath(path).as_posix() == path and not path.startswith("/")
            and ".." not in PurePosixPath(path).parts, "Safe active payload path: " + path)
    if path.endswith(".py"):
        ast.parse(body, filename=path)
        require(True, "Current Python AST: " + path)
for target in data["delta"]["targets"]:
    original = data["baseline_files"][target["from"]]
    current = original
    for i, edit in enumerate(target["edits"]):
        offset, before, after = edit["offset"], edit["before"], edit["after"]
        require(current[offset:offset+len(before)] == before, "Forward recipe %s/%d" % (target["to"], i))
        current = current[:offset] + after + current[offset+len(before):]
    require(current.encode() == files[target["to"]], "Whole forward recipe: " + target["to"])
    for i, edit in reversed(list(enumerate(target["edits"]))):
        offset, before, after = edit["offset"], edit["before"], edit["after"]
        require(current[offset:offset+len(after)] == after, "Inverse recipe %s/%d" % (target["to"], i))
        current = current[:offset] + before + current[offset+len(after):]
    require(current == original, "Whole exact inverse: " + target["from"])
for name in data["delta"]["protected_files"]:
    require(files[name].decode() == data["baseline_files"][name], "Entire protected file unchanged: " + name)
unchanged = []
for before_name, after_name in (("prepare_physical_four.py", "prepare_paired_terminal.py"),
                                ("physical_four_gate.py", "paired_terminal_gate.py"),
                                ("export_console_evidence.py", "export_console_evidence.py")):
    old = spans(data["baseline_files"][before_name])
    new = spans(files[after_name].decode())
    for name in old:
        if name == "main":
            continue
        require(name in new and old[name] == new[name], "Inherited function/class unchanged: " + after_name + ":" + name)
        unchanged.append({"file": after_name, "function": name, "pin": pin(old[name].encode())})
engine, policy = load("successor_gate.py"), load("lean_source.py")
source, accepted = load("source_authority_binding.py"), load("accepted_generic_contexts.py")
base, e17 = load("accepted_context_binding.py"), load("e17_context_binding.py")
preparer, driver, exporter = load("prepare_paired_terminal.py"), load("paired_terminal_gate.py"), load("export_console_evidence.py")
spec = json.loads(files["input.json"])
source_spec, accepted_spec = json.loads(files["SOURCE_AUTHORITIES.json"]), json.loads(files["ACCEPTED_IMPORTS.json"])
require(spec["scope"] == {"new_module_count": 3, "new_endpoint_count": 4, "new_native_processes": 9,
                         "old_module_count": 5, "old_native_processes": 0, "project_import_closure_count": 8},
        "Exact authorized three/full4/9/old5/closure8 scope")
require(preparer.MODULES == driver.MODULES == source_spec["module_order"]
        and preparer.COUNTS == driver.COUNTS == [2, 1, 1], "Exact active module and full-endpoint order")
require(preparer.OLD_MODULES == driver.OLD_MODULES == accepted_spec["semantic_order"], "Exact semantic old5")
require(spec["expected_branch"] == preparer.BRANCH == driver.BRANCH
        == "research/serotine91-mirrored-paired-terminal-verify-20261224", "Fresh dedicated branch binding")
require(spec["source_authorities"] == {"spec_file": "SOURCE_AUTHORITIES.json", "spec": pin(files["SOURCE_AUTHORITIES.json"])}
        and spec["accepted_imports"] == {"spec_file": "ACCEPTED_IMPORTS.json", "spec": pin(files["ACCEPTED_IMPORTS.json"])},
        "Actual authority data file pins")
require(driver.BINDING_PINS == {"source_authorities": pin(files["SOURCE_AUTHORITIES.json"]),
                                "accepted_imports": pin(files["ACCEPTED_IMPORTS.json"])}, "Hardcoded driver authority pins")
source_validation = source.validate_sources(source_spec, files, spec["modules"], spec["source_origins"], engine, policy)
context = accepted.validate_contexts(accepted_spec, {name: files[name] for name in accepted.required_files(accepted_spec)},
                                     engine, base, e17)
require(engine.NATIVE_PROCESSES == 0, "All actual data validators executed zero native")
require(source_validation["status"] == "ALL_3_CURRENT_SOURCES_4_FULL_AUDITS_AND_3_REVIEWS_VALIDATED_NO_NATIVE", "Current source policy and full intended-type audits pass")
actual_pin = accepted.pin
def descriptor_pin(value):
    if isinstance(value, dict) and set(value) == {"descriptor_only_fixture"}:
        return value["descriptor_only_fixture"]
    return actual_pin(value)
fixtures = {name: {suffix: {"descriptor_only_fixture": accepted.shape(item)}
                   for suffix, item in accepted_spec["materials"][name]["material"].items()}
            for name in accepted_spec["semantic_order"]}
accepted.pin = descriptor_pin
try:
    expected_copy = accepted.make_copy_receipt(accepted_spec, context, fixtures)
finally:
    accepted.pin = actual_pin
require(expected_copy["copied_file_count"] == 11, "Descriptor-only expected receipt selects exactly eleven files")
require(accepted.pin is actual_pin, "Actual hosted copy guard remains unchanged")
negative = []
for label, invalid in (("empty actual materials", {}),
                       ("fake actual source", {name: {suffix: b"not an actual object"
                                                     for suffix in accepted_spec["materials"][name]["material"]}
                                               for name in accepted_spec["semantic_order"]})):
    try:
        accepted.make_copy_receipt(accepted_spec, context, invalid)
    except (ValueError, KeyError) as error:
        negative.append({"case": label, "rejected": True, "error": str(error)})
    else:
        raise AssertionError("Actual copy guard accepted " + label)
packet = {}
packet_text = {}
def staged(path, raw=None, descriptor=None):
    require(path not in packet, "No staged duplicate: " + path)
    if raw is not None:
        descriptor = pin(raw)
        packet_text[path] = raw.decode()
    packet[path] = {"bytes": descriptor["bytes"], "sha256": descriptor["sha256"]}
code_names = ("paired_terminal_gate.py", "successor_gate.py", "consumer_runtime_hydrate.py",
              "lean_source.py", "accepted_context_binding.py", "source_authority_binding.py",
              "accepted_generic_contexts.py", "e17_context_binding.py")
for name in code_names:
    staged(name, files[name])
all_sources = {}
for name in accepted_spec["semantic_order"]:
    raw_source = data["old_sources"][name].encode()
    require(pin(raw_source) == accepted.shape(accepted_spec["materials"][name]["material"][".lean"]),
            "Actual old source matches material descriptor: " + name)
    all_sources[name] = raw_source
    for suffix, descriptor in accepted_spec["materials"][name]["material"].items():
        path = "work/" + name.replace(".", "/") + suffix
        if suffix == ".lean":
            staged(path, raw_source)
        else:
            staged(path, descriptor=descriptor)
for row in spec["modules"]:
    short = row["module"].rsplit(".", 1)[-1]
    source_body = files["sources/" + short + ".lean.txt"]
    audit_body = files[row["audit_path"]]
    require(row["audit_path"] == next(item["audit_file"] for item in source_spec["modules"]
                                      if item["module"] == row["module"]), "Normalized actual audit path: " + short)
    require(audit_body.decode() == driver.expected_audit(row), "Full exact audit rendering: " + short)
    staged("work/" + row["module"].replace(".", "/") + ".lean", source_body)
    staged(row["audit_path"], audit_body)
    all_sources[row["module"]] = source_body
for name in sorted(source.required_files(source_spec)):
    if not name.startswith(("sources/", "audits/")):
        staged("provenance/" + name, files[name])
for name in sorted(accepted.required_files(accepted_spec)):
    staged("provenance/" + name, files[name])
for name in ("input.json", "ACCEPTED_IMPORTS.json"):
    staged("provenance/" + name, files[name])
staged("provenance/ACCEPTED_CONTEXT_VALIDATION.json", dump(context))
staged("provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json", dump(expected_copy))
staged("provenance/SOURCE_VALIDATION.json", dump(source_validation))
todo, closure = list(driver.MODULES), set()
while todo:
    name = todo.pop()
    if name in closure:
        continue
    require(name in all_sources, "Actual project import source present: " + name)
    closure.add(name)
    todo.extend(item for item in policy.imports(all_sources[name].decode()) if item.startswith("P196."))
require(closure == set(driver.MODULES) | set(driver.OLD_MODULES) and len(closure) == 8,
        "Literal transitive closure is exactly new3 plus semantic old5")
require(not {accepted.QNINE, accepted.NEXT, accepted.EIGHT} & closure, "Validation-only modules excluded from semantic closure")
packet = {path.as_posix(): packet[path.as_posix()] for path in sorted(Path(name) for name in packet)}
control = dict(schema="p196-r91-mirrored-paired-terminal-control-v1", status=spec["status"],
               modules=spec["modules"], dependencies=spec["dependencies"],
               accepted_imports=spec["accepted_imports"], source_authorities=spec["source_authorities"],
               toolchain=spec["toolchain"], checker_commit=spec["checker_commit"], runtime=spec["runtime"],
               source_origins=spec["source_origins"], dependency_compilations=0, dependency_replays=0, files=packet)
control_raw = dump(control)
require("PENDING" not in repr(control), "All current authority bindings resolved")
require(list(packet) == [p.as_posix() for p in sorted(Path(k) for k in packet)], "Actual Python Path component ordering")
require("for p in sorted(packet.rglob('*')) if p.is_file()" in files["prepare_paired_terminal.py"].decode(),
        "Emitted preparer uses identical actual Path ordering")
before = data["baseline_files"]["physical_four_gate.py"]
after = files["paired_terminal_gate.py"].decode()
start = '            records.append(h.run_stage("compile",'
finish = '            axioms = h.parse_axioms'
native_old, native_new = before[before.index(start):before.index(finish)], after[after.index(start):after.index(finish)]
require(native_old == native_new and len(native_new.encode()) == 686, "Whole exact protected 686-byte native block")
run_stage = spans(files["successor_gate.py"].decode())["run_stage"]
require(len(run_stage.encode()) == 2118, "Whole unchanged 2118-byte run_stage")
baseline_refs = {path[len("history/suffix3-controller/"):]: entry
                 for path, entry in data["historical_refs"].items() if path.startswith("history/suffix3-controller/")}
baseline_tree = tree_hash(baseline_refs)
require(baseline_tree["sha"] == "75b795746d870b0f3a4ac3114eb8ca2e0157a42e"
        and baseline_tree["leaf_count"] == 333 and baseline_tree["tree_count"] == 97,
        "All 333 actual accepted baseline bodies retained")
allow = [path for path, limit in exporter.ALLOWLIST]
require(len(allow) == len(set(allow)), "Console evidence allowlist has no duplicate path")
for i, row in enumerate(spec["modules"]):
    name = row["module"]
    folder = "r91-mirrored-paired-terminal-run/modules/%02d-" % i + name.rsplit(".", 1)[-1]
    for suffix in (".lean", ".olean", ".trace"):
        require("r91-mirrored-paired-terminal-run/work/" + name.replace(".", "/") + suffix in allow,
                "Exact source/object/trace export: " + name + suffix)
    for stage in ("compile", "replay", "audit"):
        for extension in (".json", ".log"):
            require(folder + "/evidence/" + stage + extension in allow, "Exact new original stage export: " + folder + stage + extension)
require(exporter.MAX_TOTAL_RAW_BYTES == 24*1024*1024 and exporter.MAX_CONSOLE_BYTES == 36*1024*1024,
        "Original console bounds unchanged")
model = {"schema": "p196-generic-three-exact-preparation-model-v1",
         "status": "ACTUAL_PYTHON_DATA_MODEL_NO_BINARY_NATIVE_OR_PROVIDER_WORK",
         "control": control, "control_raw": control_raw.decode(), "control_pin": pin(control_raw),
         "packet_text": packet_text, "packet_files": packet,
         "expected_context_validation": context, "expected_source_validation": source_validation,
         "expected_copy_receipt": expected_copy,
         "qualification": "Receipt serialization uses explicit descriptor-only fixtures; all actual source bodies and data validators ran. No binary object or trace body was read/fabricated. Hosted actual-byte pin guards remain required and unchanged.",
         "native_processes": 0, "binary_body_reads": 0, "provider_original_requests": 0}
report = {"schema": "p196-generic-three-actual-python-controller-check-v1",
          "status": "PASS_ACTUAL_PYTHON_AST_CONTEXT_SOURCE_RECIPE_PATH_SERIALIZATION",
          "program": pin(Path(__file__).read_bytes()), "input": pin(Path(sys.argv[1]).read_bytes()),
          "check_count": len(checks), "checks": checks, "negative_cases": negative,
          "unchanged_function_spans": unchanged, "baseline_tree": baseline_tree,
          "native_block": pin(native_new.encode()), "run_stage": pin(run_stage.encode()),
          "prepared_control": pin(control_raw), "prepared_file_count": len(packet),
          "scope": spec["scope"], "execution": {"native": 0, "binary_reads": 0, "provider_original": 0, "refs": 0},
          "qualification": model["qualification"]}
Path(sys.argv[2]).write_bytes(dump(model))
Path(sys.argv[3]).write_bytes(dump(report))
print(json.dumps({"status": report["status"], "checks": len(checks), "prepared": pin(control_raw), "files": len(packet)}))
