"""Run actual source/context data validators and model the unchanged preparation.

Old source bytes are actual. Old binary/trace bodies are deliberately unavailable.
Explicit descriptor fixtures model serialization only; production actual-byte guards
are restored immediately and remain required for the future hosted preparation.
"""
from pathlib import Path
import json
from retry_common import dump, load_module, pin, require, shape

CODE_NAMES = ("paired_terminal_gate.py", "successor_gate.py", "consumer_runtime_hydrate.py",
              "lean_source.py", "accepted_context_binding.py", "source_authority_binding.py",
              "accepted_generic_contexts.py", "e17_context_binding.py", "accepted_six_contexts.py", "first_exit_context_binding.py")


def make_model(files, old_sources):
    engine = load_module("successor_gate.py", files["successor_gate.py"])
    policy = load_module("lean_source.py", files["lean_source.py"])
    source = load_module("source_authority_binding.py", files["source_authority_binding.py"])
    accepted = load_module("accepted_six_contexts.py", files["accepted_six_contexts.py"])
    prior = load_module("accepted_generic_contexts.py", files["accepted_generic_contexts.py"])
    first = load_module("first_exit_context_binding.py", files["first_exit_context_binding.py"])
    base = load_module("accepted_context_binding.py", files["accepted_context_binding.py"])
    e17 = load_module("e17_context_binding.py", files["e17_context_binding.py"])
    driver = load_module("paired_terminal_gate.py", files["paired_terminal_gate.py"])
    spec = json.loads(files["input.json"])
    sources = json.loads(files["SOURCE_AUTHORITIES.json"])
    old = json.loads(files["ACCEPTED_IMPORTS.json"])
    source_receipt = source.validate_sources(sources, files, spec["modules"], spec["source_origins"], engine, policy)
    context = accepted.validate_contexts(old, {p: files[p] for p in accepted.required_files(old)}, engine, base, e17, prior, first)
    real_pin = accepted.pin
    def descriptor_pin(value):
        if isinstance(value, dict) and set(value) == {"descriptor_only_fixture"}:
            return value["descriptor_only_fixture"]
        return real_pin(value)
    fixtures = {name: {suffix: {"descriptor_only_fixture": shape(item)}
                       for suffix, item in old["materials"][name]["material"].items()}
                for name in old["semantic_order"]}
    accepted.pin = descriptor_pin
    try:
        copy_receipt = accepted.make_copy_receipt(old, context, fixtures)
    finally:
        accepted.pin = real_pin
    require(accepted.pin is real_pin, "Production actual-byte copy guard restored")
    descriptors, text = {}, {}
    def staged(path, raw=None, descriptor=None):
        require(path not in descriptors, "Duplicate prepared path: " + path)
        if raw is not None:
            descriptor = pin(raw); text[path] = raw.decode()
        descriptors[path] = {k: descriptor[k] for k in ("bytes", "sha256")}
    for name in CODE_NAMES:
        staged(name, files[name])
    all_sources = {}
    for name in old["semantic_order"]:
        actual_source = old_sources[name].encode()
        require(pin(actual_source) == shape(old["materials"][name]["material"][".lean"]), "Actual old source identity: " + name)
        all_sources[name] = actual_source
        for suffix, desc in old["materials"][name]["material"].items():
            path = "work/" + name.replace(".", "/") + suffix
            staged(path, actual_source if suffix == ".lean" else None, desc)
    for row in spec["modules"]:
        short = row["module"].rsplit(".", 1)[-1]
        actual_source = files["sources/" + short + ".lean.txt"]
        audit = files[row["audit_path"]]
        require(audit.decode() == driver.expected_audit(row), "Literal full audit rendering: " + short)
        all_sources[row["module"]] = actual_source
        staged("work/" + row["module"].replace(".", "/") + ".lean", actual_source)
        staged(row["audit_path"], audit)
    for path in sorted(source.required_files(sources)):
        if not path.startswith(("sources/", "audits/")):
            staged("provenance/" + path, files[path])
    for path in sorted(accepted.required_files(old)):
        staged("provenance/" + path, files[path])
    for path in ("input.json", "ACCEPTED_IMPORTS.json"):
        staged("provenance/" + path, files[path])
    staged("provenance/ACCEPTED_CONTEXT_VALIDATION.json", dump(context))
    staged("provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json", dump(copy_receipt))
    staged("provenance/SOURCE_VALIDATION.json", dump(source_receipt))
    todo, closure = list(driver.MODULES), set()
    while todo:
        name = todo.pop()
        if name in closure:
            continue
        require(name in all_sources, "Missing actual project source")
        closure.add(name)
        todo.extend(x for x in policy.imports(all_sources[name].decode()) if x.startswith("P196."))
    require(closure == set(driver.MODULES) | set(driver.OLD_MODULES) and len(closure) == 11,
            "Exact six-new/five-old literal import closure")
    descriptors = {p.as_posix(): descriptors[p.as_posix()] for p in sorted(Path(n) for n in descriptors)}
    control = dict(schema="p196-r91-mirrored-boundary-six-control-v1", status=spec["status"],
                   modules=spec["modules"], dependencies=spec["dependencies"],
                   accepted_imports=spec["accepted_imports"], source_authorities=spec["source_authorities"],
                   toolchain=spec["toolchain"], checker_commit=spec["checker_commit"], runtime=spec["runtime"],
                   source_origins=spec["source_origins"], dependency_compilations=0, dependency_replays=0,
                   files=descriptors)
    require("PENDING" not in repr(control), "Control authority is resolved; native acceptance remains unclaimed")
    require(engine.NATIVE_PROCESSES == 0, "No native process in data model")
    raw = dump(control)
    return {"schema": "p196-boundary-six-actual-python-preparation-model-v1",
            "control": control, "control_raw": raw.decode(), "control_pin": pin(raw),
            "prepared_files": descriptors, "prepared_text": text, "source_validation": source_receipt,
            "accepted_context_validation": context, "expected_copy_receipt": copy_receipt,
            "import_closure": sorted(closure),
            "qualification": "Actual Python source/context validators ran on exact text. Descriptor-only binary/trace fixtures model serialization, not a positive binary copy. No old binary was read/fabricated; unchanged production actual-byte checks remain mandatory.",
            "execution": {"native": 0, "old_binary_reads": 0, "provider_original": 0, "refs": 0}}

