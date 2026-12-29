#!/usr/bin/env python3
"""Bind the accepted accepted26 closure and the future reviewed concrete target; no proof entry."""
import hashlib, json, pathlib, re
ROOT = pathlib.Path("/tmp/p196_original196_pumped_three_alias_0002_first_compile")
BASE = ROOT / "project/lean"
MODULE = "P196.FoldedDFAMonitor.Original196PumpedThreeAliasNecessaryCondition0001"
MAP_SHA = "0abd9f26b7f07d63578b86fdb34c3315c4c476ef1e22df3d6d0a06167fa86772"
BINDING_SHA = "96b37b94c494a36acff1b3f920059cd047a4db28a102916c08f17fdc8b33a69b"
DEPENDENCY_COMMIT = "698ea077f3bc52361f24edfb010a83e04c21bfed"
DEPENDENCY_PIN = {"bytes":51725,"sha256":"a1c009985a40ed7c15bc8e79f6d00a1034401def030b0312365c99094f42e161","git_blob":"dccb14ff0ad7a532c32636086a705b43ef5eb777"}
ENDPOINTS = ["Agent104.DFASafety.Original196PumpedThreeAliasNecessaryCondition0001.first_transfer","Agent104.DFASafety.Original196PumpedThreeAliasNecessaryCondition0001.second_transfer","Agent104.DFASafety.Original196PumpedThreeAliasNecessaryCondition0001.bad_family_rejected","Agent104.DFASafety.Original196PumpedThreeAliasNecessaryCondition0001.necessary_distinction"]
STAGES = {"before_restoration","before_source_installation","before_compile","before_kernel","before_axiom_audit","after_stages"}

def need(ok, message):
    if not ok: raise RuntimeError(message)

def identity(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}

def same_typed(a, b):
    if type(a) is not type(b): return False
    if type(b) is dict:
        return set(a) == set(b) and all(same_typed(a[k], b[k]) for k in b)
    if type(b) is list:
        return len(a) == len(b) and all(same_typed(x, y) for x, y in zip(a, b))
    return a == b

def read_digest(path, digest, maximum=2*1024*1024):
    need(path.is_file() and not path.is_symlink(), "Exact regular control")
    need(type(digest) is str and re.fullmatch("[0-9a-f]{64}", digest), "Bound control digest")
    need(path.stat().st_size <= maximum, "Bounded control body")
    raw = path.read_bytes()
    need(hashlib.sha256(raw).hexdigest() == digest, "Whole frozen control identity")
    return json.loads(raw), raw

def pointer(value, selector):
    need(type(selector) is str and selector.startswith("/"), "Explicit source/API selector")
    for part in selector[1:].split("/"):
        key = part.replace("~1", "/").replace("~0", "~")
        need(type(value) is dict and key in value, "Present source/API selector")
        value = value[key]
    return value

def verify(package, stage):
    package = pathlib.Path(package).resolve()
    need(stage in STAGES, "Declared dependency gate stage")
    binding, _ = read_digest(package / "target_binding.json", BINDING_SHA)
    need(binding["schema"] == "p196.original196_pumped_three_alias0001.target_binding.v1" and
         binding["status"] == "BOUND_CURRENT_TARGET_SOURCE_API_AND_ACCEPTED26" and
         binding["execution_ready"] is True, "Concrete target source/API freeze is pending")
    need(binding["module"] == MODULE and binding["direct_imports"] ==
         ["P196.FoldedDFAMonitor.NativeEncodingCompleteness.SafetyWitness"] and
         binding["ordered_endpoints"] == ENDPOINTS, "Exact one-target interface")
    need(binding["pending_full_dependency_modules"] == [] and
         type(binding["pending_full_dependency_modules"]) is list and
         binding["required_imports"] == 26 and binding["total_closure"] == 27,
         "Exact accepted import inventory; numeric zero is not an empty list")
    imported, _ = read_digest(package / "minimal_import_map.json", MAP_SHA)
    need(imported["authority"]["commit"] == DEPENDENCY_COMMIT and
         {k:imported["authority"][k] for k in DEPENDENCY_PIN} == DEPENDENCY_PIN,
         "Accepted Sink FULL authority")
    full, full_raw = read_digest(package / "reference/accepted_dependency_mapping.json", DEPENDENCY_PIN["sha256"])
    need(identity(full_raw) == DEPENDENCY_PIN and
         full["schema"] == "p196.original196.pumped_three_alias.existing_dependency_resolution.v1" and
         full["status"] == "EXISTING_ACCEPTED_26_MODULE_CLOSURE_RESOLVED_NO_REPLAY" and
         full["accepted_dependency_count"] == 26 and full["target_closure_modules"] == 27 and
         full["new_native_proof_acceptance"] is False,
         "Exact existing-custody mapping; this map is not a new FULL authority")
    authority_pins = {"reference/existing_sink_authority.json":{"bytes":136482,"sha256":"a721c8c87cee98071fa185baa06d9b566d48ec70dd17c3cda994f48768d48018","git_blob":"ab78519dbddb3e3b0b034af01a5ce0de8c4f981a"},"reference/existing_core_authority.json":{"bytes":266107,"sha256":"e340b9675aebe955ece903ddd2310aa6919f51d90716dcc5df81be42f54e40c0","git_blob":"b7507996ad25444dfa702d69f2045c18800502ff"},"reference/canonical_closure_receipt.json":{"bytes":792928,"sha256":"7e85a2e80b81ae0838978c6af0d0567aef88dda5c5414477d7a460faf46c4608","git_blob":"532e182c31180f07c7e41be8be1c2a51de27d7cb"},"reference/canonical_safety_receipt.json":{"bytes":794560,"sha256":"e4d746ae84e068b65e2a94f3b1fde92d27b3e21de4db120083ee5af8afa1bdd0","git_blob":"5a54f41e315df74440bf92bf7f600448ea0569de"},"reference/bootstrap_cache_manifest.json":{"bytes":515810,"sha256":"9888504514086269e9bc9acd783583e9390dde1856f9e4f04b0d5b909689c956","git_blob":"914f069913963e466705eaaf637f3e551394840a"}}
    authorities = {}
    for name, expected_pin in authority_pins.items():
        value, raw = read_digest(package / name, expected_pin["sha256"])
        need(identity(raw) == expected_pin, "Exact existing dependency authority body")
        authorities[name] = value
    sink = authorities["reference/existing_sink_authority.json"]
    need(sink["schema"] == "p196.root.sparse_safety_sink0001.FULL_adoption.v1" and
         sink["status"] == "FULL_ACCEPTED_EXACT_COMPILE_SAME_OBJECT_KERNEL_FRESH_AXIOMS" and
         sink["module"] == "P196.FoldedDFAMonitor.SparseSafetySink0001" and
         sink["Root_FULL"] is True and sink["compiled"] is True and
         sink["full_kernel_acceptance"] is True and sink["fresh_imported_axiom_audit_accepted"] is True and
         sink["pending_full_dependency_modules"] == [] and len(sink["complete_closure"]) == 24,
         "Genuine existing Sink subset authority")
    core = authorities["reference/existing_core_authority.json"]
    need(core["schema"] == "p196.root.third_staged_c01_import_overlay_repair1.actual_FULL_adoption.v1" and
         core["status"] == "FULL_STRICT_COMPILER_SAME_OBJECT_KERNEL_FRESH_AXIOM_AUDIT_ACCEPTED" and
         core["Root_FULL"] is True and core["compiled"] is True and
         core["FULL_accepted"] is True and core["full_kernel_acceptance"] is True,
         "Genuine existing external Core13 authority")
    core_rows = core["complete_closures"]["external_13"]
    need(type(core_rows) is list and len(core_rows) == 13 and
         core_rows[-1]["module"] == "P196.FoldedDFAMonitor.FinitePrefixCertificate.Core" and
         core_rows[-1]["acceptance"]["kind"] == "PRIOR_GENUINE_EXTERNAL_ACCEPTANCE" and
         core_rows[-1]["acceptance"]["authority_kind"] == "ACCEPTED_CORE13_CLOSURE",
         "Existing exact Core entry")
    receipts = {"Closure": authorities["reference/canonical_closure_receipt.json"],
                "Safety": authorities["reference/canonical_safety_receipt.json"]}
    for kind, record in receipts.items():
        count = 2 if kind == "Closure" else 3
        need(record["status"] == "passed" and record["errors"] == [] and
             record["toolchain"] == "leanprover/lean4:v4.19.0" and
             record["phases"]["build"] == {"returncode":0,"selected_module_count":count,"status":"passed"} and
             record["phases"]["kernel_replay"]["status"] == "passed" and
             record["phases"]["kernel_replay"]["errors"] == [] and
             record["phases"]["kernel_replay"]["incomplete_count"] == 0 and
             record["phases"]["kernel_replay"]["accepted_unchanged_count"] == 0 and
             record["phases"]["kernel_replay"]["requested_replay_count"] == count and
             record["phases"]["axioms"]["status"] == "passed" and
             record["phases"]["axioms"]["errors"] == [],
             "Existing canonical compile, official kernel and fresh audit receipt")
    bundle = authorities["reference/bootstrap_cache_manifest.json"]
    need(bundle["status"] == "FULL_IMPORT_CLOSURE_READY" and bundle["cache_only"] is True and
         bundle["new_proof_acceptance"] is False and len(bundle["modules"]) == 163,
         "Exact retained artifact manifest; no new proof acceptance")
    cache_rows = {r["module"]:r for r in bundle["modules"]}
    need(len(cache_rows) == 163, "Unique existing cache modules")
    sink_rows = {r["module"]:r for r in sink["complete_closure"]}
    need(len(sink_rows) == 24, "Unique existing Sink modules")
    native_expected = {"ClosedPaths":["Closure","68b3f6312def492c944fb0d4e7f2b3d6f9396743e00a9e2ae353392d8dfb2e3c"],"ProductWitness":["Closure","139219e421d7c3e63e8e9579dd4df6043cf234184d9d8768253dba6e9c4ecaed"],"FoldCompletion":["Safety","6d7aa298ae28edccd44d8ae5cfa967d9fc4a53bfe1c6d96c458145c3147ce162"],"SafetyWitness":["Safety","53483b98f61fb0eaa8d6196f5196be3326677594682b7f6a785e5ee0cddd2778"]}
    declarations = full["modules"]
    need(type(declarations) is list and len(declarations) == 26 and
         len({r["module"] for r in declarations}) == 26,
         "Exact 26 dependency declarations")
    accepted_rows, kinds = [], {"Sink":0,"Core":0,"Native":0}
    for declaration in declarations:
        module = declaration["module"]
        cached = cache_rows[module]
        if module in sink_rows:
            accepted = sink_rows[module]
            kinds["Sink"] += 1
        elif module == "P196.FoldedDFAMonitor.FinitePrefixCertificate.Core":
            entry = core_rows[-1]
            accepted = {"module":module,"source":entry["source"],
                        "object":entry["compiled_object"],"imports":entry["declared_direct_imports"]}
            kinds["Core"] += 1
        else:
            leaf = module.rsplit(".",1)[-1]
            need(module == "P196.FoldedDFAMonitor.NativeEncodingCompleteness."+leaf and
                 leaf in native_expected, "Exact four additional canonical modules")
            kind, accepted_key = native_expected[leaf]
            record = receipts[kind]
            retention = cached["prior_acceptance"]
            report_path = "reference/canonical_"+kind.lower()+"_receipt.json"
            need(record["source_modules_sha256"][module] == cached["source_sha256"] and
                 record["phases"]["kernel_replay"]["accepted_module_keys"][module] == accepted_key and
                 retention["accepted_key"] == accepted_key and
                 retention["primary_report_sha256"] == authority_pins[report_path]["sha256"] and
                 retention["primary_source_commit"] == record["source_commit"] and
                 retention["byte_for_byte_retained_olean_equality"] is True,
                 "Exact canonical source and accepted object retention key")
            member = "files/lean/.lake/build/lib/lean/"+module.replace(".","/")+".olean"
            matches = [r for r in cached["files"] if r["artifact_member"] == member]
            need(len(matches) == 1 and retention["original_olean_sha256"] == matches[0]["sha256"],
                 "Exact retained original compiled object")
            accepted = {"module":module,
                        "source":{"bytes":declaration["source"]["bytes"],
                                  "sha256":cached["source_sha256"],"git_blob":cached["git_blob"]},
                        "object":{"bytes":matches[0]["bytes"],"sha256":matches[0]["sha256"],"git_blob":None},
                        "imports":cached["imports"]}
            kinds["Native"] += 1
        need(declaration["direct_imports"] == [m for m in accepted["imports"] if m.startswith("P196.")] and
             declaration["source"]["sha256"] == cached["source_sha256"] and
             declaration["source"]["git_blob"] == cached["git_blob"],
             "Exact source graph against immutable existing acceptance")
        for field in ("source","object"):
            need(type(declaration[field]["bytes"]) is int and declaration[field]["bytes"] > 0 and
                 declaration[field]["bytes"] == accepted[field]["bytes"] and
                 declaration[field]["sha256"] == accepted[field]["sha256"],
                 "Exact declared source/object bytes and SHA")
            if accepted[field].get("git_blob") is not None:
                need(declaration[field]["git_blob"] == accepted[field]["git_blob"],
                     "Existing non-null whole Git identity")
        accepted_rows.append(accepted)
    need(kinds == {"Sink":21,"Core":1,"Native":4}, "Exact accepted closure composition")
    rows = imported["entries"]
    need(type(rows) is list and len(rows) == 26 and
         len({r["module"] for r in rows}) == 26 and
         [r["module"] for r in rows] == [r["module"] for r in accepted_rows],
         "Exact ordered 26-module dependency closure")
    copied = []
    for row, accepted in zip(rows, accepted_rows):
        need(row["imports"] == accepted["imports"], "Exact direct import graph")
        need(re.fullmatch(r"P196(?:\.[A-Za-z_][A-Za-z0-9_]*)+", row["module"]), "Canonical module path")
        for kind, suffix in (("source", ".lean"), ("object", ".olean")):
            pin = row[kind]; authority = accepted[kind]
            need(type(pin["bytes"]) is int and pin["bytes"] > 0 and
                 pin["bytes"] == authority["bytes"] and pin["sha256"] == authority["sha256"],
                 "Accepted source/object pair identity")
            if authority.get("git_blob") is not None:
                need(pin.get("git_blob") == authority["git_blob"], "Existing authority Git identity")
            path = BASE.joinpath(*row["module"].split(".")).with_suffix(suffix)
            need(path == ROOT / "project" / pin["path"], "Exact current source/object destination")
            if stage != "before_restoration":
                need(path.is_file() and not path.is_symlink() and
                     path.resolve() == path and path.stat().st_size == pin["bytes"],
                     "Exact restored regular import")
                with path.open("rb") as stream:
                    need(hashlib.file_digest(stream,"sha256").hexdigest() == pin["sha256"],
                         "Restored import digest")
                if stage not in {"before_source_installation"}:
                    need(path.stat().st_mode & 0o222 == 0, "Imports protected read-only")
            copied.append({"path":str(path),"bytes":pin["bytes"],"sha256":pin["sha256"]})
    need(type(binding["source_byte_cap"]) is int and binding["source_byte_cap"] > 0,
         "Exact positive target source byte cap")
    target = binding["source"]
    need(type(target) is dict and set(target) == {"bytes","sha256","git_blob"} and
         type(target["bytes"]) is int and 0 < target["bytes"] <= binding["source_byte_cap"] and
         re.fullmatch("[0-9a-f]{64}", target["sha256"]) and
         re.fullmatch("[0-9a-f]{40}", target["git_blob"]), "Concrete whole target source identity")
    authority = binding["Root_source_API"]
    need(type(authority) is dict and re.fullmatch("[0-9a-f]{40}", authority["commit"]) and
         re.fullmatch("[0-9a-f]{40}", binding["source_commit"]), "Genuine exact source publication")
    record, raw = read_digest(package / "reference/Root_target_source_API.json", authority["sha256"])
    need(identity(raw) == {k:authority[k] for k in ("bytes","sha256","git_blob")} and
         record["schema"] == authority["schema"] and record["status"] == authority["status"],
         "Pinned current target source/API authority")
    expected = {"module":MODULE,"source_bytes":target["bytes"],"source_sha256":target["sha256"],
                "source_git_blob":target["git_blob"],"reviewed_commit":binding["source_commit"],
                "source_only":True,"compiled":False,"unresolved_source_findings":[],
                "ordered_endpoints":ENDPOINTS}
    selectors = authority["selectors"]
    need(type(selectors) is dict and set(selectors) == set(expected), "Complete source/API binding")
    for name, value in expected.items():
        need(same_typed(pointer(record, selectors[name]), value), "Exact source/API field: " + name)
    return {"status":"EXACT_ACCEPTED26_AND_CURRENT_TARGET_SOURCE_API_BOUND","stage":stage,
            "module":MODULE,"dependency_closure_commit":DEPENDENCY_COMMIT,"dependency_closure_sha256":DEPENDENCY_PIN["sha256"],
            "source_sha256":target["sha256"],"source_commit":binding["source_commit"],
            "required_imports":26,"total_closure":27,"pending_full_dependency_modules":[],
            "source_object_pairs":copied,"source_or_kernel_calls":0}
