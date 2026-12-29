#!/usr/bin/env python3
"""Bind accepted Sink24 plus combined/filter FULL objects and the reviewed target; no proof entry."""
import hashlib, json, pathlib, re
ROOT = pathlib.Path("/tmp/p196_original196_uniform_strip_parity_screen_0001_first_compile")
BASE = ROOT / "project/lean"
MODULE = "P196.FoldedDFAMonitor.Original196UniformStripParityScreen0001"
MAP_SHA = "02c0485ee1baff0fd909738f48c1441d1f580639d4663b778ecea1fbcde5c9b9"
BINDING_SHA = "35f761a961c5fe8cc001923731c6a4f08e8543b01b111cdead09b54b230d4e1b"
SINK_COMMIT = "023186ff7743e390dc3a20433770ff30a8e489b5"
SINK_PIN = {"bytes":136482,"sha256":"a721c8c87cee98071fa185baa06d9b566d48ec70dd17c3cda994f48768d48018","git_blob":"ab78519dbddb3e3b0b034af01a5ce0de8c4f981a"}
ENDPOINTS = ["Agent104.DFASafety.Original196UniformStripParityScreen0001.aggregate_screen_facts"]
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
    need(binding["schema"] == "p196.original196_uniform_strip_parity_screen0001.target_binding.v1" and
         binding["status"] == "BOUND_CURRENT_TARGET_SOURCE_API_AND_ACCEPTED26" and
         binding["execution_ready"] is True, "Concrete target source/API freeze is pending")
    need(binding["module"] == MODULE and binding["direct_imports"] ==
         ["P196.FoldedDFAMonitor.Original196Filter2ExactTailBridge0001"] and
         binding["ordered_endpoints"] == ENDPOINTS, "Exact one-target interface")
    need(binding["pending_full_dependency_modules"] == [] and
         type(binding["pending_full_dependency_modules"]) is list and
         binding["required_imports"] == 26 and binding["total_closure"] == 27,
         "Exact accepted import inventory; numeric zero is not an empty list")
    imported, _ = read_digest(package / "minimal_import_map.json", MAP_SHA)
    need(imported["authority"]["commit"] == SINK_COMMIT and
         {k:imported["authority"][k] for k in SINK_PIN} == SINK_PIN,
         "Accepted Sink FULL authority")
    full, full_raw = read_digest(package / "reference/Root_Sink_FULL.json", SINK_PIN["sha256"])
    need(identity(full_raw) == SINK_PIN and
         full["schema"] == "p196.root.sparse_safety_sink0001.FULL_adoption.v1" and
         full["status"] == "FULL_ACCEPTED_EXACT_COMPILE_SAME_OBJECT_KERNEL_FRESH_AXIOMS" and
         full["module"] == "P196.FoldedDFAMonitor.SparseSafetySink0001",
         "Exact existing Sink FULL record")
    need(full["Root_FULL"] is True and full["compiled"] is True and
         full["full_kernel_acceptance"] is True and
         full["fresh_imported_axiom_audit_accepted"] is True and
         full["pending_full_dependency_modules"] == [],
         "Genuine accepted dependency evidence")
    combined_pin = {"bytes":62415,"sha256":"dfb576a57bdc8af12ff580ea4aea9a22c99c18145305cba79fe0fe3caf9b50e6","git_blob":"eb093c1569a5938710cfebe70d2e5944100b3cd1"}
    filter_pin = {"bytes":79000,"sha256":"cf69bc97208256032571d437d0795b32fa228f8ef7fad7e09c636205e6799418","git_blob":"aa3ea0e60b9c734b6080758c9de6a69adfb27427"}
    combined, combined_raw = read_digest(package / "reference/Root_combined_FULL.json", combined_pin["sha256"])
    filter_full, filter_raw = read_digest(package / "reference/Root_filter_FULL.json", filter_pin["sha256"])
    need(identity(combined_raw) == combined_pin and identity(filter_raw) == filter_pin,
         "Exact additional genuine FULL authorities")
    need(combined["schema"] == "p196.root.original196_depth_four_tail_obstruction0001.first_compile0002.actual_FULL_adoption.v1" and
         combined["status"] == "ROOT_FULL_ACCEPTED" and
         combined["module"] == "P196.FoldedDFAMonitor.Original196DepthFourTailObstruction0001" and
         combined["FULL_accepted"] is True and combined["Root_FULL_accepted"] is True and
         combined["compiled"] is True and combined["pending_full_dependency_modules"] == [] and
         combined["accepted_import_count"] == 24 and combined["total_closure"] == 25,
         "Genuine accepted combined25 module")
    need(filter_full["schema"] == "p196.root.original196_finite_tail_cohort0001.prefix_FULL.v1" and
         filter_full["status"] == "PASS_ROOT_CURRENT_PREFIX01_02_FULL" and
         filter_full["FULL_evidence_accepted"] is True and
         filter_full["scope"] == "selected_prefix_stages_01_02_only" and
         type(filter_full["modules"]) is list and len(filter_full["modules"]) == 2,
         "Genuine exact filter prefix acceptance")
    selected = filter_full["modules"][1]
    need(selected["module"] == "P196.FoldedDFAMonitor.Original196Filter2ExactTailBridge0001" and
         selected["FULL_evidence_accepted"] is True and selected["Root_FULL"] is True and
         selected["compiled"] is True and selected["pending_FULL_dependencies"] == [] and
         selected["project_import_count"] == 25 and selected["total_project_closure"] == 26,
         "Exact accepted filter26 module")
    extra_authorities = imported["additional_authorities"]
    need(extra_authorities["combined"]["commit"] == "54579809542372fd5fd90fc383ea6f87cb6ed55f" and
         {key: extra_authorities["combined"][key] for key in combined_pin} == combined_pin and
         extra_authorities["filter"]["commit"] == "2a707bd39ad556013de2dada264f450830a84643" and
         {key: extra_authorities["filter"][key] for key in filter_pin} == filter_pin,
         "Current immutable additional authority locators")
    accepted_closure = list(full["complete_closure"]) + [
        {"module": combined["module"], "imports": ["P196.FoldedDFAMonitor.SparseSafetySink0001"],
         "source": combined["source"], "object": combined["object"]},
        {"module": selected["module"], "imports": [combined["module"]],
         "source": selected["source"], "object": selected["object"]}]
    filter_closure = selected["complete_closure"]
    filter_by_module = {row["module"]: row for row in filter_closure}
    need(len(accepted_closure) == len(filter_closure) == len(filter_by_module) == 26 and
         {row["module"] for row in accepted_closure} == set(filter_by_module),
         "Exact accepted26 dependency set across authority orderings")
    for expected in accepted_closure:
        recorded = filter_by_module[expected["module"]]
        for kind in ("source", "object"):
            need(expected[kind]["bytes"] == recorded[kind]["bytes"] and
                 expected[kind]["sha256"] == recorded[kind]["sha256"] and
                 (recorded[kind].get("git_blob") is None or
                  expected[kind].get("git_blob") == recorded[kind]["git_blob"]),
                 "Filter closure retains every exact accepted source/object pair")
    rows = imported["entries"]
    need(type(rows) is list and len(rows) == 26 and
         len({r["module"] for r in rows}) == 26 and
         [r["module"] for r in rows] == [r["module"] for r in accepted_closure],
         "Exact ordered 26-module dependency closure")
    copied = []
    for row, accepted in zip(rows, accepted_closure):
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
            "module":MODULE,"Sink_FULL_commit":SINK_COMMIT,"Sink_FULL_sha256":SINK_PIN["sha256"],
            "source_sha256":target["sha256"],"source_commit":binding["source_commit"],
            "required_imports":26,"total_closure":27,"pending_full_dependency_modules":[],
            "source_object_pairs":copied,"source_or_kernel_calls":0}
