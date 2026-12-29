#!/usr/bin/env python3
"""Bind the accepted Sink24 closure and the future reviewed concrete target; no proof entry."""
import hashlib, json, pathlib, re
ROOT = pathlib.Path("/tmp/p196_original196_marker_1_3_11_15_parity_refinement_0001_first_compile")
BASE = ROOT / "project/lean"
MODULE = "P196.FoldedDFAMonitor.Original196Marker1_3_11_15ParityRefinement0001"
MAP_SHA = "d84821598fd9bd2494d122c305556464097b390637919973a80499569868a2e8"
BINDING_SHA = "0d40a2a29c95aa1d9c082d33febe71a5f8d3cdef25958304ab16604d2ebee08e"
SINK_COMMIT = "023186ff7743e390dc3a20433770ff30a8e489b5"
SINK_PIN = {"bytes":136482,"sha256":"a721c8c87cee98071fa185baa06d9b566d48ec70dd17c3cda994f48768d48018","git_blob":"ab78519dbddb3e3b0b034af01a5ce0de8c4f981a"}
ENDPOINTS = ["Agent104.DFASafety.Original196Marker1_3_11_15ParityRefinement0001.projection","Agent104.DFASafety.Original196Marker1_3_11_15ParityRefinement0001.old_first_alias_separated","Agent104.DFASafety.Original196Marker1_3_11_15ParityRefinement0001.old_second_alias_separated","Agent104.DFASafety.Original196Marker1_3_11_15ParityRefinement0001.old_third_alias_separated","Agent104.DFASafety.Original196Marker1_3_11_15ParityRefinement0001.new_first_alias_separated","Agent104.DFASafety.Original196Marker1_3_11_15ParityRefinement0001.new_second_alias_separated","Agent104.DFASafety.Original196Marker1_3_11_15ParityRefinement0001.new_third_alias_separated"]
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
    need(binding["schema"] == "p196.original196_marker_1_3_11_15_parity_refinement0001.target_binding.v1" and
         binding["status"] == "BOUND_CURRENT_TARGET_SOURCE_API_AND_SINK24" and
         binding["execution_ready"] is True, "Concrete target source/API freeze is pending")
    need(binding["module"] == MODULE and binding["direct_imports"] ==
         ["P196.FoldedDFAMonitor.SparseSafetySink0001"] and
         binding["ordered_endpoints"] == ENDPOINTS, "Exact one-target interface")
    need(binding["pending_full_dependency_modules"] == [] and
         type(binding["pending_full_dependency_modules"]) is list and
         binding["required_imports"] == 24 and binding["total_closure"] == 25,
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
    rows = imported["entries"]
    need(type(rows) is list and len(rows) == 24 and
         len({r["module"] for r in rows}) == 24 and
         [r["module"] for r in rows] == [r["module"] for r in full["complete_closure"]],
         "Exact ordered 24-module dependency closure")
    copied = []
    for row, accepted in zip(rows, full["complete_closure"]):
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
    return {"status":"EXACT_SINK24_AND_CURRENT_TARGET_SOURCE_API_BOUND","stage":stage,
            "module":MODULE,"Sink_FULL_commit":SINK_COMMIT,"Sink_FULL_sha256":SINK_PIN["sha256"],
            "source_sha256":target["sha256"],"source_commit":binding["source_commit"],
            "required_imports":24,"total_closure":25,"pending_full_dependency_modules":[],
            "source_object_pairs":copied,"source_or_kernel_calls":0}
