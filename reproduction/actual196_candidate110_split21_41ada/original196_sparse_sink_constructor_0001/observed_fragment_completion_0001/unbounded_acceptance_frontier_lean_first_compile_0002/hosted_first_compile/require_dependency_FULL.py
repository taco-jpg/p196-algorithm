#!/usr/bin/env python3
"""Bind the accepted Core13 closure and the future reviewed concrete target; no proof entry."""
import hashlib, json, pathlib, re
ROOT = pathlib.Path("/tmp/p196_original196_unbounded_acceptance_frontier_0002_first_compile")
BASE = ROOT / "project/lean"
MODULE = "P196.FoldedDFAMonitor.Original196UnboundedAcceptanceFrontier0001"
MAP_SHA = "ca01accc527c48e65e9e6c0387523c306e7833505cb480166e78f7b9eef26131"
BINDING_SHA = "1a7a4d72c8c257b6fb12f5cbd53e95691b66385efe8592ac6523fbe268419ce1"
CORE13_COMMIT = "73e4dd173b4cccc158519a401764da74dff10b37"
CORE13_PIN = {"bytes":266107,"sha256":"e340b9675aebe955ece903ddd2310aa6919f51d90716dcc5df81be42f54e40c0","git_blob":"b7507996ad25444dfa702d69f2045c18800502ff"}
ENDPOINTS = ["Agent104.DFASafety.Original196UnboundedAcceptanceFrontier0001.accepted_actual_words_unbounded_after","Agent104.DFASafety.Original196UnboundedAcceptanceFrontier0001.no_bounded_accepted_prefix_language","Agent104.DFASafety.Original196UnboundedAcceptanceFrontier0001.finite_suffix_palette_cannot_be_triangular"]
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
    need(binding["schema"] == "p196.original196_unbounded_acceptance_frontier0001.target_binding.v1" and
         binding["status"] == "BOUND_CURRENT_TARGET_SOURCE_API_AND_CORE13" and
         binding["execution_ready"] is True, "Concrete target source/API freeze is pending")
    need(binding["module"] == MODULE and binding["direct_imports"] ==
         ["P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"] and
         binding["ordered_endpoints"] == ENDPOINTS, "Exact one-target interface")
    need(binding["pending_full_dependency_modules"] == [] and
         type(binding["pending_full_dependency_modules"]) is list and
         binding["required_imports"] == 13 and binding["total_closure"] == 14,
         "Exact accepted import inventory; numeric zero is not an empty list")
    imported, _ = read_digest(package / "minimal_import_map.json", MAP_SHA)
    need(imported["authority"]["commit"] == CORE13_COMMIT and
         {k:imported["authority"][k] for k in CORE13_PIN} == CORE13_PIN,
         "Accepted Sink FULL authority")
    full, full_raw = read_digest(package / "reference/Root_Core13_FULL.json", CORE13_PIN["sha256"])
    need(identity(full_raw) == CORE13_PIN and
         full["schema"] == "p196.root.third_staged_c01_import_overlay_repair1.actual_FULL_adoption.v1" and
         full["status"] == "FULL_STRICT_COMPILER_SAME_OBJECT_KERNEL_FRESH_AXIOM_AUDIT_ACCEPTED",
         "Exact existing Root accepted Core13 supplier record")
    need(full["Root_FULL"] is True and full["compiled"] is True and
         full["FULL_accepted"] is True and full["full_kernel_acceptance"] is True,
         "Genuine accepted external dependency evidence")
    accepted_rows = full["complete_closures"]["external_13"]
    need(type(accepted_rows) is list and len(accepted_rows) == 13 and
         accepted_rows[-1]["module"] == "P196.FoldedDFAMonitor.FinitePrefixCertificate.Core" and
         {k:accepted_rows[-1]["source"][k] for k in ("bytes","sha256","git_blob")} ==
         {"bytes":8142,"sha256":"b0f93556db2b4dbf8674b9c9789b5052a537dc00f726cfe89db0f64a29148150","git_blob":"e2f8778a589af0f6ff302d2490cbb5a00c8d3ade"} and
         {k:accepted_rows[-1]["compiled_object"][k] for k in ("bytes","sha256","git_blob")} ==
         {"bytes":280296,"sha256":"ef1b6bf39f119f41f6d870ebdfd48ff4f3f57b5cce51a339391ec04eb1708b63","git_blob":"991117fb8acf87706cff0ff42e7723cde178c480"},
         "Exact Core8142 source and already accepted object")
    for accepted in accepted_rows:
        evidence = accepted["acceptance"]
        need(evidence["kind"] == "PRIOR_GENUINE_EXTERNAL_ACCEPTANCE" and
             evidence["authority_kind"] == "ACCEPTED_CORE13_CLOSURE" and
             evidence["accepted_current_operations"] == "e1d840a7bbb7899d28c5f95df8ddba7b9af6fede" and
             evidence["record"] == {"path":"reference/accepted_Core13_view.json","bytes":11093,
              "sha256":"ddce141fc7521ef76cadf766442f1d8818d1562505ae23e8184a6347eca15811",
              "git_blob":"9f3c3af302cdb105cf38222d502ea879250a0886"},
             "Existing accepted external Core13 authority")
    rows = imported["entries"]
    need(type(rows) is list and len(rows) == 13 and
         len({r["module"] for r in rows}) == 13 and
         [r["module"] for r in rows] == [r["module"] for r in accepted_rows],
         "Exact ordered 13-module dependency closure")
    copied = []
    for row, accepted in zip(rows, accepted_rows):
        need([x for x in row["imports"] if x.startswith("P196.")] == accepted["declared_direct_imports"], "Exact direct P196 import graph")
        need(re.fullmatch(r"P196(?:\.[A-Za-z_][A-Za-z0-9_]*)+", row["module"]), "Canonical module path")
        for kind, suffix in (("source", ".lean"), ("object", ".olean")):
            pin = row[kind]; authority = accepted["source" if kind == "source" else "compiled_object"]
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
    return {"status":"EXACT_CORE13_AND_CURRENT_TARGET_SOURCE_API_BOUND","stage":stage,
            "module":MODULE,"Core13_FULL_commit":CORE13_COMMIT,"Core13_FULL_sha256":CORE13_PIN["sha256"],
            "source_sha256":target["sha256"],"source_commit":binding["source_commit"],
            "required_imports":13,"total_closure":14,"pending_full_dependency_modules":[],
            "source_object_pairs":copied,"source_or_kernel_calls":0}
