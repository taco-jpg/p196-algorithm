#!/usr/bin/env python3
"""Data-only first comparison; never imports the prepared controller."""
import ast
import hashlib
import json
import pathlib
import re
import sys

root = pathlib.Path(__file__).resolve().parent
I = json.loads((root / "ExactInputs.json").read_text())
M = I["selected_manifest"]
B = I["baseline_manifest"]
runner = I["selected_runner"]
baseline = I["baseline_runner"]
donor = pathlib.Path(M["local_execution"]["donor_root"])
checks = []

def identity(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}

def matches(actual, pin):
    return (actual["bytes"] == pin["bytes"] and actual["sha256"] == pin["sha256"] and
            actual["git_blob"] == pin.get("git_blob", pin.get("computed_git_blob", actual["git_blob"])))

def check(name, operation):
    try:
        evidence = operation()
        checks.append({"id": name, "pass": True, "evidence": evidence})
    except Exception as error:
        checks.append({"id": name, "pass": False,
                       "error": type(error).__name__ + ": " + str(error)})

def require(value, message):
    if not value:
        raise AssertionError(message)

def check_patches():
    value = baseline
    for patch in I["patches"]:
        require(value.count(patch["before"]) == 1, patch["label"] + " multiplicity")
        value = value.replace(patch["before"], patch["after"], 1)
    require(value == runner, "selected source differs from literal patch replay")
    require(len(I["patches"]) == 23, "patch count")
    return {"patches": 23, "whole_source_literal": True}
check("exact_twenty_three_patch_replay", check_patches)

parsed = {}
def check_syntax():
    parsed["baseline"] = ast.parse(baseline)
    parsed["selected"] = ast.parse(runner)
    return {"python_AST_reads": 2, "controller_imports": 0}
check("AST_syntax_without_import", check_syntax)

def check_helpers():
    def bodies(source, tree):
        lines = source.splitlines(keepends=True)
        return {n.name: "".join(lines[n.lineno-1:n.end_lineno]) for n in ast.walk(tree)
                if isinstance(n, ast.FunctionDef) and n.name != "main"}
    prior = bodies(baseline, parsed["baseline"])
    current = bodies(runner, parsed["selected"])
    for name, body in prior.items():
        require(current.get(name) == body, "changed common helper " + name)
    require(set(current) - set(prior) == {"reference_existing"}, "unexpected new helper")
    return {"literal_common_helpers": sorted(prior), "new_helper": "reference_existing"}
check("all_common_helpers_literal", check_helpers)

def check_constants():
    constants = {}
    for node in parsed["selected"].body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            constants[node.targets[0].id] = ast.literal_eval(node.value)
    require(constants["EXPECTED_TARGETS"] ==
            [[t["module"],t["source"]["git_blob"],t["audit"]["git_blob"]] for t in M["targets"]],
            "target constants")
    require(constants["EXPECTED_PROVIDERS"] ==
            [[p["module"],p["source"]["git_blob"],p["object"]["sha256"],p["origin"]] for p in M["providers"]],
            "provider constants")
    require(constants["EXPECTED_PENDING_GIT_COPIES"] == [], "copy scope")
    return {"targets": 8, "providers": 66, "new_raw_publication_copies": 0}
check("literal_identity_constants", check_constants)

def check_selected_files():
    for name, pin in I["selected_files"].items():
        require(matches(identity((root / name).read_bytes()), pin), "prepared file " + name)
    return {"selected_files": len(I["selected_files"])}
check("selected_prepared_file_identities", check_selected_files)

def check_provider_union():
    prior = I["original_result"]
    require(len(prior["accepted_providers"]) == 64 and len(prior["modules"]) == 2, "64+2 original set")
    require([p["module"] for p in M["providers"]] ==
            [p["module"] for p in B["providers"]] + [a["module"] for a in prior["modules"]],
            "literal66 sequence")
    for p in M["providers"]:
        rows = prior["accepted_providers"] if p["local_acceptance_kind"] == "inherited" else prior["modules"]
        row = next(x for x in rows if x["module"] == p["module"])
        for kind in ("source","object","trace","audit"):
            if kind in p:
                expected_pin = row[kind]
                declared_pin = p[kind]
                require(declared_pin["bytes"] == expected_pin["bytes"] and
                        declared_pin["sha256"] == expected_pin["sha256"] and
                        ("git_blob" not in declared_pin or
                         declared_pin["git_blob"] == expected_pin.get("git_blob", expected_pin.get("computed_git_blob"))),
                        p["module"] + " " + kind + " receipt")
        if p["local_acceptance_kind"] == "prior_new_module":
            require(all(row[k] == "PASS" for k in ("compile","official_replay","imported_full_audit")),
                    "incomplete provider acceptance")
    return {"inherited": 64, "newly_completed": 2, "providers": 66}
check("exact_original_sixty_four_plus_two", check_provider_union)

def check_provider_metadata():
    for old,p in zip(B["providers"],M["providers"][:64]):
        require(all(p[k] == v for k,v in old.items()), "changed original provider metadata " + p["module"])
    return {"complete_prior_metadata_preserved": 64}
check("all_original_provider_definitions_retained", check_provider_metadata)

def check_raw_providers():
    count = 0
    total = 0
    for p in M["providers"]:
        for kind,relative in p["local_members"].items():
            path = donor / relative
            require(path.is_file() and not path.is_symlink(), "donor member path " + relative)
            raw = path.read_bytes()
            actual = identity(raw)
            require(matches(actual,p[kind]), "raw member identity " + relative)
            require(matches(actual,I["original_checksums"][relative]), "original checksum " + relative)
            if kind == "object":
                require(path.stat().st_mode & 0o222 == 0, "writable donor object " + relative)
            count += 1
            total += len(raw)
    return {"members": count, "authenticated_bytes": total, "copied_raw_bytes": 0}
check("all_raw_provider_members_and_modes", check_raw_providers)

def check_import_closure():
    amap = {p["module"]:p for p in M["providers"]}
    required = set()
    def visit(name):
        if name not in amap or name in required:
            return
        required.add(name)
        for dep in amap[name]["imports"]:
            visit(dep)
    for p in M["providers"]:
        observed = re.findall(r"^import ([^\n]+)$",(donor/p["local_members"]["source"]).read_text(),re.M)
        require(observed == p["imports"], "source imports " + p["module"])
        require(set(observed) <= set(amap)|{"Std"}, "unbound provider import")
    for t in M["targets"]:
        for dep in t["imports"]:
            visit(dep)
    require(M["recursive_required_accepted_modules"] == [p["module"] for p in M["providers"] if p["module"] in required],
            "required recursive closure")
    require(set(M["accepted_extra_custody_only"]) == set(amap)-required, "extra custody")
    return {"required": len(required), "extra_custody": len(amap)-len(required)}
check("raw_imports_and_recursive_closure", check_import_closure)

def check_original_receipts():
    actual = json.loads((donor/"RESULT.json").read_text())
    stages = json.loads((donor/"STAGES.json").read_text())
    require(actual == I["original_result"], "whole original result")
    require(stages == I["original_stages"], "whole original stages")
    require(matches(identity((donor/"RESULT.json").read_bytes()),M["prior_run"]["exact_result_file"]), "result identity")
    require(matches(identity((donor/"STAGES.json").read_bytes()),M["local_execution"]["receipt_pins"]["STAGES.json"]), "stage identity")
    require(stages == M["prior_run"]["original_all_stage_receipts"], "literal complete stage list")
    require([s for s in stages if s["target_stage"]] == actual["native_stages"], "native stage subset")
    require(len(stages) == 7 and len(actual["native_stages"]) == 5, "original counts")
    require([s["returncode"] for s in actual["native_stages"]] == [0,0,0,0,1], "original success/failure sequence")
    for s in stages:
        require(matches(identity((donor/"logs"/(s["stage"]+".log")).read_bytes()),s["log"]), "stage log " + s["stage"])
    return {"all_stages": 7, "successful_native": 4, "failed_native": 1}
check("exact_original_receipts_and_all_outputs", check_original_receipts)

def check_g14_provenance():
    prior = I["original_result"]
    g14,lower = prior["modules"]
    p = g14["stage_provenance"]
    require(p["mode"] == "AUDIT_ONLY_SAME_OBJECT" and p["completed_stage_repeats"] == 0, "G14 provenance mode")
    require(p["compile"] == M["prior_run"]["g14_original_compile"] and
            p["official_replay"] == M["prior_run"]["g14_original_replay"] and
            p["prior_result"] == M["prior_run"]["g14_original_result"], "G14 original completed stages")
    require(p["imported_full_audit"] == prior["native_stages"][0], "new G14 audit")
    require(lower["stage_provenance"]["stages"] == prior["native_stages"][1:4], "LowerFive triplet")
    require(g14["object"]["git_blob"] == "690012b1502484c6ff2a20dd0342bd58c9242511", "same G14 object")
    return {"G14_original_stages": 2, "new_audit": 1, "LowerFive_gates": 3, "repeats": 0}
check("mixed_run_G14_and_LowerFive_provenance", check_g14_provenance)

def check_cache():
    expected = {}
    required = [(M["prior_failure"]["repair_record"],"explicit-selected-repair")]
    required += [(x["pin"],x["label"]) for x in M["setup_failure_403"]["files"]]
    for t in M["targets"]:
        leaf = t["module"].split(".")[-1]
        required += [(t["source"],leaf+"-source"),(t["audit"],leaf+"-audit")]
    for pin,label in required:
        row = expected.setdefault(pin["git_blob"],dict(bytes=pin["bytes"],git_blob=pin["git_blob"],
              sha256=pin["sha256"],filename=pin["git_blob"]+".utf8",labels=[]))
        row["labels"].append(label)
    require(I["cache_index"] == {"schema":"p196.pinned-utf8-blob-cache.v1",
            "entries":sorted(expected.values(),key=lambda r:r["git_blob"])}, "literal cache index")
    require(len(expected) == 20, "cache size")
    require({p.name for p in (root/"blob-cache").iterdir()} == {r["filename"] for r in expected.values()}, "cache roster")
    for key,row in expected.items():
        raw=(root/"blob-cache"/row["filename"]).read_bytes()
        require(matches(identity(raw),row), "cache identity " + key)
        require(raw.decode() == I["cache_bodies"][key], "cache exact body " + key)
    return {"files": 20, "labels": sum(len(x["labels"]) for x in expected.values())}
check("all_twenty_cache_files_and_labels", check_cache)

def check_target_order():
    require([t["module"] for t in M["targets"]] == [t["module"] for t in B["targets"][2:]], "target order")
    available = {p["module"] for p in M["providers"]}
    count=0
    for i,t in enumerate(M["targets"]):
        old=B["targets"][i+2]
        require(t["audit"] == old["audit"] and t["axiom_endpoints"] == old["axiom_endpoints"], "audit or endpoint changed")
        if i:
            require(t["source"] == old["source"], "later source changed")
        source=I["cache_bodies"][t["source"]["git_blob"]]
        audit=I["cache_bodies"][t["audit"]["git_blob"]]
        require(re.findall(r"^import ([^\n]+)$",source,re.M) == t["imports"], "target import list")
        require(set(t["imports"]) <= available, "target dependency order")
        require(re.findall(r"^import ([^\n]+)$",audit,re.M) == [t["module"]], "full audit import")
        require(re.findall(r"^#print axioms (.+)$",source,re.M) == t["axiom_endpoints"], "source endpoints")
        require(re.findall(r"^#print axioms (.+)$",audit,re.M) == t["axiom_endpoints"], "full audit endpoints")
        available.add(t["module"])
        count+=len(t["axiom_endpoints"])
    require(count == 10, "endpoint total")
    return {"modules":8,"endpoints":count,"unchanged_later_sources":7,"unchanged_complete_audits":8}
check("exact_target_order_bodies_imports_and_endpoints", check_target_order)

def check_source_repair():
    selected=I["cache_bodies"][M["targets"][0]["source"]["git_blob"]]
    original=I["old_failed_source"]
    patch=M["selected_source_repair"]
    require(original.count(patch["before"])==1 and
            selected==original.replace(patch["before"],patch["after"],1), "exact source repair")
    def headers(s):
        rows={}
        for mat in re.finditer(r"^theorem ([A-Za-z0-9_']+)",s,re.M):
            end=s.index(":= by",mat.end())
            rows[mat.group(1)]=s[mat.start():end]
        return rows
    require(headers(original)==headers(selected) and len(headers(selected))==2,"complete public headers")
    require(len(selected.encode())-len(original.encode())==36,"exact36-byte repair")
    require(I["repair_peer"]["checks"]==dict(unique_patch=True,exact_inverse_delta=True,public_types_literal_equal=True,same_audit=True),"Root focused peer")
    return {"full_public_types":2,"source_byte_delta":36,"audit_changed":False}
check("only_reviewed_typed_alias_source_repair", check_source_repair)

def check_gate_sequence():
    expected=[t["module"].split(".")[-1]+"-"+s for t in M["targets"]
              for s in ("compile","official-replay","imported-audit")]
    require(M["remaining_native_stage_sequence"]==expected and len(expected)==24,"stage list")
    require(all(t["native_mode"]=="COMPILE_REPLAY_AUDIT" for t in M["targets"]),"normal target modes")
    require(not ({p["module"] for p in M["providers"]}&{t["module"] for t in M["targets"]}),"accepted target replay")
    require('stage != M["remaining_native_stage_sequence"][index]' in runner,"exact ordered guard")
    require('if object_path.exists() or object_path.is_symlink():' in runner,"new object guard")
    return {"compile":8,"replay":8,"audit":8,"accepted_repeats":0}
check("exact_twenty_four_gate_guard", check_gate_sequence)

def check_native_body():
    base_start=baseline.index('                compile_log = command(leaf + "-compile",')
    base_end=baseline.index('            unchanged()\n            audit_log = command',base_start)
    branch=baseline[base_start:base_end]
    dedented="".join(line[4:] if line.startswith("    ") else line for line in branch.splitlines(keepends=True))
    start=runner.index('            compile_log = command(leaf + "-compile",')
    end=runner.index('            unchanged()\n            audit_log = command',start)
    require(runner[start:end]==dedented,"normal compile/replay body")
    suffix_start='            unchanged()\n            audit_log = command'
    suffix_end='            row["stage_provenance"]'
    require(baseline[baseline.index(suffix_start):baseline.index(suffix_end)]==
            runner[runner.index(suffix_start):runner.index(suffix_end)],"complete audit acceptance body")
    require(baseline[baseline.index('    except BaseException as error:\n        result["status"]'):]==
            runner[runner.index('    except BaseException as error:\n        result["status"]'):],"failure and finally")
    return {"normal_compile_replay_literal_after_dedent":True,"full_audit_body_literal":True,"failure_finally_literal":True}
check("unchanged_native_gates_and_failure_preservation", check_native_body)

def check_runtime():
    require(M["limits"]==B["limits"] and M["allowed_axioms"]==B["allowed_axioms"],"runtime gates")
    require(M["runtime_pins"]==B["runtime_pins"] and M["checker"]==B["checker"],"binary identities")
    require(M["local_execution"]["lean_root"]==B["local_execution"]["lean_root"] and
            M["local_execution"]["checker_executable"]==B["local_execution"]["checker_executable"],"runtime path")
    require('activation["runner"]' in runner and 'activation["manifest"]' in runner and
            'activation["target_modules"]' in runner and 'activation["prior_result_git_blob"]' in runner,"Root activation binding")
    return {"limits":M["limits"],"same_runtime_and_checker":True,"Root_activation_required":True}
check("same_runtime_limits_axioms_and_activation", check_runtime)

def check_evidence_references():
    expected=sorted(p for p in I["original_checksums"] if not p.endswith(".olean"))
    require(expected==M["local_execution"]["evidence_reference_members"],"reference roster")
    for p in expected:
        require(matches(identity((donor/p).read_bytes()),I["original_checksums"][p]),"evidence member "+p)
    for p in M["original_evidence_files"]:
        require(matches(identity((donor/p).read_bytes()),M["local_execution"]["receipt_pins"][p]),"primary receipt "+p)
    require('destination.symlink_to(source.resolve(strict=True))' in runner and
            'reference_existing(path, destination, pin,' in runner,"reference-only restoration")
    require("shutil.copyfile(" not in runner,"unexpected raw copying")
    return {"retained_evidence_members":len(expected),"raw_provider_copy_bytes":0,"native_operations":0}
check("all_exact_evidence_and_zero_copy_routing", check_evidence_references)

def check_object_set():
    expected={p["local_members"]["object"] for p in M["providers"]}
    actual={str(p.relative_to(donor)) for p in (donor/"objects/lib/lean/P196").rglob("*.olean")}
    require(actual==expected and len(actual)==66,"complete donor object set")
    require(M["targets"][0]["module"] not in {p["module"] for p in M["providers"]},"failed proof admission")
    return {"accepted_objects":66,"failed_target_admitted":False}
check("no_failed_object_admission", check_object_set)

def check_custody():
    prior=I["original_result"]
    pending=json.loads((donor/M["accepted_object_custody"]["manifest_path"]).read_text())
    require(pending["objects"]==prior["artifact_only_pending_git_objects"] and len(pending["objects"])==8,"artifact-only records")
    require(json.loads((donor/M["accepted_object_custody"]["receipt_path"]).read_text())==
            prior["artifact_only_pending_git_manifest"],"artifact-only manifest receipt")
    require(matches(identity((donor/"DURABLE_OBJECTS.json").read_bytes()),prior["durable_manifest"]),"published custody manifest")
    for row in pending["objects"]:
        pin=row["object"]
        require("git_blob" not in pin and pin["published_to_git"] is False and "computed_git_blob" in pin,"artifact qualification")
        require(matches(identity((donor/pin["artifact_path"]).read_bytes()),pin),"artifact raw identity")
    return {"original_artifact_only_objects":8,"published_custody_objects":len(prior["durable_objects"]),"new_publication_claims":0}
check("unchanged_publication_and_artifact_only_custody", check_custody)

result={"schema":"p196.local-eight-fifteen-first-comparison.v1",
        "status":"PASS" if all(c["pass"] for c in checks) else "FAILED",
        "checks":checks,"passed":sum(c["pass"] for c in checks),"total":len(checks),
        "controller_imports":0,"controller_executions":0,"Lean_or_checker_invocations":0,
        "accepted_provider_rebuilds":0,"accepted_provider_replays":0,
        "new_raw_provider_copies":0,"history":"This is the first complete comparison of the frozen candidate."}
(root/"FirstComparison.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps({"status":result["status"],"passed":result["passed"],"total":result["total"],
                  "failed":[c for c in checks if not c["pass"]]},indent=2))
sys.exit(0 if result["status"]=="PASS" else 1)
