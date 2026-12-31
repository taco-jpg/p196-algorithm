"""Exact standalone D790 intake over the unchanged original124 provider context."""
import copy
import importlib.util
import json
import re

NAME="BFiveNineTenFifteenFourSixth"
MODULE="P196.Direct196Overflow."+NAME
OLD_MODULE="P196.Direct196Overflow.BThreeZeroEighteenSixTenReturn"
SOURCE="d7906c60f590e3eb9247b76359cfa139627065ed"
FIXED={
 "source":SOURCE,"audit":"f21d5392eb9041492383341c9abfed14c792c039",
 "imported_axiom":"239296db3951b3adbe01440302dfe2b40331337f",
 "selected_plan":"7269f8d7ef32e6bfac6244537064859d392187e1",
 "selected_target":"e7f05fd359c6b3af4c7ee966d4f5e7c416b948f2",
 "peer_map":"335bb0bf1b94f525e85cdab264996c7c9914fd35",
 "custody_helper":"5ada0e48be9129a3c702118bedc9dbced21faf18",
 "actual_restoration":"73e6eabb67bff57879413356d989a5e61ab34abf",
 "restoration_view":"5c2814e530e352209045743d2c0123e4b32ac3f7",
 "fresh_runtime":"53f8818e5ec46e1712cc0cbe0d886e1dd9fdb3f2",
 "original_runtime":"7196ab0afaf8c671e6e473f97fb0917bc4b8e7cf"}
ENDPOINTS=[
 "Direct196Overflow."+NAME+".actual_two_nine_fifteen_seven_small_impossible",
 "Direct196Overflow."+NAME+".actual_five_nine_ten_fifteen_four_small_sixth_impossible"]
REVIEW_SCOPE=("Existing complete distinct Root source/API peer365/0+12 binds exact standalone d790 source and "
 "unchanged full2/imported2 audits. No pending neutral/history supplier is imported; whole124 provider "
 "records equal the restored original context.")

def exact_plan(plan,old,raw,need,pin):
    need(plan["accepted_provider_count"]==124 and plan["pending_provider_count"]==0 and
         plan["target_count"]==1 and plan["node_count"]==125 and plan["project_import_edges"]==193 and
         not plan["pending_providers"] and plan["providers"]==old["providers"],"Changed exact124 scope")
    graph={(MODULE if m==OLD_MODULE else m):
           [(MODULE if d==OLD_MODULE else d) for d in ds] for m,ds in old["graph"].items()}
    order=[MODULE if m==OLD_MODULE else m for m in old["topological_order"]]
    need(plan["graph"]==graph and plan["topological_order"]==order and
         plan["standard_roots"]==old["standard_roots"],"Changed minimal125/193 graph")
    need(len(plan["targets"])==1,"Wrong target count")
    t=plan["targets"][0]
    need(t["module"]==MODULE and t["source"]==pin(raw["source"]) and
         t["audit"]==pin(raw["audit"]) and t["imported_audit"]==pin(raw["imported_axiom"]) and
         t["imports"]==["Lean","P196.Direct196Overflow.BTenEighteenZeroNineReturn"] and
         t["full_theorem_count"]==2 and t["predicate_bodies"]==0 and
         t["theorem_endpoints"]==ENDPOINTS and t["definition_endpoints"]==[] and
         t["status"]=="SOURCE_ONLY_UNCOMPILED" and t["object"] is None,"Changed exact target plan")

def descriptor(original,raw,need,pin):
    spec=copy.deepcopy(original)
    spec["module"]=MODULE
    spec["source_path"]=spec["source_relative_path"]="P196/Direct196Overflow/"+NAME+".lean"
    spec["source_archive_path"]="source/"+spec["source_path"]+".txt"
    spec["object_relative_path"]="P196/Direct196Overflow/"+NAME+".olean"
    for kind,suffix in (("audit","FullAudit"),("imported_axiom","ImportedAxioms")):
        spec[kind+"_path"]=spec[kind+"_relative_path"]="audits/"+NAME+suffix+".lean"
        spec[kind+"_archive_path"]="source/"+spec[kind+"_path"]+".txt"
    for kind in ("source","audit","imported_axiom"):
        b=raw[kind];p=pin(b);text=b.decode("utf-8")
        spec[kind+"_pin"]=[p["bytes"],p["sha256"]];spec[kind+"_git_sha1"]=p["git_blob"]
        commands=[line for line in text.splitlines() if line.lstrip().startswith("#")]
        expected=[] if kind=="source" else ["#print axioms "+name for name in ENDPOINTS]
        need(commands==expected,"Changed exact query command inventory")
        spec[kind+"_commands"]=commands
        spec[kind+"_queries"]=[] if kind=="source" else [["axioms",name] for name in ENDPOINTS]
        imports=re.findall(r"(?m)^import\s+([A-Za-z0-9_.]+)\s*$",text)
        need(imports==(["Lean","P196.Direct196Overflow.BTenEighteenZeroNineReturn"]
                       if kind=="source" else [MODULE]),"Changed exact direct imports")
        spec[kind+"_imports"]=imports
    spec["literal_declarations"]=spec["public_theorem_declarations"]=2
    spec["predicate_declarations"]=0
    spec["source_plan_git_sha1"]=pin(raw["selected_plan"])["git_blob"]
    spec["source_review_blob"]="8272609b4b99e027ebac60e33b2b1bb421b1e6c4"
    spec["source_review_packet"]=FIXED["peer_map"];spec["source_review_scope"]=REVIEW_SCOPE
    return spec

def select(C,ROOT,P,original_spec,need,pin,exact,safe,read,consumption):
    files=C["source_repair"]["files"];raw={}
    for k,d in files.items():
        p=safe(ROOT,d["path"]);exact(p,d["pin"]);raw[k]=p.read_bytes()
    need(set(FIXED)<=set(files) and all(files[k]["pin"]["git_blob"]==g for k,g in FIXED.items()),
         "Changed fixed D790 authority")
    need(original_spec["module"]==OLD_MODULE and
         original_spec["source_git_sha1"]=="3c9a58a9b06971dcd8228fa4a5c798704f44dbde",
         "Changed original driver descriptor")
    oldpath=P/"SELECTED124_DEPENDENCY_PLAN.json"
    need(pin(oldpath.read_bytes())["git_blob"]=="de258fb05abeecd5608e2c2df6cd63188d9e1875",
         "Changed original provider plan")
    exact_plan(json.loads(raw["selected_plan"]),read(oldpath),raw,need,pin)
    pm=json.loads(raw["peer_map"])
    need(pm["status"]=="DISTINCT_SOURCE_API_REVIEW_CLOSED_UNCOMPILED" and
         (pm["passed"],pm["failed"],pm["assessment_count"])==(365,0,12) and
         pm["selected"]=={"source":FIXED["source"],"full":FIXED["audit"],
                         "imported":FIXED["imported_axiom"],"plan":FIXED["selected_plan"]},
         "No exact distinct D790 source peer")
    need({r["path"] for r in pm["files"]}==
         {"EXPECTATIONS.json","PEER_CHECKER.js","ACTUAL.json","REPORT.json","README.md",
          "AUTHOR_INPUTS.json","OLD124_PLAN.json"},"Incomplete D790 source peer")
    for r in pm["files"]:
        key="peer_"+r["path"];p={k:r[k] for k in ("bytes","sha256","git_blob")}
        need(key in raw and pin(raw[key])==p and files[key]["pin"]==p,"Peer payload changed")
    report=json.loads(raw["peer_REPORT.json"])
    need(report["reviewer"]=="Root972" and report["author"]=="retained169_scope_check" and
         report["status"]==pm["status"] and report["selected"]==pm["selected"] and
         (report["passed"],report["failed"],len(report["assessments"]))==(365,0,12) and
         all(x["status"]=="NO_SOURCE_FINDING" for x in report["assessments"]),
         "Distinct source review scope differs")
    spec=descriptor(original_spec,raw,need,pin)
    need(json.loads(raw["selected_target"])==spec,"Target descriptor exceeds explicit independent selection")
    helper=safe(ROOT,files["custody_helper"]["path"])
    S=importlib.util.spec_from_file_location("original_fresh_custody_helpers",helper)
    H=importlib.util.module_from_spec(S);S.loader.exec_module(H)
    R=json.loads(raw["actual_restoration"]);V=json.loads(raw["restoration_view"])
    need(V==H.restoration_view(R,pin(raw["actual_restoration"]),need),"Restoration view changed")
    D=C["targets"]["d790"]
    need(D["provider_cache"]==R["destination"] and
         D["restoration"]["path"]==str(safe(ROOT,files["restoration_view"]["path"])) and
         D["restoration"]["pin"]==pin(raw["restoration_view"]) and
         R["input_manifest"]==pin((P/"CLOSED_ACCEPTED_OBJECT_MANIFEST.json").read_bytes()),
         "Changed exact provider cache join")
    oldrt=json.loads(raw["original_runtime"]);rt=json.loads(raw["fresh_runtime"])
    H.runtime_metadata(oldrt,rt,need)
    need(C["runtime_readiness"]["pin"]==pin(raw["fresh_runtime"]) and
         C["toolchain"]==rt["toolchain"] and C["checker_root"]==rt["checker_root"],
         "Changed actual runtime selection")
    return spec
