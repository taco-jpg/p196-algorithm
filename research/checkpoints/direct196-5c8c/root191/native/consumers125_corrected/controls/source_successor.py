"""Exact source/API intake of two independently reviewed consumers of local F894."""
import copy
import importlib.util
import json
import re

OLD_MODULE="P196.Direct196Overflow.BThreeZeroEighteenSixTenReturn"
PARENT="P196.Direct196Overflow.BFiveNineTenFifteenFourSixth"
PROVIDER="7fb8acf71309a8896c369c599b4617529e292a73"
CASES={
  "646137": {
    "module": "P196.Direct196Overflow.BTwoFourteenFourteenSeventeenFourSixth",
    "source": "646137d668645465989a23a11863737669216e09",
    "audit": "f72fb504499b659f913ce3c7b8290f9da287108c",
    "imported_axiom": "b1d46e59aea0ff9c27cffc85250b56c5e2c62913",
    "original_plan": "1cdb02590e95ab3f27085d15175702e2a22b5a53",
    "selected_plan": "2c64dcffaed0979a0f967607e1c488fa05cee94f",
    "peer_map": "bc493f0706046d24ff25d292992dfe375795a652",
    "peer_report": "3287c94c458b596fc2e94d796ff1812644ca12d4",
    "endpoints": [
      "Direct196Overflow.BTwoFourteenFourteenSeventeenFourSixth.actual_two_fourteen_fourteen_seventeen_four_small_sixth_impossible"
    ],
    "queries": 1
  },
  "41e334": {
    "module": "P196.Direct196Overflow.BFiveFourteenTenFiveFourSixth",
    "source": "41e3348add1a9bfc76ee81b444dab6dc41980c83",
    "audit": "6d49104149dcd8d4bb66d791620c1c3dbd822063",
    "imported_axiom": "c4f4e77117e7858c8b633fc8442f3785348ee116",
    "original_plan": "fdf72b44675ea453b867ab4c3ae2498c005ede0e",
    "selected_plan": "44757c7d2c5a0902c23a8a43bc7287d9067175ee",
    "peer_map": "badb37d32925e8adf0e356a01d5fadc7b23e04cd",
    "peer_report": "bb53634edfdd412ba0d3e092b599a063147b3569",
    "endpoints": [
      "Direct196Overflow.BFiveFourteenTenFiveFourSixth.actual_two_seventeen_four_twelve_eleven_impossible",
      "Direct196Overflow.BFiveFourteenTenFiveFourSixth.actual_five_fourteen_ten_five_four_sixth_le_ten"
    ],
    "queries": 2
  }
}
COMMON={
 "custody_helper":"5ada0e48be9129a3c702118bedc9dbced21faf18",
 "actual_restoration":"73e6eabb67bff57879413356d989a5e61ab34abf",
 "restoration_view":"5c2814e530e352209045743d2c0123e4b32ac3f7",
 "fresh_runtime":"53f8818e5ec46e1712cc0cbe0d886e1dd9fdb3f2",
 "original_runtime":"7196ab0afaf8c671e6e473f97fb0917bc4b8e7cf",
 "provider_row":PROVIDER}
REVIEW_SCOPES={
 "646137":"Exact unchanged source646137/full1/imported1 and its original pending plan retain distinct source/API peer490/0+12. Only the already verified local F894 provider authority is resolved; no mathematical re-review or supplier execution.",
 "41e334":"Exact unchanged source41e334/full2/imported2 and its original pending plan retain Root's complete three-source peer1093/0+12, specifically this348/0 component. Other two sources are not selected. Only local F894 authority is resolved."}

def selection(C,need):
    ident=C["source_repair"]["target_id"]
    need(ident in CASES and set(C["targets"])=={ident},"Unselected singleton consumer")
    return ident,CASES[ident]

def exact_plan(ident,F,base,raw,need,pin):
    old=json.loads(raw["original_plan"]);new=json.loads(raw["selected_plan"])
    provider=json.loads(raw["provider_row"]);t=old["targets"][0]
    need(len(base["providers"])==len(old["providers"])==124 and old["providers"]==base["providers"],
         "Changed original124 provider records")
    need(provider["module"]==PARENT and provider["status"]=="LOCAL_FOUR_GATE_VERIFIED" and
         old["pending_providers"]=={PARENT:provider["original_frozen_record"]},
         "Changed exact previously pending supplier")
    need(new["providers"]==dict(old["providers"],**{PARENT:provider}) and new["pending_providers"]=={},
         "Only whole verified F894 may be added")
    need(new["targets"]==old["targets"] and len(new["targets"])==1 and
         new["graph"]==old["graph"] and new["topological_order"]==old["topological_order"] and
         new["standard_roots"]==old["standard_roots"]==base["standard_roots"],
         "Changed source target or minimal dependency graph")
    need(new["original_source_plan"]==pin(raw["original_plan"]) and
         new["authority_resolution"]["whole_selected_provider"]==pin(raw["provider_row"]),
         "Missing explicit original-to-effective authority join")
    need(new["accepted_provider_count"]==125 and new["historical_provider_count"]==124 and
         new["local_four_gate_provider_count"]==1 and new["pending_provider_count"]==0 and
         new["target_count"]==1 and new["node_count"]==126 and new["project_import_edges"]==194,
         "Changed qualified minimal125 context")
    graph=new["graph"];order=new["topological_order"]
    need(len(order)==len(set(order))==126 and set(graph)==set(order)==set(new["providers"])|{F["module"]},
         "Graph node mismatch")
    pos={m:i for i,m in enumerate(order)}
    need(sum(d in graph for ds in graph.values() for d in ds)==194 and
         all(d in new["standard_roots"] or d in pos and pos[d]<pos[m]
             for m,ds in graph.items() for d in ds),"Graph imports or topological order differ")
    for m,r in new["providers"].items():
        need(graph[m]==r["imports"],"Provider graph differs from whole selected record")
    need(graph[F["module"]]==(["Lean",PARENT] if ident=="646137" else [PARENT]) and t["module"]==F["module"] and
         t["source"]==pin(raw["source"]) and t["audit"]==pin(raw["audit"]) and
         t["imported_audit"]==pin(raw["imported_axiom"]) and t["imports"]==["Lean",PARENT] and
         t["full_theorem_count"]==F["queries"] and t["predicate_bodies"]==0 and
         t["theorem_endpoints"]==F["endpoints"] and t["definition_endpoints"]==[] and
         t["status"]=="SOURCE_ONLY_UNCOMPILED" and t["object"] is None,
         "Changed exact source/type/audit selection")
    return t

def descriptor(ident,F,original,raw,need,pin):
    spec=copy.deepcopy(original);name=F["module"].split(".")[-1]
    spec["module"]=F["module"]
    spec["source_path"]=spec["source_relative_path"]="P196/Direct196Overflow/"+name+".lean"
    spec["source_archive_path"]="source/"+spec["source_path"]+".txt"
    spec["object_relative_path"]="P196/Direct196Overflow/"+name+".olean"
    for kind,suffix in (("audit","FullAudit"),("imported_axiom","ImportedAxioms")):
        spec[kind+"_path"]=spec[kind+"_relative_path"]="audits/"+name+suffix+".lean"
        spec[kind+"_archive_path"]="source/"+spec[kind+"_path"]+".txt"
    for kind in ("source","audit","imported_axiom"):
        b=raw[kind];p=pin(b);text=b.decode("utf-8")
        spec[kind+"_pin"]=[p["bytes"],p["sha256"]];spec[kind+"_git_sha1"]=p["git_blob"]
        commands=[line for line in text.splitlines() if line.lstrip().startswith("#")]
        expected=[] if kind=="source" else ["#print axioms "+name for name in F["endpoints"]]
        need(commands==expected,"Changed exact query command inventory")
        spec[kind+"_commands"]=commands
        spec[kind+"_queries"]=[] if kind=="source" else [["axioms",name] for name in F["endpoints"]]
        imports=re.findall(r"(?m)^import\s+([A-Za-z0-9_.]+)\s*$",text)
        need(imports==(["Lean",PARENT] if kind=="source" else [F["module"]]),
             "Changed exact direct imports")
        spec[kind+"_imports"]=imports
    spec["literal_declarations"]=spec["public_theorem_declarations"]=F["queries"]
    spec["predicate_declarations"]=0
    spec["source_plan_git_sha1"]=F["selected_plan"]
    spec["source_review_blob"]=F["peer_report"];spec["source_review_packet"]=F["peer_map"]
    spec["source_review_scope"]=REVIEW_SCOPES[ident]
    spec["provider_scope"]={"accepted":125,"historical_accepted":124,"local_four_gate_verified":1,
        "pending":0,"targets":1,"nodes":126,"provider_project_edges":193,"total_project_edges":194,
        "standard_runtime_roots":["Lean","Std"],"provider_execution_permitted":False,
        "canonical_pool_admission":False}
    return spec

def source_peer(ident,F,raw,need,pin):
    pm=json.loads(raw["peer_map"]);report=json.loads(raw["peer_REPORT.json"])
    paths=pm["paths"] if ident=="646137" else pm["files"]
    need(len(paths)==(7 if ident=="646137" else 5) and
         len({r["path"] for r in paths})==len(paths),"Incomplete exact source-peer package")
    for r in paths:
        key="peer_"+r["path"];p={k:r[k] for k in ("bytes","sha256","git_blob")}
        need(key in raw and pin(raw[key])==p,"Changed existing whole source-peer payload")
    need(pin(raw["peer_REPORT.json"])["git_blob"]==F["peer_report"],
         "Wrong original distinct source-peer report")
    if ident=="646137":
        need(pm["status"]==report["status"]=="PASS_SOURCE_API_PEER_NO_FINDING_SOURCE_ONLY_UNCOMPILED" and
             pm["selected_source"]==F["source"] and
             (report["passed"],report["failed"],report["substantive_assessments"])==(490,0,12) and
             report["findings"]==[] and pm["stage_query_counts"]==[0,0,1,1],
             "Wrong exact646137 source peer")
        for key,kind in (("source","source"),("full","audit"),("imported","imported_axiom"),("plan","original_plan")):
            need(report["selected"][key]==pin(raw[kind]),"Exact646137 source-peer selection differs")
        need(pm["authorship_correction"]["source_audit_plan_checker_actual_unchanged"] is True and
             pm["authorship_correction"]["checks_reexecuted"] is False,
             "Original attribution correction qualification missing")
    else:
        need(pm["status"]==report["status"]=="DISTINCT_STATIC_SOURCE_API_PEER_CLOSED_UNCOMPILED" and
             (report["passed"],report["failed"],report["assessment_count"])==(1093,0,12),
             "Wrong exact41e334 whole source-peer report")
        selected=[r for r in report["components"] if r["id"]=="terminal5141054"]
        need(len(selected)==1 and selected[0]["source"]==pin(raw["source"]) and
             (selected[0]["passed"],selected[0]["failed"])==(348,0),
             "Wrong exact41e334 component")
    need(report["native_actions"]==0,"Source peer is not original execution evidence")

def select(C,ROOT,P,original_spec,need,pin,exact,safe,read,consumption):
    ident,F=selection(C,need);files=C["source_repair"]["files"];raw={}
    for k,d in files.items():
        p=safe(ROOT,d["path"]);exact(p,d["pin"]);raw[k]=p.read_bytes()
    fixed=dict(COMMON,**{k:F[k] for k in ("source","audit","imported_axiom","original_plan","selected_plan","peer_map")})
    need(set(fixed)<=set(files) and all(files[k]["pin"]["git_blob"]==v for k,v in fixed.items()),
         "Changed exact consumer inputs")
    need(original_spec["module"]==OLD_MODULE and
         original_spec["source_git_sha1"]=="3c9a58a9b06971dcd8228fa4a5c798704f44dbde",
         "Changed original driver descriptor")
    oldpath=P/"SELECTED124_DEPENDENCY_PLAN.json"
    need(pin(oldpath.read_bytes())["git_blob"]=="de258fb05abeecd5608e2c2df6cd63188d9e1875",
         "Changed original provider plan")
    exact_plan(ident,F,read(oldpath),raw,need,pin);source_peer(ident,F,raw,need,pin)
    spec=descriptor(ident,F,original_spec,raw,need,pin)
    need(json.loads(raw["selected_target"])==spec,"Descriptor exceeds exact independent selection")
    helper=safe(ROOT,files["custody_helper"]["path"])
    S=importlib.util.spec_from_file_location("original_fresh_custody_helpers",helper)
    H=importlib.util.module_from_spec(S);S.loader.exec_module(H)
    R=json.loads(raw["actual_restoration"]);V=json.loads(raw["restoration_view"])
    need(V==H.restoration_view(R,pin(raw["actual_restoration"]),need),"Original124 restoration view changed")
    D=C["targets"][ident]
    need(D["provider_cache"]==R["destination"] and
         D["restoration"]["path"]==str(safe(ROOT,files["restoration_view"]["path"])) and
         D["restoration"]["pin"]==pin(raw["restoration_view"]) and
         R["input_manifest"]==pin((P/"CLOSED_ACCEPTED_OBJECT_MANIFEST.json").read_bytes()),
         "Changed original124 copy provenance")
    oldrt=json.loads(raw["original_runtime"]);rt=json.loads(raw["fresh_runtime"])
    H.runtime_metadata(oldrt,rt,need)
    need(C["runtime_readiness"]["pin"]==pin(raw["fresh_runtime"]) and
         C["toolchain"]==rt["toolchain"] and C["checker_root"]==rt["checker_root"],
         "Changed actual runtime selection")
    return spec
