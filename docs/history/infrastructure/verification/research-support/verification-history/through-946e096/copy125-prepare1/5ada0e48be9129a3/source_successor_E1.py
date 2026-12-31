"""E1 proof successor and exact fresh-host custody joins; no native execution."""
import copy
import importlib.util
import json

ORIGINAL_V2 = "5a810e0f284330b9b08299990785dd83349735ea"
SELECTED = "e1b0000cbe677da2b3cf47d6563ce20d5a7b899b"
FIXED = {
 "source": SELECTED,
 "delta": "ee95208c2dc554f354d36defefc24164c65e9415",
 "peer_map": "f9d71f9eada80e73e447b4a25dc56caa211ae5ff",
 "original_v2_log": "476fa0d6c4821871da9d08e2ea1ca4168575417c",
 "historical_config": "6474634905c4e5c49128468fe14535571c4880f2",
 "historical_helper": "c04c7520cc01fe9894b8e577e8c44d75e55f4e52",
 "actual_restoration": "73e6eabb67bff57879413356d989a5e61ab34abf",
 "fresh_runtime": "53f8818e5ec46e1712cc0cbe0d886e1dd9fdb3f2",
 "original_runtime": "7196ab0afaf8c671e6e473f97fb0917bc4b8e7cf",
 "runtime_join": "f27104a4316d24c850ee5b221bbbb2f324facb0d"}
V2_CUSTODY = ("Exact compile log independently preserved; exit1 and later-three NOT_RUN are Root-reported. "
              "Full original v2 outcome and source-entry bytes are unavailable on the fresh host and are not reconstructed.")
PLAN_SCOPE = ("Only the target source pin changes through the exact reversible one-proof successor. "
              "All 124 provider rows, imports, graph, historical source repairs, audits and query contracts remain literal.")
VIEW_SCOPE = ("This is a newly computed compatibility view of the actual fresh-host copy-only receipt. "
              "It is not an original historical receipt and gives no new proof credit.")

def apply_delta(original, selected, delta, need, pin):
    need(pin(original)==delta["original"] and pin(selected)==delta["successor"],"E1 source identity differs")
    need(len(delta["edits"])==1,"E1 must have exactly one proof-block edit")
    text=original.decode("utf-8")
    for e in delta["edits"]:
        need(set(e)=={"before","after"} and text.count(e["before"])==1,"Nonunique E1 forward edit")
        text=text.replace(e["before"],e["after"],1)
    need(text.encode("utf-8")==selected,"E1 forward mismatch")
    for e in reversed(delta["edits"]):
        need(text.count(e["after"])==1,"Nonunique E1 inverse edit")
        text=text.replace(e["after"],e["before"],1)
    need(text.encode("utf-8")==original,"E1 inverse mismatch")

def restoration_view(actual, original_pin, need):
    need(actual["schema"]=="p196.fresh-host.exact124-copy-only-restoration.v1" and
         actual["status"]=="PASS_EXACT_SOURCE_OBJECT_CUSTODY_NO_NATIVE" and
         actual["provider_count"]==actual["complete_pairs"]==len(actual["records"])==124,
         "Incomplete fresh provider restoration")
    need(all(actual[k]==0 for k in ("provider_compilations","provider_replays",
                                   "target_invocations","canonical_admissions")),"Fresh restoration has native credit")
    need(len({r["module"] for r in actual["records"]})==124,"Duplicate restoration module")
    rows=[]
    for r in actual["records"]:
        files={}
        for kind in ("source","object"):
            v=r[kind]
            need(v["original_pin"]==v["actual_pin"] and v["action"]=="ORIGINAL_BYTES_COPIED",
                 "Provider bytes were substituted")
            files[kind]={"status":"EXACT_WHOLE_READBACK","pin":v["actual_pin"],
                         "destination":v["destination"],"original_archive":v["archive"],
                         "original_member":v["member"]}
        rows.append({"module":r["module"],"complete":True,"files":files})
    return {"schema":"p196.fresh-host.restoration-compatibility-view.v1",
            "status":"DERIVED_EXACT_COPY_ONLY_VIEW_NOT_ORIGINAL_RECEIPT",
            "actual_restoration":original_pin,"required":124,"complete":124,
            "destination":actual["destination"],"native_actions":0,"provider_builds":0,
            "provider_replays":0,"rows":rows,"qualification":VIEW_SCOPE}

def runtime_metadata(original, fresh, need):
    fixed=("schema","status","expected_standard_inputs","runtime_identity_inputs",
           "official_checker_revision","failures","lean_invocations","checker_invocations",
           "provider_builds","provider_replays")
    need(all(original[k]==fresh[k] for k in fixed) and not fresh["failures"],
         "Runtime status or original contract differs")
    need(len(original["records"])==len(fresh["records"])==1476 and
         len(original["official_checker_source_records"])==
         len(fresh["official_checker_source_records"])==21,"Incomplete runtime metadata")
    for group in ("records","official_checker_source_records"):
        for old,new in zip(original[group],fresh[group]):
            expected=copy.deepcopy(old);p=old["actual"]["path"];relocated=None
            for root in ("toolchain","checker_root"):
                if p.startswith(original[root]+"/"):
                    relocated=fresh[root]+p[len(original[root]):];break
            need(relocated is not None,"Original runtime path outside exact roots")
            expected["actual"]["path"]=relocated
            need(expected==new and new["pass"] is True,"Runtime identity or mode substituted")

def select(C,ROOT,P,original_spec,need,pin,exact,safe,read,consumption):
    files=C["source_repair"]["files"];raw={}
    for name,d in files.items():
        p=safe(ROOT,d["path"]);exact(p,d["pin"]);raw[name]=p.read_bytes()
    need(set(FIXED)<=set(files) and all(files[k]["pin"]["git_blob"]==v for k,v in FIXED.items()),
         "Changed E1 authority input")
    historical=ROOT/"historical/v2";oldC=json.loads(raw["historical_config"])
    need(oldC["adapter_pin"]["git_blob"]=="f481693bde811ca77c75b5c1d64872eda9ecf5f1" and
         oldC["source_repair"]["helper_pin"]["git_blob"]==FIXED["historical_helper"],
         "Historical v2 control differs")
    helper=safe(ROOT,files["historical_helper"]["path"])
    HS=importlib.util.spec_from_file_location("literal_original_a0_v2_successor",helper)
    H=importlib.util.module_from_spec(HS);HS.loader.exec_module(H)
    oldspec=H.select(oldC,historical,P,original_spec,need,pin,exact,safe,read,historical/"consumption")
    oldsource=safe(historical,oldC["source_repair"]["files"]["source"]["path"]).read_bytes()
    need(oldspec["source_git_sha1"]==ORIGINAL_V2 and pin(oldsource)["git_blob"]==ORIGINAL_V2,
         "Historical repair selection differs")
    delta=json.loads(raw["delta"]);pm=json.loads(raw["peer_map"])
    need(delta["schema"]=="p196-a0-explicit-carry-successor-delta-v1" and
         delta["original"]["git_blob"]==ORIGINAL_V2 and delta["successor"]["git_blob"]==SELECTED,
         "Wrong E1 repair")
    apply_delta(oldsource,raw["source"],delta,need,pin)
    need(delta["full_audit"]==oldspec["audit_git_sha1"]=="942bdfa9713fee7737aa48dfbc1cfca6d661ba2a" and
         delta["imported_audit"]==oldspec["imported_axiom_git_sha1"]=="303d45d9a907781517a060ad7c8fdc4d596f81fe" and
         delta["public_statements_unchanged"] is True and delta["imports_unchanged"] is True and
         delta["resource_change"] is False,"E1 public/audit/resource contract differs")
    need(pm["status"]=="PASS_SOURCE_DELTA_ONLY_UNCOMPILED" and
         pm["selected_source"]==SELECTED and pm["original_failed_source"]==ORIGINAL_V2 and
         pm["exact_delta"]==FIXED["delta"] and pm["original_log"]==FIXED["original_v2_log"] and
         pm["checks"]=={"passed":44,"failed":0,"assessments":6},"No exact E1 distinct source peer")
    need({r["path"] for r in pm["payloads"]}==
         {"complete_inputs.json","check_source_delta.js","actual_checks.json","assessments.json","REVIEW.json"},
         "Incomplete E1 source peer")
    for r in pm["payloads"]:
        key="peer_"+r["path"];expected={k:r[k] for k in ("bytes","sha256","git_blob")}
        need(key in raw and pin(raw[key])==expected and files[key]["pin"]==expected,"E1 peer payload differs")
    report=json.loads(raw["peer_REVIEW.json"])
    need(report["status"]=="PASS_SOURCE_DELTA_ONLY_UNCOMPILED" and not report["findings"] and
         report["checks"]==pm["checks"] and report["selected_source"]==delta["successor"] and
         report["original_failed_source"]==delta["original"] and report["exact_delta"]==pin(raw["delta"]) and
         report["original_compile_log"]==pin(raw["original_v2_log"]),"E1 peer report differs")
    actual=delta["actual_original"]
    need(actual["session"]==58426 and actual["exit"]==1 and
         actual["status"]=="FAILED_OR_INCOMPLETE_PRESERVED" and actual["later_stages"]=="NOT_RUN" and
         actual["log"]=={k:pin(raw["original_v2_log"])[k] for k in ("bytes","sha256")} and
         "omega" in raw["original_v2_log"].decode("utf-8"),"Original v2 partial failure differs")
    need(report["scope"]["actual_failure_status_attribution"]==
         "Root-reported; exact original 686-byte compile log is independently whole-read. No original v2 outcome/entry body reacquired.",
         "Original v2 evidence availability misrepresented")
    oldplan_path=safe(historical,oldC["source_repair"]["files"]["selected_plan"]["path"])
    oldplan_raw=oldplan_path.read_bytes();expected=json.loads(oldplan_raw)
    need(pin(oldplan_raw)["git_blob"]=="86cf14ae7614604fbd7760bd36a7eb24c67ff538",
         "Historical selected plan differs")
    expected["targets"][0]["source"]=delta["successor"]
    expected["source_successor"]={"original_v2_plan":pin(oldplan_raw),"delta":pin(raw["delta"]),
        "distinct_peer":pin(raw["peer_map"]),"original_v2_compile_log":pin(raw["original_v2_log"]),
        "original_v2_custody":V2_CUSTODY,"qualification":PLAN_SCOPE}
    need(json.loads(raw["selected_plan"])==expected,"E1 plan changes beyond source and explicit provenance")
    spec=copy.deepcopy(oldspec);spec["source_pin"]=[delta["successor"]["bytes"],delta["successor"]["sha256"]]
    spec["source_git_sha1"]=SELECTED;spec["source_plan_git_sha1"]=pin(raw["selected_plan"])["git_blob"]
    need(json.loads(raw["selected_target"])==spec,"E1 target changes beyond source and plan pins")
    restored=json.loads(raw["actual_restoration"]);view=json.loads(raw["restoration_view"])
    need(view==restoration_view(restored,pin(raw["actual_restoration"]),need),
         "Fresh restoration compatibility view differs")
    D=C["targets"]["a0"]
    need(D["provider_cache"]==restored["destination"] and
         D["restoration"]["path"]==str(safe(ROOT,files["restoration_view"]["path"])) and
         D["restoration"]["pin"]==pin(raw["restoration_view"]) and
         restored["input_manifest"]==pin((P/"CLOSED_ACCEPTED_OBJECT_MANIFEST.json").read_bytes()),
         "Fresh provider cache authority differs")
    original_runtime=json.loads(raw["original_runtime"]);fresh_runtime=json.loads(raw["fresh_runtime"])
    runtime_metadata(original_runtime,fresh_runtime,need)
    join=json.loads(raw["runtime_join"])
    need(join["original_report"]==pin(raw["original_runtime"]) and
         join["fresh_report"]==pin(raw["fresh_runtime"]) and
         join["status"]=="PASS_ALL1497_ORIGINAL_BYTES_AND_MODES_EQUAL_NEW_PATHS_ONLY" and
         C["runtime_readiness"]["pin"]==pin(raw["fresh_runtime"]) and
         C["toolchain"]==fresh_runtime["toolchain"] and C["checker_root"]==fresh_runtime["checker_root"],
         "Fresh runtime relocation authority differs")
    return spec
