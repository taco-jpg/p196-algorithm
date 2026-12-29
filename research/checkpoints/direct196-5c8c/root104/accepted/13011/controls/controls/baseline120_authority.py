"""Retain the reviewed exact120/runtime authority inside the129-provider continuation."""
import json
def normal(p):
    return dict(bytes=p["bytes"],sha256=p["sha256"],git_blob=p.get("git_blob",p.get("blob")))
def verify_baseline120(C,P,OLD,W,R,L,K,exact,need,sha,pin):
    a=C["portable_recovery_authority"]["baseline120"]
    need(a["schema"]=="p196.retained120.explicit-recovery-authority.v1","baseline authority schema changed")
    for key in ("provider_result","runtime_report","runtime_manifest"):
        e=a[key];exact((W/e["relative_path"]).read_bytes(),e)
    need(a["selection"]["git_blob"]=="14a70eb4d9e270875472a830bb0f4b30a1a68587","original120 selection changed")
    exact((W/"input/baseline120.json").read_bytes(),a["selection"])
    restoration=json.loads((W/a["provider_result"]["relative_path"]).read_bytes())
    need(restoration["schema"]=="p196.actual69.restore-only-result.v1" and restoration["status"]=="RESTORED_EXACT120","restoration incomplete")
    need(restoration["selection"]==a["selection"] and restoration["expected_provider_count"]==restoration["complete_provider_count"]==restoration["restored_sources"]==restoration["restored_objects"]==120,"restoration counts changed")
    need(restoration["missing"]==[] and restoration["missing_physical_carriers"]==[],"restoration has missing bytes")
    need(all(restoration[k]==0 for k in ("new_proof_actions","accepted_rebuilds","accepted_replays","new_admissions")),"restoration invoked proof work")
    rows={r["module"]:r for r in restoration["records"]}
    need(len(rows)==len(restoration["records"])==120 and set(rows)==set(P["providers"]),"restoration module selection changed")
    counts={"original83":0,"canonical13":0,"nested_three16":0,"direct_three8":0}
    for n,p in P["providers"].items():
        r=rows[n]
        need(r["imports"]==p["imports"] and r["original_source"]==normal(p["source"]) and r["original_object"]==normal(p["object"]),"restored tuple differs from original")
        need(r["original_evidence_selection"]==a["selection"] and r["original_evidence_key"]=="providers."+n+".evidence","original receipt pointer changed")
        for kind in ("source","object"):
            need(r[kind] is not None and r[kind]["pin"]==normal(p[kind]),"restored source/object pin missing")
        evidence=p["evidence"]
        if p.get("origin")=="ORIGINAL128":
            b=evidence["historical_binding"]
            need(b["source_sha256"]==p["source"]["sha256"] and b["object_sha256"]==p["object"]["sha256"] and b["imports"]==p["imports"],"original baseline receipt tuple changed")
            need(b["new_compilation"] is False and b["new_replay"] is False,"baseline recovery qualification changed")
            counts["original83"]+=1
        elif "authority_join" in evidence:
            j=evidence["authority_join"];old=j["original_record"]
            if j["classification"]=="HISTORICAL_CANONICAL_RECORD_REUSE":
                need(dict(bytes=old["source_bytes"],sha256=old["source_sha256"],git_blob=old["source_blob"])==normal(p["source"]),"historical canonical source tuple changed")
                need(dict(bytes=old["object_bytes"],sha256=old["object_sha256"],git_blob=old["object_git_blob_sha1_computed"])==normal(p["object"]),"historical canonical object tuple changed")
                need(j["new_adoption"] is False,"new canonical adoption inferred")
                counts["canonical13"]+=1
            else:
                need(j["classification"]=="HISTORICAL_RESEARCH_THREE_GATES","unexpected nested historical authority")
                need(normal(old["source_pin"])==normal(p["source"]) and normal(old["object_pin"])==normal(p["object"]),"historical research tuple changed")
                need(old["status"]=="PASSED" and old["same_object_after_replay_and_audit"] is True,"historical gate record changed")
                need(j["full_type_gate_claimed"] is False and j["canonical_adoption_claimed"] is False,"historical authority upgraded")
                stages=old["stages"]
                need(len(stages) in (2,3) and all(s["status"]=="passed" and s["exit_code"]==0 for s in stages),"historical saved action changed")
                if len(stages)==2:
                    need("strict_result" in old and old["strict_result"]["bytes"]>0,"separate historical strict receipt missing")
                counts["nested_three16"]+=1
        else:
            need(evidence["kind"]=="ORIGINAL_RESEARCH_THREE_GATES_1210S","unexpected direct historical authority")
            need(normal(evidence["source"])==normal(p["source"]) and normal(evidence["object"])==normal(p["object"]),"direct historical tuple changed")
            need(evidence["same_object"] is True and evidence["full_type_gate_imputed"] is False and evidence["canonical_adoption_imputed"] is False,"direct historical authority upgraded")
            need(len(evidence["stages"])==3 and all(s["exit_code"]==0 and s["wall_seconds"]==1210 for s in evidence["stages"]),"direct historical three saved actions changed")
            counts["direct_three8"]+=1
    need(counts==dict(original83=83,canonical13=13,nested_three16=16,direct_three8=8),"original qualification partition changed")
    runtime=json.loads((W/a["runtime_report"]["relative_path"]).read_bytes())
    need(runtime["schema"]=="p196.root94.exact-runtime-recovery.v1" and runtime["status"]=="PASS","runtime report not passed")
    need(runtime["official_entries"]==len(runtime["checks"])==4617 and all(c["passed"] is True for c in runtime["checks"]) and runtime["failed"]==[],"official runtime validation incomplete")
    need(runtime["old_runtime36_lean_regular_files"]==4605 and runtime["old_runtime36_lean_mismatches"]==[],"old Lean payload equivalence missing")
    need(runtime["old_runtime36_manifest_sha256"]==OLD["runtime_manifest"]["sha256"],"original runtime manifest binding changed")
    need(runtime["official_manifest_sha256"]==C["runtime_manifest"]["sha256"]=="0731067ccc520c6882651ddc8386d1dbb8b9f34634a991a0192d4a3a3ee80283","fresh official manifest changed")
    need(runtime["compiler"]==str(L) and runtime["checker"]==str(K) and runtime["runtime_root"]==C["runtime_paths"]["official_root"],"owned runtime paths changed")
    need(runtime["compiler_sha256"]==P["runtime"]["compiler_sha256"] and runtime["checker_sha256"]==P["runtime"]["checker_sha256"],"runtime binary identity changed")
    need(runtime["native_calls"]==runtime["provider_rebuilds"]==runtime["provider_replays"]==0,"runtime recovery ran proof work")
    need(sha(L)==P["runtime"]["compiler_sha256"] and sha(K)==P["runtime"]["checker_sha256"],"restored binaries differ")
    ready=json.loads((W/"input/runtime_readiness.json").read_bytes())
    need(ready["status"]=="EXACT_MANIFEST_PASS_NO_TOOL_EXECUTION" and ready["manifest_sha256"]==C["runtime_manifest"]["sha256"],"explicit runtime readiness changed")
    need(ready["runtime_equivalence_report"]==a["runtime_report"] and ready["compiler_sha256"]==P["runtime"]["compiler_sha256"] and ready["checker_sha256"]==P["runtime"]["checker_sha256"],"runtime readiness binding changed")
    need(C["original_runtime_manifest"]==OLD["runtime_manifest"] and a["accepted_proof_rebuilds"]==a["accepted_proof_replays"]==0,"old runtime history or no-replay boundary changed")
