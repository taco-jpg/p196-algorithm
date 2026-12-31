"""Exact97 historical authority and current restored-byte custody; no native work."""
import json
AGENT107="P196.Agent107FoldedTransducer.Agent107TransducerDefs"
def normal(p):
    return dict(bytes=p["bytes"],sha256=p["sha256"],git_blob=p.get("git_blob",p.get("blob")))
def verify_subset_authority(C,P,PORT,OLD,W,R,L,K,exact,need,sha,pin):
    a=C["portable_recovery_authority"]
    need(a["schema"]=="p196.61414.exact97-restored-authority.v1","subset authority schema changed")
    for key in ("provider_result","priority9_result","portable136","runtime_report","runtime_manifest"):
        e=a[key];exact((W/e["relative_path"]).read_bytes(),e)
    need(a["accepted_proof_rebuilds"]==a["accepted_proof_replays"]==0 and a["historical_fourth_gate_imputed"] is False and a["canonical_adoption_imputed"] is False,"recovery boundary changed")
    need(PORT["schema"]=="p196.portable-existing-provider-locations.v1" and PORT["status"]=="RESTORED_EXISTING_ACCEPTED_BYTES","portable locations incomplete")
    need(PORT["provider_count"]==len(PORT["providers"])==136 and PORT["original_qualifications_preserved"] is True,"portable136 boundary changed")
    need(all(PORT[k]==0 for k in ("new_compilations","new_replays","new_admissions")),"portable recovery ran proof work")
    need(PORT["original_base140"]["git_blob"]=="fc84d0afd73ebcc4eeb968f53b0d395433916e0f","original provider authority changed")
    restoration=json.loads((W/a["provider_result"]["relative_path"]).read_bytes())
    need(restoration["schema"]=="p196.actual69.restore-only-result.v1" and restoration["status"]=="RESTORED_EXACT120","existing120 restoration incomplete")
    need(restoration["expected_provider_count"]==restoration["complete_provider_count"]==restoration["restored_sources"]==restoration["restored_objects"]==120,"existing120 counts changed")
    need(restoration["selection"]["git_blob"]=="14a70eb4d9e270875472a830bb0f4b30a1a68587","existing120 selection changed")
    need(restoration["missing"]==[] and restoration["missing_physical_carriers"]==[] and all(restoration[k]==0 for k in ("new_proof_actions","accepted_rebuilds","accepted_replays","new_admissions")),"existing120 restoration qualification changed")
    oldrows={r["module"]:r for r in restoration["records"]}
    need(len(oldrows)==len(restoration["records"])==120,"existing120 restoration rows differ")
    extra=json.loads((W/a["priority9_result"]["relative_path"]).read_bytes())
    need(extra["schema"]=="p196.priority9.restore-report.v1" and extra["status"]=="RESTORED_PRIORITY9_EXACT_BYTES","priority9 restoration incomplete")
    need((extra["verified_existing120"],extra["restored_provider_count"],extra["resulting_provider_count"],extra["physical_inputs_verified"])==(120,9,129,52),"priority9 original counts changed")
    need(all(extra[k]==0 for k in ("new_compilations","new_replays","new_admissions","new_target_native_actions")) and extra["historical_fourth_gate_imputed"] is False and extra["canonical_adoption_imputed"] is False,"priority9 original qualification changed")
    extrarows={r["module"]:r for r in extra["records"]}
    need(len(extrarows)==len(extra["records"])==9 and AGENT107 in extrarows,"priority9 restored rows differ")
    need(set(P["providers"])-set(oldrows)=={AGENT107},"selected97 recovery partition changed")
    exact((W/a["scope_copy"]["relative_path"]).read_bytes(),a["scope_copy"])
    copied=json.loads((W/a["scope_copy"]["relative_path"]).read_bytes())
    need(copied["status"]=="EXACT_ACCEPTED_BYTES_NO_NATIVE" and copied["provider_count"]==97 and copied["accepted_replays"]==copied["accepted_rebuilds"]==0,"owned97 copy incomplete")
    copiedrows={r["module"]:r for r in copied["records"]}
    need(len(copiedrows)==len(copied["records"])==97 and set(copiedrows)==set(P["providers"]),"owned copy selection changed")
    counts=dict(original84=0,canonical10=0,three_gate3=0)
    for n,p in P["providers"].items():
        loc=PORT["providers"][n]
        need(loc["imports"]==p["imports"] and loc["authority"]["kind"]=="literal_base140" and loc["authority"]["key"]==n,"portable row authority changed")
        need(loc["authority"]["pin"]==PORT["original_base140"],"portable original tuple authority changed")
        for kind in ("source","object"):
            need(normal(loc[kind])==normal(p[kind]),"portable source/object differs")
            local=copiedrows[n]["local"][kind]
            need(normal(local["origin"])==normal(local["selected"])==normal(p[kind]) and local["origin"]["path"]==loc[kind]["path"],"copied origin tuple differs")
        if n==AGENT107:
            row=extrarows[n]
            need(row["imports"]==p["imports"] and row["original_provider_record_key"]==n,"Agent107 authority key differs")
            need(row["transport_origin"]["kind"]=="existing_local_original335_zip","Agent107 original archive qualification changed")
            for kind in ("source","object"):
                need(normal(row[kind])==normal(p[kind]) and row[kind]["restored_path"]==loc[kind]["path"],"Agent107 restored pair differs")
        else:
            row=oldrows[n]
            need(row["imports"]==p["imports"] and row["original_evidence_selection"]==restoration["selection"] and row["original_evidence_key"]=="providers."+n+".evidence","existing120 receipt pointer differs")
            for kind in ("source","object"):
                need(row["original_"+kind]==row[kind]["pin"]==normal(p[kind]) and row[kind]["restored_path"]==loc[kind]["path"],"existing120 restored pair differs")
        evidence=p["evidence"]
        if p.get("origin")=="ORIGINAL128":
            need(n in OLD["providers"] and p==OLD["providers"][n],"original84 row changed")
            b=evidence["historical_binding"]
            need(b["source_sha256"]==p["source"]["sha256"] and b["object_sha256"]==p["object"]["sha256"] and b["imports"]==p["imports"],"baseline receipt tuple differs")
            need(b["new_compilation"] is False and b["new_replay"] is False,"baseline qualification changed")
            counts["original84"]+=1
        else:
            j=evidence["authority_join"];old=j["original_record"]
            need(old["module"]==n and old["imports"]==p["imports"],"historical record module/imports differ")
            if j["classification"]=="HISTORICAL_CANONICAL_RECORD_REUSE":
                need(dict(bytes=old["source_bytes"],sha256=old["source_sha256"],git_blob=old["source_blob"])==normal(p["source"]),"canonical source tuple differs")
                need(dict(bytes=old["object_bytes"],sha256=old["object_sha256"],git_blob=old["object_git_blob_sha1_computed"])==normal(p["object"]),"canonical object tuple differs")
                need(j["new_adoption"] is False,"new canonical adoption inferred")
                counts["canonical10"]+=1
            else:
                need(j["classification"]=="HISTORICAL_RESEARCH_THREE_GATES","unexpected historical class")
                need(normal(old["source_pin"])==normal(p["source"]) and normal(old["object_pin"])==normal(p["object"]),"research source/object tuple differs")
                need(old["status"]=="PASSED" and old["same_object_after_replay_and_audit"] is True,"saved historical acceptance differs")
                need(j["full_type_gate_claimed"] is False and j["canonical_adoption_claimed"] is False,"historical authority upgraded")
                need(j["original_limits"]==dict(cpu_seconds=1200,wall_seconds=1210,address_space_bytes=8589934592,threads=1),"historical limits changed")
                stages=old["stages"]
                need(len(stages)==2 and all(s["status"]=="passed" and s["exit_code"]==0 and not s["wall_timeout"] and s["limits"]==j["original_limits"] for s in stages),"saved replay/audit records differ")
                need(old["strict_result"]["bytes"]>0 and normal(old["strict_log"])["bytes"]>=0,"separate original strict receipt locator missing")
                counts["three_gate3"]+=1
    need(counts==dict(original84=84,canonical10=10,three_gate3=3),"selected historical partition differs")
    need(C["retained_acceptances"]=={},"unexpected new scoped-native provider")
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
