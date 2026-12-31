def restore_original_guard4_passes(m,imports,prior_ready):
    restoration_raw=get_blob(m["guard4_restoration"]);r=json.loads(restoration_raw)
    require(r["schema"]=="P196_ORIGINAL_GUARD5_EXACT_GUARD4_PASS_RESTORATION_V1" and
            r["followup_provider_compiler_calls"]==r["historical_registry_or_ledger_writes"]==0 and
            r["historical_original37_object_identity_claim"] is False,"Exact copy-only fresh cache restoration")
    inventory=json.loads(get_blob(r["original_cloud_inventory"]))
    require(inventory["schema"]==r["original_cloud_inventory_schema"] and
            inventory["original_run"]==52943525384 and inventory["original_job"]==163915349359 and
            inventory["original_head"]=="90d5ae85278419e111c7b13d47525efda33b7fd3" and
            inventory["counts"]["files"]==len(inventory["files"])==r["original_inventory_count"] and
            inventory["all_decoded_byte_identities_verified"] is True and
            inventory["all_raw_blobs_published"] is True,
            "Full authenticated original Guard4 cloud-member inventory")
    members={x["path"]:{k:x[k] for k in ("git_blob","bytes","sha256")} for x in inventory["files"]}
    require(len(members)==r["original_inventory_count"],"No repeated original inventory path")
    art=r["artifact"];run=r["original_run"]
    require(art["id"]==18319254833 and art["bytes"]==1285461 and
            art["sha256"]=="d2ca8533f697a3ff464c18b67da1e880e57693b0a2cde3cd3fc3e82d3240991d" and
            run=={"run_id":52943525384,"job_id":163915349359,
                  "head":"90d5ae85278419e111c7b13d47525efda33b7fd3","attempt":1},
            "Exact original archive authority")
    meta=api_json("/repos/"+REPO+"/actions/artifacts/"+str(art["id"]))
    require(meta["id"]==art["id"] and meta["name"]==art["name"] and
            meta["size_in_bytes"]==art["bytes"] and meta["digest"]=="sha256:"+art["sha256"] and
            meta["expired"] is False and meta["workflow_run"]["id"]==run["run_id"] and
            meta["workflow_run"]["head_sha"]==run["head"],"Original artifact metadata")
    archive=OUT.parent/("original-guard4-pass-cache-"+os.environ["GITHUB_RUN_ID"]+".zip")
    download("https://api.github.com/repos/"+REPO+"/actions/artifacts/"+str(art["id"])+"/zip",
             archive,{"bytes":art["bytes"],"sha256":art["sha256"]},auth=True)
    save(OUT/"PRIOR_GUARD4_ARTIFACT_METADATA.json",meta)
    ready=dict(prior_ready);restored=[]
    require(len(ready)==12,"Exact first twelve objects already restored")
    with zipfile.ZipFile(archive) as z:
        names=[x.filename for x in z.infolist()]
        require(len(names)==len(set(names)),"No duplicate original ZIP member")
        for info in z.infolist():
            name=info.filename.rstrip("/")
            require(name and not name.startswith("/") and "\\" not in name and
                    all(part not in ("",".","..") for part in name.split("/")) and
                    not info.flag_bits & 1 and ((info.external_attr>>16)&0o170000)!=0o120000,
                    "Safe original ZIP member")
        def member(path,pin):
            info=z.getinfo(path)
            require(not info.is_dir() and info.file_size==pin["bytes"],"Exact original member length")
            return check(z.read(info),pin,"Original artifact member "+path)
        controls={}
        for key,item in r["archive_control_members"].items():
            require(members[item["path"]]==item["pin"],"Original control-member pin")
            raw=member(item["path"],item["pin"])
            require(raw==get_blob(item["pin"]),"Published and original control bytes agree")
            controls[key]=json.loads(raw)
        b=controls["batch"];cache=controls["fresh_cache"];original=controls["manifest"]
        require(b["manifest"]==r["original_manifest"] and b["selection"]==r["original_selection"] and
                b["run_id"]==run["run_id"] and b["head"]==run["head"] and b["attempt"]==1 and
                [x["status"] for x in b["results"]]==["PASS","PASS","PASS","REJECTED","PASS","PASS"] and
                [x["index"] for x in b["results"]]==[0,1,2,3,4,6] and
                [x["index"] for x in b["uninvoked"]]==[5,7] and
                all(x["status"]=="EXPLICIT_UNINVOKED" and x["compiler_invocations"]==0 for x in b["uninvoked"]) and
                cache["rows"]==[] and len(cache["verified_new_guard_objects"])==len(r["rows"])==5 and
                cache["dependency_compiler_invocations"]==0 and cache["copied_dependency_count"]==12 and
                b["restored_provider_compiler_invocations"]==0 and b["prior_fresh_objects_copied"]==12 and
                b["dependency_cache_compiler_invocations"]==0 and b["new_guard_source_compiler_invocations"]==6 and
                b["source_compiler_invocations"]==6,
                "Original Guard4 exact pass/reject/no-entry partition")
        require(controls["activation"]["controller"]==r["original_controller"] and
                controls["activation"]["manifest"]==r["original_manifest"] and
                controls["activation"]["selection"]==r["original_selection"] and
                controls["activation"]["authority"]==r["archive_control_members"]["authority"]["pin"] and
                controls["authority"]["manifest"]==r["original_manifest"] and
                controls["authority"]["selection"]==r["original_selection"],"Original frozen Guard4 binding")
        results_by_index={x["index"]:x for x in b["results"]}
        require([x["index"] for x in r["rows"]]==[0,1,2,4,6],"Exact five successful original subjects")
        for position,row in enumerate(r["rows"]):
            index=row["index"]
            require(row["original_target"]==original["build_order"][index] and
                    row["original_receipt"]==results_by_index[index]["original"] and
                    row["qualified_receipt"]==results_by_index[index] and
                    row["fresh_cache_row"]==cache["verified_new_guard_objects"][position] and
                    row["fresh_cache_row"]["module"]==row["module"] and
                    row["fresh_cache_row"]["fresh"]["index"]==index and
                    row["fresh_cache_row"]["fresh"]["source"]==row["source"] and
                    row["fresh_cache_row"]["fresh"]["object"]==row["object"],
                    "Exact original source, receipt and cache joins")
            raw={}
            for kind,path in row["archive_members"].items():
                require(members[path]==row["member_pins"][kind],"Exact original file inventory join")
                raw[kind]=member(path,row["member_pins"][kind])
            source=check(raw["source"],row["source"],"Restored original source")
            require(imports_of(source)==row["imports"] and source==get_blob(row["source"]),
                    "Exact original supplier source without recompilation")
            receipt=json.loads(raw["receipt"]);qualified=json.loads(raw["qualified_receipt"])
            consumed=json.loads(raw["consumed"]);started=json.loads(raw["process_started"])
            require(receipt==row["original_receipt"] and qualified==row["qualified_receipt"] and
                    receipt["status"]==qualified["status"]=="PASS" and receipt["exit_code"]==0 and
                    receipt["adoptable_object"] is True and qualified["usable_fresh_object"] is True and
                    receipt["candidate_object"]==row["object"] and receipt["source"]==row["source"] and
                    receipt["limits"]==m["limits"] and receipt["dependency_cache_compiler_invocations"]==0 and
                    receipt["new_guard_source_compiler_invocations"]==1,"Original successful compile receipt")
            require(raw["stderr"]==b"" and
                    {"bytes":len(raw["stdout"]),"sha256":sha(raw["stdout"])}==receipt["stdout"] and
                    {"bytes":len(raw["stderr"]),"sha256":sha(raw["stderr"])}==receipt["stderr"] and
                    audits(raw["stdout"].decode("utf-8"),row["audits"])==receipt["printed_axioms"],
                    "Original exact ordered audit and stream joins")
            command=consumed["command"]
            require(consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and
                    consumed["target"]==row["original_target"] and consumed["limits"]==m["limits"] and
                    consumed["role"]=="new_guard_source" and consumed["reentry_allowed"] is False and
                    len(command)==6 and command[1:4]==["-j","1","-o"] and
                    command[-1]==row["original_target"]["relative_source"] and
                    Path(command[4]).name==row["module"].split(".")[-1]+".olean" and
                    started["module"]==row["module"] and started["source"]==row["source"] and
                    started["role"]=="new_guard_source" and
                    started["dependency_cache_compiler_invocations"]==0 and
                    started["new_guard_source_compiler_invocations"]==1 and
                    isinstance(started["pid"],int) and started["pid"]>0,"Original real entry markers")
            require(all(name in ready or name in OFFICIAL_SDK_MODULES for name in row["imports"]),
                    "Restored supplier dependency order")
            for name in row["imports"]:
                if name in ready:
                    check((imports/(name.replace(".","/")+".olean")).read_bytes(),
                          ready[name]["object"],"Unchanged restored dependency "+name)
            data=check(raw["object"],row["object"],"Exact original fresh .olean")
            dest=imports/(row["module"].replace(".","/")+".olean")
            require(not dest.exists(),"No restored object replacement")
            dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(data);dest.chmod(0o444)
            check(dest.read_bytes(),row["object"],"Restored fresh object readback")
            require(row["restored_index"]==position+12,"Exact combined restoration index")
            folder=OUT/("restored_"+str(position+12));folder.mkdir()
            for kind,value in raw.items():
                if kind!="object":
                    (folder/("ORIGINAL_"+kind.upper()+(".txt" if kind in ("source","stdout","stderr") else ".json"))).write_bytes(value)
            record={"module":row["module"],"source":row["source"],"object":row["object"],
                "original_run":run,"artifact":art,"original_members":row["archive_members"],
                "member_pins":row["member_pins"],"status":"RESTORED_EXACT_PRIOR_FRESH_OBJECT",
                "source_compiler_invocations":0,"provider_compiler_invocations":0,
                "historical_original37_object_identity_claim":False}
            save(folder/"RESTORE_RECEIPT.json",record);emit_cloud_files(folder);restored.append(record)
            ready[row["module"]]={"object":row["object"],"source":row["source"],"index":index,
                                  "origin":"ORIGINAL_GUARD4_FRESH_OBJECT_COPIED"}
        prior_audits=r["prior_public_type_audits"]
        require([x["original_index"] for x in prior_audits]==[0,1,2,4,6] and
                [x["receipt"]["public_type_count"] for x in prior_audits]==[18,9,10,16,12] and
                b["imported_type_audit_compiler_invocations"]==5 and
                b["imported_type_audit_results"]==[x["receipt"] for x in prior_audits],
                "Exact65 previously passed imported public types")
        for ca in prior_audits:
            audit_raw={}
            for kind,path in ca["archive_members"].items():
                require(members[path]==ca["member_pins"][kind],"Prior public-type inventory join")
                audit_raw[kind]=member(path,ca["member_pins"][kind])
            receipt=json.loads(audit_raw["receipt"]);entry=json.loads(audit_raw["entry"])
            require(receipt==ca["receipt"]==results_by_index[ca["original_index"]]["imported_type_audit"] and
                    receipt["status"]=="PASS" and receipt["exit_code"]==0 and
                    receipt["public_type_count"]==ca["descriptor"]["public_type_count"] and
                    receipt["source"]==ca["descriptor"]["source"] and receipt["limits"]==m["limits"] and
                    receipt["original_subject_proof_recompilations"]==0 and
                    receipt["accepted_provider_source_invocations"]==0 and
                    receipt["separate_official_object_checker"] is False,"Original public-type audit passed")
            require(audit_raw["source"]==get_blob(ca["descriptor"]["source"]) and audit_raw["stderr"]==b"" and
                    audits(audit_raw["stdout"].decode("utf-8"),ca["descriptor"]["audits"])==receipt["printed_axioms"] and
                    {"bytes":len(audit_raw["stdout"]),"sha256":sha(audit_raw["stdout"]),
                     "git_blob":blobsha(audit_raw["stdout"])}==receipt["stdout"] and
                    {"bytes":len(audit_raw["stderr"]),"sha256":sha(audit_raw["stderr"]),
                     "git_blob":blobsha(audit_raw["stderr"])}==receipt["stderr"] and
                    entry["source"]==ca["descriptor"]["source"] and entry["command"]==receipt["command"] and
                    entry["limits"]==m["limits"] and entry["accepted_provider_source_invocations"]==0 and
                    entry["original_subject_proof_recompilations"]==0 and entry["automatic_retry_allowed"] is False,
                    "Exact prior audit source, streams and entry")
            folder=OUT/("prior_guard4_public_types_"+str(ca["original_index"]));folder.mkdir()
            for kind,value in audit_raw.items():
                (folder/("ORIGINAL_"+kind.upper()+(".olean" if kind=="object" else
                    ".txt" if kind in ("source","stdout","stderr") else ".json"))).write_bytes(value)
            save(folder/"REUSE_RECEIPT.json",{"status":"PRIOR_PUBLIC_TYPE_AUDIT_PRESERVED_NOT_REEXECUTED",
                "original_run":run,"descriptor":ca["descriptor"],"original_receipt":receipt,
                "audit_compiler_invocations":0,"provider_compiler_invocations":0})
            emit_cloud_files(folder)
    require(len(restored)==5 and len(ready)==17 and
            sum(x["object"]["bytes"] for x in restored)==2560040,
            "Five exact Guard4 objects added to original twelve")
    save(OUT/"RESTORED_GUARD4_CACHE.json",{"status":"FIVE_GUARD4_PASS_OBJECTS_RESTORED",
        "restoration":m["guard4_restoration"],"rows":restored,"archive_requests":1,"automatic_retry":False,
        "source_compiler_invocations":0,"provider_compiler_invocations":0,"historical_registry_or_ledger_writes":0})
    return ready,restored
