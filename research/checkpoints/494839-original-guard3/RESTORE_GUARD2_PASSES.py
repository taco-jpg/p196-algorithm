def restore_original_guard2_passes(m,imports,prior_ready):
    restoration_raw=get_blob(m["guard2_restoration"]);r=json.loads(restoration_raw)
    require(r["schema"]=="P196_ORIGINAL_GUARD3_EXACT_GUARD2_PASS_RESTORATION_V1" and
            r["followup_provider_compiler_calls"]==r["historical_registry_or_ledger_writes"]==0 and
            r["historical_original37_object_identity_claim"] is False,"Exact copy-only fresh cache restoration")
    inventory=json.loads(get_blob(r["original_cloud_inventory"]))
    require(inventory["schema"]=="P196_ROOT_GUARD2_ORIGINAL_CLOUD_INVENTORY_V1" and
            inventory["original_run"]==52936714817 and inventory["original_job"]==163892575043 and
            inventory["original_head"]=="c0bf360d6f944af9b646794a78ab0c9a099430eb" and
            inventory["counts"]["files"]==len(inventory["files"])==107 and
            inventory["all_decoded_byte_identities_verified"] is True and
            inventory["all_raw_blobs_published"] is True,
            "Full authenticated original Guard2 cloud-member inventory")
    members={x["path"]:{k:x[k] for k in ("git_blob","bytes","sha256")} for x in inventory["files"]}
    require(len(members)==107,"No repeated original inventory path")
    art=r["artifact"];run=r["original_run"]
    require(art["id"]==18317058081 and art["bytes"]==350648 and
            art["sha256"]=="f66eeebb54e993aff59f57a995261381854151b06bccd8a0abb40810eecb45cd" and
            run=={"run_id":52936714817,"job_id":163892575043,
                  "head":"c0bf360d6f944af9b646794a78ab0c9a099430eb","attempt":1},
            "Exact original archive authority")
    meta=api_json("/repos/"+REPO+"/actions/artifacts/"+str(art["id"]))
    require(meta["id"]==art["id"] and meta["name"]==art["name"] and
            meta["size_in_bytes"]==art["bytes"] and meta["digest"]=="sha256:"+art["sha256"] and
            meta["expired"] is False and meta["workflow_run"]["id"]==run["run_id"] and
            meta["workflow_run"]["head_sha"]==run["head"],"Original artifact metadata")
    archive=OUT.parent/("original-guard2-pass-cache-"+os.environ["GITHUB_RUN_ID"]+".zip")
    download("https://api.github.com/repos/"+REPO+"/actions/artifacts/"+str(art["id"])+"/zip",
             archive,{"bytes":art["bytes"],"sha256":art["sha256"]},auth=True)
    save(OUT/"PRIOR_GUARD2_ARTIFACT_METADATA.json",meta)
    ready=dict(prior_ready);restored=[]
    require(len(ready)==7,"Exact first seven objects already restored")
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
                [x["status"] for x in b["results"]]==["PASS","PASS","REJECTED","REJECTED"] and
                [x["index"] for x in b["results"]]==[0,1,2,3] and
                [x["index"] for x in b["uninvoked"]]==[4,5,6,7] and
                all(x["status"]=="EXPLICIT_UNINVOKED" and x["compiler_invocations"]==0 for x in b["uninvoked"]) and
                len(cache["rows"])==len(r["rows"])==2 and cache["dependency_compiler_invocations"]==2 and
                b["restored_provider_compiler_invocations"]==0 and b["prior_fresh_objects_copied"]==7 and
                b["dependency_cache_compiler_invocations"]==2 and b["new_guard_source_compiler_invocations"]==2,
                "Original Guard2 exact pass/reject/no-entry partition")
        require(controls["activation"]["controller"]==r["original_controller"] and
                controls["activation"]["manifest"]==r["original_manifest"] and
                controls["activation"]["selection"]==r["original_selection"] and
                controls["activation"]["authority"]==r["archive_control_members"]["authority"]["pin"] and
                controls["authority"]["manifest"]==r["original_manifest"] and
                controls["authority"]["selection"]==r["original_selection"],"Original frozen Guard2 binding")
        for index,row in enumerate(r["rows"]):
            require(row["index"]==index and row["original_target"]==original["build_order"][index] and
                    row["original_receipt"]==b["results"][index]["original"] and
                    row["qualified_receipt"]==b["results"][index] and row["fresh_cache_row"]==cache["rows"][index],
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
                    receipt["limits"]==m["limits"] and receipt["dependency_cache_compiler_invocations"]==1 and
                    receipt["new_guard_source_compiler_invocations"]==0,"Original successful compile receipt")
            require(raw["stderr"]==b"" and
                    {"bytes":len(raw["stdout"]),"sha256":sha(raw["stdout"])}==receipt["stdout"] and
                    {"bytes":len(raw["stderr"]),"sha256":sha(raw["stderr"])}==receipt["stderr"] and
                    audits(raw["stdout"].decode("utf-8"),row["audits"])==receipt["printed_axioms"],
                    "Original exact ordered audit and stream joins")
            command=consumed["command"]
            require(consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and
                    consumed["target"]==row["original_target"] and consumed["limits"]==m["limits"] and
                    consumed["role"]=="dependency_cache_rebuild" and consumed["reentry_allowed"] is False and
                    len(command)==6 and command[1:4]==["-j","1","-o"] and
                    command[-1]==row["original_target"]["relative_source"] and
                    Path(command[4]).name==row["module"].split(".")[-1]+".olean" and
                    started["module"]==row["module"] and started["source"]==row["source"] and
                    started["role"]=="dependency_cache_rebuild" and
                    started["dependency_cache_compiler_invocations"]==1 and
                    started["new_guard_source_compiler_invocations"]==0 and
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
            require(row["restored_index"]==index+7,"Exact combined restoration index")
            folder=OUT/("restored_"+str(index+7));folder.mkdir()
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
                                  "origin":"ORIGINAL_GUARD2_FRESH_CACHE_COPIED"}
        ca=r["prior_core_type_audit"];audit_raw={}
        for kind,path in ca["archive_members"].items():
            require(members[path]==ca["member_pins"][kind],"Prior Core type-audit inventory join")
            audit_raw[kind]=member(path,ca["member_pins"][kind])
        receipt=json.loads(audit_raw["receipt"]);entry=json.loads(audit_raw["entry"])
        require(receipt==ca["receipt"]==b["results"][1]["imported_type_audit"]==
                b["imported_type_audit_results"][0] and b["imported_type_audit_compiler_invocations"]==1 and
                receipt["status"]=="PASS" and receipt["exit_code"]==0 and
                receipt["public_type_count"]==19 and receipt["source"]==ca["descriptor"]["source"] and
                receipt["limits"]==m["limits"] and receipt["original_subject_proof_recompilations"]==0 and
                receipt["accepted_provider_source_invocations"]==0 and
                receipt["separate_official_object_checker"] is False,"Original Core19 type audit passed")
        require(audit_raw["source"]==get_blob(ca["descriptor"]["source"]) and
                audit_raw["stderr"]==b"" and
                audits(audit_raw["stdout"].decode("utf-8"),ca["descriptor"]["audits"])==receipt["printed_axioms"] and
                {"bytes":len(audit_raw["stdout"]),"sha256":sha(audit_raw["stdout"]),
                 "git_blob":blobsha(audit_raw["stdout"])}==receipt["stdout"] and
                {"bytes":len(audit_raw["stderr"]),"sha256":sha(audit_raw["stderr"]),
                 "git_blob":blobsha(audit_raw["stderr"])}==receipt["stderr"] and
                entry["source"]==ca["descriptor"]["source"] and entry["command"]==receipt["command"] and
                entry["limits"]==m["limits"] and entry["accepted_provider_source_invocations"]==0 and
                entry["original_subject_proof_recompilations"]==0 and entry["automatic_retry_allowed"] is False,
                "Exact prior Core audit source, streams and entry")
        folder=OUT/"prior_core_public_types";folder.mkdir()
        for kind,value in audit_raw.items():
            (folder/("ORIGINAL_"+kind.upper()+(".olean" if kind=="object" else
                ".txt" if kind in ("source","stdout","stderr") else ".json"))).write_bytes(value)
        save(folder/"REUSE_RECEIPT.json",{"status":"PRIOR_CORE19_AUDIT_PRESERVED_NOT_REEXECUTED",
            "original_run":run,"descriptor":ca["descriptor"],"original_receipt":receipt,
            "audit_compiler_invocations":0,"provider_compiler_invocations":0})
        emit_cloud_files(folder)
    require(len(restored)==2 and len(ready)==9 and
            sum(x["object"]["bytes"] for x in restored)==387640,
            "Both exact Guard2 objects added to original seven")
    save(OUT/"RESTORED_GUARD2_CACHE.json",{"status":"TWO_GUARD2_PASS_OBJECTS_RESTORED",
        "restoration":m["guard2_restoration"],"rows":restored,"archive_requests":1,"automatic_retry":False,
        "source_compiler_invocations":0,"provider_compiler_invocations":0,"historical_registry_or_ledger_writes":0})
    return ready,restored
