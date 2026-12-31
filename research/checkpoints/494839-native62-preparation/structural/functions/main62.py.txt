def main62():
    require(NATIVE62_PLAN_STATUS=="ROOT_FROZEN_NATIVE62_TERMINAL_CONTINUATION",
            "Unactivated Native62 requires exact complete61 evidence, exact selected source cohort and Root freeze")
    require(NATIVE42_PLAN_STATUS=="ROOT_FROZEN_NATIVE42_COMPLETE_CONTINUATION",
            "Unactivated Native42: exact original evidence and Root freeze are absent")
    raw=(HERE/"RESTORE_MANIFEST.json").read_bytes();m=json.loads(raw)
    require([x["source"]["git_blob"] for x in m["subjects"]]==NATIVE62_TARGETS,"Only the exact Root-frozen Native62 subjects")
    require(m["limits"]=={"timeout_seconds":1200,"address_space_bytes":6442450944,"jobs":1},"Unchanged limits")
    require(m["provider_count"]==NATIVE62_PROVIDER_COUNT,"Frozen accepted cone")
    require(type(NATIVE62_FROZEN_TARGET_COUNT) is int and NATIVE62_FROZEN_TARGET_COUNT>0,"Root must freeze the unactivated Native62 template")
    require(len(NATIVE62_TARGETS)==NATIVE62_FROZEN_TARGET_COUNT and len(set(NATIVE62_TARGETS))==NATIVE62_FROZEN_TARGET_COUNT,"Unique source identities")
    planned={r["module"] for r in m["providers"]}|set(OFFICIAL_SDK_MODULES)
    require(not set(NATIVE62_TARGETS)&{r["source"]["git_blob"] for r in m["providers"]},"No accepted source reentry")
    for target in m["subjects"]:
        require(target["module"] not in planned,"New module only")
        require(all(n in planned for n in target["imports"]),"Closed topological import graph")
        planned.add(target["module"])
    guard62(raw,json.loads((HERE/"ACTIVATE.json").read_bytes()))
    (OUT/"RESTORE_MANIFEST.json").write_bytes(raw)
    lean=install_runtime(m);sdk=official_sdk_modules(lean,m);imports=restore(m);results=[];blocked=[];installed=[]
    available={r["module"] for r in m["providers"]}|sdk
    emit_cloud_files(OUT)
    for index,target in enumerate(m["subjects"]):
        missing=[n for n in target["imports"] if n not in available]
        if missing:
            record={"status":"UNINVOKED_MISSING_ACCEPTED_SUPPLIER","module":target["module"],
                    "source":target["source"],"missing_modules":missing,"original_invocations":0}
            blocked.append(record)
            folder=OUT/("source_"+str(index));folder.mkdir(exist_ok=False)
            save(folder/"UNINVOKED.json",record);emit_cloud_files(folder)
            continue
        result=invoke(target,m["limits"],lean,imports,index);results.append(result)
        if result["status"]=="PASS":
            require(result["adoptable_object"] is True,"New supplier adoption")
            obj=OUT/("source_"+str(index))/(target["module"].split(".")[-1]+".olean")
            data=check(obj.read_bytes(),result["candidate_object"],"New audited supplier")
            destination=imports/(target["module"].replace(".","/")+".olean")
            require(destination.resolve().is_relative_to(imports.resolve()),"New destination escape")
            require(not destination.exists(),"Never replace accepted provider")
            destination.parent.mkdir(parents=True,exist_ok=True)
            with destination.open("xb") as f:
                f.write(data);f.flush();os.fsync(f.fileno())
            destination.chmod(0o444)
            available.add(target["module"])
            record={"module":target["module"],"source":target["source"],
                    "object":result["candidate_object"],"audits":result["printed_axioms"],
                    "mode":"0444","accepted_provider_invocations":0}
            installed.append(record)
            save(OUT/("source_"+str(index))/"INSTALLED_SUPPLIER.json",record)
        emit_cloud_files(OUT/("source_"+str(index)))
    save(OUT/"BATCH_RECEIPT.json",{"results":results,"selected_source_count":len(NATIVE62_TARGETS),
        "uninvoked":[x["source"]["git_blob"] for x in blocked],"blocked":blocked,
        "installed_new_suppliers":installed,
        "accepted_provider_invocations":0,"automatic_reentry_allowed":False})
    emit_cloud_files(OUT)
    return 0 if len(results)==len(NATIVE62_TARGETS) and not blocked and all(x["status"]=="PASS" for x in results) else 1

