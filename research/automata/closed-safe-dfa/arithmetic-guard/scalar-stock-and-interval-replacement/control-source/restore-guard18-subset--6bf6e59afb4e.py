def restore_guard18_subset(m, imports):
    """Copy the exact58 required original objects; preserve all original scopes."""
    import zlib
    d = json.loads(get_blob(m["guard18_snapshot"]))
    require(d["schema"] == "P196_ORIGINAL_GUARD19_EXACT_GUARD18_SUBSET_V1" and
            d["status"] == "EXACT_ORIGINAL_GUARD18_SUBSET_COPY_ONLY" and
            d["actual_source_compilations_allowed"] is False and
            d["passed_type_replay_allowed"] is False and
            d["automatic_retry_allowed"] is False and
            d["separate_official_object_checker"] is False and
            all(d[key] == 0 for key in ("source_compiler_invocations",
                "provider_compiler_invocations", "imported_type_audit_invocations",
                "original_endpoint_requests", "old_archive_downloads",
                "historical_registry_or_ledger_writes")),
            "Exact qualified-subset copy only")
    run = d["original_run"]
    require(run == {"run_id":53014964391, "job_id":164153765985,
                    "head":"b3771e3eed5b1439923dc3f6cfc81d29bb1f6f9c", "attempt":1},
            "Exact original Guard18 origin")
    docs = {}
    for key in ("batch", "cache", "inventory", "root_adoption", "root_review",
                "observer_qualification"):
        docs[d[key]["git_blob"]] = json.loads(get_blob(d[key]))
    b = docs[d["batch"]["git_blob"]]
    cache = docs[d["cache"]["git_blob"]]
    inventory = docs[d["inventory"]["git_blob"]]
    adoption = docs[d["root_adoption"]["git_blob"]]
    review = docs[d["root_review"]["git_blob"]]
    require(inventory["run_id"] == run["run_id"] and
            inventory["job_id"] == run["job_id"] and inventory["head"] == run["head"] and
            inventory["original_run_reexecutions"] == 0 and inventory["file_count"] == 1054,
            "Complete authenticated original Guard18 custody")
    members = {row["path"]:row["pin"] for row in inventory["files"]}
    require(len(members) == len(inventory["files"]) == 1054 and
            sum(pin["bytes"] for pin in members.values()) == inventory["raw_bytes"],
            "Exact complete original member catalogue")
    def member(item):
        require(members[item["path"]] == item["pin"], "Original member identity")
        return get_blob(item["pin"])
    controls = {key:json.loads(member(item))
                for key,item in d["control_members"].items()}
    require(d["control_members"]["batch"]["pin"] == d["batch"] and
            d["control_members"]["cache"]["pin"] == d["cache"] and
            d["control_members"]["manifest"]["pin"] == d["original_manifest"] and
            d["control_members"]["selection"]["pin"] == d["original_selection"] and
            d["control_members"]["authority"]["pin"] == d["original_authority"] and
            controls["activation"]["controller"] == d["original_controller"] and
            controls["activation"]["authority"] == d["original_authority"] and
            controls["activation"]["manifest"] == d["original_manifest"] and
            controls["activation"]["selection"] == d["original_selection"] and
            controls["manifest"]["runtime"] == m["runtime"] and
            controls["manifest"]["limits"] == m["limits"],
            "Exact executed controls, toolchain and limits")
    require(review["findings"] == [] and review["comparisons"] == len(review["checks"]) == 186 and
            all(row["pass"] is True for row in review["checks"]) and
            adoption["root_review"] == d["root_review"] and
            adoption["observer_qualification"] == d["observer_qualification"] and
            adoption["inventory"] == d["inventory"] and
            adoption["batch"] == d["batch"] and adoption["cache"] == d["cache"] and
            adoption["provider_or_source_replay"] == 0,
            "Exact closed Root original-evidence adoption")
    require(b["schema"] == "P196_ORIGINAL_GUARD18_COMPLETE_BATCH_V1" and
            b["manifest"] == d["original_manifest"] and b["selection"] == d["original_selection"] and
            b["run_id"] == run["run_id"] and b["head"] == run["head"] and b["attempt"] == 1 and
            [r["index"] for r in b["results"]] == list(range(5)) and
            [r["status"] for r in b["results"]] == ["REJECTED","PASS","PASS","REJECTED","PASS"] and
            b["uninvoked"] == [] and b["source_compiler_invocations"] ==
                b["new_guard_source_compiler_invocations"] == 5 and
            b["imported_type_audit_compiler_invocations"] == 3 and
            b["dependency_cache_compiler_invocations"] ==
                b["restored_provider_compiler_invocations"] ==
                b["prior_passed_type_audit_reexecutions"] == 0,
            "Exact original three full passes and two consumed source failures")
    require(cache["copied_dependency_count"] == len(cache["restored_rows"]) == 83 and
            len(cache["native_restored_rows"]) == 62 and
            len(cache["root361_restored_rows"]) == 21 and
            cache["restored_rows"] ==
                cache["native_restored_rows"] + cache["root361_restored_rows"] and
            cache["rows"] == [] and
            cache["root361_new_full_public_type_audits"] == 0 and
            len(cache["verified_new_guard_objects"]) == len(adoption["accepted"]) == 3 and
            adoption["counts"]["native_qualified_pool_objects"] == 65 and
            adoption["counts"]["combined_qualified_objects"] == 86,
            "Complete prior qualification retained; this restoration is only a subset")
    def pin3(pin):
        return {key:pin[key] for key in ("git_blob","bytes","sha256")}
    def resolve(locator):
        require(locator["document"] in (d["cache"], d["root_adoption"]),
                "Only exact current authority documents")
        value = docs[locator["document"]["git_blob"]]
        for key in locator["path"]:
            value = value[key]
        return value
    rows = d["rows"]
    require(len(rows) == len(d["provider_order"]) == 58 and
            len(set(d["provider_order"])) == 58 and
            [r["module"] for r in rows] == d["provider_order"] and
            [r["index"] for r in rows] == list(range(58)) and
            sum(r["object"]["bytes"] for r in rows) == 44989448 and
            d["counts"]["native"] == 37 and d["counts"]["external_original"] == 21 and
            d["counts"]["new_full_public_type_credit"] == 0 and
            imports.is_dir() and not any(imports.iterdir()),
            "Exact empty-cache58-object restoration")
    ready = {}
    restored = []
    carriers = OUT / "prior_object_carriers"
    carriers.mkdir(exist_ok=False)
    for row in rows:
        module = row["module"]
        require(re.fullmatch(r"P196(?:\.[A-Za-z_][A-Za-z0-9_]*)+", module) is not None and
                module not in ready and row["retain_complete_original_qualification_row"] is True and
                row["new_source_or_type_credit"] == 0 and
                all(name in ready or name in OFFICIAL_SDK_MODULES for name in row["imports"]),
                "Unique module and complete original import order")
        snapshot = resolve(row["snapshot_locator"])
        qualification = resolve(row["qualification_locator"])
        if row["kind"] == "ORIGINAL_GUARD18_SOURCE_AND_TYPES_PASS":
            target = next(t for t in controls["manifest"]["build_order"] if t["module"] == module)
            q = b["results"][target["index"]]
            require(qualification in adoption["accepted"] and qualification["module"] == module and
                    qualification["status"] == "ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
                    qualification["original_run"] == run and
                    q["status"] == "PASS" and q["usable_fresh_object"] is True and
                    q["original"]["status"] == "PASS" and q["original"]["exit_code"] == 0 and
                    q["original"]["adoptable_object"] is True and
                    q["original"]["candidate_object"] == qualification["object"] == row["object"] and
                    q["imported_type_audit"]["status"] == "PASS" and
                    q["imported_type_audit"]["exit_code"] == 0 and
                    q["imported_type_audit"]["source"] == target["public_type_audit"]["source"] and
                    q["imported_type_audit"]["public_type_count"] == target["public_type_count"] and
                    snapshot == {"module":module,"fresh":{
                        "index":target["index"],"source":target["source"],
                        "object":row["object"],"origin":"ORIGINAL_GUARD18_SOURCE_BUILD"}} and
                    pin3(qualification["source"]) == pin3(row["source"]),
                    "Exact required source-and-full-type-qualified parent")
        else:
            require(snapshot == qualification and snapshot["module"] == module and
                    pin3(snapshot["source"]) == pin3(row["source"]) and
                    snapshot["object"] == row["object"],
                    "Exact previously qualified source/object snapshot")
            if row["kind"] == "ROOT361_ORIGINAL_NAMED_AUDITS":
                require(snapshot in cache["root361_restored_rows"] and
                        snapshot["imports"] == row["imports"] and
                        snapshot["origin"]["no_compile"] is True and
                        snapshot["origin"]["no_replay"] is True and
                        snapshot["origin"]["full_public_type_audits_granted"] == 0,
                        "Original external named-audit scope; zero full-type credit")
            else:
                require(row["kind"] == "PRIOR_NATIVE_QUALIFICATION_COPIED_IN_GUARD18" and
                        snapshot in cache["native_restored_rows"],
                        "Original native scope preserved without replay")
        for name in row["imports"]:
            if name in ready:
                check((imports/(name.replace(".","/")+".olean")).read_bytes(),
                      ready[name]["object"], "Unchanged exact supplier "+name)
        transport = row["transport"]
        require(transport["object"] == row["object"], "Carrier retains the original object")
        payload = get_blob(transport["payload"])
        if transport["kind"] == "EXACT_ZLIB_ORIGINAL_OBJECT":
            carrier = json.loads(get_blob(transport["carrier_descriptor"]))
            require(module == "P196.Foundations.LychrelDigitSums" and
                    carrier["schema"] == "p196-exact-zlib-object-carrier-v1" and
                    carrier["algorithm"] == transport["algorithm"] == "zlib" and
                    carrier["compressed"] == transport["payload"] and
                    carrier["object"] == row["object"] and
                    row["object"]["bytes"] == 13922984 and
                    transport["retained_path"] == "prior_object_carriers/"+module+".olean.zlib",
                    "Documented exact Foundation compressed carrier, no raw-blob assumption")
            decoder = zlib.decompressobj()
            raw = decoder.decompress(payload, row["object"]["bytes"] + 1)
            require(decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail,
                    "Exactly one complete bounded zlib stream")
        else:
            require(transport["kind"] == "EXACT_RAW_GIT_OBJECT" and
                    transport["payload"] == row["object"] and
                    transport["retained_path"] == "prior_object_carriers/"+module+".olean",
                    "Exact published raw object carrier")
            raw = payload
        check(raw, row["object"], "Authenticated original object "+module)
        if "guard18_member" in transport:
            item = transport["guard18_member"]
            require(members[item["path"]] == item["pin"] == transport["payload"],
                    "Exact retained original Guard18 object member")
        dest = imports/(module.replace(".","/")+".olean")
        require(not dest.exists(), "No original object is replaced")
        dest.parent.mkdir(parents=True, exist_ok=True)
        for path,data,pin in ((dest,raw,row["object"]),
                              (OUT/transport["retained_path"],payload,transport["payload"])):
            with path.open("xb") as stream:
                stream.write(data);stream.flush();os.fsync(stream.fileno())
            path.chmod(0o444)
            check(path.read_bytes(), pin, "Exact copied and retained bytes "+module)
        folder = OUT/("restored_"+str(row["index"]))
        folder.mkdir(exist_ok=False)
        record = {
            "module":module,"source":row["source"],"object":row["object"],
            "status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",
            "kind":row["kind"],"original_snapshot":snapshot,
            "original_qualification":qualification,"retained_carrier":transport,
            "original_guard18_cache":d["cache"],"original_guard18_adoption":d["root_adoption"],
            "original_qualification_scope_unchanged":True,"new_full_public_type_credit":0,
            "source_compiler_invocations":0,"provider_compiler_invocations":0,
            "imported_type_audit_invocations":0,"original_endpoint_requests":0,
            "old_archive_downloads":0,"historical_registry_or_ledger_writes":0}
        save(folder/"RESTORE_RECEIPT.json",record);emit_cloud_files(folder)
        restored.append(record)
        ready[module]={"source":row["source"],"object":row["object"],
                       "index":row["index"],"origin":"ORIGINAL_GUARD18_QUALIFIED_SUBSET_COPIED"}
    require(len(ready) == len(restored) == 58 and
            sum(r["object"]["bytes"] for r in restored) == 44989448 and
            sum(r["kind"] == "ROOT361_ORIGINAL_NAMED_AUDITS" for r in restored) == 21,
            "All58 exact copied objects, unchanged original scopes")
    save(carriers/"CARRIER_CATALOG.json",{
        "schema":"P196_GUARD19_RETAINED_ORIGINAL_OBJECT_CARRIERS_V1",
        "descriptor":m["guard18_snapshot"],"rows":[r["transport"] for r in rows]})
    emit_cloud_files(carriers)
    save(OUT/"RESTORED_GUARD18_SUBSET.json",{
        "schema":"P196_ORIGINAL_GUARD19_EXACT_SUBSET_COPY_RESULT_V1",
        "descriptor":m["guard18_snapshot"],"rows":restored,
        "source_compiler_invocations":0,"provider_compiler_invocations":0,
        "imported_type_audit_invocations":0,"original_endpoint_requests":0,
        "old_archive_downloads":0,"historical_registry_or_ledger_writes":0})
    return ready, restored
