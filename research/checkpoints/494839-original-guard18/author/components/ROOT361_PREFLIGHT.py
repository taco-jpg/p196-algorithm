    external=m["root361_copy"]
    copy_descriptor=json.loads(get_blob(external["descriptor"]))
    copy_plan=json.loads(get_blob(external["plan"]))
    copy_peer=json.loads(get_blob(external["independent_peer"]))
    require(copy_peer["status"]==external["peer_status"] and
            copy_peer["subject"]["helper"]==external["helper"] and
            copy_peer["subject"]["descriptor"]==external["descriptor"] and
            copy_peer["subject"]["interface"]==external["interface"] and
            copy_peer["subject"]["full_api"]==external["author_api"] and
            copy_descriptor["plan"]==external["plan"] and
            copy_descriptor["counts"]==external["counts"] and
            copy_descriptor["transport"]==external["transport"] and
            external["namespace_isolated"] is True and
            external["entry_function"]=="restore_root361_cofinal_copy" and
            all(external[k]==0 for k in ("source_compiler_invocations","provider_compiler_invocations",
                "checker_invocations","imported_type_audit_invocations","new_full_public_type_credit")) and
            external["counts"]["copy_modules"]==21 and
            external["counts"]["copied_object_bytes"]==8934672 and
            external["counts"]["full_public_type_audits_granted"]==0,
            "Closed isolated exact Root361 copy component with unchanged original scopes")
    get_blob(external["helper"]);get_blob(external["interface"])
    get_blob(external["scope_qualification"]);get_blob(external["original_scope_join"])
    external_by_module={row["module"]:row for row in copy_plan["providers"]}
    copy_rows=[external_by_module[name] for name in copy_descriptor["copy_modules"]]
    require(len(external_by_module)==22 and len(copy_rows)==21 and
            sum(row["object"]["bytes"] for row in copy_rows)==8934672,
            "Exact21 original additional providers; one Foundation reuse")
