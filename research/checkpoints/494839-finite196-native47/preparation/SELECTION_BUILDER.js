function buildNative47SelectionBlock(input,H){
 const fixed=JSON.parse(input.fixed_targets.raw),q=JSON.parse(input.supplier_qualification.raw),p=JSON.parse(input.parent_interfaces.raw),peer=JSON.parse(input.parent_interface_peer.raw),u=JSON.parse(input.unentered_intake.raw),tb=JSON.parse(input.target_bindings.raw);
 const rows=fixed.build_order,J=x=>"json.loads("+JSON.stringify(JSON.stringify(x))+")",pick=(x,ks)=>Object.fromEntries(ks.map(k=>[k,x[k]]));
 const qs=q.subjects.map(s=>Object.fromEntries(Object.entries(s).filter(([k])=>!["qualified","pending"].includes(k))));
 const qkeys=["schema","status","authority","retained_actual225","root_selection","retained_seed","exact_current_target_selectors","counts","scope","source_compiler_invocations","imported_driver_invocations","native_invocations","ref_mutations","findings","retained_primary_authority","retained_native46_qualification","retained_native46_uninvoked","repaired_parent_interfaces","static","static_linkage"];
 const pkeys=["schema","authority","counts","source_changes","driver_changes","API_changes","native_invocations","retained_native46_parent_interfaces","contract_paths"];
 const rs=p.repair_interfaces.map(r=>Object.fromEntries(Object.entries(r).filter(([k])=>k!=="rows")));
 const adjuncts=[input.supplier_qualification.pin,input.parent_interfaces.pin,input.parent_interface_peer.pin,input.target_bindings.pin,input.unentered_intake.pin];
 if(rows.length!==10||q.subjects.length!==10||p.contracts.length!==171||p.contract_paths.length!==10||p.repair_interfaces.length!==2)throw Error("exact ten targets and complete current parent contracts");
 for(let i=0;i<10;i++)if(!H.equal([rows[i].module,rows[i].source,rows[i].public_type_audit.source,rows[i].api,rows[i].peer],[q.subjects[i].module,q.subjects[i].source,q.subjects[i].driver,q.subjects[i].API,q.subjects[i].peer]))throw Error("current supplier tuple "+i);
 if(!H.equal(q.static_linkage.target_bindings,input.target_bindings.pin)||!H.equal(tb.targets,q.targets)||!H.equal(q.repaired_parent_interfaces,input.parent_interfaces.pin)||!H.equal(q.retained_native46_uninvoked.input,input.unentered_intake.pin)||!H.equal(q.retained_native46_uninvoked.subjects,u.subjects))throw Error("exact current metadata companion joins");
 if(peer.findings.length||!H.equal(peer.subject.parent_interfaces,input.parent_interfaces.pin))throw Error("closed exact distinct current-parent peer");
 return `    # Ten exact fresh source/type/API/peer tuples under actual229/current1183.
    fresh_targets47 = ${J(rows)}
    require(m["build_order"] == fresh_targets47 and m["counts"] == EXPECTED_COUNTS == ${J(fixed.counts)},
        "Exact ten fresh tuples and 24 complete public types and ordered audits")
    require(CURRENT_CONSUMED_COUNT == 1183 and m["current_consumption"]["count"] == 1183 and
        len(m["current_consumption"]["excluded_source_ids"]) == 1183 and
        all(t["source"]["git_blob"] not in m["current_consumption"]["excluded_source_ids"] for t in fresh_targets47),
        "Actual1183 exclusions and ten unconsumed source identities")
    require(len(providers) == 229 and sum(p["object"]["bytes"] for p in providers) == 132088400 and
        m["current_parent_qualification"] == ${J(input.supplier_qualification.pin)} and
        m["current_source_metadata_adjuncts"] == ${J(adjuncts)},
        "Actual229 existing objects and exact reviewed current metadata companions")
    supplier47 = json.loads(get_blob(m["current_parent_qualification"]))
    require({k:supplier47[k] for k in ${J(qkeys)}} == ${J(pick(q,qkeys))} and
        supplier47["authority"]["providers"] == m["baseline"]["actual229"] and
        supplier47["authority"]["current"] == m["current_consumption"]["authority"] and
        supplier47["source_compiler_invocations"] == supplier47["imported_driver_invocations"] == supplier47["native_invocations"] == supplier47["ref_mutations"] == 0 and
        supplier47["findings"] == [] and len(supplier47["subjects"]) == 10,
        "Complete exact current229 qualification and literal historical snapshots")
    supplier_checks47 = json.loads(get_blob(supplier47["static"]["checks"]))
    require(supplier_checks47["comparisons"] == 3844 and len(supplier_checks47["checks"]) == 3844 and
        supplier_checks47["findings"] == [] and supplier_checks47["source_invocations"] == supplier_checks47["type_invocations"] == supplier_checks47["native_invocations"] == 0 and
        all(c["ok"] is True for c in supplier_checks47["checks"]),
        "Closed complete supplier static report with zero actual invocations")
    target_bindings47 = json.loads(get_blob(${J(input.target_bindings.pin)}))
    require(target_bindings47["targets"] == supplier47["targets"] and
        target_bindings47["exact_current_target_selectors"] == supplier47["exact_current_target_selectors"] == ${J(input.fixed_targets.pin)} and
        target_bindings47["retained_original_manifest46"] == m["baseline"]["native46_original_manifest"],
        "Complete current source/type/API selectors retain exact original46 provenance")
    parent_interfaces47 = json.loads(get_blob(${J(input.parent_interfaces.pin)}))
    parent_peer47 = json.loads(get_blob(${J(input.parent_interface_peer.pin)}))
    require({k:parent_interfaces47[k] for k in ${J(pkeys)}} == ${J(pick(p,pkeys))} and
        parent_interfaces47["authority"] == supplier47["authority"] and
        parent_peer47 == ${J(peer)} and parent_peer47["subject"]["parent_interfaces"] == ${J(input.parent_interfaces.pin)} and
        parent_peer47["findings"] == [] and len(parent_interfaces47["contracts"]) == 171 and
        len(parent_interfaces47["consumer_contract_bindings"]) == 8 and len(parent_interfaces47["contract_paths"]) == 10 and
        len(parent_interfaces47["repair_interfaces"]) == 2,
        "Whole pinned current-parent packet and distinct review preserve both reviewed changed used proof bodies")
    repair_by_module47 = {r["module"]:r for r in parent_interfaces47["repair_interfaces"]}
    repaired_summaries47 = ${J(rs)}
    repair_positions47 = [[0,3],[3,7]]
    for k47, r47 in enumerate(parent_interfaces47["repair_interfaces"]):
        ni47, oi47 = repair_positions47[k47]
        rt47 = fresh_targets47[ni47]
        ri47 = json.loads(get_blob(r47["source_inverse"]))
        require({k:v for k,v in r47.items() if k != "rows"} == repaired_summaries47[k47] and
            r47["module"] == rt47["module"] and r47["after"] == rt47["source"] and
            r47["driver"] == rt47["public_type_audit"]["source"] == prior_manifest46["build_order"][oi47]["public_type_audit"]["source"] and
            r47["before"] == prior_manifest46["build_order"][oi47]["source"] and
            r47["current_API"] == rt47["api"] and r47["current_full_peer"] == rt47["peer"] and
            r47["all_headers_literal"] is True and r47["non_theorem_definitions_literal"] is True and
            ri47["before"] == r47["before"] and ri47["after"] == r47["after"] and
            identity(ri47["full_before_utf8"].encode("utf-8")) == r47["before"] and
            identity(ri47["full_after_utf8"].encode("utf-8")) == r47["after"] and
            get_blob(r47["before"]) == ri47["full_before_utf8"].encode("utf-8") and
            get_blob(r47["after"]) == ri47["full_after_utf8"].encode("utf-8"),
            "Each repair binds complete before/after bytes, unchanged driver and exact current API/peer")
        for hr47 in r47["rows"]:
            hb47, ha47 = hr47["before"], hr47["after"]
            require(hr47["full_header_literal"] is True and hb47["full_header"] == ha47["full_header"] and
                hr47["whole_declaration_literal"] == (hb47["full_declaration"] == ha47["full_declaration"]) and
                ri47["full_before_utf8"].encode("utf-16-le")[2*hb47["source_start_utf16"]:2*hb47["source_end_utf16"]] == hb47["full_declaration"].encode("utf-16-le") and
                ri47["full_after_utf8"].encode("utf-16-le")[2*ha47["source_start_utf16"]:2*ha47["source_end_utf16"]] == ha47["full_declaration"].encode("utf-16-le") and
                (hr47["whole_declaration_literal"] is True or (ha47["private"] is False and re.search(r"\\btheorem\\s+", ha47["full_header"]))),
                "All repaired headers and exact UTF16 source extents retain only the reviewed public proof changes")
    require(sum(len(r["rows"]) for r in parent_interfaces47["repair_interfaces"]) == 11,
        "All eleven repaired declaration headers are present")
    supplier_subjects47 = ${J(qs)}
    for i47, s47 in enumerate(supplier47["subjects"]):
        t47 = fresh_targets47[i47]
        require({k:v for k,v in s47.items() if k not in ["qualified", "pending"]} == supplier_subjects47[i47] and
            s47["index"] == i47 and s47["module"] == t47["module"] and s47["source"] == t47["source"] and
            s47["driver"] == t47["public_type_audit"]["source"] and s47["API"] == s47["primary_API"] == t47["api"] and
            s47["peer"] == t47["peer"] and s47["peer_status"] == t47["peer_status"] and
            s47["authority"] == supplier47["authority"] and s47["own_status"] == "SOURCE_ONLY_UNCOMPILED" and
            len(s47["qualified"]) == s47["counts"]["qualified"] and len(s47["pending"]) == s47["counts"]["pending"] and
            s47["counts"]["own"] == 1 and s47["counts"]["total"] == len(s47["qualified"]) + len(s47["pending"]) + 1 and
            s47["full_public_type_count"] == t47["public_type_audit"]["public_type_count"] and
            s47["ordered_axiom_audits"] == s47["source_audit_projection"]["qualified"] == t47["audits"],
            "Each selected source/type/API/peer retains its entire qualified and pending supplier scope")
        for a47 in s47["qualified"]:
            qa47 = a47["qualification"]
            require(qa47["authority"] == m["baseline"]["actual229"] and qa47["path"] == ["providers", qa47["provider_index"]] and
                0 <= qa47["provider_index"] < 229 and qa47["status"] == "QUALIFIED_ACTUAL229" and
                a47["record"] == providers[qa47["provider_index"]] and a47["module"] == a47["record"]["module"] and
                a47["source"] == a47["record"]["source"] and a47["object"] == a47["record"]["object"],
                "Every qualified reference joins its entire actual229 source/object row literally")
        for a47 in s47["pending"]:
            require(0 <= a47["selected_index"] < i47, "Pending parent precedes the selected child")
            pt47 = fresh_targets47[a47["selected_index"]]
            require(a47["module"] == pt47["module"] and a47["source"] == pt47["source"] and
                a47["driver"] == pt47["public_type_audit"]["source"] and a47["API"] == a47["primary_API"] == pt47["api"] and
                a47["peer"] == pt47["peer"] and a47["peer_status"] == pt47["peer_status"] and
                a47["status"] == "REVIEWED_PENDING_NATIVE_SAME_SELECTION",
                "Every pending reference binds the exact earlier source/type/API/peer tuple")
            if a47["historical_source"] != a47["source"]:
                rr47 = repair_by_module47[a47["module"]]
                require(a47["historical_source"] == rr47["before"] and a47["source"] == rr47["after"] and
                    a47["current_source_resolution"] == {"kind":"MEASURED_REPAIR_PUBLIC_INTERFACE_RETAINED",
                        "source_inverse":rr47["source_inverse"],"current_full_peer":rr47["current_full_peer"]},
                    "Changed pending owner uses its exact reviewed full-source inverse and peer")
    require(sum(len(s["qualified"]) for s in supplier47["subjects"]) == 345 and
        sum(len(s["pending"]) for s in supplier47["subjects"]) == 16,
        "Complete 345 qualified and sixteen earlier-selected pending references")
    source_bytes_by_module47 = {}
    owner_by_module47 = {}
    require(len(supplier47["qualified_suppliers"]) == 51 and len(supplier47["selected_pending_suppliers"]) == 10,
        "All 51 distinct qualified and ten selected owners are present")
    for ow47 in supplier47["qualified_suppliers"]:
        require(0 <= ow47["provider_index"] < 229, "Qualified owner index is within actual229")
        op47 = providers[ow47["provider_index"]]
        ob47 = ow47["full_source_utf8"].encode("utf-8")
        require(ow47["status"] == "QUALIFIED_ACTUAL229" and ow47["provider_row"] == op47 and ow47["module"] == op47["module"] and
            ow47["source"] == op47["source"] == identity(ob47) and ow47["object"] == op47["object"] and
            ow47["imports"] == op47["imports"] == imports_of(ob47) and ow47["module"] not in owner_by_module47,
            "Complete qualified owner source bytes retain their admitted object and imports")
        source_bytes_by_module47[ow47["module"]] = ob47
        owner_by_module47[ow47["module"]] = {"module":ow47["module"],"status":"QUALIFIED_ACTUAL229",
            "provider_index":ow47["provider_index"],"source":ow47["source"],"object":ow47["object"]}
    for ow47 in supplier47["selected_pending_suppliers"]:
        require(0 <= ow47["selected_index"] < 10, "Selected owner index is within fixed ten")
        ot47 = fresh_targets47[ow47["selected_index"]]
        require(ow47["status"] == "SELECTED_FRESH_NATIVE47_PENDING" and ow47["module"] == ot47["module"] and
            ow47["source"] == ot47["source"] and ow47["driver"] == ot47["public_type_audit"]["source"] and
            ow47["API"] == ot47["api"] and ow47["peer"] == ot47["peer"] and ow47["imports"] == ot47["imports"] and
            ow47["module"] not in owner_by_module47,
            "Every fresh owner retains its exact source/type/API/peer identity and no admitted object")
        source_bytes_by_module47[ow47["module"]] = get_blob(ow47["source"])
        owner_by_module47[ow47["module"]] = {k:ow47[k] for k in ["module","status","selected_index","source","driver","API","peer"]}
    require(len(source_bytes_by_module47) == len(owner_by_module47) == 61, "All complete current owner sources are unique")
    contract_arrays47 = []
    for cp47 in parent_interfaces47["contract_paths"]:
        ct47 = fresh_targets47[cp47["selected_index"]]
        require(cp47["module"] == ct47["module"] and cp47["API"] == ct47["api"],
            "Every defining-contract path binds its exact frozen consumer API")
        contract_arrays47.append(select_path(json.loads(get_blob(cp47["API"])),cp47["path"]))
    require(sum(len(a) for a in contract_arrays47) == 171 and
        len(set((c["consumer_index"],c["contract_index"]) for c in parent_interfaces47["contracts"])) == 171,
        "All defining-contract array positions occur exactly once")
    for c47 in parent_interfaces47["contracts"]:
        hc47, nc47 = c47["historical_contract"], c47["current_contract"]
        co47 = owner_by_module47[nc47["module"]]
        cb47 = source_bytes_by_module47[nc47["module"]]
        require(c47["consumer_module"] == fresh_targets47[c47["consumer_index"]]["module"] and
            c47["retained_consumer_API"] == fresh_targets47[c47["consumer_index"]]["api"] and
            contract_arrays47[c47["consumer_index"]][c47["contract_index"]] == hc47 and
            c47["current_owner"] == co47 and nc47["source"] == co47["source"] and
            c47["qualified_name"] == hc47["qualified_name"] == nc47["qualified_name"] and
            c47["header_literal"] is True and hc47["full_header"] == nc47["full_header"] and
            identity(nc47["full_header"].encode("utf-8")) == nc47["header_identity"] == hc47["header_identity"] and
            identity(hc47["full_declaration"].encode("utf-8")) == hc47["declaration_identity"] and
            identity(nc47["full_declaration"].encode("utf-8")) == nc47["declaration_identity"] and
            c47["body_literal"] == (hc47["full_declaration"] == nc47["full_declaration"]) and
            c47["source_rebound"] == (hc47["source"] != nc47["source"]) and
            cb47[nc47["source_start_byte"]:nc47["source_end_byte"]] == nc47["full_declaration"].encode("utf-8"),
            "Every complete used header/body binds the literal primary contract and exact current owner source extent")
        if c47["body_literal"] is False:
            rr47 = repair_by_module47[nc47["module"]]
            require(hc47["source"] == rr47["before"] and nc47["source"] == rr47["after"] and co47["peer"] == rr47["current_full_peer"] and
                any(x["before"]["full_declaration"] == hc47["full_declaration"] and x["after"]["full_declaration"] == nc47["full_declaration"] and
                    x["full_header_literal"] is True for x in rr47["rows"]),
                "Changed used proof body has the exact full-header-preserving reviewed source repair")
    require(sum(1 for c in parent_interfaces47["contracts"] if c["body_literal"]) == 169 and
        sum(1 for c in parent_interfaces47["contracts"] if not c["body_literal"]) == 2 and
        sum(1 for c in parent_interfaces47["contracts"] if c["source_rebound"]) == 8,
        "Exactly 171 literal headers,169 literal used bodies,two reviewed changed used bodies and eight owner substitutions")
    for bc47 in parent_interfaces47["consumer_contract_bindings"]:
        require(any(c["consumer_module"] == bc47["consumer"] and c["retained_consumer_API"] == bc47["consumer_API"] and
            c["contract_index"] == bc47["contract_index"] and c["qualified_name"] == bc47["qualified_name"] and
            c["historical_contract"] == bc47["historical_contract"] and c["current_contract"] == bc47["selected_contract"] and
            c["current_owner"] == bc47["current_owner"] and c["source_rebound"] is True and
            bc47["full_source_header_literal"] is True and bc47["whole_declaration_literal"] == c["body_literal"] and
            bc47["primary_consumer_API_unchanged"] is True for c in parent_interfaces47["contracts"]),
            "Each additive consumer binding matches its complete current contract row")
    unentered_intake47 = json.loads(get_blob(${J(input.unentered_intake.pin)}))
    require(unentered_intake47 == ${J(u)} and supplier47["retained_native46_uninvoked"]["input"] == ${J(input.unentered_intake.pin)} and
        supplier47["retained_native46_uninvoked"]["subjects"] == unentered_intake47["subjects"] and len(unentered_intake47["subjects"]) == 3,
        "Three unchanged selected sources retain complete explicit-uninvoked identity evidence")
    prior_adoption47 = json.loads(get_blob(supplier47["authority"]["adoption"]))
    for u47 in unentered_intake47["subjects"]:
        old_target47 = prior_manifest46["build_order"][u47["prior_native46_index"]]
        new_target47 = fresh_targets47[u47["selected_index"]]
        original_uninvoked47 = json.loads(get_blob(u47["original_uninvoked"]["pin"]))
        require(u47["source"] == old_target47["source"] == new_target47["source"] and
            u47["driver"] == old_target47["public_type_audit"]["source"] == new_target47["public_type_audit"]["source"] and
            u47["complete_disposition"] in prior_adoption47["uninvoked"] and u47["source_and_type_entries"] == 0 and
            u47["observer_result"] == m["baseline"]["native46_observation"] and original_uninvoked47["index"] == u47["prior_native46_index"] and
            original_uninvoked47["module"] == u47["module"] == new_target47["module"] and original_uninvoked47["source"] == u47["source"] and
            original_uninvoked47["status"] == "EXPLICIT_UNINVOKED" and original_uninvoked47["compiler_invocations"] == 0,
            "Unchanged child joins exact original46 zero-entry evidence with no successful source reentry")
`;
}