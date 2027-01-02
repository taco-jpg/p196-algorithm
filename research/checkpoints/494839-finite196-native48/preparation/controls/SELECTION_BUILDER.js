function buildNative48SelectionBlock(input,H){
 const fixed=JSON.parse(input.fixed_targets.raw),q=JSON.parse(input.supplier_qualification.raw),p=JSON.parse(input.parent_interfaces.raw),peer=JSON.parse(input.parent_interface_peer.raw),u=JSON.parse(input.unentered_intake.raw),tb=JSON.parse(input.target_bindings.raw);
 const rows=fixed.build_order,J=x=>"json.loads("+JSON.stringify(JSON.stringify(x))+")",pick=(x,ks)=>Object.fromEntries(ks.map(k=>[k,x[k]]));
 const qs=q.subjects.map(s=>Object.fromEntries(Object.entries(s).filter(([k])=>!["qualified","pending"].includes(k))));
 const qkeys=["schema","status","authority","retained_actual229","root_selection","retained_seed","exact_current_target_selectors","counts","scope","source_compiler_invocations","imported_driver_invocations","native_invocations","ref_mutations","findings","retained_primary_authority","retained_native47_qualification","retained_native47_uninvoked","retained_native47_parent_interfaces","fourclock_effective_parent","repaired_parent_interfaces","static","static_linkage"];
 const pkeys=["schema","authority","counts","source_changes","driver_changes","API_changes","native_invocations","retained_native47_parent_interfaces","retained_native47_parent_peer","retained_native47_qualification","retained_fourclock_effective_parent","contract_paths"];
 const changed=p.repair_interfaces.map(r=>r.rows.filter(x=>x.whole_declaration_literal===false));
 const overlay=JSON.parse(input.four_overlay.raw),overlayPeer=JSON.parse(input.four_overlay_peer.raw),overlayJoin=JSON.parse(input.four_peer_join.raw);
 const rs=p.repair_interfaces.map(r=>Object.fromEntries(Object.entries(r).filter(([k])=>k!=="rows")));
 const adjuncts=[input.supplier_qualification.pin,input.parent_interfaces.pin,input.parent_interface_peer.pin,input.target_bindings.pin,input.unentered_intake.pin];
 if(rows.length!==9||q.subjects.length!==9||p.contracts.length!==126||p.contract_paths.length!==9||p.repair_interfaces.length!==2)throw Error("exact nine targets and complete current parent contracts");
 for(let i=0;i<9;i++)if(!H.equal([rows[i].module,rows[i].source,rows[i].public_type_audit.source,rows[i].api,rows[i].peer],[q.subjects[i].module,q.subjects[i].source,q.subjects[i].driver,q.subjects[i].API,q.subjects[i].peer]))throw Error("current supplier tuple "+i);
 if(!H.equal(q.static_linkage.target_bindings,input.target_bindings.pin)||!H.equal(tb.targets,q.targets)||!H.equal(q.repaired_parent_interfaces,input.parent_interfaces.pin)||!H.equal(q.retained_native47_uninvoked.input,input.unentered_intake.pin)||!H.equal(q.retained_native47_uninvoked.subjects,u.subjects))throw Error("exact current metadata companion joins");
 if(peer.findings.length||peer.status!=="CLOSED_CURRENT233_PARENT_INTERFACE_REVIEW_PENDING_NATIVE"||!H.equal(peer.subject,{parent_interfaces:input.parent_interfaces.pin,qualification:input.supplier_qualification.pin,target_bindings:input.target_bindings.pin,fixed_targets:input.fixed_targets.pin}))throw Error("closed exact distinct current-parent peer");
 if(!H.equal(changed.map(a=>a.map(x=>[x.name,x.before.private,x.after.private])),[[["returned_scalar_core_legal_calendar_with_growth",false,false]],[["middle_ge",true,true]]]))throw Error("exact two reviewed proof repairs with truthful visibility");
 if(!H.equal(q.fourclock_effective_parent.packet,input.four_overlay.pin)||!H.equal(q.fourclock_effective_parent.peer,input.four_overlay_peer.pin)||!H.equal(q.fourclock_effective_parent.current_parent_peer_join,input.four_peer_join.pin))throw Error("exact FourClock effective overlay and closed peer joins");
 return `    # Nine exact fresh source/type/API/peer tuples under actual233/current1189.
    fresh_targets48 = ${J(rows)}
    require(m["build_order"] == fresh_targets48 and m["counts"] == EXPECTED_COUNTS == ${J(fixed.counts)},
        "Exact nine fresh tuples, 18 complete public types and 16 ordered audits")
    require(CURRENT_CONSUMED_COUNT == 1189 and m["current_consumption"]["count"] == 1189 and
        len(m["current_consumption"]["excluded_source_ids"]) == 1189 and
        all(t["source"]["git_blob"] not in m["current_consumption"]["excluded_source_ids"] for t in fresh_targets48),
        "Actual1189 exclusions and nine unconsumed source identities")
    require(len(providers) == 233 and sum(p["object"]["bytes"] for p in providers) == 134077296 and
        m["current_parent_qualification"] == ${J(input.supplier_qualification.pin)} and
        m["current_source_metadata_adjuncts"] == ${J(adjuncts)},
        "Actual233 existing objects and exact reviewed current metadata companions")
    supplier48 = json.loads(get_blob(m["current_parent_qualification"]))
    require({k:supplier48[k] for k in ${J(qkeys)}} == ${J(pick(q,qkeys))} and
        supplier48["authority"]["providers"] == m["baseline"]["actual233"] and
        supplier48["authority"]["current"] == m["current_consumption"]["authority"] and
        supplier48["source_compiler_invocations"] == supplier48["imported_driver_invocations"] == supplier48["native_invocations"] == supplier48["ref_mutations"] == 0 and
        supplier48["findings"] == [] and len(supplier48["subjects"]) == 9,
        "Complete exact current233 qualification and literal historical snapshots")
    supplier_checks48 = json.loads(get_blob(supplier48["static"]["checks"]))
    require(supplier_checks48["comparisons"] == 3391 and len(supplier_checks48["checks"]) == 3391 and
        supplier_checks48["findings"] == [] and supplier_checks48["source_invocations"] == supplier_checks48["type_invocations"] == supplier_checks48["native_invocations"] == 0 and
        all(c["ok"] is True for c in supplier_checks48["checks"]),
        "Closed complete supplier static report with zero actual invocations")
    target_bindings48 = json.loads(get_blob(${J(input.target_bindings.pin)}))
    require(target_bindings48["targets"] == supplier48["targets"] and
        target_bindings48["exact_current_target_selectors"] == supplier48["exact_current_target_selectors"] == ${J(input.fixed_targets.pin)} and
        target_bindings48["retained_original_manifest47"] == m["baseline"]["native47_original_manifest"],
        "Complete current source/type/API selectors retain exact original47 provenance")
    parent_interfaces48 = json.loads(get_blob(${J(input.parent_interfaces.pin)}))
    parent_peer48 = json.loads(get_blob(${J(input.parent_interface_peer.pin)}))
    require({k:parent_interfaces48[k] for k in ${J(pkeys)}} == ${J(pick(p,pkeys))} and
        parent_interfaces48["authority"] == supplier48["authority"] and
        parent_peer48 == ${J(peer)} and parent_peer48["subject"]["parent_interfaces"] == ${J(input.parent_interfaces.pin)} and
        parent_peer48["findings"] == [] and len(parent_interfaces48["contracts"]) == 126 and
        len(parent_interfaces48["consumer_contract_bindings"]) == 7 and len(parent_interfaces48["contract_paths"]) == 9 and
        len(parent_interfaces48["repair_interfaces"]) == 2,
        "Whole pinned current-parent packet and distinct review preserve both reviewed changed used proof bodies")
    require(parent_interfaces48["retained_native47_parent_interfaces"] == prior_manifest47["current_source_metadata_adjuncts"][1] and
        parent_interfaces48["retained_native47_parent_peer"] == prior_manifest47["current_source_metadata_adjuncts"][2] and
        parent_interfaces48["retained_native47_qualification"] == prior_manifest47["current_parent_qualification"] and
        supplier48["retained_native47_parent_interfaces"] == {"packet":parent_interfaces48["retained_native47_parent_interfaces"],
            "qualification":parent_interfaces48["retained_native47_qualification"],"peer":parent_interfaces48["retained_native47_parent_peer"]} and
        parent_interfaces48["retained_fourclock_effective_parent"] == supplier48["fourclock_effective_parent"],
        "Current effective parents retain the complete already validated prior47 packet and separate FourClock overlay")
    repair_by_module48 = {r["module"]:r for r in parent_interfaces48["repair_interfaces"]}
    reviewed_changed_rows48 = ${J(changed)}
    repaired_summaries48 = ${J(rs)}
    repair_positions48 = [[0,1],[3,5]]
    for k48, r48 in enumerate(parent_interfaces48["repair_interfaces"]):
        ni48, oi48 = repair_positions48[k48]
        rt48 = fresh_targets48[ni48]
        ri48 = json.loads(get_blob(r48["source_inverse"]))
        require({k:v for k,v in r48.items() if k != "rows"} == repaired_summaries48[k48] and
            r48["module"] == rt48["module"] and r48["after"] == rt48["source"] and
            r48["driver"] == rt48["public_type_audit"]["source"] == prior_manifest47["build_order"][oi48]["public_type_audit"]["source"] and
            r48["before"] == prior_manifest47["build_order"][oi48]["source"] and
            r48["current_API"] == rt48["api"] and r48["current_full_peer"] == rt48["peer"] and
            r48["all_headers_literal"] is True and r48["non_theorem_definitions_literal"] is True and
            ri48["before"] == r48["before"] and ri48["after"] == r48["after"] and
            identity(ri48["full_before_utf8"].encode("utf-8")) == r48["before"] and
            identity(ri48["full_after_utf8"].encode("utf-8")) == r48["after"] and
            get_blob(r48["before"]) == ri48["full_before_utf8"].encode("utf-8") and
            get_blob(r48["after"]) == ri48["full_after_utf8"].encode("utf-8"),
            "Each repair binds complete before/after bytes, unchanged driver and exact current API/peer")
        for hr48 in r48["rows"]:
            hb48, ha48 = hr48["before"], hr48["after"]
            require(hr48["full_header_literal"] is True and hb48["full_header"] == ha48["full_header"] and
                hr48["whole_declaration_literal"] == (hb48["full_declaration"] == ha48["full_declaration"]) and
                ri48["full_before_utf8"].encode("utf-16-le")[2*hb48["source_start_utf16"]:2*hb48["source_end_utf16"]] == hb48["full_declaration"].encode("utf-16-le") and
                ri48["full_after_utf8"].encode("utf-16-le")[2*ha48["source_start_utf16"]:2*ha48["source_end_utf16"]] == ha48["full_declaration"].encode("utf-16-le") and
                (hb48["name"] == ha48["name"] == hr48["name"] and hb48["private"] == ha48["private"]) and
                (hr48["whole_declaration_literal"] is True or (hr48 in reviewed_changed_rows48[k48] and re.search(r"\\btheorem\\s+", ha48["full_header"]))),
                "All repaired headers and exact UTF16 source extents retain only the two exact reviewed proof changes and their original visibility")
    require(sum(len(r["rows"]) for r in parent_interfaces48["repair_interfaces"]) == 13,
        "All thirteen repaired declaration headers are present")
    supplier_subjects48 = ${J(qs)}
    for i48, s48 in enumerate(supplier48["subjects"]):
        t48 = fresh_targets48[i48]
        require({k:v for k,v in s48.items() if k not in ["qualified", "pending"]} == supplier_subjects48[i48] and
            s48["index"] == i48 and s48["module"] == t48["module"] and s48["source"] == t48["source"] and
            s48["driver"] == t48["public_type_audit"]["source"] and s48["API"] == s48["primary_API"] == t48["api"] and
            s48["peer"] == t48["peer"] and s48["peer_status"] == t48["peer_status"] and
            s48["authority"] == supplier48["authority"] and s48["own_status"] == "SOURCE_ONLY_UNCOMPILED" and
            len(s48["qualified"]) == s48["counts"]["qualified"] and len(s48["pending"]) == s48["counts"]["pending"] and
            s48["counts"]["own"] == 1 and s48["counts"]["total"] == len(s48["qualified"]) + len(s48["pending"]) + 1 and
            s48["full_public_type_count"] == t48["public_type_audit"]["public_type_count"] and
            s48["ordered_axiom_audits"] == s48["source_audit_projection"]["qualified"] == t48["audits"],
            "Each selected source/type/API/peer retains its entire qualified and pending supplier scope")
        for a48 in s48["qualified"]:
            qa48 = a48["qualification"]
            require(qa48["authority"] == m["baseline"]["actual233"] and qa48["path"] == ["providers", qa48["provider_index"]] and
                0 <= qa48["provider_index"] < 233 and qa48["status"] == "QUALIFIED_ACTUAL233" and
                a48["record"] == providers[qa48["provider_index"]] and a48["module"] == a48["record"]["module"] and
                a48["source"] == a48["record"]["source"] and a48["object"] == a48["record"]["object"],
                "Every qualified reference joins its entire actual233 source/object row literally")
        for a48 in s48["pending"]:
            require(0 <= a48["selected_index"] < i48, "Pending parent precedes the selected child")
            pt48 = fresh_targets48[a48["selected_index"]]
            require(a48["module"] == pt48["module"] and a48["source"] == pt48["source"] and
                a48["driver"] == pt48["public_type_audit"]["source"] and a48["API"] == a48["primary_API"] == pt48["api"] and
                a48["peer"] == pt48["peer"] and a48["peer_status"] == pt48["peer_status"] and
                a48["status"] == "REVIEWED_PENDING_NATIVE_SAME_SELECTION",
                "Every pending reference binds the exact earlier source/type/API/peer tuple")
            if a48["historical_source"] != a48["source"]:
                rr48 = repair_by_module48[a48["module"]]
                require(a48["historical_source"] == rr48["before"] and a48["source"] == rr48["after"] and
                    a48["current_source_resolution"] == {"kind":"MEASURED_REPAIR_PUBLIC_INTERFACE_RETAINED",
                        "source_inverse":rr48["source_inverse"],"current_full_peer":rr48["current_full_peer"]},
                    "Changed pending owner uses its exact reviewed full-source inverse and peer")
    require(sum(len(s["qualified"]) for s in supplier48["subjects"]) == 294 and
        sum(len(s["pending"]) for s in supplier48["subjects"]) == 12,
        "Complete 294 qualified and twelve earlier-selected pending references")
    source_bytes_by_module48 = {}
    owner_by_module48 = {}
    require(len(supplier48["qualified_suppliers"]) == 55 and len(supplier48["selected_pending_suppliers"]) == 9,
        "All 55 distinct qualified and nine selected owners are present")
    for ow48 in supplier48["qualified_suppliers"]:
        require(0 <= ow48["provider_index"] < 233, "Qualified owner index is within actual233")
        op48 = providers[ow48["provider_index"]]
        ob48 = ow48["full_source_utf8"].encode("utf-8")
        require(ow48["status"] == "QUALIFIED_ACTUAL233" and ow48["provider_row"] == op48 and ow48["module"] == op48["module"] and
            ow48["source"] == op48["source"] == identity(ob48) and ow48["object"] == op48["object"] and
            ow48["imports"] == op48["imports"] == imports_of(ob48) and ow48["module"] not in owner_by_module48,
            "Complete qualified owner source bytes retain their admitted object and imports")
        source_bytes_by_module48[ow48["module"]] = ob48
        owner_by_module48[ow48["module"]] = {"module":ow48["module"],"status":"QUALIFIED_ACTUAL233",
            "provider_index":ow48["provider_index"],"source":ow48["source"],"object":ow48["object"]}
    for ow48 in supplier48["selected_pending_suppliers"]:
        require(0 <= ow48["selected_index"] < 9, "Selected owner index is within fixed nine")
        ot48 = fresh_targets48[ow48["selected_index"]]
        require(ow48["status"] == "SELECTED_FRESH_NATIVE48_PENDING" and ow48["module"] == ot48["module"] and
            ow48["source"] == ot48["source"] and ow48["driver"] == ot48["public_type_audit"]["source"] and
            ow48["API"] == ot48["api"] and ow48["peer"] == ot48["peer"] and ow48["imports"] == ot48["imports"] and
            ow48["module"] not in owner_by_module48,
            "Every fresh owner retains its exact source/type/API/peer identity and no admitted object")
        source_bytes_by_module48[ow48["module"]] = get_blob(ow48["source"])
        owner_by_module48[ow48["module"]] = {k:ow48[k] for k in ["module","status","selected_index","source","driver","API","peer"]}
    require(len(source_bytes_by_module48) == len(owner_by_module48) == 64, "All complete current owner sources are unique")
    contract_arrays48 = []
    for cp48 in parent_interfaces48["contract_paths"]:
        ct48 = fresh_targets48[cp48["selected_index"]]
        require(cp48["module"] == ct48["module"] and cp48["API"] == ct48["api"],
            "Every defining-contract path binds its exact frozen consumer API")
        contract_arrays48.append(select_path(json.loads(get_blob(cp48["API"])),cp48["path"]))
    require(sum(len(a) for a in contract_arrays48) == 126 and
        len(set((c["consumer_index"],c["contract_index"]) for c in parent_interfaces48["contracts"])) == 126,
        "All defining-contract array positions occur exactly once")
    for c48 in parent_interfaces48["contracts"]:
        hc48, nc48 = c48["historical_contract"], c48["current_contract"]
        co48 = owner_by_module48[nc48["module"]]
        cb48 = source_bytes_by_module48[nc48["module"]]
        require(c48["consumer_module"] == fresh_targets48[c48["consumer_index"]]["module"] and
            c48["retained_consumer_API"] == fresh_targets48[c48["consumer_index"]]["api"] and
            contract_arrays48[c48["consumer_index"]][c48["contract_index"]] == hc48 and
            c48["current_owner"] == co48 and nc48["source"] == co48["source"] and
            c48["qualified_name"] == hc48["qualified_name"] == nc48["qualified_name"] and
            c48["header_literal"] is True and hc48["full_header"] == nc48["full_header"] and
            identity(nc48["full_header"].encode("utf-8")) == nc48["header_identity"] == hc48["header_identity"] and
            identity(hc48["full_declaration"].encode("utf-8")) == hc48["declaration_identity"] and
            identity(nc48["full_declaration"].encode("utf-8")) == nc48["declaration_identity"] and
            c48["body_literal"] == (hc48["full_declaration"] == nc48["full_declaration"]) and
            c48["source_rebound"] == (hc48["source"] != nc48["source"]) and
            cb48[nc48["source_start_byte"]:nc48["source_end_byte"]] == nc48["full_declaration"].encode("utf-8"),
            "Every complete used header/body binds the literal primary contract and exact current owner source extent")
        if c48["body_literal"] is False:
            if co48["status"] == "SELECTED_FRESH_NATIVE48_PENDING":
                rr48 = repair_by_module48[nc48["module"]]
                require(hc48["source"] == rr48["before"] and nc48["source"] == rr48["after"] and co48["peer"] == rr48["current_full_peer"] and
                    any(x["before"]["full_declaration"] == hc48["full_declaration"] and x["after"]["full_declaration"] == nc48["full_declaration"] and
                        x["full_header_literal"] is True for x in rr48["rows"]),
                    "Changed fresh used proof body has the exact full-header-preserving reviewed source repair")
            else:
                rr48 = repair_by_module47[nc48["module"]]
                require(co48["status"] == "QUALIFIED_ACTUAL233" and co48["source"] == providers[co48["provider_index"]]["source"] and
                    co48["object"] == providers[co48["provider_index"]]["object"] and
                    hc48["source"] == rr48["before"] and nc48["source"] == rr48["after"] and
                    any(x["before"]["full_declaration"] == hc48["full_declaration"] and x["after"]["full_declaration"] == nc48["full_declaration"] and
                        x["full_header_literal"] is True for x in rr48["rows"]) and
                    any(x["consumer_module"] == c48["consumer_module"] and x["contract_index"] == c48["contract_index"] and
                        x["historical_contract"] == hc48 and x["current_contract"] == nc48 and
                        x["current_owner"]["source"] == co48["source"] and x["current_owner"]["peer"] == rr48["current_full_peer"]
                        for x in parent_interfaces47["contracts"]),
                    "Previously repaired used body retains the exact prior47 review and its actual233 admitted source/object")
    require(sum(1 for c in parent_interfaces48["contracts"] if c["body_literal"]) == 124 and
        sum(1 for c in parent_interfaces48["contracts"] if not c["body_literal"]) == 2 and
        sum(1 for c in parent_interfaces48["contracts"] if c["source_rebound"]) == 7,
        "Exactly 126 literal headers,124 literal used bodies,two reviewed changed used bodies and seven owner substitutions")
    for bc48 in parent_interfaces48["consumer_contract_bindings"]:
        require(any(c["consumer_module"] == bc48["consumer"] and c["retained_consumer_API"] == bc48["consumer_API"] and
            c["contract_index"] == bc48["contract_index"] and c["qualified_name"] == bc48["qualified_name"] and
            c["historical_contract"] == bc48["historical_contract"] and c["current_contract"] == bc48["selected_contract"] and
            c["current_owner"] == bc48["current_owner"] and c["source_rebound"] is True and
            bc48["full_source_header_literal"] is True and bc48["whole_declaration_literal"] == c["body_literal"] and
            bc48["primary_consumer_API_unchanged"] is True for c in parent_interfaces48["contracts"]),
            "Each additive consumer binding matches its complete current contract row")
    require(len(parent_interfaces48["previous_effective_contract_bindings"]) == 44 and
        len(set((x["consumer_index"],x["contract_index"]) for x in parent_interfaces48["previous_effective_contract_bindings"])) == 44,
        "All forty-four retained effective consumer positions occur exactly once")
    for ep48 in parent_interfaces48["previous_effective_contract_bindings"]:
        require(any(c["consumer_module"] == ep48["consumer_module"] and c["contract_index"] == ep48["contract_index"] and
            c["current_contract"] == ep48["prior_effective_contract"] and c["current_owner"] == ep48["prior_owner"]
            for c in parent_interfaces47["contracts"]) and
            any(c["consumer_index"] == ep48["consumer_index"] and c["consumer_module"] == ep48["consumer_module"] and
                c["contract_index"] == ep48["contract_index"] and c["qualified_name"] == ep48["qualified_name"] and
                c["current_contract"] == ep48["current_contract"] and c["current_owner"] == ep48["current_owner"]
                for c in parent_interfaces48["contracts"]) and
            ep48["full_header_literal"] is True and
            ep48["prior_effective_contract"]["full_header"] == ep48["current_contract"]["full_header"] and
            ep48["whole_declaration_literal"] == (ep48["prior_effective_contract"]["full_declaration"] == ep48["current_contract"]["full_declaration"]) and
            ep48["source_rebound"] == (ep48["prior_effective_contract"]["source"] != ep48["current_contract"]["source"]),
            "Every previous effective contract retains its exact full old/current owner and body joins")
        if ep48["whole_declaration_literal"] is False:
            er48 = repair_by_module48[ep48["current_contract"]["module"]]
            require(ep48["prior_effective_contract"]["source"] == er48["before"] and ep48["current_contract"]["source"] == er48["after"] and
                any(r["before"]["full_declaration"] == ep48["prior_effective_contract"]["full_declaration"] and
                    r["after"]["full_declaration"] == ep48["current_contract"]["full_declaration"] and r["full_header_literal"] is True
                    for r in er48["rows"]), "A changed previous effective body uses only its exact current reviewed repair")
    four_overlay48 = json.loads(get_blob(supplier48["fourclock_effective_parent"]["packet"]))
    four_peer48 = json.loads(get_blob(supplier48["fourclock_effective_parent"]["peer"]))
    four_join48 = json.loads(get_blob(supplier48["fourclock_effective_parent"]["current_parent_peer_join"]))
    require(four_overlay48 == ${J(overlay)} and four_peer48 == ${J(overlayPeer)} and four_join48 == ${J(overlayJoin)} and
        four_peer48["primary"] == supplier48["fourclock_effective_parent"]["packet"] and
        four_peer48["subject"] == four_overlay48["subject"] and four_peer48["effective"] == four_overlay48["effective"] and
        four_peer48["findings"] == [] and four_join48["primary"] == supplier48["fourclock_effective_parent"]["packet"] and
        four_join48["retained_overlay_peer"] == supplier48["fourclock_effective_parent"]["peer"]["git_blob"] and
        four_join48["retained_Four_peer"] == fresh_targets48[8]["peer"] and
        four_join48["current_parent"]["source"] == fresh_targets48[3]["source"] and
        four_join48["current_parent"]["driver"] == fresh_targets48[3]["public_type_audit"]["source"] and
        four_join48["current_parent"]["API"] == fresh_targets48[3]["api"] and
        four_join48["current_parent"]["peer"] == fresh_targets48[3]["peer"],
        "Complete FourClock overlay and distinct review retain their historical markers and exact current full-parent peer")
    four_contracts48 = json.loads(get_blob(four_overlay48["effective"]["contracts"]))
    four_closure48 = json.loads(get_blob(four_overlay48["effective"]["closure"]))
    four_binding48 = json.loads(get_blob(four_overlay48["effective"]["binding"]))
    require(four_join48["effective_contracts"] == four_overlay48["effective"]["contracts"] and
        four_join48["effective_closure"] == four_overlay48["effective"]["closure"] and
        four_join48["binding"] == four_overlay48["effective"]["binding"] and
        four_contracts48["subject"] == {"module":fresh_targets48[8]["module"],"source":fresh_targets48[8]["source"]} and
        four_closure48["subject"] == {"module":fresh_targets48[8]["module"],"source":fresh_targets48[8]["source"],
            "driver":fresh_targets48[8]["public_type_audit"]["source"]} and
        four_binding48["frozen_subject"]["source"] == fresh_targets48[8]["source"] and
        four_binding48["frozen_subject"]["driver"] == fresh_targets48[8]["public_type_audit"]["source"] and
        four_binding48["frozen_subject"]["API"] == fresh_targets48[8]["api"] and
        four_binding48["frozen_subject"]["full_peer"] == fresh_targets48[8]["peer"] and
        four_binding48["source_changed"] is False and four_binding48["driver_changed"] is False and four_binding48["API_changed"] is False and
        four_binding48["theorem_reproofs"] == four_binding48["graph_evaluations"] == four_binding48["native_invocations"] == 0 and
        len(four_contracts48["contracts"]) == 11 and len(four_closure48["nodes"]) == 33 and len(four_binding48["changed_contracts"]) == 1,
        "FourClock effective contracts and whole closure retain its unchanged primary source, full types and API")
    four_contract_fields48 = ["module","namespace","name","qualified_name","kind","private","visibility","source",
        "source_start_utf16","source_end_utf16","source_start_byte","source_end_byte","full_header","full_declaration",
        "header_identity","declaration_identity"]
    for ec48 in four_contracts48["contracts"]:
        require(any(c["consumer_index"] == 8 and c["contract_index"] == ec48["contract_index"] and
            {k:c["current_contract"][k] for k in four_contract_fields48} == {k:ec48[k] for k in four_contract_fields48}
            for c in parent_interfaces48["contracts"]), "Each FourClock effective definition has the same exact current header, body and owner")
    for en48 in four_closure48["nodes"]:
        require(en48["module"] in owner_by_module48 and en48["source"] == owner_by_module48[en48["module"]]["source"] and
            identity(en48["full_source_utf8"].encode("utf-8")) == en48["source"] and
            en48["full_source_utf8"].encode("utf-8") == source_bytes_by_module48[en48["module"]] and
            imports_of(en48["full_source_utf8"].encode("utf-8")) == en48["imports"],
            "Every whole FourClock effective closure source joins its actual233 or earlier selected owner")
    for fc48 in four_binding48["changed_contracts"]:
        require(fc48["index"] == 10 and fc48["before"] == contract_arrays48[8][10] and
            fc48["after"] == four_contracts48["contracts"][10] and
            fc48["full_header_literal"] is True and fc48["whole_body_literal"] is True and
            fc48["before"]["full_header"] == fc48["after"]["full_header"] and
            fc48["before"]["full_declaration"] == fc48["after"]["full_declaration"],
            "The sole FourClock parent substitution retains the complete original header and body")
    unentered_intake48 = json.loads(get_blob(${J(input.unentered_intake.pin)}))
    require(unentered_intake48 == ${J(u)} and supplier48["retained_native47_uninvoked"]["input"] == ${J(input.unentered_intake.pin)} and
        supplier48["retained_native47_uninvoked"]["subjects"] == unentered_intake48["subjects"] and len(unentered_intake48["subjects"]) == 4,
        "Four unchanged selected sources retain complete explicit-uninvoked identity evidence")
    prior_adoption48 = json.loads(get_blob(supplier48["authority"]["adoption"]))
    for u48 in unentered_intake48["subjects"]:
        old_target48 = prior_manifest47["build_order"][u48["prior_native47_index"]]
        new_target48 = fresh_targets48[u48["selected_index"]]
        original_uninvoked48 = json.loads(get_blob(u48["original_uninvoked"]["pin"]))
        require(u48["source"] == old_target48["source"] == new_target48["source"] and
            u48["driver"] == old_target48["public_type_audit"]["source"] == new_target48["public_type_audit"]["source"] and
            u48["complete_disposition"] in prior_adoption48["uninvoked"] and u48["source_and_type_entries"] == 0 and
            u48["observer_result"] == m["baseline"]["native47_observation"] and original_uninvoked48["index"] == u48["prior_native47_index"] and
            original_uninvoked48["module"] == u48["module"] == new_target48["module"] and original_uninvoked48["source"] == u48["source"] and
            original_uninvoked48["status"] == "EXPLICIT_UNINVOKED" and original_uninvoked48["compiler_invocations"] == 0,
            "Unchanged child joins exact original47 zero-entry evidence with no successful source reentry")
`;
}