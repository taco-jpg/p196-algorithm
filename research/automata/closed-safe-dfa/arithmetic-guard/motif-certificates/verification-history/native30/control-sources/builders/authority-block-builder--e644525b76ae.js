function validateNative29Authority(d,H){
 const checks=[],eq=H.equal,must=(v,label)=>{checks.push({label,matched:!!v});if(!v)throw Error("Native29 authority: "+label);};
 const a=d.native29_adoption.data,r=d.native29_ratification.data,p=d.actual180.data,c=d.current1108.data,old=d.actual173.data,oldc=d.current1099.data,olda=d.native28_adoption.data,m=d.prior_manifest.data,ar=d.native29_adopter_receipt.data,or=d.native29_observer_receipt.data,o=d.prior_observation.data,rb=d.prior_member_readback.data,cu=d.prior_custody.data,pr=d.prior_physical_readback.data;
 for(const [key,w]of Object.entries(d))if(w&&typeof w.raw==="string"&&w.pin)must(eq(H.textPin(w.raw),w.pin),"Whole immutable document "+key);
 must(p.schema==="P196_ACTUAL180_QUALIFIED_PROVIDER_TABLE_V1"&&p.status==="ACTUAL_COMPLETE_FINITE196_NATIVE29_PARTITION_ADOPTED","Exact actual180 schema and status");
 must(eq([p.retained_actual173,p.adoption,p.current1108],[d.actual173.pin,d.native29_adoption.pin,d.current1108.pin]),"Complete actual180 authority joins");
 must(p.providers.length===180&&eq(p.providers.slice(0,173),old.providers)&&eq(p.providers.slice(173),a.source_and_type_admissions),"First173 literal complete scopes plus seven actual admissions");
 must(eq(p.counts,{prior_qualified:173,new_source_and_type_admissions:7,providers:180,total_object_bytes:94689880,new_object_bytes:4182936,new_public_types:23,new_ordered_audits:23})&&p.providers.reduce((n,x)=>n+x.object.bytes,0)===94689880,"Actual object/type/audit totals");
 must(a.schema==="P196_FINITE196_NATIVE29_ROOT_ADOPTION_V1"&&a.status==="VERIFIED_COMPLETE_NATIVE29_PARTITION"&&a.complete_batch===true&&eq(a.findings,[])&&a.comparisons===1527,"Exact complete actual Native29 partition");
 must(eq(a.origin,{run_id:53225833596,job_id:164827112114,head:"34e268e998137dcd5017390dc2bcbaf2718d9bb2",stage:"affc4819dedcc91fdc04835ee5a315bbebebdf09",attempt:1,run_number:1}),"Exact original Native29 origin");
 must(eq([a.prior_actual173,a.prior_adoption,a.prior_held_base_safety_adoption,a.prior_native12_adoption],[d.actual173.pin,d.native28_adoption.pin,m.baseline.held_base_safety_adoption,m.baseline.native12_adoption]),"Prior and distinct held source/type origins unchanged");
 must(a.original_provider_count===173&&a.provider_count_after_admission===180&&a.prior_provider_scopes_unchanged===true&&a.provider_recompilations===0&&a.new_original_object_bytes===4182936,"No prior recompilation or enlarged credit");
 must(eq([a.source_and_type_admissions.length,a.consumed.length,a.rejected_sources.length,a.uninvoked.length,a.unresolved_sources.length,a.no_source_entry.length],[7,9,2,1,0,0]),"Complete mixed partition7/9/2/1/0/0");
 must(eq(a.source_dispositions.map(x=>x.status),["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED","EXPLICIT_UNINVOKED","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE"]),"Exact ten dispositions");
 must(eq(a.source_and_type_admissions.map(x=>x.index),[0,2,3,6,7,8,9]),"Exact seven admitted positions");
 must(eq(a.consumed,a.source_dispositions.filter(x=>x.consumed))&&eq(a.rejected_sources,[a.source_dispositions[1],a.source_dispositions[4]])&&eq(a.uninvoked,[a.source_dispositions[5]]),"Exact consumption/rejection/uninvoked projection");
 must(a.rejected_sources.every(x=>x.consumed===true&&x.admitted===false)&&a.uninvoked[0].consumed===false,"Rejected consumed without admission; FlatDebt never consumed");
 must(eq(a.uninvoked[0].source.git_blob,"ce0747f45823585b762f66f67fe0fa60e849d3e5"),"Exact still-uninvoked FlatDebt source");
 must(eq(a.rejected_sources.map(x=>x.source.git_blob),["b30e31c1ff1d2a58d58ba6e2d04487cbcf16734e","80b31d6872bf63886e3de39403cc718832f55894"]),"Exact rejected LongCap and GrowthDebt identities");
 const fields=["index","module","source","driver","source_API","source_peer","imports","public_types","ordered_source_audits","ordered_type_audits","printed_axioms","object","object_member","type_object_member","scope","evidence","original_run"];
 for(const row of a.source_and_type_admissions){
  const t=m.build_order[row.index],object=o.admitted_candidates.find(x=>x.index===row.index);
  must(!!object&&row.status==="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS","Actual fully qualified row "+row.index);
  must(eq([row.module,row.source,row.driver,row.source_API,row.source_peer,row.imports,row.public_types,row.ordered_source_audits,row.ordered_type_audits,row.original_run],[t.module,t.source,t.public_type_audit.source,t.api,t.peer,t.imports,t.public_type_audit.public_type_count,t.audits,t.public_type_audit.audits,a.origin]),"Complete frozen source/type/API/peer/import scope "+row.index);
  must(eq([row.object,row.object_member,row.type_object_member,row.printed_axioms],[object.object,object.object_member,object.type_object_member,object.printed_axioms]),"Exact actual source/type objects and axioms "+row.index);
  must(fields.every(k=>Object.prototype.hasOwnProperty.call(row,k)),"Every complete admitted scope field "+row.index);
  must(eq(row.printed_axioms.map(x=>x.declaration),row.ordered_source_audits)&&row.printed_axioms.every(x=>x.axioms.every(v=>d.prior_observer_plan.data.allowed_axioms.includes(v))&&!x.axioms.includes("sorryAx")),"Original permitted axiom order "+row.index);
 }
 const ids=[...new Set([...oldc.excluded_source_ids,...a.consumed.map(x=>x.source.git_blob)])].sort();
 must(c.schema==="P196_CURRENT_ORIGINAL1108_CONSUMPTION_V1"&&c.status==="ROOT_ADOPTED_CURRENT_EXACT1108","Exact current1108 schema/status");
 must(eq([c.prior_context,c.prior_count,c.native29_adoption,c.native29_observation,c.native29_inventory],[d.current1099.pin,1099,d.native29_adoption.pin,a.observer_result,a.inventory]),"Current ledger exact original authority joins");
 must(c.count===1108&&eq(c.excluded_source_ids,ids)&&new Set(ids).size===1108,"Sorted exact1099 plus nine actual source markers");
 must(eq([c.entered_native29,c.entered_native29_count,c.native29_uninvoked,c.native29_unresolved,c.native29_no_source_entry],[a.consumed,9,a.uninvoked,[],[]]),"Exact ledger whole source partition");
 must(!c.excluded_source_ids.includes(a.uninvoked[0].source.git_blob),"Uninvoked FlatDebt remains fresh");
 must(eq(p.binary_full_readback,{prior173:old.binary_full_readback,native29:a.binary_full_readback}),"Prior complete object readback scope literal");
 must(r.schema==="P196_NATIVE29_ROOT_ACTUAL_RATIFICATION_V1"&&r.status==="ROOT_ADOPTED_EXACT_NATIVE29_SOURCE_AND_IMPORTED_TYPES","Root final actual180 ratification");
 must(eq([r.providers,r.current,r.adoption],[d.actual180.pin,d.current1108.pin,d.native29_adoption.pin]),"Root whole actual authority pins");
 must(eq(r.prior,{providers:d.actual173.pin,current:d.current1099.pin,adoption:d.native28_adoption.pin,ratification:d.native28_ratification.pin}),"Exact prior173 authority retained");
 must(eq(r.origin,a.origin)&&eq(r.source_and_type_admissions,a.source_and_type_admissions)&&eq(r.counts,p.counts),"Complete Root admitted scope and counts");
 must(eq(r.partition,{consumed:9,admitted:7,rejected:2,uninvoked:1,unresolved:0,no_source_entry:0}),"Exact Root actual partition");
 must(eq(r.execution,{actual_observer_invocations:1,complete_observer_results:1,original_log_requests:1,actual_adopter_invocations:1,complete_adopter_results:1,distinct_adopter_results:1,actual_native_activations:1,publisher_invocations:2,prior_provider_or_type_replays:0,old_original_endpoint_requests:0}),"One actual data result and observer; publisher2 native1 history");
 must(eq([r.observer_actual_receipt,r.adopter_actual_receipt],[d.native29_observer_receipt.pin,d.native29_adopter_receipt.pin]),"Exact two original actual receipts");
 must(eq(ar.documents,{adoption:d.native29_adoption.pin,current:d.current1108.pin,providers:d.actual180.pin})&&eq([ar.source,ar.source_peer],[r.adopter_source,r.adopter_peer]),"Actual data helper exact produced documents and distinct peer");
 must(ar.schema==="P196_FINITE196_NATIVE29_ACTUAL_DATA_ADOPTER_RECEIPT_V1"&&ar.status==="ONE_EXACT_ACTUAL_DATA_ADOPTER_CALL_COMPLETED","Actual data receipt schema/status");
 must(eq([ar.actual_adopter_invocations,ar.complete_adopter_results,ar.distinct_adopter_results,ar.actual_observer_invocations,ar.complete_observer_results,ar.original_log_requests,ar.actual_native_activations,ar.publisher_invocations,ar.prior_provider_or_type_replays,ar.old_original_endpoint_requests],[1,1,1,1,1,1,1,2,0,0]),"Exact current data execution counters");
 must(or.schema==="P196_NATIVE29_ROOT_ACTUAL_OBSERVER_RECEIPT_V1"&&or.status==="ONE_ORIGINAL_AWAITED_OBSERVATION_COMPLETED","Actual observer receipt schema/status");
 must(eq([or.source,or.plan,or.source_peer,or.input,or.complete_results,or.custody,or.whole_member_readback,or.physical_readback],[a.observer,a.observer_plan,a.observer_peer,a.observer_input,a.observer_result,a.custody,a.binary_full_readback,d.prior_physical_readback.pin]),"Actual raw observer receipt selector joins");
 must(eq([or.actual_observer_invocations,or.actual_observer_completions,or.original_job_log_requests,or.actual_native_activations,or.publisher_invocations,or.actual_adopter_invocations],[1,1,1,1,2,0]),"Actual observer record precedes data adoption");
 must(eq(a.current_native29_publication_history,r.current_publication_history),"Whole actual publisher2/native1 history");
 must(eq([a.current_native29_publication_history.publisher_invocations,a.current_native29_publication_history.actual_native_activations,a.current_native29_publication_history.first_publisher_activation_creations,a.current_native29_publication_history.first_publisher_ref_actions],[2,1,0,0]),"First read-only404 did not activate");
 for(const k of ["prior_native16_observer_execution","prior_native16_observer_error_history","prior_native16_ratification","prior_native17_observer_execution","prior_native17_ratification","prior_native18_observer_execution","prior_native18_ratification","prior_native19_observer_execution","prior_native19_ratification","prior_native20_observer_execution","prior_native20_ratification","prior_native21_observer_execution","prior_native21_ratification","prior_native22_observer_execution","prior_native22_ratification","prior_native23_observer_execution","prior_native23_ratification","prior_native23_publication_history","prior_native24_observer_execution","prior_native24_ratification","prior_native24_data_adopter_history","prior_native24_publication_history","prior_native25_zero_entry_history","prior_native26_observer_execution","prior_native26_ratification","prior_native26_data_adopter_history","prior_native26_publication_history","prior_native27_observer_execution","prior_native27_ratification","prior_native27_data_adopter_history","prior_native27_publication_history"])must(eq(a[k],olda[k]),"Literal complete earlier history "+k);
 must(eq([a.prior_native28_observer_execution,a.prior_native28_ratification],[olda.observer_execution,d.native28_ratification.pin]),"Immediate prior28 observer and ratification preserved");
 must(eq([a.prior_native24_data_adopter_history,r.prior_native24_data_adopter_history],[olda.prior_native24_data_adopter_history,olda.prior_native24_data_adopter_history]),"Native24 data2/2/1 history literal");
 must(eq([a.prior_native25_zero_entry_history,r.prior_native25_zero_entry_history],[olda.prior_native25_zero_entry_history,olda.prior_native25_zero_entry_history]),"Native25 zero-entry no-adoption literal");
 must(eq(o.plan,a.observer_plan)&&eq(d.prior_observation.pin,a.observer_result)&&o.comparisons===1527&&o.checks.length===1527&&o.checks.every(x=>x.pass)&&eq(o.findings,[]),"Actual complete1527/0 observer");
 must(eq([o.run_id,o.job_id,o.head,o.restored_providers,o.selected_sources,o.admitted_source_count,o.admitted_full_types,o.admitted_ordered_audits],[a.origin.run_id,a.origin.job_id,a.origin.head,173,10,7,23,23]),"Exact actual observer source/type scope");
 must(rb.schema==="P196_NATIVE29_ROOT_WHOLE_MEMBER_READBACK_V1"&&rb.status==="ALL_CURRENT_ORIGINAL_MEMBER_BYTES_MATCH","Exact current whole-member schema/status");
 must(eq([rb.file_count,rb.members.length,rb.total_bytes,rb.utf8_members,rb.binary_members],[121,121,4975209,107,14])&&new Set(rb.members.map(x=>x.path)).size===121&&rb.members.every(x=>x.matched===true),"Every current original member fully matched");
 must(rb.members.reduce((n,x)=>n+x.pin.bytes,0)===4975209&&new Set(rb.members.map(x=>x.pin.git_blob)).size===105,"Exact whole-current byte and distinct-blob totals");
 must(eq([a.binary_full_readback,cu.whole_member_readback,or.whole_member_readback],[d.prior_member_readback.pin,d.prior_member_readback.pin,d.prior_member_readback.pin]),"Whole byte custody pin joins");
 must(eq([rb.physical_checkpoint,cu.physical_checkpoint,or.physical_checkpoint,pr.commit],[a.physical_checkpoint.commit,a.physical_checkpoint.commit,a.physical_checkpoint.commit,a.physical_checkpoint.commit]),"Exact current physical commit string selectors");
 must(eq([rb.physical_readback,cu.physical_readback,or.physical_readback],[d.prior_physical_readback.pin,d.prior_physical_readback.pin,d.prior_physical_readback.pin]),"Whole physical checkpoint readback identity");
 must(pr.status==="ALL_PATHS_MATCH"&&pr.mismatches===0&&pr.paths===pr.checks.length&&pr.checks.every(x=>x.matched===true),"Exact physical whole path readback");
 must(eq(cu.documents.inventory,a.inventory)&&eq(d.prior_custody.pin,a.custody)&&cu.complete_current_member_access===true,"Full original inventory and custody");
 must(d.authority_checkpoint&&d.authority_checkpoint_readback,"Physical actual180 authority checkpoint required");
 const cp=d.authority_checkpoint_readback.data;
 must(cp.schema==="P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1"&&cp.status==="ALL_PATHS_MATCH"&&cp.commit===d.authority_checkpoint&&cp.mismatches===0&&cp.paths===cp.checks.length&&cp.checks.every(x=>x.matched===true),"Whole Root current authority checkpoint");
 for(const k of ["actual180","current1108","native29_adoption","native29_ratification","native29_adopter_receipt"])must(cp.checks.some(x=>x.sha===d[k].pin.git_blob&&x.matched===true),"Physical exact adopted authority "+k);
 return{schema:"P196_NATIVE30_PRIOR_ACTUAL29_AUTHORITY_CHECKS_V1",status:"CLOSED_EXACT_ACTUAL180_CURRENT1108_AUTHORITY",comparisons:checks.length,findings:[],checks,adoption:a,scope_projection:a.source_and_type_admissions.map(row=>Object.fromEntries(fields.map(k=>[k,row[k]]))),execution:{native:0,observer:0,adopter:0,original_endpoints:0,refs:0}};
}
function buildNative30AuthorityBlock(d,H){
 const verified=validateNative29Authority(d,H),a=verified.adoption,r=d.native29_ratification.data;
 const j=v=>{const s=JSON.stringify(v);if(s.includes('"""'))throw Error("Unsafe JSON literal");return 'json.loads(r"""'+s+'""")';};
 const fields=["index","module","source","driver","source_API","source_peer","imports","public_types","ordered_source_audits","ordered_type_audits","printed_axioms","object","object_member","type_object_member","scope","evidence","original_run"];
 return `    adoption29 = json.loads(get_blob(m["baseline"]["native29_adoption"]))
    require(adoption29["schema"] == "P196_FINITE196_NATIVE29_ROOT_ADOPTION_V1" and
        adoption29["status"] == "VERIFIED_COMPLETE_NATIVE29_PARTITION" and
        adoption29["origin"] == ${j(a.origin)} and
        adoption29["prior_actual173"] == m["baseline"]["actual173"] and
        adoption29["prior_adoption"] == m["baseline"]["native28_adoption"] and
        adoption29["prior_held_base_safety_adoption"] == m["baseline"]["held_base_safety_adoption"] and
        adoption29["prior_native12_adoption"] == m["baseline"]["native12_adoption"] and
        adoption29["findings"] == [] and adoption29["complete_batch"] is True and
        adoption29["comparisons"] == 1527 and
        len(adoption29["source_and_type_admissions"]) == 7 and
        len(adoption29["consumed"]) == 9 and len(adoption29["rejected_sources"]) == 2 and
        len(adoption29["uninvoked"]) == 1 and
        adoption29["unresolved_sources"] == adoption29["no_source_entry"] == [] and
        adoption29["original_provider_count"] == 173 and
        adoption29["provider_count_after_admission"] == 180 and
        adoption29["prior_provider_scopes_unchanged"] is True and
        adoption29["provider_recompilations"] == 0 and
        adoption29["new_original_object_bytes"] == 4182936 and
        adoption29["binary_full_readback"] == m["baseline"]["native29_member_readback"],
        "Exact actual Native29 seven-admission nine-consumed mixed partition")
    require(adoption29["source_dispositions"] == ${j(a.source_dispositions)} and
        adoption29["consumed"] == [row for row in adoption29["source_dispositions"] if row["consumed"] is True] and
        adoption29["rejected_sources"] == [adoption29["source_dispositions"][1],adoption29["source_dispositions"][4]] and
        adoption29["uninvoked"] == [adoption29["source_dispositions"][5]] and
        all(row["admitted"] is False and row["consumed"] is True for row in adoption29["rejected_sources"]) and
        adoption29["uninvoked"][0]["consumed"] is False and
        [row["index"] for row in adoption29["source_and_type_admissions"]] == [0,2,3,6,7,8,9],
        "Seven exact admissions; two rejected source identities consumed; FlatDebt explicitly uninvoked")
    expected_scopes29 = ${j(verified.scope_projection)}
    scope_fields29 = ${j(fields)}
    require([{k: row[k] for k in scope_fields29} for row in adoption29["source_and_type_admissions"]] == expected_scopes29 and
        all(row["status"] == "ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
            row["ordered_type_audits"] == row["ordered_source_audits"] and
            row["original_run"] == adoption29["origin"] and
            [x["declaration"] for x in row["printed_axioms"]] == row["ordered_source_audits"] and
            all(set(x["axioms"]).issubset({"propext","Classical.choice","Quot.sound"}) for x in row["printed_axioms"])
            for row in adoption29["source_and_type_admissions"]),
        "Exact whole source/type/API/peer/import/object/audit and original receipt scope")
    require(adoption29["observer_execution"] ==
            {"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1} and
        adoption29["actual_observer_invocations"] == adoption29["complete_results"] ==
            adoption29["original_job_log_requests"] == 1 and
        adoption29["prior_native28_observer_execution"] == adoption28["observer_execution"] and
        adoption29["prior_native28_ratification"] == m["baseline"]["native28_ratification"] and
        adoption29["prior_native28_data_adopter_history"] == ${j(a.prior_native28_data_adopter_history)} and
        adoption29["prior_native28_publication_history"] == ${j(a.prior_native28_publication_history)},
        "One current observer and exact immediately prior Native28 histories")
    for old_history_key, old_history_value in adoption28.items():
        if old_history_key.startswith("prior_native"):
            require(adoption29[old_history_key] == old_history_value,
                "Complete literal earlier adoption history " + old_history_key)
    require(adoption29["prior_native24_data_adopter_history"] == adoption28["prior_native24_data_adopter_history"] and
        adoption29["prior_native24_data_adopter_history"]["execution"] == ratification24["execution"] and
        adoption29["prior_native24_data_adopter_history"]["receipt"] == m["baseline"]["native24_adopter_actual_receipt"] and
        adoption29["prior_native24_data_adopter_history"]["resolved_history"] == m["baseline"]["native24_adopter_resolved_history"] and
        adoption29["prior_native24_data_adopter_history"]["initial_uncertainty"] == m["baseline"]["native24_adopter_initial_uncertainty"],
        "Native24 two completed data evaluations and one distinct immutable result remain literal")
    zero_history29 = adoption29["prior_native25_zero_entry_history"]
    require(zero_history29 == adoption28["prior_native25_zero_entry_history"] and
        zero_history29["closure"] == m["baseline"]["native25_zero_entry_closure"] and
        zero_history29["counts"] == zero25["counts"] and
        zero_history29["execution"] == zero25["execution"] and
        zero_history29["source_dispositions"] == zero25["source_dispositions"] and
        zero_history29["unchanged_authority"] == zero25["unchanged_authority"] and
        zero_history29["new_adoption_created"] is False and zero25["execution"]["actual_adopter_invocations"] == 0,
        "Native25 remains a separate zero-entry history without invented adoption")
    current29 = json.loads(get_blob(m["baseline"]["current1108"]))
    ids29 = sorted(set(current28["excluded_source_ids"] +
        [x["source"]["git_blob"] for x in adoption29["consumed"]]))
    require(current29["schema"] == "P196_CURRENT_ORIGINAL1108_CONSUMPTION_V1" and
        current29["status"] == "ROOT_ADOPTED_CURRENT_EXACT1108" and
        current29["prior_context"] == m["baseline"]["current1099"] and current29["prior_count"] == 1099 and
        current29["native29_adoption"] == m["baseline"]["native29_adoption"] and
        current29["native29_observation"] == adoption29["observer_result"] and
        current29["native29_inventory"] == adoption29["inventory"] and
        current29["entered_native29"] == adoption29["consumed"] and
        current29["entered_native29_count"] == 9 and
        current29["native29_uninvoked"] == adoption29["uninvoked"] and
        current29["native29_unresolved"] == current29["native29_no_source_entry"] == [] and
        current29["count"] == CURRENT_CONSUMED_COUNT and
        current29["excluded_source_ids"] == ids29 and len(set(ids29)) == CURRENT_CONSUMED_COUNT and
        all(x["source"]["git_blob"] not in ids29 for x in adoption29["uninvoked"]),
        "Exact sorted current1108 union; uninvoked FlatDebt is not consumed")
    providers30 = json.loads(get_blob(m["baseline"]["actual180"]))
    require(providers30["schema"] == "P196_ACTUAL180_QUALIFIED_PROVIDER_TABLE_V1" and
        providers30["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE29_PARTITION_ADOPTED" and
        providers30["retained_actual173"] == m["baseline"]["actual173"] and
        providers30["adoption"] == m["baseline"]["native29_adoption"] and
        providers30["current1108"] == m["baseline"]["current1108"] and
        providers30["providers"][:173] == providers29["providers"] and
        providers30["providers"][173:] == adoption29["source_and_type_admissions"] and
        len(providers30["providers"]) == EXPECTED_COUNTS["copied_providers"] and
        providers30["counts"] == ${j(d.actual180.data.counts)} and
        sum(row["object"]["bytes"] for row in providers30["providers"]) == EXPECTED_COUNTS["copied_object_bytes"] and
        providers30["binary_full_readback"] ==
            {"prior173":providers29["binary_full_readback"],"native29":adoption29["binary_full_readback"]},
        "First173 complete provider rows literal plus seven exact source/type-qualified object rows")
    ratification29 = json.loads(get_blob(m["baseline"]["native29_ratification"]))
    require(ratification29["schema"] == "P196_NATIVE29_ROOT_ACTUAL_RATIFICATION_V1" and
        ratification29["status"] == "ROOT_ADOPTED_EXACT_NATIVE29_SOURCE_AND_IMPORTED_TYPES" and
        ratification29["prior"] == {"providers":m["baseline"]["actual173"],"current":m["baseline"]["current1099"],
            "adoption":m["baseline"]["native28_adoption"],"ratification":m["baseline"]["native28_ratification"]} and
        ratification29["adoption"] == m["baseline"]["native29_adoption"] and
        ratification29["providers"] == m["baseline"]["actual180"] and ratification29["current"] == m["baseline"]["current1108"] and
        ratification29["origin"] == adoption29["origin"] and
        ratification29["source_and_type_admissions"] == adoption29["source_and_type_admissions"] and
        ratification29["counts"] == ${j(r.counts)} and
        ratification29["partition"] == ${j(r.partition)} and
        ratification29["execution"] == ${j(r.execution)} and
        ratification29["current_publication_history"] == adoption29["current_native29_publication_history"] and
        ratification29["prior_native24_data_adopter_history"] == adoption29["prior_native24_data_adopter_history"] and
        ratification29["prior_native25_zero_entry_history"] == zero_history29,
        "Exact actual180 Root ratification with current selector schema and complete scopes")
    publication29 = adoption29["current_native29_publication_history"]
    require(publication29 == ${j(a.current_native29_publication_history)} and
        publication29["publisher_invocations"] == 2 and publication29["actual_native_activations"] == 1 and
        publication29["first_publisher_activation_creations"] == publication29["first_publisher_ref_actions"] == 0,
        "First read-only canonical-path404 then one actual Native29 activation; no compiler replay")
    adopter_receipt29 = json.loads(get_blob(m["baseline"]["native29_adopter_actual_receipt"]))
    observer_receipt29 = json.loads(get_blob(m["baseline"]["native29_observer_actual_receipt"]))
    require(adopter_receipt29 == ${j(d.native29_adopter_receipt.data)} and
        observer_receipt29 == ${j(d.native29_observer_receipt.data)} and
        ratification29["adopter_actual_receipt"] == m["baseline"]["native29_adopter_actual_receipt"] and
        ratification29["observer_actual_receipt"] == m["baseline"]["native29_observer_actual_receipt"] and
        ratification29["adopter_source"] == adopter_receipt29["source"] and
        ratification29["adopter_peer"] == adopter_receipt29["source_peer"] and
        adopter_receipt29["documents"] == {"adoption":m["baseline"]["native29_adoption"],
            "current":m["baseline"]["current1108"],"providers":m["baseline"]["actual180"]} and
        observer_receipt29["source"] == adoption29["observer"] and
        observer_receipt29["plan"] == adoption29["observer_plan"] and
        observer_receipt29["source_peer"] == adoption29["observer_peer"] and
        observer_receipt29["input"] == adoption29["observer_input"] and
        observer_receipt29["complete_results"] == adoption29["observer_result"] and
        observer_receipt29["whole_member_readback"] == adoption29["binary_full_readback"] and
        observer_receipt29["custody"] == adoption29["custody"] and
        observer_receipt29["physical_readback"] == m["baseline"]["native29_raw_evidence_checkpoint_readback"],
        "Exact current one observer and one data-adopter receipt; original actual field names preserved")
    member_readback29 = json.loads(get_blob(m["baseline"]["native29_member_readback"]))
    custody29 = json.loads(get_blob(m["baseline"]["native29_custody"]))
    require(member_readback29["schema"] == "P196_NATIVE29_ROOT_WHOLE_MEMBER_READBACK_V1" and
        member_readback29["status"] == "ALL_CURRENT_ORIGINAL_MEMBER_BYTES_MATCH" and
        member_readback29["file_count"] == len(member_readback29["members"]) == 121 and
        member_readback29["total_bytes"] == sum(x["pin"]["bytes"] for x in member_readback29["members"]) == 4975209 and
        member_readback29["utf8_members"] == 107 and member_readback29["binary_members"] == 14 and
        len({x["path"] for x in member_readback29["members"]}) == 121 and
        len({x["pin"]["git_blob"] for x in member_readback29["members"]}) == 105 and
        all(x["matched"] is True for x in member_readback29["members"]) and
        member_readback29["physical_checkpoint"] == adoption29["physical_checkpoint"]["commit"] and
        member_readback29["physical_readback"] == m["baseline"]["native29_raw_evidence_checkpoint_readback"] and
        custody29["whole_member_readback"] == m["baseline"]["native29_member_readback"] and
        custody29["physical_checkpoint"] == member_readback29["physical_checkpoint"] and
        custody29["physical_readback"] == member_readback29["physical_readback"] and
        custody29["complete_current_member_access"] is True and
        custody29["documents"]["inventory"] == adoption29["inventory"] and
        custody29["original_job_log_requests"] == 1 and
        adoption29["custody"] == m["baseline"]["native29_custody"],
        "All121 original members fully matched with exact commit-string custody selectors")
    authority_readback29 = json.loads(get_blob(m["baseline"]["native29_adoption_checkpoint_readback"]))
    require(authority_readback29["schema"] == "P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1" and
        authority_readback29["status"] == "ALL_PATHS_MATCH" and
        authority_readback29["commit"] == m["baseline"]["native29_adoption_checkpoint"] and
        authority_readback29["mismatches"] == 0 and
        authority_readback29["paths"] == len(authority_readback29["checks"]) and
        all(x["matched"] is True for x in authority_readback29["checks"]) and
        all(any(x["sha"] == m["baseline"][name]["git_blob"] and x["matched"] is True
                for x in authority_readback29["checks"])
            for name in ("actual180","current1108","native29_adoption","native29_ratification","native29_adopter_actual_receipt")),
        "Whole physical CP738 publication of the exact adopted authority")
    require(current29["excluded_source_ids"] == m["current_consumption"]["excluded_source_ids"] and
        m["current_consumption"]["authority"] == m["baseline"]["current1108"] and
        m["current_consumption"]["count"] == CURRENT_CONSUMED_COUNT,
        "Complete current1108 exclusion set")
    providers = providers30["providers"]
`;
}