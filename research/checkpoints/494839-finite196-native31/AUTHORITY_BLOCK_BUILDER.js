function validateNative30Authority(d,H){
 const checks=[],eq=H.equal,must=(v,label)=>{checks.push({label,matched:!!v});if(!v)throw Error("Native30 authority: "+label);};
 const a=d.native30_adoption.data,r=d.native30_ratification.data,p=d.actual185.data,c=d.current1114.data,old=d.actual180.data,oldc=d.current1108.data,olda=d.native29_adoption.data,m=d.prior_manifest.data,ar=d.native30_adopter_receipt.data,or=d.native30_observer_receipt.data,o=d.prior_observation.data,rb=d.prior_member_readback.data,cu=d.prior_custody.data,pr=d.prior_physical_readback.data;
 for(const [key,w]of Object.entries(d))if(w&&typeof w.raw==="string"&&w.pin)must(eq(H.textPin(w.raw),w.pin),"Whole immutable document "+key);
 must(p.schema==="P196_ACTUAL185_QUALIFIED_PROVIDER_TABLE_V1"&&p.status==="ACTUAL_COMPLETE_FINITE196_NATIVE30_PARTITION_ADOPTED","Exact actual185 schema and status");
 must(eq([p.retained_actual180,p.adoption,p.current1114],[d.actual180.pin,d.native30_adoption.pin,d.current1114.pin]),"Complete actual185 authority joins");
 must(p.providers.length===185&&eq(p.providers.slice(0,180),old.providers)&&eq(p.providers.slice(180),a.source_and_type_admissions),"First180 literal complete scopes plus five actual admissions");
 must(eq(p.counts,{prior_qualified:180,new_source_and_type_admissions:5,providers:185,total_object_bytes:98338896,new_object_bytes:3649016,new_public_types:13,new_ordered_audits:13})&&p.providers.reduce((n,x)=>n+x.object.bytes,0)===98338896,"Actual object/type/audit totals");
 must(a.schema==="P196_FINITE196_NATIVE30_ROOT_ADOPTION_V1"&&a.status==="VERIFIED_COMPLETE_NATIVE30_PARTITION"&&a.complete_batch===true&&eq(a.findings,[])&&a.comparisons===1087,"Exact complete actual Native30 partition");
 must(eq(a.origin,{"run_id":53229768577,"job_id":164839856516,"head":"e7917619b33ba77bedce2a4a5379edfa89cd5b6e","stage":"5cd543ebca036632f84377b02bbb2fac254fad80","attempt":1,"run_number":1}),"Exact original Native30 origin");
 must(eq([a.prior_actual180,a.prior_adoption,a.prior_held_base_safety_adoption,a.prior_native12_adoption],[d.actual180.pin,d.native29_adoption.pin,m.baseline.held_base_safety_adoption,m.baseline.native12_adoption]),"Prior and distinct held source/type origins unchanged");
 must(a.original_provider_count===180&&a.provider_count_after_admission===185&&a.prior_provider_scopes_unchanged===true&&a.provider_recompilations===0&&a.new_original_object_bytes===3649016,"No prior recompilation or enlarged credit");
 must(eq([a.source_and_type_admissions.length,a.consumed.length,a.rejected_sources.length,a.uninvoked.length,a.unresolved_sources.length,a.no_source_entry.length],[5,6,1,0,0,0]),"Complete mixed partition5/6/1/0/0/0");
 must(eq(a.source_dispositions.map(x=>x.status),["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED"]),"Exact six dispositions");
 must(eq(a.source_and_type_admissions.map(x=>x.index),[0,1,2,3,4]),"Exact five admitted positions");
 must(eq(a.consumed,a.source_dispositions.filter(x=>x.consumed))&&eq(a.rejected_sources,[a.source_dispositions[5]])&&eq(a.uninvoked,[]),"Exact consumption/rejection/uninvoked projection");
 must(a.rejected_sources.every(x=>x.consumed===true&&x.admitted===false)&&a.uninvoked.length===0,"Rejected source consumed without admission; no uninvoked source");
 must(eq(a.rejected_sources.map(x=>x.source.git_blob),["adc8de67a078a124321c3095df77c30deb9b2f35"]),"Exact rejected RightAlias identity");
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
 must(c.schema==="P196_CURRENT_ORIGINAL1114_CONSUMPTION_V1"&&c.status==="ROOT_ADOPTED_CURRENT_EXACT1114","Exact current1114 schema/status");
 must(eq([c.prior_context,c.prior_count,c.native30_adoption,c.native30_observation,c.native30_inventory],[d.current1108.pin,1108,d.native30_adoption.pin,a.observer_result,a.inventory]),"Current ledger exact original authority joins");
 must(c.count===1114&&eq(c.excluded_source_ids,ids)&&new Set(ids).size===1114,"Sorted exact1108 plus six actual source markers");
 must(eq([c.entered_native30,c.entered_native30_count,c.native30_uninvoked,c.native30_unresolved,c.native30_no_source_entry],[a.consumed,6,a.uninvoked,[],[]]),"Exact ledger whole source partition");
 must(a.uninvoked.length===0&&a.consumed.every(x=>c.excluded_source_ids.includes(x.source.git_blob)),"All six entered source identities are consumed; no uninvoked row");
 must(eq(p.binary_full_readback,{prior180:old.binary_full_readback,native30:a.binary_full_readback}),"Prior complete object readback scope literal");
 must(r.schema==="P196_NATIVE30_ROOT_ACTUAL_RATIFICATION_V1"&&r.status==="ROOT_ADOPTED_EXACT_NATIVE30_SOURCE_AND_IMPORTED_TYPES","Root final actual185 ratification");
 must(eq([r.providers,r.current,r.adoption],[d.actual185.pin,d.current1114.pin,d.native30_adoption.pin]),"Root whole actual authority pins");
 must(eq(r.prior,{providers:d.actual180.pin,current:d.current1108.pin,adoption:d.native29_adoption.pin,ratification:d.native29_ratification.pin}),"Exact prior180 authority retained");
 must(eq(r.origin,a.origin)&&eq(r.source_and_type_admissions,a.source_and_type_admissions)&&eq(r.counts,p.counts),"Complete Root admitted scope and counts");
 must(eq(r.partition,{consumed:6,admitted:5,rejected:1,uninvoked:0,unresolved:0,no_source_entry:0,complete:true}),"Exact Root actual partition");
 must(eq(r.execution,{actual_observer_invocations:1,complete_observer_results:1,original_log_requests:1,actual_adopter_invocations:1,complete_adopter_results:1,distinct_adopter_results:1,actual_native_activations:1,publisher_invocations:2,prior_provider_or_type_replays:0,old_original_endpoint_requests:0}),"One actual data result and observer; publisher2 native1 history");
 must(eq([r.observer_actual_receipt,r.adopter_actual_receipt],[d.native30_observer_receipt.pin,d.native30_adopter_receipt.pin]),"Exact two original actual receipts");
 must(eq(ar.documents,{adoption:d.native30_adoption.pin,current:d.current1114.pin,providers:d.actual185.pin})&&eq([ar.source,ar.source_peer],[r.adopter_source,r.adopter_peer]),"Actual data helper exact produced documents and distinct peer");
 must(ar.schema==="P196_FINITE196_NATIVE30_ACTUAL_DATA_ADOPTER_RECEIPT_V1"&&ar.status==="ONE_EXACT_ACTUAL_DATA_ADOPTER_CALL_COMPLETED","Actual data receipt schema/status");
 must(eq([ar.actual_adopter_invocations,ar.complete_adopter_results,ar.distinct_adopter_results,ar.actual_observer_invocations,ar.complete_observer_results,ar.original_log_requests,ar.actual_native_activations,ar.publisher_invocations,ar.prior_provider_or_type_replays,ar.old_original_endpoint_requests],[1,1,1,1,1,1,1,2,0,0]),"Exact current data execution counters");
 must(or.schema==="P196_NATIVE30_ROOT_ACTUAL_OBSERVER_RECEIPT_V1"&&or.status==="ONE_ORIGINAL_AWAITED_OBSERVATION_COMPLETED","Actual observer receipt schema/status");
 must(eq([or.source,or.plan,or.source_peer,or.input,or.complete_results,or.custody,or.whole_member_readback,or.physical_readback],[a.observer,a.observer_plan,a.observer_peer,a.observer_input,a.observer_result,a.custody,a.binary_full_readback,d.prior_physical_readback.pin]),"Actual raw observer receipt selector joins");
 must(eq([or.actual_observer_invocations,or.actual_observer_completions,or.original_job_log_requests,or.actual_native_activations,or.publisher_invocations,or.actual_adopter_invocations],[1,1,1,1,2,0]),"Actual observer record precedes data adoption");
 must(eq(a.current_native30_publication_history,r.current_publication_history),"Whole actual publisher2/native1 history");
 must(eq([a.current_native30_publication_history.publisher_invocations,a.current_native30_publication_history.actual_native_activations,a.current_native30_publication_history.first_publisher_activation_creations,a.current_native30_publication_history.first_publisher_ref_actions],[2,1,0,0]),"First read-only content fetch failure did not activate");
 for(const k of ["prior_native16_observer_execution","prior_native16_observer_error_history","prior_native16_ratification","prior_native17_observer_execution","prior_native17_ratification","prior_native18_observer_execution","prior_native18_ratification","prior_native19_observer_execution","prior_native19_ratification","prior_native20_observer_execution","prior_native20_ratification","prior_native21_observer_execution","prior_native21_ratification","prior_native22_observer_execution","prior_native22_ratification","prior_native23_observer_execution","prior_native23_ratification","prior_native23_publication_history","prior_native24_observer_execution","prior_native24_ratification","prior_native24_data_adopter_history","prior_native24_publication_history","prior_native25_zero_entry_history","prior_native26_observer_execution","prior_native26_ratification","prior_native26_data_adopter_history","prior_native26_publication_history","prior_native27_observer_execution","prior_native27_ratification","prior_native27_data_adopter_history","prior_native27_publication_history","prior_native28_observer_execution","prior_native28_ratification","prior_native28_data_adopter_history","prior_native28_publication_history"])must(eq(a[k],olda[k]),"Literal complete earlier history "+k);
 must(eq([a.prior_native29_observer_execution,a.prior_native29_ratification],[olda.observer_execution,d.native29_ratification.pin]),"Immediate prior29 observer and ratification preserved");
 must(eq([a.prior_native24_data_adopter_history,r.prior_native24_data_adopter_history],[olda.prior_native24_data_adopter_history,olda.prior_native24_data_adopter_history]),"Native24 data2/2/1 history literal");
 must(eq([a.prior_native25_zero_entry_history,r.prior_native25_zero_entry_history],[olda.prior_native25_zero_entry_history,olda.prior_native25_zero_entry_history]),"Native25 zero-entry no-adoption literal");
 must(eq(o.plan,a.observer_plan)&&eq(d.prior_observation.pin,a.observer_result)&&o.comparisons===1087&&o.checks.length===1087&&o.checks.every(x=>x.pass)&&eq(o.findings,[]),"Actual complete1087/0 observer");
 must(eq([o.run_id,o.job_id,o.head,o.restored_providers,o.selected_sources,o.admitted_source_count,o.admitted_full_types,o.admitted_ordered_audits],[a.origin.run_id,a.origin.job_id,a.origin.head,180,6,5,13,13]),"Exact actual observer source/type scope");
 must(rb.schema==="P196_NATIVE30_ROOT_WHOLE_MEMBER_READBACK_V1"&&rb.status==="ALL_CURRENT_ORIGINAL_MEMBER_BYTES_MATCH","Exact current whole-member schema/status");
 must(eq([rb.file_count,rb.members.length,rb.total_bytes,rb.utf8_members,rb.binary_members],[85,85,4302889,75,10])&&new Set(rb.members.map(x=>x.path)).size===85&&rb.members.every(x=>x.matched===true),"Every current original member fully matched");
 must(rb.members.reduce((n,x)=>n+x.pin.bytes,0)===4302889&&new Set(rb.members.map(x=>x.pin.git_blob)).size===74,"Exact whole-current byte and distinct-blob totals");
 must(eq([a.binary_full_readback,cu.whole_member_readback,or.whole_member_readback],[d.prior_member_readback.pin,d.prior_member_readback.pin,d.prior_member_readback.pin]),"Whole byte custody pin joins");
 must(eq([rb.physical_checkpoint,cu.physical_checkpoint,or.physical_checkpoint,pr.commit],[a.physical_checkpoint.commit,a.physical_checkpoint.commit,a.physical_checkpoint.commit,a.physical_checkpoint.commit]),"Exact current physical commit string selectors");
 must(eq([rb.physical_readback,cu.physical_readback,or.physical_readback],[d.prior_physical_readback.pin,d.prior_physical_readback.pin,d.prior_physical_readback.pin]),"Whole physical checkpoint readback identity");
 must(pr.status==="ALL_PATHS_MATCH"&&pr.mismatches===0&&pr.paths===pr.checks.length&&pr.checks.every(x=>x.matched===true),"Exact physical whole path readback");
 must(eq(cu.documents.inventory,a.inventory)&&eq(d.prior_custody.pin,a.custody)&&cu.complete_current_member_access===true,"Full original inventory and custody");
 must(d.authority_checkpoint&&d.authority_checkpoint_readback,"Physical actual185 authority checkpoint required");
 const cp=d.authority_checkpoint_readback.data;
 must(cp.schema==="P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1"&&cp.status==="ALL_PATHS_MATCH"&&cp.commit===d.authority_checkpoint&&cp.mismatches===0&&cp.paths===cp.checks.length&&cp.checks.every(x=>x.matched===true),"Whole Root current authority checkpoint");
 for(const k of ["actual185","current1114","native30_adoption","native30_ratification","native30_adopter_receipt"])must(cp.checks.some(x=>x.sha===d[k].pin.git_blob&&x.matched===true),"Physical exact adopted authority "+k);
 return{schema:"P196_NATIVE31_PRIOR_ACTUAL30_AUTHORITY_CHECKS_V1",status:"CLOSED_EXACT_ACTUAL185_CURRENT1114_AUTHORITY",comparisons:checks.length,findings:[],checks,adoption:a,scope_projection:a.source_and_type_admissions.map(row=>Object.fromEntries(fields.map(k=>[k,row[k]]))),execution:{native:0,observer:0,adopter:0,original_endpoints:0,refs:0}};
}
function buildNative31AuthorityBlock(d,H){
 const verified=validateNative30Authority(d,H),a=verified.adoption,r=d.native30_ratification.data;
 const j=v=>{const s=JSON.stringify(v);if(s.includes('"""'))throw Error("Unsafe JSON literal");return 'json.loads(r"""'+s+'""")';};
 const fields=["index","module","source","driver","source_API","source_peer","imports","public_types","ordered_source_audits","ordered_type_audits","printed_axioms","object","object_member","type_object_member","scope","evidence","original_run"];
 return `    adoption30 = json.loads(get_blob(m["baseline"]["native30_adoption"]))
    require(adoption30["schema"] == "P196_FINITE196_NATIVE30_ROOT_ADOPTION_V1" and
        adoption30["status"] == "VERIFIED_COMPLETE_NATIVE30_PARTITION" and
        adoption30["origin"] == ${j(a.origin)} and
        adoption30["prior_actual180"] == m["baseline"]["actual180"] and
        adoption30["prior_adoption"] == m["baseline"]["native29_adoption"] and
        adoption30["prior_held_base_safety_adoption"] == m["baseline"]["held_base_safety_adoption"] and
        adoption30["prior_native12_adoption"] == m["baseline"]["native12_adoption"] and
        adoption30["findings"] == [] and adoption30["complete_batch"] is True and
        adoption30["comparisons"] == 1087 and
        len(adoption30["source_and_type_admissions"]) == 5 and
        len(adoption30["consumed"]) == 6 and len(adoption30["rejected_sources"]) == 1 and
        len(adoption30["uninvoked"]) == 0 and
        adoption30["unresolved_sources"] == adoption30["no_source_entry"] == [] and
        adoption30["original_provider_count"] == 180 and
        adoption30["provider_count_after_admission"] == 185 and
        adoption30["prior_provider_scopes_unchanged"] is True and
        adoption30["provider_recompilations"] == 0 and
        adoption30["new_original_object_bytes"] == 3649016 and
        adoption30["binary_full_readback"] == m["baseline"]["native30_member_readback"],
        "Exact actual Native30 five-admission six-consumed mixed partition")
    require(adoption30["source_dispositions"] == ${j(a.source_dispositions)} and
        adoption30["consumed"] == [row for row in adoption30["source_dispositions"] if row["consumed"] is True] and
        adoption30["rejected_sources"] == [adoption30["source_dispositions"][5]] and
        adoption30["uninvoked"] == [] and
        all(row["admitted"] is False and row["consumed"] is True for row in adoption30["rejected_sources"]) and
        [row["index"] for row in adoption30["source_and_type_admissions"]] == [0,1,2,3,4],
        "Five exact admissions; rejected RightAlias consumed; no uninvoked source")
    expected_scopes30 = ${j(verified.scope_projection)}
    scope_fields30 = ${j(fields)}
    require([{k: row[k] for k in scope_fields30} for row in adoption30["source_and_type_admissions"]] == expected_scopes30 and
        all(row["status"] == "ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
            row["ordered_type_audits"] == row["ordered_source_audits"] and
            row["original_run"] == adoption30["origin"] and
            [x["declaration"] for x in row["printed_axioms"]] == row["ordered_source_audits"] and
            all(set(x["axioms"]).issubset({"propext","Classical.choice","Quot.sound"}) for x in row["printed_axioms"])
            for row in adoption30["source_and_type_admissions"]),
        "Exact whole source/type/API/peer/import/object/audit and original receipt scope")
    require(adoption30["observer_execution"] ==
            {"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1} and
        adoption30["actual_observer_invocations"] == adoption30["complete_results"] ==
            adoption30["original_job_log_requests"] == 1 and
        adoption30["prior_native29_observer_execution"] == adoption29["observer_execution"] and
        adoption30["prior_native29_ratification"] == m["baseline"]["native29_ratification"] and
        adoption30["prior_native29_data_adopter_history"] == ${j(a.prior_native29_data_adopter_history)} and
        adoption30["prior_native29_publication_history"] == ${j(a.prior_native29_publication_history)},
        "One current observer and exact immediately prior Native29 histories")
    for old_history_key, old_history_value in adoption29.items():
        if old_history_key.startswith("prior_native"):
            require(adoption30[old_history_key] == old_history_value,
                "Complete literal earlier adoption history " + old_history_key)
    require(adoption30["prior_native24_data_adopter_history"] == adoption29["prior_native24_data_adopter_history"] and
        adoption30["prior_native24_data_adopter_history"]["execution"] == ratification24["execution"] and
        adoption30["prior_native24_data_adopter_history"]["receipt"] == m["baseline"]["native24_adopter_actual_receipt"] and
        adoption30["prior_native24_data_adopter_history"]["resolved_history"] == m["baseline"]["native24_adopter_resolved_history"] and
        adoption30["prior_native24_data_adopter_history"]["initial_uncertainty"] == m["baseline"]["native24_adopter_initial_uncertainty"],
        "Native24 two completed data evaluations and one distinct immutable result remain literal")
    zero_history30 = adoption30["prior_native25_zero_entry_history"]
    require(zero_history30 == adoption29["prior_native25_zero_entry_history"] and
        zero_history30["closure"] == m["baseline"]["native25_zero_entry_closure"] and
        zero_history30["counts"] == zero25["counts"] and
        zero_history30["execution"] == zero25["execution"] and
        zero_history30["source_dispositions"] == zero25["source_dispositions"] and
        zero_history30["unchanged_authority"] == zero25["unchanged_authority"] and
        zero_history30["new_adoption_created"] is False and zero25["execution"]["actual_adopter_invocations"] == 0,
        "Native25 remains a separate zero-entry history without invented adoption")
    current30 = json.loads(get_blob(m["baseline"]["current1114"]))
    ids30 = sorted(set(current29["excluded_source_ids"] +
        [x["source"]["git_blob"] for x in adoption30["consumed"]]))
    require(current30["schema"] == "P196_CURRENT_ORIGINAL1114_CONSUMPTION_V1" and
        current30["status"] == "ROOT_ADOPTED_CURRENT_EXACT1114" and
        current30["prior_context"] == m["baseline"]["current1108"] and current30["prior_count"] == 1108 and
        current30["native30_adoption"] == m["baseline"]["native30_adoption"] and
        current30["native30_observation"] == adoption30["observer_result"] and
        current30["native30_inventory"] == adoption30["inventory"] and
        current30["entered_native30"] == adoption30["consumed"] and
        current30["entered_native30_count"] == 6 and
        current30["native30_uninvoked"] == adoption30["uninvoked"] and
        current30["native30_unresolved"] == current30["native30_no_source_entry"] == [] and
        current30["count"] == CURRENT_CONSUMED_COUNT and
        current30["excluded_source_ids"] == ids30 and len(set(ids30)) == CURRENT_CONSUMED_COUNT and
        all(x["source"]["git_blob"] not in ids30 for x in adoption30["uninvoked"]),
        "Exact sorted current1114 union from six actual source markers")
    providers31 = json.loads(get_blob(m["baseline"]["actual185"]))
    require(providers31["schema"] == "P196_ACTUAL185_QUALIFIED_PROVIDER_TABLE_V1" and
        providers31["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE30_PARTITION_ADOPTED" and
        providers31["retained_actual180"] == m["baseline"]["actual180"] and
        providers31["adoption"] == m["baseline"]["native30_adoption"] and
        providers31["current1114"] == m["baseline"]["current1114"] and
        providers31["providers"][:180] == providers30["providers"] and
        providers31["providers"][180:] == adoption30["source_and_type_admissions"] and
        len(providers31["providers"]) == EXPECTED_COUNTS["copied_providers"] and
        providers31["counts"] == ${j(d.actual185.data.counts)} and
        sum(row["object"]["bytes"] for row in providers31["providers"]) == EXPECTED_COUNTS["copied_object_bytes"] and
        providers31["binary_full_readback"] ==
            {"prior180":providers30["binary_full_readback"],"native30":adoption30["binary_full_readback"]},
        "First180 complete provider rows literal plus five exact source/type-qualified object rows")
    ratification30 = json.loads(get_blob(m["baseline"]["native30_ratification"]))
    require(ratification30["schema"] == "P196_NATIVE30_ROOT_ACTUAL_RATIFICATION_V1" and
        ratification30["status"] == "ROOT_ADOPTED_EXACT_NATIVE30_SOURCE_AND_IMPORTED_TYPES" and
        ratification30["prior"] == {"providers":m["baseline"]["actual180"],"current":m["baseline"]["current1108"],
            "adoption":m["baseline"]["native29_adoption"],"ratification":m["baseline"]["native29_ratification"]} and
        ratification30["adoption"] == m["baseline"]["native30_adoption"] and
        ratification30["providers"] == m["baseline"]["actual185"] and ratification30["current"] == m["baseline"]["current1114"] and
        ratification30["origin"] == adoption30["origin"] and
        ratification30["source_and_type_admissions"] == adoption30["source_and_type_admissions"] and
        ratification30["counts"] == ${j(r.counts)} and
        ratification30["partition"] == ${j(r.partition)} and
        ratification30["execution"] == ${j(r.execution)} and
        ratification30["current_publication_history"] == adoption30["current_native30_publication_history"] and
        ratification30["prior_native24_data_adopter_history"] == adoption30["prior_native24_data_adopter_history"] and
        ratification30["prior_native25_zero_entry_history"] == zero_history30,
        "Exact actual185 Root ratification with current selector schema and complete scopes")
    publication30 = adoption30["current_native30_publication_history"]
    require(publication30 == ${j(a.current_native30_publication_history)} and
        publication30["publisher_invocations"] == 2 and publication30["actual_native_activations"] == 1 and
        publication30["first_publisher_activation_creations"] == publication30["first_publisher_ref_actions"] == 0,
        "First read-only controller fetch failure then one actual Native30 activation; no compiler replay")
    adopter_receipt30 = json.loads(get_blob(m["baseline"]["native30_adopter_actual_receipt"]))
    observer_receipt30 = json.loads(get_blob(m["baseline"]["native30_observer_actual_receipt"]))
    require(adopter_receipt30 == ${j(d.native30_adopter_receipt.data)} and
        observer_receipt30 == ${j(d.native30_observer_receipt.data)} and
        ratification30["adopter_actual_receipt"] == m["baseline"]["native30_adopter_actual_receipt"] and
        ratification30["observer_actual_receipt"] == m["baseline"]["native30_observer_actual_receipt"] and
        ratification30["adopter_source"] == adopter_receipt30["source"] and
        ratification30["adopter_peer"] == adopter_receipt30["source_peer"] and
        adopter_receipt30["documents"] == {"adoption":m["baseline"]["native30_adoption"],
            "current":m["baseline"]["current1114"],"providers":m["baseline"]["actual185"]} and
        observer_receipt30["source"] == adoption30["observer"] and
        observer_receipt30["plan"] == adoption30["observer_plan"] and
        observer_receipt30["source_peer"] == adoption30["observer_peer"] and
        observer_receipt30["input"] == adoption30["observer_input"] and
        observer_receipt30["complete_results"] == adoption30["observer_result"] and
        observer_receipt30["whole_member_readback"] == adoption30["binary_full_readback"] and
        observer_receipt30["custody"] == adoption30["custody"] and
        observer_receipt30["physical_readback"] == m["baseline"]["native30_raw_evidence_checkpoint_readback"],
        "Exact current one observer and one data-adopter receipt; original actual field names preserved")
    member_readback30 = json.loads(get_blob(m["baseline"]["native30_member_readback"]))
    custody30 = json.loads(get_blob(m["baseline"]["native30_custody"]))
    require(member_readback30["schema"] == "P196_NATIVE30_ROOT_WHOLE_MEMBER_READBACK_V1" and
        member_readback30["status"] == "ALL_CURRENT_ORIGINAL_MEMBER_BYTES_MATCH" and
        member_readback30["file_count"] == len(member_readback30["members"]) == 85 and
        member_readback30["total_bytes"] == sum(x["pin"]["bytes"] for x in member_readback30["members"]) == 4302889 and
        member_readback30["utf8_members"] == 75 and member_readback30["binary_members"] == 10 and
        len({x["path"] for x in member_readback30["members"]}) == 85 and
        len({x["pin"]["git_blob"] for x in member_readback30["members"]}) == 74 and
        all(x["matched"] is True for x in member_readback30["members"]) and
        member_readback30["physical_checkpoint"] == adoption30["physical_checkpoint"]["commit"] and
        member_readback30["physical_readback"] == m["baseline"]["native30_raw_evidence_checkpoint_readback"] and
        custody30["whole_member_readback"] == m["baseline"]["native30_member_readback"] and
        custody30["physical_checkpoint"] == member_readback30["physical_checkpoint"] and
        custody30["physical_readback"] == member_readback30["physical_readback"] and
        custody30["complete_current_member_access"] is True and
        custody30["documents"]["inventory"] == adoption30["inventory"] and
        custody30["original_job_log_requests"] == 1 and
        adoption30["custody"] == m["baseline"]["native30_custody"],
        "All85 original members fully matched with exact commit-string custody selectors")
    authority_readback30 = json.loads(get_blob(m["baseline"]["native30_adoption_checkpoint_readback"]))
    require(authority_readback30["schema"] == "P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1" and
        authority_readback30["status"] == "ALL_PATHS_MATCH" and
        authority_readback30["commit"] == m["baseline"]["native30_adoption_checkpoint"] and
        authority_readback30["mismatches"] == 0 and
        authority_readback30["paths"] == len(authority_readback30["checks"]) and
        all(x["matched"] is True for x in authority_readback30["checks"]) and
        all(any(x["sha"] == m["baseline"][name]["git_blob"] and x["matched"] is True
                for x in authority_readback30["checks"])
            for name in ("actual185","current1114","native30_adoption","native30_ratification","native30_adopter_actual_receipt")),
        "Whole physical CP742 publication of the exact adopted authority")
    require(current30["excluded_source_ids"] == m["current_consumption"]["excluded_source_ids"] and
        m["current_consumption"]["authority"] == m["baseline"]["current1114"] and
        m["current_consumption"]["count"] == CURRENT_CONSUMED_COUNT,
        "Complete current1114 exclusion set")
    providers = providers31["providers"]
`;
}