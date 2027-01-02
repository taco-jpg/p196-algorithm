function validateNative31Authority(d,H){
 const checks=[],eq=H.equal,must=(v,label)=>{checks.push({label,matched:!!v});if(!v)throw Error("Native31 authority: "+label);};
 const a=d.native31_adoption.data,r=d.native31_ratification.data,p=d.actual189.data,c=d.current1119.data,old=d.actual185.data,oldc=d.current1114.data,olda=d.native30_adoption.data,m=d.prior_manifest.data,ar=d.native31_adopter_receipt.data,or=d.native31_observer_receipt.data,o=d.prior_observation.data,rb=d.prior_member_readback.data,cu=d.prior_custody.data,pr=d.prior_physical_readback.data;
 for(const [key,w]of Object.entries(d))if(w&&typeof w.raw==="string"&&w.pin)must(eq(H.textPin(w.raw),w.pin),"Whole immutable document "+key);
 must(p.schema==="P196_ACTUAL189_QUALIFIED_PROVIDER_TABLE_V1"&&p.status==="ACTUAL_COMPLETE_FINITE196_NATIVE31_PARTITION_ADOPTED","Exact actual189 schema and status");
 must(eq([p.retained_actual185,p.adoption,p.current1119],[d.actual185.pin,d.native31_adoption.pin,d.current1119.pin]),"Complete actual189 authority joins");
 must(p.providers.length===189&&eq(p.providers.slice(0,185),old.providers)&&eq(p.providers.slice(185),a.source_and_type_admissions),"First185 literal complete scopes plus four actual admissions");
 must(eq(p.counts,{prior_qualified:185,new_source_and_type_admissions:4,providers:189,total_object_bytes:102209184,new_object_bytes:3870288,new_public_types:5,new_ordered_audits:4})&&p.providers.reduce((n,x)=>n+x.object.bytes,0)===102209184,"Actual object/type/audit totals");
 must(a.schema==="P196_FINITE196_NATIVE31_ROOT_ADOPTION_V1"&&a.status==="VERIFIED_COMPLETE_NATIVE31_PARTITION"&&a.complete_batch===true&&eq(a.findings,[])&&a.comparisons===915,"Exact complete actual Native31 partition");
 must(eq(a.origin,{"run_id":53234516700,"job_id":164855190827,"head":"e5020a4e453c6a681a88f3f1f99a4fd12ae4af1b","stage":"93bdab2b34b7ec889b3dabe8779c705158588d4c","attempt":1,"run_number":1}),"Exact original Native31 origin");
 must(eq([a.prior_actual185,a.prior_adoption,a.prior_held_base_safety_adoption,a.prior_native12_adoption],[d.actual185.pin,d.native30_adoption.pin,m.baseline.held_base_safety_adoption,m.baseline.native12_adoption]),"Prior and distinct held source/type origins unchanged");
 must(a.original_provider_count===185&&a.provider_count_after_admission===189&&a.prior_provider_scopes_unchanged===true&&a.provider_recompilations===0&&a.new_original_object_bytes===3870288,"No prior recompilation or enlarged credit");
 must(eq([a.source_and_type_admissions.length,a.consumed.length,a.rejected_sources.length,a.uninvoked.length,a.unresolved_sources.length,a.no_source_entry.length],[4,5,1,0,0,0]),"Complete mixed partition4/5/1/0/0/0");
 must(eq(a.source_dispositions.map(x=>x.status),["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED"]),"Exact five dispositions");
 must(eq(a.source_and_type_admissions.map(x=>x.index),[0,1,2,3]),"Exact four admitted positions");
 must(eq(a.consumed,a.source_dispositions.filter(x=>x.consumed))&&eq(a.rejected_sources,[a.source_dispositions[4]])&&eq(a.uninvoked,[]),"Exact consumption/rejection/uninvoked projection");
 must(a.rejected_sources.every(x=>x.consumed===true&&x.admitted===false)&&a.uninvoked.length===0,"Rejected source consumed without admission; no uninvoked source");
 must(eq(a.rejected_sources.map(x=>x.source.git_blob),["f8b116e673f545dfb015113d7d948df23632b17c"]),"Exact rejected Contraction identity");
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
 must(c.schema==="P196_CURRENT_ORIGINAL1119_CONSUMPTION_V1"&&c.status==="ROOT_ADOPTED_CURRENT_EXACT1119","Exact current1119 schema/status");
 must(eq([c.prior_context,c.prior_count,c.native31_adoption,c.native31_observation,c.native31_inventory],[d.current1114.pin,1114,d.native31_adoption.pin,a.observer_result,a.inventory]),"Current ledger exact original authority joins");
 must(c.count===1119&&eq(c.excluded_source_ids,ids)&&new Set(ids).size===1119,"Sorted exact1114 plus five actual source markers");
 must(eq([c.entered_native31,c.entered_native31_count,c.native31_uninvoked,c.native31_unresolved,c.native31_no_source_entry],[a.consumed,5,a.uninvoked,[],[]]),"Exact ledger whole source partition");
 must(a.uninvoked.length===0&&a.consumed.every(x=>c.excluded_source_ids.includes(x.source.git_blob)),"All five entered source identities are consumed; no uninvoked row");
 must(eq(p.binary_full_readback,{prior185:old.binary_full_readback,native31:a.binary_full_readback}),"Prior complete object readback scope literal");
 must(r.schema==="P196_NATIVE31_ROOT_ACTUAL_RATIFICATION_V1"&&r.status==="ROOT_ADOPTED_EXACT_NATIVE31_SOURCE_AND_IMPORTED_TYPES","Root final actual189 ratification");
 must(eq([r.providers,r.current,r.adoption],[d.actual189.pin,d.current1119.pin,d.native31_adoption.pin]),"Root whole actual authority pins");
 must(eq(r.prior,{providers:d.actual185.pin,current:d.current1114.pin,adoption:d.native30_adoption.pin,ratification:d.native30_ratification.pin}),"Exact prior185 authority retained");
 must(eq(r.origin,a.origin)&&eq(r.source_and_type_admissions,a.source_and_type_admissions)&&eq(r.counts,p.counts),"Complete Root admitted scope and counts");
 must(eq(r.partition,{consumed:5,admitted:4,rejected:1,uninvoked:0,unresolved:0,no_source_entry:0,complete:true}),"Exact Root actual partition");
 must(eq(r.execution,{actual_observer_invocations:1,complete_observer_results:1,original_log_requests:1,actual_adopter_invocations:1,complete_adopter_results:1,distinct_adopter_results:1,actual_native_activations:1,publisher_invocations:1,prior_provider_or_type_replays:0,old_original_endpoint_requests:0}),"One actual data result and observer; publisher1 native1 history");
 must(eq([r.observer_actual_receipt,r.adopter_actual_receipt],[d.native31_observer_receipt.pin,d.native31_adopter_receipt.pin]),"Exact two original actual receipts");
 must(eq(ar.documents,{adoption:d.native31_adoption.pin,current:d.current1119.pin,providers:d.actual189.pin})&&eq([ar.source,ar.source_peer],[r.adopter_source,r.adopter_peer]),"Actual data helper exact produced documents and distinct peer");
 must(ar.schema==="P196_FINITE196_NATIVE31_ACTUAL_DATA_ADOPTER_RECEIPT_V1"&&ar.status==="ONE_EXACT_ACTUAL_DATA_ADOPTER_CALL_COMPLETED","Actual data receipt schema/status");
 must(eq([ar.actual_adopter_invocations,ar.complete_adopter_results,ar.distinct_adopter_results,ar.actual_observer_invocations,ar.complete_observer_results,ar.original_log_requests,ar.actual_native_activations,ar.publisher_invocations,ar.prior_provider_or_type_replays,ar.old_original_endpoint_requests],[1,1,1,1,1,1,1,1,0,0]),"Exact current data execution counters");
 must(or.schema==="P196_NATIVE31_ROOT_OBSERVER_RECEIPT_V1","Exact original observer receipt schema");
 must(eq([or.source,or.plan,or.peer,or.input,or.output,or.member_readback],[a.observer,a.observer_plan,a.observer_peer,a.observer_input,a.observer_result,a.binary_full_readback]),"Exact raw observer receipt source/peer/output/member selectors");
 must(eq([or.actual_invocations,or.completed_results,or.original_job_log_requests,or.comparisons],[1,1,1,915])&&eq(or.findings,[])&&eq(or.source_dispositions,a.source_dispositions),"Exact one actual complete observer and source partition");
 must(eq([or.admitted_source_count,or.admitted_full_types,or.admitted_ordered_audits],[4,5,4]),"Exact observer candidate type and audit counts");
 const oe=d.prior_observer_entry.data,lr=d.prior_log_receipt.data,pub=d.prior_publication_receipt.data;
 must(eq(or.entry,d.prior_observer_entry.pin)&&oe.schema==="P196_NATIVE31_ROOT_OBSERVER_ENTRY_V1"&&eq([oe.source,oe.plan,oe.peer,oe.input,oe.member_readback],[or.source,or.plan,or.peer,or.input,or.member_readback])&&oe.actual_invocations===1&&oe.automatic_retry===false,"Exact immutable original observer entry without retry");
 must(lr.schema==="P196_NATIVE31_ORIGINAL_LOG_RECEIPT_V1"&&lr.status==="ORIGINAL_RESPONSE_SAVED"&&lr.requests===1&&eq([lr.run_id,lr.job_id,lr.head,lr.stage,lr.attempt],[a.origin.run_id,a.origin.job_id,a.origin.head,a.origin.stage,1]),"Sole original log request exact origin");
 must(eq([cu.original_job_log_receipt,cu.original_job_log],[d.prior_log_receipt.pin,lr.raw]),"Authenticated whole original log and acquisition receipt");
 must(eq(a.current_native31_publication_history,r.current_publication_history),"Whole actual publisher1/native1 history");
 const ph=a.current_native31_publication_history;
 must(eq([ph.publisher_invocations,ph.actual_native_activations,ph.successful_publisher_checks,ph.automatic_retry],[1,1,6,false]),"One exact successful publisher and activation");
 must(pub.schema==="P196_NATIVE31_ROOT_PUBLISHER_RECEIPT_V1"&&pub.invocation===1&&pub.activation_successful===true&&pub.automatic_retry===false&&pub.result.checks===6&&pub.result.ref.success===true,"Actual one-call publisher receipt");
 must(eq([ph.activation_receipt,pub.result.parent,pub.result.commit,ph.actual_activation_parent,ph.actual_activation_head],[d.prior_publication_receipt.pin,a.origin.stage,a.origin.head,a.origin.stage,a.origin.head]),"Actual publisher exact origin and immutable receipt");
 must(eq(ph.publication_result,{record:d.prior_publication_receipt.pin,path:["result"]})&&eq(ph.parent_preflight_basis.returned_result,ph.publication_result)&&eq([ph.initial_stage_checkpoint,ph.initial_stage_readback],[pub.checkpoint.commit,pub.checkpoint_readback]),"Embedded publisher result and distinct initial-stage evidence preserved");
 for(const k of ["prior_native16_observer_execution","prior_native16_observer_error_history","prior_native16_ratification","prior_native17_observer_execution","prior_native17_ratification","prior_native18_observer_execution","prior_native18_ratification","prior_native19_observer_execution","prior_native19_ratification","prior_native20_observer_execution","prior_native20_ratification","prior_native21_observer_execution","prior_native21_ratification","prior_native22_observer_execution","prior_native22_ratification","prior_native23_observer_execution","prior_native23_ratification","prior_native23_publication_history","prior_native24_observer_execution","prior_native24_ratification","prior_native24_data_adopter_history","prior_native24_publication_history","prior_native25_zero_entry_history","prior_native26_observer_execution","prior_native26_ratification","prior_native26_data_adopter_history","prior_native26_publication_history","prior_native27_observer_execution","prior_native27_ratification","prior_native27_data_adopter_history","prior_native27_publication_history","prior_native28_observer_execution","prior_native28_ratification","prior_native28_data_adopter_history","prior_native28_publication_history"])must(eq(a[k],olda[k]),"Literal complete earlier history "+k);
 for(const k of ["prior_native29_observer_execution","prior_native29_ratification","prior_native29_data_adopter_history","prior_native29_publication_history"])must(eq(a[k],olda[k]),"Literal complete previous29 history "+k);
 must(eq([a.prior_native30_observer_execution,a.prior_native30_ratification],[olda.observer_execution,d.native30_ratification.pin]),"Immediate prior29 observer and ratification preserved");
 must(eq([a.prior_native24_data_adopter_history,r.prior_native24_data_adopter_history],[olda.prior_native24_data_adopter_history,olda.prior_native24_data_adopter_history]),"Native24 data2/2/1 history literal");
 must(eq([a.prior_native25_zero_entry_history,r.prior_native25_zero_entry_history],[olda.prior_native25_zero_entry_history,olda.prior_native25_zero_entry_history]),"Native25 zero-entry no-adoption literal");
 must(eq(o.plan,a.observer_plan)&&eq(d.prior_observation.pin,a.observer_result)&&o.comparisons===915&&o.checks.length===915&&o.checks.every(x=>x.pass)&&eq(o.findings,[]),"Actual complete1087/0 observer");
 must(eq([o.run_id,o.job_id,o.head,o.restored_providers,o.selected_sources,o.admitted_source_count,o.admitted_full_types,o.admitted_ordered_audits],[a.origin.run_id,a.origin.job_id,a.origin.head,185,5,4,5,4]),"Exact actual observer source/type scope");
 must(rb.schema==="P196_NATIVE31_ROOT_WHOLE_MEMBER_READBACK_V1"&&rb.status==="ALL_ORIGINAL_MEMBER_BYTES_MATCH","Exact current whole-member schema/status");
 must(Array.isArray(rb.checks)&&eq([rb.members,rb.checks.length,rb.unique_members,rb.comparisons,rb.total_bytes],[71,71,63,71,4478364])&&eq(rb.findings,[])&&new Set(rb.checks.map(x=>x.path)).size===71&&rb.checks.every(x=>x.matched===true),"Every current original member fully matched");
 must(rb.checks.reduce((n,x)=>n+x.pin.bytes,0)===4478364&&new Set(rb.checks.map(x=>x.pin.git_blob)).size===63,"Exact whole-current byte and distinct-blob totals");
 must(eq([rb.checks.filter(x=>x.encoding==="utf8").length,rb.checks.filter(x=>x.encoding==="base64").length],[63,8])&&rb.checks.every(x=>["utf8","base64"].includes(x.encoding)),"Exact text and binary full-read scope");
 must(rb.checks.every(x=>eq(x.origin,{run_id:a.origin.run_id,job_id:a.origin.job_id,head:a.origin.head,stage:a.origin.stage})),"Every whole-read member exact original origin");
 must(eq([a.binary_full_readback,cu.whole_member_readback,or.member_readback],[d.prior_member_readback.pin,d.prior_member_readback.pin,d.prior_member_readback.pin]),"Whole byte custody pin joins");
 must(eq(rb.checkpoint,cu.physical_checkpoint)&&eq([rb.checkpoint.commit,cu.physical_checkpoint.commit,pr.commit],[a.physical_checkpoint.commit,a.physical_checkpoint.commit,a.physical_checkpoint.commit]),"Exact complete physical checkpoint objects");
 must(eq(cu.physical_path_readback,d.prior_physical_readback.pin)&&eq([pr.commit,pr.tree,pr.parent,pr.paths],[rb.checkpoint.commit,rb.checkpoint.tree,rb.checkpoint.parent,rb.checkpoint.paths]),"Whole physical checkpoint readback identity");
 must(pr.status==="ALL_PATHS_MATCH"&&pr.mismatches===0&&pr.paths===pr.checks.length&&pr.checks.every(x=>x.matched===true),"Exact physical whole path readback");
 const prefix=d.prior_manifest.data.checkpoint_root+"/original/",phys=new Map(pr.checks.map(x=>[x.path,x.sha]));
 must(rb.checks.every(x=>phys.get(prefix+x.path)===x.pin.git_blob),"Every exact original member physical placement");
 must(eq(cu.documents.inventory,a.inventory)&&eq(rb.inventory,a.inventory)&&eq(d.prior_custody.pin,a.custody)&&cu.complete_current_member_access===true,"Full original inventory and custody");
 must(d.authority_checkpoint&&d.authority_checkpoint_readback,"Physical actual189 authority checkpoint required");
 const cp=d.authority_checkpoint_readback.data;
 must(cp.schema==="P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1"&&cp.status==="ALL_PATHS_MATCH"&&cp.commit===d.authority_checkpoint&&cp.mismatches===0&&cp.paths===cp.checks.length&&cp.checks.every(x=>x.matched===true),"Whole Root current authority checkpoint");
 for(const k of ["actual189","current1119","native31_adoption","native31_ratification","native31_adopter_receipt"])must(cp.checks.some(x=>x.sha===d[k].pin.git_blob&&x.matched===true),"Physical exact adopted authority "+k);
 return{schema:"P196_NATIVE32_PRIOR_ACTUAL30_AUTHORITY_CHECKS_V1",status:"CLOSED_EXACT_ACTUAL189_CURRENT1119_AUTHORITY",comparisons:checks.length,findings:[],checks,adoption:a,scope_projection:a.source_and_type_admissions.map(row=>Object.fromEntries(fields.map(k=>[k,row[k]]))),execution:{native:0,observer:0,adopter:0,original_endpoints:0,refs:0}};
}
function buildNative32AuthorityBlock(d,H){
 const verified=validateNative31Authority(d,H),a=verified.adoption,r=d.native31_ratification.data;
 const j=v=>{const s=JSON.stringify(v);if(s.includes('"""'))throw Error("Unsafe JSON literal");return 'json.loads(r"""'+s+'""")';};
 const fields=["index","module","source","driver","source_API","source_peer","imports","public_types","ordered_source_audits","ordered_type_audits","printed_axioms","object","object_member","type_object_member","scope","evidence","original_run"];
 return `    adoption31 = json.loads(get_blob(m["baseline"]["native31_adoption"]))
    require(adoption31["schema"] == "P196_FINITE196_NATIVE31_ROOT_ADOPTION_V1" and
        adoption31["status"] == "VERIFIED_COMPLETE_NATIVE31_PARTITION" and
        adoption31["origin"] == ${j(a.origin)} and
        adoption31["prior_actual185"] == m["baseline"]["actual185"] and
        adoption31["prior_adoption"] == m["baseline"]["native30_adoption"] and
        adoption31["prior_held_base_safety_adoption"] == m["baseline"]["held_base_safety_adoption"] and
        adoption31["prior_native12_adoption"] == m["baseline"]["native12_adoption"] and
        adoption31["findings"] == [] and adoption31["complete_batch"] is True and
        adoption31["comparisons"] == 915 and
        len(adoption31["source_and_type_admissions"]) == 4 and
        len(adoption31["consumed"]) == 5 and len(adoption31["rejected_sources"]) == 1 and
        len(adoption31["uninvoked"]) == 0 and
        adoption31["unresolved_sources"] == adoption31["no_source_entry"] == [] and
        adoption31["original_provider_count"] == 185 and
        adoption31["provider_count_after_admission"] == 189 and
        adoption31["prior_provider_scopes_unchanged"] is True and
        adoption31["provider_recompilations"] == 0 and
        adoption31["new_original_object_bytes"] == 3870288 and
        adoption31["binary_full_readback"] == m["baseline"]["native31_member_readback"],
        "Exact actual Native31 four-admission five-consumed mixed partition")
    require(adoption31["source_dispositions"] == ${j(a.source_dispositions)} and
        adoption31["consumed"] == [row for row in adoption31["source_dispositions"] if row["consumed"] is True] and
        adoption31["rejected_sources"] == [adoption31["source_dispositions"][4]] and
        adoption31["uninvoked"] == [] and
        all(row["admitted"] is False and row["consumed"] is True for row in adoption31["rejected_sources"]) and
        [row["index"] for row in adoption31["source_and_type_admissions"]] == [0,1,2,3],
        "Four exact admissions; rejected Contraction consumed; no uninvoked source")
    expected_scopes31 = ${j(verified.scope_projection)}
    scope_fields31 = ${j(fields)}
    require([{k: row[k] for k in scope_fields31} for row in adoption31["source_and_type_admissions"]] == expected_scopes31 and
        all(row["status"] == "ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
            row["ordered_type_audits"] == row["ordered_source_audits"] and
            row["original_run"] == adoption31["origin"] and
            [x["declaration"] for x in row["printed_axioms"]] == row["ordered_source_audits"] and
            all(set(x["axioms"]).issubset({"propext","Classical.choice","Quot.sound"}) for x in row["printed_axioms"])
            for row in adoption31["source_and_type_admissions"]),
        "Exact whole source/type/API/peer/import/object/audit and original receipt scope")
    require(adoption31["observer_execution"] ==
            {"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1} and
        adoption31["actual_observer_invocations"] == adoption31["complete_results"] ==
            adoption31["original_job_log_requests"] == 1 and
        adoption31["prior_native30_observer_execution"] == adoption30["observer_execution"] and
        adoption31["prior_native30_ratification"] == m["baseline"]["native30_ratification"] and
        adoption31["prior_native30_data_adopter_history"] == ${j(a.prior_native30_data_adopter_history)} and
        adoption31["prior_native30_publication_history"] == ${j(a.prior_native30_publication_history)},
        "One current observer and exact immediately prior Native30 histories")
    for old_history_key, old_history_value in adoption30.items():
        if old_history_key.startswith("prior_native"):
            require(adoption31[old_history_key] == old_history_value,
                "Complete literal earlier adoption history " + old_history_key)
    require(adoption31["prior_native24_data_adopter_history"] == adoption30["prior_native24_data_adopter_history"] and
        adoption31["prior_native24_data_adopter_history"]["execution"] == ratification24["execution"] and
        adoption31["prior_native24_data_adopter_history"]["receipt"] == m["baseline"]["native24_adopter_actual_receipt"] and
        adoption31["prior_native24_data_adopter_history"]["resolved_history"] == m["baseline"]["native24_adopter_resolved_history"] and
        adoption31["prior_native24_data_adopter_history"]["initial_uncertainty"] == m["baseline"]["native24_adopter_initial_uncertainty"],
        "Native24 two completed data evaluations and one distinct immutable result remain literal")
    zero_history31 = adoption31["prior_native25_zero_entry_history"]
    require(zero_history31 == adoption30["prior_native25_zero_entry_history"] and
        zero_history31["closure"] == m["baseline"]["native25_zero_entry_closure"] and
        zero_history31["counts"] == zero25["counts"] and
        zero_history31["execution"] == zero25["execution"] and
        zero_history31["source_dispositions"] == zero25["source_dispositions"] and
        zero_history31["unchanged_authority"] == zero25["unchanged_authority"] and
        zero_history31["new_adoption_created"] is False and zero25["execution"]["actual_adopter_invocations"] == 0,
        "Native25 remains a separate zero-entry history without invented adoption")
    current31 = json.loads(get_blob(m["baseline"]["current1119"]))
    ids31 = sorted(set(current30["excluded_source_ids"] +
        [x["source"]["git_blob"] for x in adoption31["consumed"]]))
    require(current31["schema"] == "P196_CURRENT_ORIGINAL1119_CONSUMPTION_V1" and
        current31["status"] == "ROOT_ADOPTED_CURRENT_EXACT1119" and
        current31["prior_context"] == m["baseline"]["current1114"] and current31["prior_count"] == 1114 and
        current31["native31_adoption"] == m["baseline"]["native31_adoption"] and
        current31["native31_observation"] == adoption31["observer_result"] and
        current31["native31_inventory"] == adoption31["inventory"] and
        current31["entered_native31"] == adoption31["consumed"] and
        current31["entered_native31_count"] == 5 and
        current31["native31_uninvoked"] == adoption31["uninvoked"] and
        current31["native31_unresolved"] == current31["native31_no_source_entry"] == [] and
        current31["count"] == CURRENT_CONSUMED_COUNT and
        current31["excluded_source_ids"] == ids31 and len(set(ids31)) == CURRENT_CONSUMED_COUNT and
        all(x["source"]["git_blob"] not in ids31 for x in adoption31["uninvoked"]),
        "Exact sorted current1119 union from five actual source markers")
    providers32 = json.loads(get_blob(m["baseline"]["actual189"]))
    require(providers32["schema"] == "P196_ACTUAL189_QUALIFIED_PROVIDER_TABLE_V1" and
        providers32["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE31_PARTITION_ADOPTED" and
        providers32["retained_actual185"] == m["baseline"]["actual185"] and
        providers32["adoption"] == m["baseline"]["native31_adoption"] and
        providers32["current1119"] == m["baseline"]["current1119"] and
        providers32["providers"][:185] == providers31["providers"] and
        providers32["providers"][185:] == adoption31["source_and_type_admissions"] and
        len(providers32["providers"]) == EXPECTED_COUNTS["copied_providers"] and
        providers32["counts"] == ${j(d.actual189.data.counts)} and
        sum(row["object"]["bytes"] for row in providers32["providers"]) == EXPECTED_COUNTS["copied_object_bytes"] and
        providers32["binary_full_readback"] ==
            {"prior185":providers31["binary_full_readback"],"native31":adoption31["binary_full_readback"]},
        "First185 complete provider rows literal plus four exact source/type-qualified object rows")
    ratification31 = json.loads(get_blob(m["baseline"]["native31_ratification"]))
    require(ratification31["schema"] == "P196_NATIVE31_ROOT_ACTUAL_RATIFICATION_V1" and
        ratification31["status"] == "ROOT_ADOPTED_EXACT_NATIVE31_SOURCE_AND_IMPORTED_TYPES" and
        ratification31["prior"] == {"providers":m["baseline"]["actual185"],"current":m["baseline"]["current1114"],
            "adoption":m["baseline"]["native30_adoption"],"ratification":m["baseline"]["native30_ratification"]} and
        ratification31["adoption"] == m["baseline"]["native31_adoption"] and
        ratification31["providers"] == m["baseline"]["actual189"] and ratification31["current"] == m["baseline"]["current1119"] and
        ratification31["origin"] == adoption31["origin"] and
        ratification31["source_and_type_admissions"] == adoption31["source_and_type_admissions"] and
        ratification31["counts"] == ${j(r.counts)} and
        ratification31["partition"] == ${j(r.partition)} and
        ratification31["execution"] == ${j(r.execution)} and
        ratification31["current_publication_history"] == adoption31["current_native31_publication_history"] and
        ratification31["prior_native24_data_adopter_history"] == adoption31["prior_native24_data_adopter_history"] and
        ratification31["prior_native25_zero_entry_history"] == zero_history31,
        "Exact actual189 Root ratification with current selector schema and complete scopes")
    publication31 = adoption31["current_native31_publication_history"]
    require(publication31 == ${j(a.current_native31_publication_history)} and
        publication31["publisher_invocations"] == publication31["actual_native_activations"] == 1 and
        publication31["successful_publisher_checks"] == 6 and publication31["automatic_retry"] is False,
        "One exact original Native31 publication and activation with no retry")
    publication_receipt31 = json.loads(get_blob(m["baseline"]["native31_publication_receipt"]))
    require(publication_receipt31 == ${j(d.prior_publication_receipt.data)} and
        publication31["activation_receipt"] == m["baseline"]["native31_publication_receipt"] and
        publication_receipt31["invocation"] == 1 and
        publication_receipt31["activation_successful"] is True and
        publication_receipt31["result"]["checks"] == 6 and publication_receipt31["result"]["ref"]["success"] is True and
        publication_receipt31["result"]["parent"] == adoption31["origin"]["stage"] and
        publication_receipt31["result"]["commit"] == adoption31["origin"]["head"] and
        publication31["publication_result"] == {"record":m["baseline"]["native31_publication_receipt"],"path":["result"]},
        "Exact embedded publisher result and original one-call origin")
    adopter_receipt31 = json.loads(get_blob(m["baseline"]["native31_adopter_actual_receipt"]))
    observer_receipt31 = json.loads(get_blob(m["baseline"]["native31_observer_actual_receipt"]))
    require(adopter_receipt31 == ${j(d.native31_adopter_receipt.data)} and
        observer_receipt31 == ${j(d.native31_observer_receipt.data)} and
        ratification31["adopter_actual_receipt"] == m["baseline"]["native31_adopter_actual_receipt"] and
        ratification31["observer_actual_receipt"] == m["baseline"]["native31_observer_actual_receipt"] and
        ratification31["adopter_source"] == adopter_receipt31["source"] and
        ratification31["adopter_peer"] == adopter_receipt31["source_peer"] and
        adopter_receipt31["documents"] == {"adoption":m["baseline"]["native31_adoption"],
            "current":m["baseline"]["current1119"],"providers":m["baseline"]["actual189"]} and
        observer_receipt31["source"] == adoption31["observer"] and
        observer_receipt31["plan"] == adoption31["observer_plan"] and
        observer_receipt31["peer"] == adoption31["observer_peer"] and
        observer_receipt31["input"] == adoption31["observer_input"] and
        observer_receipt31["output"] == adoption31["observer_result"] and
        observer_receipt31["member_readback"] == adoption31["binary_full_readback"] and
        observer_receipt31["actual_invocations"] == observer_receipt31["completed_results"] ==
            observer_receipt31["original_job_log_requests"] == 1,
        "Exact current one observer and one data-adopter receipt with actual original selectors")
    observer_entry31 = json.loads(get_blob(m["baseline"]["native31_observer_entry"]))
    original_log_receipt31 = json.loads(get_blob(m["baseline"]["native31_original_log_receipt"]))
    require(observer_entry31 == ${j(d.prior_observer_entry.data)} and
        original_log_receipt31 == ${j(d.prior_log_receipt.data)} and
        observer_receipt31["entry"] == m["baseline"]["native31_observer_entry"] and
        observer_entry31["source"] == observer_receipt31["source"] and
        observer_entry31["input"] == observer_receipt31["input"] and
        observer_entry31["actual_invocations"] == original_log_receipt31["requests"] == 1 and
        observer_entry31["automatic_retry"] is False,
        "Exact immutable observer entry and sole original log acquisition")
    member_readback31 = json.loads(get_blob(m["baseline"]["native31_member_readback"]))
    custody31 = json.loads(get_blob(m["baseline"]["native31_custody"]))
    require(member_readback31["schema"] == "P196_NATIVE31_ROOT_WHOLE_MEMBER_READBACK_V1" and
        member_readback31["status"] == "ALL_ORIGINAL_MEMBER_BYTES_MATCH" and
        member_readback31["members"] == len(member_readback31["checks"]) ==
            member_readback31["comparisons"] == 71 and
        member_readback31["unique_members"] == 63 and member_readback31["findings"] == [] and
        member_readback31["total_bytes"] == sum(x["pin"]["bytes"] for x in member_readback31["checks"]) == 4478364 and
        len({x["path"] for x in member_readback31["checks"]}) == 71 and
        len({x["pin"]["git_blob"] for x in member_readback31["checks"]}) == 63 and
        all(x["matched"] is True for x in member_readback31["checks"]) and
        sum(1 for x in member_readback31["checks"] if x["encoding"] == "utf8") == 63 and
        sum(1 for x in member_readback31["checks"] if x["encoding"] == "base64") == 8 and
        all(x["origin"] == ${j({run_id:a.origin.run_id,job_id:a.origin.job_id,head:a.origin.head,stage:a.origin.stage})}
            for x in member_readback31["checks"]) and
        member_readback31["checkpoint"]["commit"] == adoption31["physical_checkpoint"]["commit"] and
        custody31["whole_member_readback"] == m["baseline"]["native31_member_readback"] and
        custody31["physical_checkpoint"] == member_readback31["checkpoint"] and
        custody31["physical_path_readback"] == m["baseline"]["native31_raw_evidence_checkpoint_readback"] and
        custody31["complete_current_member_access"] is True and
        custody31["documents"]["inventory"] == member_readback31["inventory"] == adoption31["inventory"] and
        custody31["original_job_log_receipt"] == m["baseline"]["native31_original_log_receipt"] and
        custody31["original_job_log"] == original_log_receipt31["raw"] and
        adoption31["custody"] == m["baseline"]["native31_custody"],
        "All71 original members fully matched through exact checks-array and checkpoint-object custody")
    raw_path_readback31 = json.loads(get_blob(m["baseline"]["native31_raw_evidence_checkpoint_readback"]))
    require(raw_path_readback31["status"] == "ALL_PATHS_MATCH" and raw_path_readback31["mismatches"] == 0 and
        raw_path_readback31["commit"] == member_readback31["checkpoint"]["commit"] and
        raw_path_readback31["tree"] == member_readback31["checkpoint"]["tree"] and
        raw_path_readback31["parent"] == member_readback31["checkpoint"]["parent"] and
        raw_path_readback31["paths"] == len(raw_path_readback31["checks"]) and
        all(x["matched"] is True for x in raw_path_readback31["checks"]),
        "Whole exact original physical path readback")
    raw_member_paths31 = {x["path"]: x["sha"] for x in raw_path_readback31["checks"]}
    require(all(raw_member_paths31.get("research/checkpoints/494839-finite196-native31/original/" + x["path"]) == x["pin"]["git_blob"]
            for x in member_readback31["checks"]),
        "Every whole-read original member has its exact immutable physical placement")
    authority_readback31 = json.loads(get_blob(m["baseline"]["native31_adoption_checkpoint_readback"]))
    require(authority_readback31["schema"] == "P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1" and
        authority_readback31["status"] == "ALL_PATHS_MATCH" and
        authority_readback31["commit"] == m["baseline"]["native31_adoption_checkpoint"] and
        authority_readback31["mismatches"] == 0 and
        authority_readback31["paths"] == len(authority_readback31["checks"]) and
        all(x["matched"] is True for x in authority_readback31["checks"]) and
        all(any(x["sha"] == m["baseline"][name]["git_blob"] and x["matched"] is True
                for x in authority_readback31["checks"])
            for name in ("actual189","current1119","native31_adoption","native31_ratification","native31_adopter_actual_receipt")),
        "Whole physical CP745 publication of the exact adopted authority")
    require(current31["excluded_source_ids"] == m["current_consumption"]["excluded_source_ids"] and
        m["current_consumption"]["authority"] == m["baseline"]["current1119"] and
        m["current_consumption"]["count"] == CURRENT_CONSUMED_COUNT,
        "Complete current1119 exclusion set")
    providers = providers32["providers"]
`;
}