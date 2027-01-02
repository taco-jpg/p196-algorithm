function validateNative32Authority(d,H){
 const checks=[],eq=H.equal,must=(v,label)=>{checks.push({label,matched:!!v});if(!v)throw Error("Native32 authority: "+label);};
 const a=d.native32_adoption.data,r=d.native32_ratification.data,p=d.actual192.data,c=d.current1125.data,old=d.actual189.data,oldc=d.current1119.data,olda=d.native31_adoption.data,m=d.prior_manifest.data,ar=d.native32_adopter_receipt.data,or=d.native32_observer_receipt.data,o=d.prior_observation.data,rb=d.prior_member_readback.data,cu=d.prior_custody.data,pr=d.prior_physical_readback.data;
 for(const [key,w]of Object.entries(d))if(w&&typeof w.raw==="string"&&w.pin)must(eq(H.textPin(w.raw),w.pin),"Whole immutable document "+key);
 must(p.schema==="P196_ACTUAL192_QUALIFIED_PROVIDER_TABLE_V1"&&p.status==="ACTUAL_COMPLETE_FINITE196_NATIVE32_PARTITION_ADOPTED","Exact actual192 schema/status");
 must(eq([p.retained_actual189,p.adoption,p.current1125],[d.actual189.pin,d.native32_adoption.pin,d.current1125.pin]),"Complete actual192 authority joins");
 must(p.providers.length===192&&eq(p.providers.slice(0,189),old.providers)&&eq(p.providers.slice(189),a.source_and_type_admissions),"First189 literal complete scopes plus three actual admissions");
 must(eq(p.counts,{prior_qualified:189,new_source_and_type_admissions:3,providers:192,total_object_bytes:103566304,new_object_bytes:1357120,new_public_types:8,new_ordered_audits:8})&&p.providers.reduce((n,x)=>n+x.object.bytes,0)===103566304,"Actual source object/type/audit totals");
 must(a.schema==="P196_FINITE196_NATIVE32_ROOT_ADOPTION_V1"&&a.status==="VERIFIED_COMPLETE_NATIVE32_PARTITION"&&a.complete_batch===true&&eq(a.findings,[])&&a.comparisons===909,"Exact valid complete Native32 partition");
 must(eq(a.origin,{run_id:53238954648,job_id:164869482307,head:"e0774f7347e9a91e6b04f56a5fadf89e7ba0963a",stage:"bef8fc7b7773b6e73429a0901b8439a9fa5c76d7",attempt:1,run_number:1}),"Exact original Native32 origin");
 must(eq([a.prior_actual189,a.prior_adoption,a.prior_held_base_safety_adoption,a.prior_native12_adoption],[d.actual189.pin,d.native31_adoption.pin,m.baseline.held_base_safety_adoption,m.baseline.native12_adoption]),"Prior and distinct held source/type origins unchanged");
 must(a.original_provider_count===189&&a.provider_count_after_admission===192&&a.prior_provider_scopes_unchanged===true&&a.provider_recompilations===0&&a.new_original_object_bytes===1357120,"No prior recompilation or enlarged credit");
 must(eq([a.source_and_type_admissions.length,a.consumed.length,a.rejected_sources.length,a.uninvoked.length,a.unresolved_sources.length,a.no_source_entry.length],[3,6,3,0,0,0]),"Complete mixed partition3/6/3/0/0/0");
 must(eq(a.source_dispositions.map(x=>x.status),["SOURCE_REJECTED","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED"]),"Exact six original dispositions");
 must(eq(a.source_and_type_admissions.map(x=>x.index),[1,3,4])&&eq(a.rejected_sources.map(x=>x.index),[0,2,5]),"Exact admitted and rejected positions");
 must(eq(a.consumed,a.source_dispositions.filter(x=>x.consumed))&&eq(a.rejected_sources,a.source_dispositions.filter(x=>x.status==="SOURCE_REJECTED"))&&eq(a.uninvoked,[]),"Exact complete partition projections");
 must(a.rejected_sources.every(x=>x.consumed===true&&x.admitted===false),"Rejected source consumed without admission");
 must(eq(a.rejected_sources.map(x=>x.source.git_blob),["df58877147d6e6ff1d0aa1dd26eee09a1e1bcadd","262e7c095cf8ea49d41131874f732b906f0b9639","efa57d07e51a767073718f1ce1874c79e6cf1453"]),"Exact three rejected original identities");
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
 must(c.schema==="P196_CURRENT_ORIGINAL1125_CONSUMPTION_V1"&&c.status==="ROOT_ADOPTED_CURRENT_EXACT1125","Exact current1125 schema/status");
 must(eq([c.prior_context,c.prior_count,c.native32_adoption,c.native32_observation,c.native32_inventory],[d.current1119.pin,1119,d.native32_adoption.pin,a.observer_result,a.inventory]),"Current ledger exact original authority joins");
 must(c.count===1125&&eq(c.excluded_source_ids,ids)&&new Set(ids).size===1125,"Sorted exact1119 plus six actual source markers");
 must(eq([c.entered_native32,c.entered_native32_count,c.native32_uninvoked,c.native32_unresolved,c.native32_no_source_entry],[a.consumed,6,[],[],[]]),"Exact ledger whole source partition");
 must(a.consumed.every(x=>c.excluded_source_ids.includes(x.source.git_blob)),"Every original source entry is consumed");
 must(eq(p.binary_full_readback,{prior189:old.binary_full_readback,native32:a.binary_full_readback}),"Prior complete object readback scope literal");
 must(r.schema==="P196_NATIVE32_ROOT_ACTUAL_RATIFICATION_V1"&&r.status==="ROOT_ADOPTED_EXACT_NATIVE32_SOURCE_AND_IMPORTED_TYPES","Root final actual192 ratification");
 must(eq([r.providers,r.current,r.adoption],[d.actual192.pin,d.current1125.pin,d.native32_adoption.pin]),"Root whole actual authority pins");
 must(eq(r.prior,{providers:d.actual189.pin,current:d.current1119.pin,adoption:d.native31_adoption.pin,ratification:d.native31_ratification.pin}),"Exact prior189 authority retained");
 must(eq(r.origin,a.origin)&&eq(r.source_and_type_admissions,a.source_and_type_admissions)&&eq(r.counts,p.counts),"Complete Root admitted scope and counts");
 must(eq(r.partition,{consumed:6,admitted:3,rejected:3,uninvoked:0,unresolved:0,no_source_entry:0,complete:true}),"Exact Root actual partition");
 must(eq(r.execution,{actual_observer_invocations:2,complete_observer_results:2,valid_observer_results:1,original_log_requests:1,actual_adopter_invocations:1,complete_adopter_results:1,distinct_adopter_results:1,actual_native_activations:1,publisher_invocations:1,prior_provider_or_type_replays:0,old_original_endpoint_requests:0}),"Truthful observer2/completions2/valid1 and one data/native/log/publication");
 must(eq([r.observer_actual_receipt,r.adopter_actual_receipt],[d.native32_observer_receipt.pin,d.native32_adopter_receipt.pin]),"Exact current actual receipts");
 must(ar.schema==="P196_NATIVE32_ACTUAL_DATA_ADOPTER_RECEIPT_V1"&&ar.status==="ROOT_DATA_ADOPTION_COMPLETED_RATIFICATION_PENDING","Literal completed data receipt historical status");
 must(eq(ar.documents,{adoption:d.native32_adoption.pin,current:d.current1125.pin,providers:d.actual192.pin})&&eq([ar.source,ar.peer],[r.adopter_source,r.adopter_peer]),"Actual data helper exact produced documents and distinct peer");
 must(eq([ar.actual_adopter_invocations,ar.complete_adopter_results,ar.distinct_adopter_results,ar.original_native_source_type_log_replays],[1,1,1,0]),"One exact actual data evaluation/completion/result without replay");
 must(eq(ar.counts,{prior_providers:189,admitted:3,providers:192,entered:6,rejected:3,uninvoked:0,unresolved:0,no_source_entry:0,exclusions:1125,new_public_types:8,new_ordered_audits:8}),"Exact data receipt counts");
 must(eq(ar.observer_history,{invocations:2,completions:2,valid:1,first_invalid:d.prior_invalid_observation.pin,valid_result:d.prior_observation.pin}),"Data receipt retains both observer outcomes");
 must(or.schema==="P196_NATIVE32_REPAIRED_ACTUAL_OBSERVER_RECEIPT_V1"&&or.status==="VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES","Exact fresh repaired observer receipt");
 must(eq([or.source,or.plan,or.peer,or.input,or.result,or.custody],[a.observer,a.observer_plan,a.observer_peer,a.observer_input,a.observer_result,a.custody]),"Raw repaired observer source/peer/result/custody selectors");
 must(eq([or.actual_observer_invocations,or.complete_results,or.valid_results,or.source_specific_invocations,or.source_specific_complete_results,or.original_job_log_requests,or.original_source_type_provider_log_replays,or.comparisons],[2,2,1,1,1,1,0,909])&&eq(or.findings,[]),"Two total complete observations with one valid result and no replay");
 must(eq(or.candidates,a.source_and_type_admissions.map(x=>({module:x.module,source:x.source,object:x.object})))&&eq([or.admitted_full_types,or.admitted_ordered_audits],[8,8]),"Exact raw observer projected candidate/type/audit counts");
 const oe=d.prior_observer_entry.data,lr=d.prior_log_receipt.data,pub=d.prior_publication_receipt.data,pe=d.prior_publisher_entry.data,ih=d.prior_invalid_observer_history.data,ir=d.prior_invalid_observer_receipt.data,io=d.prior_invalid_observation.data,ie=d.prior_invalid_observer_entry.data,iv=d.prior_observer_repair_inverse.data;
 must(oe.schema==="P196_NATIVE32_REPAIRED_ACTUAL_OBSERVER_ENTRY_V1"&&eq(or.entry,d.prior_observer_entry.pin)&&eq([oe.source,oe.plan,oe.peer,oe.input],[or.source,or.plan,or.peer,or.input]),"Exact immutable fresh observer entry");
 must(eq([oe.source_specific_invocation,oe.total_observer_invocation,oe.automatic_retry_allowed,oe.original_source_type_provider_log_replays],[1,2,false,0]),"Fresh source once; total observer history two");
 must(eq([r.first_invalid_observer_receipt,r.first_invalid_observer_history,or.first_invalid_receipt,or.first_invalid_history,oe.first_invalid_receipt,oe.first_invalid_history],[d.prior_invalid_observer_receipt.pin,d.prior_invalid_observer_history.pin,d.prior_invalid_observer_receipt.pin,d.prior_invalid_observer_history.pin,d.prior_invalid_observer_receipt.pin,d.prior_invalid_observer_history.pin]),"All exact first-invalid history joins");
 must(ih.schema==="P196_NATIVE32_FIRST_INVALID_OBSERVER_HISTORY_V1"&&ih.status==="FIRST_ORIGINAL_OBSERVATION_COMPLETE_INVALID_EVIDENCE_NO_ADMISSIONS","Exact first-invalid whole history");
 must(eq([ih.entry,ih.receipt,ih.result,ih.plan,ih.input,ih.custody,ih.whole_member_readback,ih.physical_readback],[d.prior_invalid_observer_entry.pin,d.prior_invalid_observer_receipt.pin,d.prior_invalid_observation.pin,a.observer_plan,a.observer_input,a.custody,a.binary_full_readback,d.prior_physical_readback.pin]),"Same actual original input/custody preserved across the repair");
 must(eq(ih.execution,{actual_observer_invocations:1,complete_results:1,valid_results:0,original_job_log_requests:1,adopter_invocations:0,source_or_type_or_provider_replays:0})&&ih.comparisons===874&&ih.findings.length===12,"First complete invalid observation1/1/0 and twelve findings");
 must(eq(ih.admitted_candidates,[])&&eq([ih.admitted_source_count,ih.admitted_full_types,ih.admitted_ordered_audits],[0,0,0])&&io.status==="INVALID_EVIDENCE"&&io.comparisons===874&&eq(io.findings,ih.findings)&&eq(io.admitted_candidates,[]),"First invalid observation grants no source/type credit");
 must(eq([ir.source,ir.plan,ir.input,ir.entry,ir.result],[ih.source,ih.plan,ih.input,ih.entry,ih.result])&&eq([ie.source,ie.plan,ie.input],[ih.source,ih.plan,ih.input]),"First-invalid receipt/entry actual selectors and bytes");
 must(eq(a.current_native32_observer_first_invalid,r.current_native32_observer_first_invalid)&&eq(a.current_native32_observer_first_invalid,{history:d.prior_invalid_observer_history.pin,result:d.prior_invalid_observation.pin,receipt:d.prior_invalid_observer_receipt.pin,entry:d.prior_invalid_observer_entry.pin,source:ih.source,peer:ih.source_peer,comparisons:874,findings:12,actual_observer_invocations:1,complete_results:1,valid_results:0}),"Complete first-invalid projection remains literal");
 must(eq([a.current_native32_observer_repair_inverse,r.current_native32_observer_repair_inverse,ih.correction.inverse],[d.prior_observer_repair_inverse.pin,d.prior_observer_repair_inverse.pin,d.prior_observer_repair_inverse.pin]),"Exact whole runtime-literal repair inverse joined");
 must(eq(H.textPin(iv.before_utf8),ih.source)&&eq(H.textPin(iv.after_utf8),a.observer)&&iv.before_utf8.replace('"/native321-runtime-"','"/native311-runtime-"')===iv.after_utf8&&iv.forward_exact===true&&iv.inverse_exact===true,"Only the numeric runtime literal changed in the observer");
 must(iv.after_utf8===d.prior_observer.raw&&d.prior_controller.raw.includes("native311-runtime-")&&d.prior_observer.raw.includes("native311-runtime-")&&!d.prior_observer.raw.includes("native321-runtime-"),"Controller and admitted-evidence observer retain exact native311 runtime");
 must(eq([a.actual_observer_invocations,a.complete_results,a.valid_results],[2,2,1])&&eq(a.observer_execution,{actual_observer_invocations:2,complete_results:2,valid_results:1,source_specific_invocations:1,source_specific_complete_results:1,original_job_log_requests:1}),"Adoption records complete current observer history2/2/1");
 must(lr.schema==="P196_NATIVE32_ORIGINAL_JOB_LOG_RECEIPT_V1"&&lr.status==="WHOLE_ORIGINAL_LOG_SAVED_NO_REPLAY"&&lr.requests===1&&eq([lr.run_id,lr.job_id,lr.head],[a.origin.run_id,a.origin.job_id,a.origin.head]),"Sole original log request exact available origin fields");
 must(eq([cu.original_job_log_receipt,cu.original_job_log],[d.prior_log_receipt.pin,lr.log]),"Authenticated whole original log and acquisition receipt");
 must(eq(a.current_native32_publication_history,r.current_publication_history),"Whole actual publisher1/native1 history");
 const ph=a.current_native32_publication_history;
 must(eq([ph.publisher_invocations,ph.actual_native_activations,ph.successful_publisher_checks,ph.automatic_retry],[1,1,6,false]),"One exact successful publisher and activation");
 must(pub.schema==="P196_NATIVE32_ACTUAL_PUBLISHER_RECEIPT_V1"&&pub.publisher_invocations===1&&pub.successful===true&&pub.result.checks===6&&pub.result.ref.success===true,"Actual one-call publisher receipt exact schema");
 must(eq([pub.entry,ph.publisher_entry],[d.prior_publisher_entry.pin,d.prior_publisher_entry.pin])&&pe.schema==="P196_NATIVE32_ACTUAL_PUBLISHER_ENTRY_V1"&&pe.automatic_retry_allowed===false,"Exact publication entry without automatic retry");
 must(eq([ph.activation_receipt,pub.result.parent,pub.result.commit,pub.actual_parent,pub.actual_commit,ph.actual_activation_parent,ph.actual_activation_head],[d.prior_publication_receipt.pin,a.origin.stage,a.origin.head,a.origin.stage,a.origin.head,a.origin.stage,a.origin.head]),"Actual publisher exact origin and immutable receipt");
 must(eq(ph.publication_result,{record:d.prior_publication_receipt.pin,path:["result"]})&&eq(ph.parent_preflight_basis.returned_result,ph.publication_result)&&eq([ph.initial_stage_checkpoint,ph.initial_stage_readback],[pub.stage_checkpoint.commit,d.prior_publication_stage_readback.pin]),"Exact embedded publisher result and original stage evidence");
 must(eq(pub.stage_checkpoint,pe.stage)&&eq(pe.readback,d.prior_publication_stage_readback.pin)&&eq(pub.parent_checks.slice(0,5),ph.parent_preflight_basis.required_files)&&eq(pub.parent_checks[5],{activation_absent:true}),"Complete five canonical files and activation-absence checks");
 must(ph.parent_preflight_basis.required_files[0].path.endsWith("/CONTROLLER.py")&&ph.parent_preflight_basis.required_files[1].path.endsWith("/MANIFEST.json"),"Literal canonical publisher paths");
 for(const k of Object.keys(olda).filter(k=>/^prior_native\d+_(?:observer_execution|observer_error_history|ratification|data_adopter_history|publication_history|zero_entry_history)$/.test(k)))must(eq(a[k],olda[k]),"Literal complete earlier history "+k);
 must(eq([a.prior_native31_observer_execution,a.prior_native31_ratification,a.prior_native31_publication_history],[olda.observer_execution,d.native31_ratification.pin,olda.current_native31_publication_history]),"Immediate Native31 observer/ratification/publication history preserved");
 must(eq([a.prior_native24_data_adopter_history,r.prior_native24_data_adopter_history],[olda.prior_native24_data_adopter_history,olda.prior_native24_data_adopter_history]),"Native24 data2/2/1 history literal");
 must(eq([a.prior_native25_zero_entry_history,r.prior_native25_zero_entry_history],[olda.prior_native25_zero_entry_history,olda.prior_native25_zero_entry_history]),"Native25 zero-entry no-adoption literal");
 must(eq(o.plan,a.observer_plan)&&eq(d.prior_observation.pin,a.observer_result)&&o.comparisons===909&&o.checks.length===909&&o.checks.every(x=>x.pass)&&eq(o.findings,[]),"Actual valid complete909/0 observer");
 must(eq([o.run_id,o.job_id,o.head,o.restored_providers,o.selected_sources,o.admitted_source_count,o.admitted_full_types,o.admitted_ordered_audits],[a.origin.run_id,a.origin.job_id,a.origin.head,189,6,3,8,8]),"Exact actual observer source/type scope");
 must(rb.schema==="P196_NATIVE32_CURRENT_WHOLE_MEMBER_READBACK_V1"&&rb.status==="ALL_CURRENT_ORIGINAL_BYTES_MATCH","Exact current whole-member schema/status");
 must(Array.isArray(rb.checks)&&eq([rb.files,rb.checks.length,rb.unique_blobs,rb.total_bytes,rb.mismatches],[71,71,62,1995998,0])&&new Set(rb.checks.map(x=>x.path)).size===71&&rb.checks.every(x=>x.whole_bytes_matched===true),"Every current original member wholly matched");
 must(rb.checks.reduce((n,x)=>n+x.pin.bytes,0)===1995998&&new Set(rb.checks.map(x=>x.pin.git_blob)).size===62&&rb.checks.filter(x=>x.path.endsWith(".olean")).length===6,"Exact whole-current byte/distinct-blob/binary-member totals");
 must(eq([rb.original_job_log_requests,rb.compiler_replays,cu.original_endpoint_requests,cu.old_original_endpoint_requests],[1,0,1,0]),"Original log once and zero replay retained in raw custody");
 must(eq([a.binary_full_readback,cu.current_member_readback],[d.prior_member_readback.pin,d.prior_member_readback.pin]),"Whole byte custody pin joins");
 must(eq(rb.physical_checkpoint,cu.physical_checkpoint)&&eq([rb.physical_checkpoint.commit,pr.commit],[a.physical_checkpoint.commit,a.physical_checkpoint.commit]),"Exact complete raw physical checkpoint objects");
 must(eq([rb.physical_readback,cu.physical_readback],[d.prior_physical_readback.pin,d.prior_physical_readback.pin])&&eq([pr.commit,pr.tree,pr.parent,pr.paths],[rb.physical_checkpoint.commit,rb.physical_checkpoint.tree,rb.physical_checkpoint.parent,rb.physical_checkpoint.paths]),"Whole raw physical checkpoint readback identity");
 must(pr.status==="ALL_PATHS_MATCH"&&pr.mismatches===0&&pr.paths===pr.checks.length&&pr.checks.every(x=>x.matched===true),"Exact physical whole path readback");
 const prefix=m.checkpoint_root+"/original/",phys=new Map(pr.checks.map(x=>[x.path,x.sha]));
 must(rb.checks.every(x=>phys.get(prefix+x.path)===x.pin.git_blob),"Every exact original member physical placement");
 must(eq(cu.documents.inventory,a.inventory)&&eq(rb.inventory,a.inventory)&&eq(d.prior_custody.pin,a.custody)&&cu.complete_current_member_access===true,"Full original inventory and custody");
 must(d.authority_checkpoint&&d.authority_checkpoint_readback,"Physical actual192 authority checkpoint required");
 const cp=d.authority_checkpoint_readback.data;
 must(cp.schema==="P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1"&&cp.status==="ALL_PATHS_MATCH"&&cp.commit===d.authority_checkpoint&&cp.mismatches===0&&cp.paths===cp.checks.length&&cp.checks.every(x=>x.matched===true),"Whole Root current authority checkpoint");
 for(const k of ["actual192","current1125","native32_adoption","native32_ratification","native32_adopter_receipt","native32_observer_receipt","prior_invalid_observer_history","prior_invalid_observer_receipt","prior_invalid_observation","prior_invalid_observer_entry","prior_observer_repair_inverse"])must(cp.checks.some(x=>x.sha===d[k].pin.git_blob&&x.matched===true),"Physical exact adopted authority/history "+k);
 return{schema:"P196_NATIVE33_PRIOR_ACTUAL32_AUTHORITY_CHECKS_V1",status:"CLOSED_EXACT_ACTUAL192_CURRENT1125_AUTHORITY",comparisons:checks.length,findings:[],checks,adoption:a,scope_projection:a.source_and_type_admissions.map(row=>Object.fromEntries(fields.map(k=>[k,row[k]]))),execution:{native:0,observer:0,adopter:0,original_endpoints:0,refs:0}};
}
function buildNative33AuthorityBlock(d,H){
 const verified=validateNative32Authority(d,H),a=verified.adoption,r=d.native32_ratification.data;
 const j=v=>{const s=JSON.stringify(v);if(s.includes('"""'))throw Error("Unsafe JSON literal");return 'json.loads(r"""'+s+'""")';};
 const fields=["index","module","source","driver","source_API","source_peer","imports","public_types","ordered_source_audits","ordered_type_audits","printed_axioms","object","object_member","type_object_member","scope","evidence","original_run"];
 return `    adoption32 = json.loads(get_blob(m["baseline"]["native32_adoption"]))
    require(adoption32["schema"] == "P196_FINITE196_NATIVE32_ROOT_ADOPTION_V1" and
        adoption32["status"] == "VERIFIED_COMPLETE_NATIVE32_PARTITION" and
        adoption32["origin"] == ${j(a.origin)} and
        adoption32["prior_actual189"] == m["baseline"]["actual189"] and
        adoption32["prior_adoption"] == m["baseline"]["native31_adoption"] and
        adoption32["prior_held_base_safety_adoption"] == m["baseline"]["held_base_safety_adoption"] and
        adoption32["prior_native12_adoption"] == m["baseline"]["native12_adoption"] and
        adoption32["findings"] == [] and adoption32["complete_batch"] is True and
        adoption32["comparisons"] == 909 and
        len(adoption32["source_and_type_admissions"]) == 3 and
        len(adoption32["consumed"]) == 6 and len(adoption32["rejected_sources"]) == 3 and
        len(adoption32["uninvoked"]) == 0 and
        adoption32["unresolved_sources"] == adoption32["no_source_entry"] == [] and
        adoption32["original_provider_count"] == 189 and
        adoption32["provider_count_after_admission"] == 192 and
        adoption32["prior_provider_scopes_unchanged"] is True and
        adoption32["provider_recompilations"] == 0 and
        adoption32["new_original_object_bytes"] == 1357120 and
        adoption32["binary_full_readback"] == m["baseline"]["native32_member_readback"],
        "Exact actual Native32 three-admission six-consumed mixed partition")
    require(adoption32["source_dispositions"] == ${j(a.source_dispositions)} and
        adoption32["consumed"] == [row for row in adoption32["source_dispositions"] if row["consumed"] is True] and
        adoption32["rejected_sources"] == [adoption32["source_dispositions"][i] for i in [0,2,5]] and
        adoption32["uninvoked"] == [] and
        all(row["admitted"] is False and row["consumed"] is True for row in adoption32["rejected_sources"]) and
        [row["index"] for row in adoption32["source_and_type_admissions"]] == [1,3,4],
        "Three exact admissions; three rejected sources consumed; no uninvoked source")
    expected_scopes32 = ${j(verified.scope_projection)}
    scope_fields32 = ${j(fields)}
    require([{k: row[k] for k in scope_fields32} for row in adoption32["source_and_type_admissions"]] == expected_scopes32 and
        all(row["status"] == "ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
            row["ordered_type_audits"] == row["ordered_source_audits"] and
            row["original_run"] == adoption32["origin"] and
            [x["declaration"] for x in row["printed_axioms"]] == row["ordered_source_audits"] and
            all(set(x["axioms"]).issubset({"propext","Classical.choice","Quot.sound"}) for x in row["printed_axioms"])
            for row in adoption32["source_and_type_admissions"]),
        "Exact whole source/type/API/peer/import/object/audit and original receipt scope")
    require(adoption32["observer_execution"] == ${j(a.observer_execution)} and
        adoption32["actual_observer_invocations"] == adoption32["complete_results"] == 2 and
        adoption32["valid_results"] == adoption32["original_job_log_requests"] == 1 and
        adoption32["prior_native31_observer_execution"] == adoption31["observer_execution"] and
        adoption32["prior_native31_ratification"] == m["baseline"]["native31_ratification"] and
        adoption32["prior_native31_data_adopter_history"] == ${j(a.prior_native31_data_adopter_history)} and
        adoption32["prior_native31_publication_history"] == ${j(a.prior_native31_publication_history)},
        "Two completed current observations, one valid; exact immediately prior Native31 histories")
    for old_history_key, old_history_value in adoption31.items():
        if old_history_key.startswith("prior_native"):
            require(adoption32[old_history_key] == old_history_value,
                "Complete literal earlier adoption history " + old_history_key)
    require(adoption32["prior_native24_data_adopter_history"] == adoption31["prior_native24_data_adopter_history"] and
        adoption32["prior_native24_data_adopter_history"]["execution"] == ratification24["execution"] and
        adoption32["prior_native24_data_adopter_history"]["receipt"] == m["baseline"]["native24_adopter_actual_receipt"] and
        adoption32["prior_native24_data_adopter_history"]["resolved_history"] == m["baseline"]["native24_adopter_resolved_history"] and
        adoption32["prior_native24_data_adopter_history"]["initial_uncertainty"] == m["baseline"]["native24_adopter_initial_uncertainty"],
        "Native24 two completed data evaluations and one distinct immutable result remain literal")
    zero_history32 = adoption32["prior_native25_zero_entry_history"]
    require(zero_history32 == adoption31["prior_native25_zero_entry_history"] and
        zero_history32["closure"] == m["baseline"]["native25_zero_entry_closure"] and
        zero_history32["counts"] == zero25["counts"] and
        zero_history32["execution"] == zero25["execution"] and
        zero_history32["source_dispositions"] == zero25["source_dispositions"] and
        zero_history32["unchanged_authority"] == zero25["unchanged_authority"] and
        zero_history32["new_adoption_created"] is False and zero25["execution"]["actual_adopter_invocations"] == 0,
        "Native25 remains a separate zero-entry history without invented adoption")
    current32 = json.loads(get_blob(m["baseline"]["current1125"]))
    ids32 = sorted(set(current31["excluded_source_ids"] +
        [x["source"]["git_blob"] for x in adoption32["consumed"]]))
    require(current32["schema"] == "P196_CURRENT_ORIGINAL1125_CONSUMPTION_V1" and
        current32["status"] == "ROOT_ADOPTED_CURRENT_EXACT1125" and
        current32["prior_context"] == m["baseline"]["current1119"] and current32["prior_count"] == 1119 and
        current32["native32_adoption"] == m["baseline"]["native32_adoption"] and
        current32["native32_observation"] == adoption32["observer_result"] and
        current32["native32_inventory"] == adoption32["inventory"] and
        current32["entered_native32"] == adoption32["consumed"] and
        current32["entered_native32_count"] == 6 and
        current32["native32_uninvoked"] == adoption32["uninvoked"] and
        current32["native32_unresolved"] == current32["native32_no_source_entry"] == [] and
        current32["count"] == CURRENT_CONSUMED_COUNT and
        current32["excluded_source_ids"] == ids32 and len(set(ids32)) == CURRENT_CONSUMED_COUNT and
        all(x["source"]["git_blob"] not in ids32 for x in adoption32["uninvoked"]),
        "Exact sorted current1125 union from six actual source markers")
    providers33 = json.loads(get_blob(m["baseline"]["actual192"]))
    require(providers33["schema"] == "P196_ACTUAL192_QUALIFIED_PROVIDER_TABLE_V1" and
        providers33["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE32_PARTITION_ADOPTED" and
        providers33["retained_actual189"] == m["baseline"]["actual189"] and
        providers33["adoption"] == m["baseline"]["native32_adoption"] and
        providers33["current1125"] == m["baseline"]["current1125"] and
        providers33["providers"][:189] == providers32["providers"] and
        providers33["providers"][189:] == adoption32["source_and_type_admissions"] and
        len(providers33["providers"]) == EXPECTED_COUNTS["copied_providers"] and
        providers33["counts"] == ${j(d.actual192.data.counts)} and
        sum(row["object"]["bytes"] for row in providers33["providers"]) == EXPECTED_COUNTS["copied_object_bytes"] and
        providers33["binary_full_readback"] ==
            {"prior189":providers32["binary_full_readback"],"native32":adoption32["binary_full_readback"]},
        "First189 complete provider rows literal plus three exact source/type-qualified object rows")
    ratification32 = json.loads(get_blob(m["baseline"]["native32_ratification"]))
    require(ratification32["schema"] == "P196_NATIVE32_ROOT_ACTUAL_RATIFICATION_V1" and
        ratification32["status"] == "ROOT_ADOPTED_EXACT_NATIVE32_SOURCE_AND_IMPORTED_TYPES" and
        ratification32["prior"] == {"providers":m["baseline"]["actual189"],"current":m["baseline"]["current1119"],
            "adoption":m["baseline"]["native31_adoption"],"ratification":m["baseline"]["native31_ratification"]} and
        ratification32["adoption"] == m["baseline"]["native32_adoption"] and
        ratification32["providers"] == m["baseline"]["actual192"] and ratification32["current"] == m["baseline"]["current1125"] and
        ratification32["origin"] == adoption32["origin"] and
        ratification32["source_and_type_admissions"] == adoption32["source_and_type_admissions"] and
        ratification32["counts"] == ${j(r.counts)} and
        ratification32["partition"] == ${j(r.partition)} and
        ratification32["execution"] == ${j(r.execution)} and
        ratification32["current_publication_history"] == adoption32["current_native32_publication_history"] and
        ratification32["prior_native24_data_adopter_history"] == adoption32["prior_native24_data_adopter_history"] and
        ratification32["prior_native25_zero_entry_history"] == zero_history32,
        "Exact actual192 Root ratification with current selector schema and complete scopes")
    publication32 = adoption32["current_native32_publication_history"]
    require(publication32 == ${j(a.current_native32_publication_history)} and
        publication32["publisher_invocations"] == publication32["actual_native_activations"] == 1 and
        publication32["successful_publisher_checks"] == 6 and publication32["automatic_retry"] is False,
        "One exact original Native32 publication and activation with no retry")
    publication_receipt32 = json.loads(get_blob(m["baseline"]["native32_publication_receipt"]))
    require(publication_receipt32 == ${j(d.prior_publication_receipt.data)} and
        publication32["activation_receipt"] == m["baseline"]["native32_publication_receipt"] and
        publication_receipt32["publisher_invocations"] == 1 and
        publication_receipt32["successful"] is True and
        publication_receipt32["result"]["checks"] == 6 and publication_receipt32["result"]["ref"]["success"] is True and
        publication_receipt32["result"]["parent"] == adoption32["origin"]["stage"] and
        publication_receipt32["result"]["commit"] == adoption32["origin"]["head"] and
        publication32["publication_result"] == {"record":m["baseline"]["native32_publication_receipt"],"path":["result"]},
        "Exact embedded publisher result and original one-call origin")
    adopter_receipt32 = json.loads(get_blob(m["baseline"]["native32_adopter_actual_receipt"]))
    observer_receipt32 = json.loads(get_blob(m["baseline"]["native32_observer_actual_receipt"]))
    require(adopter_receipt32 == ${j(d.native32_adopter_receipt.data)} and
        observer_receipt32 == ${j(d.native32_observer_receipt.data)} and
        ratification32["adopter_actual_receipt"] == m["baseline"]["native32_adopter_actual_receipt"] and
        ratification32["observer_actual_receipt"] == m["baseline"]["native32_observer_actual_receipt"] and
        ratification32["adopter_source"] == adopter_receipt32["source"] and
        ratification32["adopter_peer"] == adopter_receipt32["peer"] and
        adopter_receipt32["documents"] == {"adoption":m["baseline"]["native32_adoption"],
            "current":m["baseline"]["current1125"],"providers":m["baseline"]["actual192"]} and
        adopter_receipt32["actual_adopter_invocations"] == adopter_receipt32["complete_adopter_results"] ==
            adopter_receipt32["distinct_adopter_results"] == 1 and
        adopter_receipt32["original_native_source_type_log_replays"] == 0 and
        observer_receipt32["source"] == adoption32["observer"] and
        observer_receipt32["plan"] == adoption32["observer_plan"] and
        observer_receipt32["peer"] == adoption32["observer_peer"] and
        observer_receipt32["input"] == adoption32["observer_input"] and
        observer_receipt32["result"] == adoption32["observer_result"] and
        observer_receipt32["custody"] == adoption32["custody"] and
        observer_receipt32["actual_observer_invocations"] == observer_receipt32["complete_results"] == 2 and
        observer_receipt32["valid_results"] == observer_receipt32["source_specific_invocations"] ==
            observer_receipt32["source_specific_complete_results"] == observer_receipt32["original_job_log_requests"] == 1 and
        observer_receipt32["original_source_type_provider_log_replays"] == 0,
        "One actual data-adopter result and truthful observer2/completions2/valid1")
    observer_entry32 = json.loads(get_blob(m["baseline"]["native32_observer_entry"]))
    original_log_receipt32 = json.loads(get_blob(m["baseline"]["native32_original_log_receipt"]))
    publication_entry32 = json.loads(get_blob(m["baseline"]["native32_publisher_entry"]))
    require(observer_entry32 == ${j(d.prior_observer_entry.data)} and
        original_log_receipt32 == ${j(d.prior_log_receipt.data)} and
        publication_entry32 == ${j(d.prior_publisher_entry.data)} and
        observer_receipt32["entry"] == m["baseline"]["native32_observer_entry"] and
        observer_entry32["source"] == observer_receipt32["source"] and
        observer_entry32["input"] == observer_receipt32["input"] and
        observer_entry32["source_specific_invocation"] == original_log_receipt32["requests"] == 1 and
        observer_entry32["total_observer_invocation"] == 2 and
        observer_entry32["automatic_retry_allowed"] is False and
        publication_receipt32["entry"] == m["baseline"]["native32_publisher_entry"] and
        publication_entry32["automatic_retry_allowed"] is False and
        publication_receipt32["stage_checkpoint"] == publication_entry32["stage"] and
        publication_receipt32["parent_checks"][:5] == publication32["parent_preflight_basis"]["required_files"] and
        publication_receipt32["parent_checks"][5] == {"activation_absent":True},
        "Exact fresh observer entry, sole original log and immutable publisher entry")
    invalid_history32 = json.loads(get_blob(m["baseline"]["native32_first_invalid_observer_history"]))
    invalid_receipt32 = json.loads(get_blob(m["baseline"]["native32_first_invalid_observer_receipt"]))
    invalid_result32 = json.loads(get_blob(m["baseline"]["native32_first_invalid_observation"]))
    invalid_entry32 = json.loads(get_blob(m["baseline"]["native32_first_invalid_observer_entry"]))
    observer_repair_inverse32 = json.loads(get_blob(m["baseline"]["native32_observer_repair_inverse"]))
    require(invalid_history32 == ${j(d.prior_invalid_observer_history.data)} and
        invalid_receipt32 == ${j(d.prior_invalid_observer_receipt.data)} and
        invalid_entry32 == ${j(d.prior_invalid_observer_entry.data)} and
        invalid_history32["result"] == invalid_receipt32["result"] == m["baseline"]["native32_first_invalid_observation"] and
        invalid_history32["receipt"] == m["baseline"]["native32_first_invalid_observer_receipt"] and
        invalid_history32["entry"] == m["baseline"]["native32_first_invalid_observer_entry"] and
        invalid_history32["plan"] == observer_receipt32["plan"] and
        invalid_history32["input"] == observer_receipt32["input"] and
        invalid_history32["execution"] == {"actual_observer_invocations":1,"complete_results":1,"valid_results":0,
            "original_job_log_requests":1,"adopter_invocations":0,"source_or_type_or_provider_replays":0} and
        invalid_result32["status"] == "INVALID_EVIDENCE" and invalid_result32["comparisons"] == 874 and
        invalid_result32["findings"] == invalid_history32["findings"] and len(invalid_result32["findings"]) == 12 and
        invalid_result32["admitted_candidates"] == [] and
        invalid_history32["admitted_source_count"] == invalid_history32["admitted_full_types"] ==
            invalid_history32["admitted_ordered_audits"] == 0 and
        adoption32["current_native32_observer_first_invalid"] == ${j(a.current_native32_observer_first_invalid)} and
        ratification32["current_native32_observer_first_invalid"] == adoption32["current_native32_observer_first_invalid"] and
        observer_receipt32["first_invalid_history"] == observer_entry32["first_invalid_history"] ==
            ratification32["first_invalid_observer_history"] == m["baseline"]["native32_first_invalid_observer_history"] and
        observer_receipt32["first_invalid_receipt"] == observer_entry32["first_invalid_receipt"] ==
            ratification32["first_invalid_observer_receipt"] == m["baseline"]["native32_first_invalid_observer_receipt"],
        "First completed invalid observation1/1/0 is preserved separately and grants no admission")
    require(adoption32["current_native32_observer_repair_inverse"] ==
            ratification32["current_native32_observer_repair_inverse"] ==
            invalid_history32["correction"]["inverse"] == m["baseline"]["native32_observer_repair_inverse"] and
        observer_repair_inverse32["before"] == invalid_history32["source"] and
        observer_repair_inverse32["after"] == adoption32["observer"] and
        observer_repair_inverse32["forward_exact"] is True and observer_repair_inverse32["inverse_exact"] is True and
        observer_repair_inverse32["before_utf8"].replace('"/native321-runtime-"','"/native311-runtime-"',1) ==
            observer_repair_inverse32["after_utf8"] and
        get_blob(invalid_history32["source"]).decode("utf-8") == observer_repair_inverse32["before_utf8"] and
        get_blob(adoption32["observer"]).decode("utf-8") == observer_repair_inverse32["after_utf8"],
        "Whole one-literal observer successor retains the original native311 runtime")
    valid_observation32 = json.loads(get_blob(adoption32["observer_result"]))
    require(valid_observation32["status"] == "VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES" and
        valid_observation32["comparisons"] == len(valid_observation32["checks"]) == 909 and
        valid_observation32["findings"] == [] and all(x["pass"] is True for x in valid_observation32["checks"]) and
        valid_observation32["plan"] == adoption32["observer_plan"] and
        valid_observation32["source_dispositions"] == adoption32["source_dispositions"] and
        valid_observation32["restored_providers"] == 189 and valid_observation32["selected_sources"] == 6 and
        valid_observation32["admitted_source_count"] == 3 and
        valid_observation32["admitted_full_types"] == valid_observation32["admitted_ordered_audits"] == 8,
        "Only the fresh valid909/0 observation supplies current admission evidence")
    member_readback32 = json.loads(get_blob(m["baseline"]["native32_member_readback"]))
    custody32 = json.loads(get_blob(m["baseline"]["native32_custody"]))
    require(member_readback32["schema"] == "P196_NATIVE32_CURRENT_WHOLE_MEMBER_READBACK_V1" and
        member_readback32["status"] == "ALL_CURRENT_ORIGINAL_BYTES_MATCH" and
        member_readback32["files"] == len(member_readback32["checks"]) == 71 and
        member_readback32["unique_blobs"] == 62 and member_readback32["mismatches"] == 0 and
        member_readback32["total_bytes"] == sum(x["pin"]["bytes"] for x in member_readback32["checks"]) == 1995998 and
        len({x["path"] for x in member_readback32["checks"]}) == 71 and
        len({x["pin"]["git_blob"] for x in member_readback32["checks"]}) == 62 and
        all(x["whole_bytes_matched"] is True for x in member_readback32["checks"]) and
        sum(1 for x in member_readback32["checks"] if x["path"].endswith(".olean")) == 6 and
        member_readback32["original_job_log_requests"] == 1 and member_readback32["compiler_replays"] == 0 and
        member_readback32["physical_checkpoint"]["commit"] == adoption32["physical_checkpoint"]["commit"] and
        custody32["current_member_readback"] == m["baseline"]["native32_member_readback"] and
        custody32["physical_checkpoint"] == member_readback32["physical_checkpoint"] and
        custody32["physical_readback"] == member_readback32["physical_readback"] ==
            m["baseline"]["native32_raw_evidence_checkpoint_readback"] and
        custody32["complete_current_member_access"] is True and
        custody32["documents"]["inventory"] == member_readback32["inventory"] == adoption32["inventory"] and
        custody32["original_job_log_receipt"] == m["baseline"]["native32_original_log_receipt"] and
        custody32["original_job_log"] == original_log_receipt32["log"] and
        custody32["original_endpoint_requests"] == 1 and custody32["old_original_endpoint_requests"] == 0 and
        adoption32["custody"] == m["baseline"]["native32_custody"],
        "All71 original members fully matched through exact whole_bytes_matched and physical_checkpoint selectors")
    raw_path_readback32 = json.loads(get_blob(m["baseline"]["native32_raw_evidence_checkpoint_readback"]))
    require(raw_path_readback32["status"] == "ALL_PATHS_MATCH" and raw_path_readback32["mismatches"] == 0 and
        raw_path_readback32["commit"] == member_readback32["physical_checkpoint"]["commit"] and
        raw_path_readback32["tree"] == member_readback32["physical_checkpoint"]["tree"] and
        raw_path_readback32["parent"] == member_readback32["physical_checkpoint"]["parent"] and
        raw_path_readback32["paths"] == len(raw_path_readback32["checks"]) and
        all(x["matched"] is True for x in raw_path_readback32["checks"]),
        "Whole exact original physical path readback")
    raw_member_paths32 = {x["path"]: x["sha"] for x in raw_path_readback32["checks"]}
    require(all(raw_member_paths32.get("research/checkpoints/494839-finite196-native32/original/" + x["path"]) == x["pin"]["git_blob"]
            for x in member_readback32["checks"]),
        "Every whole-read original member has its exact immutable physical placement")
    authority_readback32 = json.loads(get_blob(m["baseline"]["native32_adoption_checkpoint_readback"]))
    require(authority_readback32["schema"] == "P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1" and
        authority_readback32["status"] == "ALL_PATHS_MATCH" and
        authority_readback32["commit"] == m["baseline"]["native32_adoption_checkpoint"] and
        authority_readback32["mismatches"] == 0 and
        authority_readback32["paths"] == len(authority_readback32["checks"]) and
        all(x["matched"] is True for x in authority_readback32["checks"]) and
        all(any(x["sha"] == m["baseline"][name]["git_blob"] and x["matched"] is True
                for x in authority_readback32["checks"])
            for name in ("actual192","current1125","native32_adoption","native32_ratification","native32_adopter_actual_receipt","native32_observer_actual_receipt","native32_first_invalid_observer_history","native32_first_invalid_observer_receipt","native32_first_invalid_observation","native32_first_invalid_observer_entry","native32_observer_repair_inverse")),
        "Whole physical CP749 publication of the exact adopted authority")
    require(current32["excluded_source_ids"] == m["current_consumption"]["excluded_source_ids"] and
        m["current_consumption"]["authority"] == m["baseline"]["current1125"] and
        m["current_consumption"]["count"] == CURRENT_CONSUMED_COUNT,
        "Complete current1125 exclusion set")
    providers = providers33["providers"]
`;
}