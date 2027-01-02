/* Pure preparation only: bind immutable Native42 original documents. Never invokes the observer. */
function bindFinite196Native42Observer(d,H){
 const eq=H.equal,parse=k=>JSON.parse(d[k].raw),pin=k=>d[k].pin,enc=v=>JSON.stringify(v,null,2)+"\n";
 const need=(v,m)=>{if(!v)throw Error(m);};
 for(const k of Object.keys(d).sort())need(eq(H.textPin(d[k].raw),pin(k)),"Whole wrapper "+k);
 const prior=parse("unbound_plan"),p=JSON.parse(d.unbound_plan.raw),m=parse("manifest");
 const run=parse("run"),jobs=parse("jobs"),result=parse("result"),inventory=parse("inventory");
 const activation=parse("activation"),savedActivation=parse("saved_activation"),custody=parse("custody");
 const pubEntry=parse("publisher_entry"),pubResult=parse("publisher_result"),stageReadback=parse("stage_readback");
 const memberReadback=parse("member_readback"),pathReadback=parse("path_readback"),peer=parse("control_peer"),release=parse("release");
 need(d.unbound_plan.raw===enc(prior),"Exact canonical unbound plan serialization");
 need(prior.schema==="P196_FINITE196_NATIVE42_OBSERVER_PLAN_V1"&&prior.unbound_fields.length===12,"Unbound schema and twelve fields");
 for(const path of prior.unbound_fields){let v=prior;for(const k of path.split("."))v=v[k];need(v===null,"Genuine unbound "+path);}
 need(eq(prior.targets,m.build_order)&&eq(prior.baseline,m.baseline)&&eq(prior.counts,m.counts),"Literal frozen proof selection");
 need(eq(custody.origin,{run_id:run.id,job_id:jobs.jobs[0].id,head:run.head_sha,stage:pubResult.parent,attempt:1,run_number:1}),"Exact actual origin");
 need(run.id===53290980470&&jobs.jobs.length===1&&jobs.jobs[0].id===165035133372,"Original run and sole job");
 need(run.head_sha==="565d9561bfa842de20c3a27aaa20b37bd3a967cb"&&pubResult.parent==="38ced290daeb8d9066404419a3a6255e29955825","Measured head and stage");
 need(custody.schema==="P196_ROOT_NATIVE42_ORIGINAL_CUSTODY_V1"&&custody.status==="COMPLETE_MIXED_PARTITION_ORIGINAL_CUSTODY_CLOSED_OBSERVER_PENDING","Actual custody schema");
 for(const k of ["run","jobs","result","inventory"])need(eq(custody[k],pin(k)),"Custody "+k);
 need(eq(activation,savedActivation)&&eq(custody.activation_published,pin("activation"))&&eq(custody.activation_saved,pin("saved_activation"))&&custody.activation_values_equal===true,"Distinct exact activation serializations");
 need(eq(pubResult.activation,pin("activation"))&&pubResult.commit===run.head_sha&&pubResult.ref.success===true,"Actual publisher result");
 need(eq(activation.controller,prior.frozen.controller)&&eq(activation.manifest,pin("manifest"))&&eq(activation.workflow,prior.frozen.workflow),"Frozen activation controls");
 need(eq(activation.peer,pin("control_peer"))&&eq(activation.release,pin("release")),"Actual flat Root release");
 need(peer.status==="CLOSED_COMPACT_FINITE196_NATIVE42_CONTROL"&&release.status==="ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH","Closed control and release status");
 need(eq(pubEntry.stage_readback,pin("stage_readback"))&&pubEntry.stage.commit===pubResult.parent&&stageReadback.commit===pubResult.parent,"Exact stage readback");
 need(eq(custody.member_readback,pin("member_readback"))&&eq(custody.physical_readback,pin("path_readback"))&&pathReadback.commit===custody.physical_checkpoint.commit,"Whole original custody and physical checkpoint");
 need(inventory.files.length===65&&inventory.total_bytes===3922783&&custody.current_members===65&&custody.current_bytes===3922783,"Exact original inventory size");
 need(eq(custody.raw_tree,result.raw_tree)&&inventory.raw_tree===result.raw_tree,"Exact original raw tree");
 need(custody.original_log_requests===1&&custody.prior_provider_compiler_invocations===0&&eq(custody.findings,[]),"Closed original-log and provider counters");
 need(eq(pubEntry.original41_noentry,pin("zero41"))&&eq(pubEntry.transport,pin("transport_receipt")),"Current publication retained history");
 p.status="BOUND_CURRENT_NATIVE42_ORIGINAL_EVIDENCE_PENDING_ROOT_OBSERVATION";
 p.frozen.control_peer=pin("control_peer");p.frozen.release=pin("release");p.frozen.activation=pin("activation");
 p.original_activation=activation;
 p.expected_run={...prior.expected_run,id:run.id,head:run.head_sha,stage:pubResult.parent,job_id:jobs.jobs[0].id};
 p.root_stage_readback=pin("stage_readback");
 p.current_publication_history={
   schema:"P196_NATIVE42_ACTUAL_PUBLICATION_HISTORY_V1",status:"ACTUAL_SINGLE_PUBLICATION_COMPLETE",
   publisher:pubEntry.publisher,entry:pin("publisher_entry"),result:pin("publisher_result"),
   separate_publisher_receipt:null,separate_receipt_qualification:"Root supplied the exact entry and returned result; no separate publisher receipt exists.",
   stage:pubEntry.stage,stage_readback:pin("stage_readback"),head:pubResult.commit,activation:pin("activation"),
   publisher_invocations:1,native_activations:1,automatic_retry:false
 };
 const documents={};for(const k of ["run","jobs","result","inventory","activation","custody"])documents[k]=pin(k);
 p.current_original_evidence={
   schema:"P196_NATIVE42_CURRENT_ORIGINAL_EVIDENCE_BINDING_V1",
   documents,custody:pin("custody"),custody_record:custody,
   activation_published:pin("activation"),activation_saved:pin("saved_activation"),
   activation_values_equal:true,whole_member_readback:pin("member_readback"),
   physical_checkpoint:custody.physical_checkpoint,physical_readback:pin("path_readback"),
   raw_tree:result.raw_tree,member_count:inventory.files.length,total_bytes:inventory.total_bytes,
   original_log:custody.original_log,original_log_entry:custody.log_entry,original_log_requests:1,
   qualification:"The observer must independently read and hash every current original member and derive every source/type disposition. Root custody is retained whole."
 };
 p.current_origin_binding={
   status:"EXACT_ACTUAL_ORIGINAL_ORIGIN_AND_CUSTODY_BOUND_OBSERVER_UNENTERED",
   origin:custody.origin,publication_entry:pin("publisher_entry"),publication_result:pin("publisher_result"),
   actual_control_peer:pin("control_peer"),actual_release:pin("release"),
   current_documents:documents,whole_member_readback:pin("member_readback"),
   root_history_join:pin("root_history_join"),original_endpoint_requests_by_preparer:0,
   observer_invocations_by_preparer:0,adopter_invocations_by_preparer:0,
   current_authority:custody.current_authority,
   custody_reported_partition:{
     source_invocations:custody.source_compiler_invocations,
     type_invocations:custody.imported_type_compiler_invocations,
     source_and_full_type_passes:custody.source_and_full_type_passes,
     public_types_passed:custody.public_types_passed,
     rejected_sources:custody.rejected_source_count,
     explicit_uninvoked:custody.uninvoked_source_count,
     admission_claims:0
   }
 };
 p.unbound_fields=[];
 p.complete_validation_preflight.receipt=pin("predicate_receipt");
 p.transport_preflight.root_receipt=pin("transport_receipt");
 p.native41_zero_entry_history.root_closure=pin("zero41");
 p.historical_native42_unbound_preparation={
   source:pin("unbound_source"),plan:pin("unbound_plan"),interface:pin("unbound_interface"),
   root_history_join:pin("root_history_join"),actual_observer_invocations:0,
   qualification:"The genuine unbound snapshot is immutable. Current binding changes only explicit origin/evidence/history fields and the observer's exact plan pin."
 };
 p.qualification="Bound preparation for the same six frozen source/type tuples against actual211/current1158. Exact Native42 terminal original documents, whole Root custody and physical readback are assigned. All source/type/object/axiom/command/partial gates remain literal. Native41 zero entry and prior transport/predicate evidence stay separate. No observer or adopter has been invoked by this preparation; Root owns the sole reviewed observation and any later admission.";
 const planRaw=enc(p),planPin=H.textPin(planRaw);
 const beforeLine="const EXPECTED_PLAN="+JSON.stringify(pin("unbound_plan"))+";";
 const afterLine="const EXPECTED_PLAN="+JSON.stringify(planPin)+";";
 need(d.unbound_source.raw.split(beforeLine).length===2,"Exactly one old plan pin line");
 const sourceRaw=d.unbound_source.raw.replace(beforeLine,afterLine);
 const input={schema:"P196_FINITE196_NATIVE42_OBSERVER_INPUT_V1",documents:{}};
 for(const k of ["run","jobs","result","inventory","activation","custody"])input.documents[k]={pin:pin(k),raw:d[k].raw};
 const inputRaw=enc(input),changes=[];
 for(const key of [...Object.keys(prior),...Object.keys(p).filter(k=>!Object.prototype.hasOwnProperty.call(prior,k))]){
   const had=Object.prototype.hasOwnProperty.call(prior,key),has=Object.prototype.hasOwnProperty.call(p,key);
   if(had!==has||!eq(prior[key],p[key]))changes.push({field:key,before_exists:had,...(had?{before:prior[key]}:{}),after_exists:has,...(has?{after:p[key]}:{})});
 }
 const inverse={
   schema:"P196_NATIVE42_BOUND_OBSERVER_COMPLETE_INVERSE_V1",
   source:{before:pin("unbound_source"),after:H.textPin(sourceRaw),regions:[{before:beforeLine,after:afterLine}]},
   plan:{before:pin("unbound_plan"),after:planPin,serialization:"JSON.stringify(value,null,2)+'\\n'",top_level_changes:changes},
   input:H.textPin(inputRaw),
   unchanged_source_bytes_except_exact_plan_pin:true,
   unchanged_plan_top_level_fields:Object.keys(prior).filter(k=>!changes.some(r=>r.field===k)),
   no_source_schema_adapter:true,no_actual_entry_invoked:true,
   qualification:"Top-level before/after values plus exact retained plan reconstruct the complete prior and current plan bytes; the one source region reconstructs complete source bytes in both directions."
 };
 return{planRaw,sourceRaw,inputRaw,inverse,summary:{source:H.textPin(sourceRaw),plan:planPin,input:H.textPin(inputRaw),plan_changed_fields:changes.map(r=>r.field),source_regions:1,observer_invocations:0}};
}
