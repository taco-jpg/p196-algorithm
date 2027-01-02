function validateNative33ZeroEntry(d,H){
 const checks=[],must=(v,label)=>{checks.push({label,matched:!!v});if(!v)throw Error("Native33 zero-entry: "+label);},eq=(a,b,label)=>must(H.equal(a,b),label);
 for(const key of ["zero33","failure33","result33","inventory33","log_receipt33","publisher_entry33","publisher_receipt33","publisher_result33","prior_manifest","prior_controller","actual192","current1125","native32_adoption","native32_ratification"]){const w=d[key];must(w&&H.equal(H.textPin(w.raw),w.pin),"Whole exact record "+key);if(w.data!==undefined)eq(JSON.parse(w.raw),w.data,"Whole decoded record "+key);}
 const z=d.zero33.data,m=d.prior_manifest.data,f=d.failure33.data,r=d.result33.data,inv=d.inventory33.data;
 eq(z.schema,"P196_NATIVE33_ROOT_ZERO_SOURCE_ENTRY_HISTORY_V1","Exact closed history schema");
 eq(z.status,"CLOSED_PRE_NATIVE_CONTROLLER_FAILURE_NO_AUTHORITY_CHANGE","Exact zero-entry status");
 eq(z.mismatches,0,"Zero findings");eq(z.comparisons,14,"Retained complete Root checks");must(z.checks.length===14&&z.checks.every(x=>x.ok===true),"All complete Root history checks");
 const auth={providers:d.actual192.pin,current:d.current1125.pin,adoption:d.native32_adoption.pin,ratification:d.native32_ratification.pin,object_bytes:103566304,provider_count:192,source_identity_count:1125};
 eq(z.unchanged_authority,auth,"Complete unchanged actual192 authority");
 eq(z.execution,{publisher_invocations:1,controller_workflow_runs:1,runtime_install_invocations:0,prior_provider_compiler_invocations:0,source_compiler_invocations:0,imported_type_invocations:0,original_log_requests:1,actual_observer_invocations:0,actual_adopter_invocations:0},"Exact closed execution counts");
 eq(z.new_adoption_created,false,"No Native33 adoption");
 eq(z.failure,f,"Complete actual failure");eq(f.consumed_markers,[],"No consumed identity");
 eq(f.message,"First189 complete provider rows literal plus three exact source/type-qualified object rows","Measured controller branch");
 eq(z.original.result,d.result33.pin,"Original result pin");eq(z.original.inventory,d.inventory33.pin,"Original inventory pin");eq(z.original.log_receipt,d.log_receipt33.pin,"Original log receipt pin");
 eq(z.original.raw_tree,r.raw_tree,"Original result raw tree");eq(inv.raw_tree,r.raw_tree,"Original inventory raw tree");
 eq(z.original.files,inv.files,"All original members literal");
 eq(inv.files.map(x=>x.path),["ACTIVATE.json","ACTIVATION_CUSTODY.json","CONTROLLER_FAILURE.json"],"Exact pre-source member partition");
 eq(inv.files.find(x=>x.path==="CONTROLLER_FAILURE.json").pin,d.failure33.pin,"Exact original failure member");
 eq(inv.file_count,3,"Three members");eq(inv.total_bytes,3619,"Whole member bytes");
 eq([r.run_id,r.head,r.attempt,r.run_number],[z.origin.run_id,z.origin.head,z.origin.attempt,z.origin.run_number],"Actual original run identities");
 eq([inv.run_id,inv.head],[z.origin.run_id,z.origin.head],"Original inventory identities");
 eq([r.controller,r.manifest],[d.prior_controller.pin,d.prior_manifest.pin],"Original frozen controls");
 eq(z.publisher.entry,d.publisher_entry33.pin,"Whole publication entry");
 eq(z.publisher.receipt,d.publisher_receipt33.pin,"Whole publication receipt");
 eq(z.publisher.result,d.publisher_result33.pin,"Whole publication result");
 eq(d.publisher_receipt33.data.publisher_actual_invocations,1,"One actual publisher");
 eq(d.publisher_result33.data.commit,z.origin.head,"Actual publication head");eq(d.publisher_result33.data.parent,z.origin.stage,"Actual publication parent");
 eq(d.log_receipt33.data.actual_requests,1,"One original log request");eq(d.log_receipt33.data.log,z.original.log,"Saved log bytes pin");
 eq(z.source_dispositions,m.build_order.map((t,index)=>({index,module:t.module,source:t.source,status:"NO_SOURCE_ENTRY_PRE_NATIVE_CONTROLLER_FAILURE",source_compiler_invocations:0,imported_type_invocations:0,consumed:false})),"Every same source has no source/type entry");
 must(m.build_order.every(t=>!d.current1125.data.excluded_source_ids.includes(t.source.git_blob)),"All five source identities still outside current1125");
 eq(d.actual192.data.providers.length,192,"Actual192 whole provider count");eq(d.current1125.data.count,1125,"Actual1125 unchanged");
 const main=d.prior_controller.raw.slice(d.prior_controller.raw.indexOf("\ndef main():\n"));
 const order=["activation_guard()","m, providers = validate_inputs()","preflight = publish_blob(","ready = restore_qualified(","lean = install_runtime(","for index, target in enumerate("].map(x=>main.indexOf(x));
 must(order.every((n,i)=>n>=0&&(!i||n>order[i-1])),"Exact controller validation occurs before preflight, restore, runtime and source loop");
 return{schema:"P196_NATIVE34_NATIVE33_ZERO_ENTRY_VALIDATION_V1",status:"CLOSED_CURRENT192_UNCHANGED_SAME_FIVE_UNENTERED",comparisons:checks.length,checks,findings:[],authority:auth};
}
