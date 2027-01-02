function buildHeldNative38Type1ObserverPlan(d,H){
 const read=(k)=>{const w=d[k];if(!w||typeof w.raw!=="string"||!H.equal(H.textPin(w.raw),w.pin))throw Error("Whole plan input "+k);return JSON.parse(w.raw);};
 const m=read("manifest"),dep=read("dependencies"),table=read("current_providers");
 if(!H.equal(m.dependencies,d.dependencies.pin)||!H.equal(m.current_authority.providers,d.current_providers.pin))throw Error("Current exact dependency authority");
 if(m.subjects.length!==2||m.counts.public_types!==2||m.counts.ordered_audits!==2||m.counts.new_sources!==0)throw Error("Exact held-two scope");
 const records={},original=[];
 for(const s of m.subjects){
  const e=s.complete_subject_evidence,i=s.index,folder="source_"+i,tf=folder+"_public_types";
  for(const r of e.original_members){
   if(r.path.endsWith(".olean"))continue;
   const w=d["original_"+r.pin.git_blob];
   if(!w||!H.equal(w.pin,r.pin)||!H.equal(H.textPin(w.raw),r.pin))throw Error("Whole original held member "+r.path);
   records[r.path]=w;
  }
  const obj=p=>JSON.parse(records[p].raw);
  original.push({index:i,module:s.module,subject:s,
   original_source_receipt:obj(folder+"/RECEIPT.json"),
   original_qualified_receipt:obj(folder+"/QUALIFIED_RECEIPT.json"),
   original_failed_type_receipt:obj(tf+"/RECEIPT.json"),
   original_consumed:obj(folder+"/SOURCE_CONSUMED.json"),
   original_started:obj(folder+"/PROCESS_STARTED.json"),
   original_source_stdout:records[folder+"/STDOUT.txt"].raw,
   original_source_stderr:records[folder+"/STDERR.txt"].raw,
   source_provenance:e.original_run,source_recompilations:0,
   held_status:"SOURCE_PASS_TYPE_REJECTED_NOT_ADMITTED"});
 }
 const providers=dep.providers.map(r=>{
  const p=table.providers[r.provider_index];
  if(!H.equal(p,r.original_qualification))throw Error("Literal qualified row "+r.module);
  const qualification={};for(const k of ["status","kind","qualification"])if(k in p)qualification[k]=p[k];
  return{module:p.module,source:p.source,object:p.object,imports:p.imports,qualification,
   provider_compiler_invocations:0,prior_type_reexecutions:0};
 });
 if(providers.length!==42||providers.reduce((n,p)=>n+p.object.bytes,0)!==38886464)throw Error("Exact copied provider totals");
 return{schema:"P196_HELD_NATIVE38_TYPE1_OBSERVER_PLAN_V1",
  status:"UNBOUND_PREPARATION_NO_ACTUAL_OBSERVER_ENTRY",
  repository:m.repository,workflow_path:m.workflow_path,checkpoint_root:m.checkpoint_root,
  frozen:{controller:d.controller.pin,manifest:d.manifest.pin,workflow:d.workflow.pin,
   publisher:d.publisher.pin,control_peer:null,release:null,activation:null},
  manifest:m,counts:m.counts,expected_type_run:null,original_activation:null,
  expected_inventory:null,complete_member_readback:null,complete_member_paths:null,
  expected_restore:{authority:m.baseline,providers,provider_count:m.counts.copied_providers,
   object_bytes:m.counts.copied_object_bytes,provider_compiler_invocations:0,prior_type_reexecutions:0,
   old_original_endpoint_requests:0,old_archive_downloads:0},
  expected_runtime:{archive:m.runtime.archive,executable:m.runtime.executable,
   hydration_receipt:m.runtime.hydration_pin,version_from_original:m.runtime.version,version_probe_invocations:0},
  expected_source_authority:{schema:"P196_HELD_NATIVE38_TYPE1_ORIGINAL_AUTHORITY_V1",
   contract:m.contract,original_authority:m.original_authority,subjects:original,
   source_recompilations:0,held_status:"SOURCE_PASS_TYPE_REJECTED_NOT_ADMITTED"},
  expected_inputs_verified:{schema:"P196_HELD_NATIVE38_TYPE1_INPUTS_VERIFIED_V1",
   manifest:d.manifest.pin,contract:m.contract,current_authority:m.current_authority,
   original_authority:m.original_authority,dependencies:m.dependencies,subjects:m.subjects,counts:m.counts,
   all_full_source_and_driver_bytes_verified:true,source_compiler_invocations_authorized:0,
   type_compiler_invocations_upper_bound:2,automatic_retry_allowed:false},
  original_source_records:records,expected_public_type_names:m.expected_public_type_names,
  allowed_axioms:["propext","Classical.choice","Quot.sound"],limits:m.limits,
  input_contract:{schema:"P196_HELD_NATIVE38_TYPE1_OBSERVER_INPUT_V1",
   documents:["run","jobs","result","inventory","activation","member_readback","custody"],
   document_shape:"{pin:{git_blob,bytes,sha256},raw:exact UTF8 string}",
   custody_schema:"P196_HELD_NATIVE38_TYPE1_ROOT_CUSTODY_V1",
   custody_status:"ROOT_AUTHENTICATED_CURRENT_TYPE_ONLY_EVIDENCE",
   member_readback_schema:"P196_HELD_NATIVE38_TYPE1_COMPLETE_CURRENT_MEMBER_READBACK_V1",
   member_readback_status:"ALL_CURRENT_MEMBERS_BYTE_EXACT",
   member_readback_layout:"files[{path,pin,actual}], file_count, unique_blob_count, total_bytes, inventory, physical_commit",
   required_custody_fields:["repository","run_id","job_id","head","documents","complete_current_member_access","original_job_log","member_readback","result_record"]},
  provenance:{historical_observer:d.historical_observer.pin,historical_plan:d.historical_plan.pin,
   control_contract:m.contract,driver_repair_peer:m.subjects[0].driver_repair_peer,
   driver_inverse:m.subjects[0].driver_inverse},
  qualification:"Prepared exact two-subject type-only evidence contract. Native38 source PASS and held object identities are historical; neither held source may be recompiled. Only a fresh actual corrected full-type PASS can become an admission candidate. Current203 rows and current1146 remain unchanged until separate Root adoption.",
  execution:{observer_invocations:0,native_invocations:0,source_compiler_invocations:0,
   type_compiler_invocations:0,original_endpoint_requests:0,ref_mutations:0}};
}