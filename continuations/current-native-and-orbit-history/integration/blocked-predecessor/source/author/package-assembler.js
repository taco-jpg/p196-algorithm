"use strict";
return function packageCurrentIntegration(H,input){
 const check=(ok,msg)=>{if(!ok)throw Error(msg);},same=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const rows=[],seen=new Map(),checks=[];
 function add(role,raw,pin){check(typeof role==="string"&&typeof raw==="string","Complete named body");const got=H.pin(raw);check(same(got,pin),"Exact body "+role);if(seen.has(pin.git_blob)){const r=rows[seen.get(pin.git_blob)];check(r.complete_utf8===raw&&!r.roles.includes(role),"Literal alias "+role);r.roles.push(role);}else{seen.set(pin.git_blob,rows.length);rows.push({roles:[role],identity:pin,complete_utf8:raw});}checks.push({name:"complete inline role "+role,passed:true});}
 const C=JSON.parse(input.consumer.complete_utf8),F=JSON.parse(input.final11.complete_utf8);
 check(same(H.pin(input.consumer.complete_utf8),input.consumer.identity)&&same(H.pin(input.final11.complete_utf8),input.final11.identity),"Exact current components");
 for(const r of C.records)add("consumer/"+r.path,r.complete_utf8,r.identity);
 for(const r of F.records)add("final11/"+r.path,r.complete_utf8,r.identity);
 for(const r of input.extra_records)add(r.role,r.complete_utf8,r.identity);
 const roles=rows.flatMap(r=>r.roles);check(new Set(roles).size===roles.length,"Unique global role domain");
 check(input.checker_summary.checks===1087&&input.checker_summary.failed===0,"Selected completed author checks");
 const required=input.required_complete_external_records;
 check(new Set(required.map(r=>r.identity.git_blob)).size===required.length,"Unique required external bodies");
 const source={
  schema:"p196.chained-progress.integration-current-source.v1",
  status:"COMPLETE_SOURCE_ONLY_PENDING_INDEPENDENT_AND_ROOT_ACCEPTANCE",
  author_task:"/root/portable_final_gate_context",
  current_consumer:input.consumer.identity,current_Final11:input.final11.identity,
  complete_generated_component:input.component,
  complete_correspondence:input.correspondence,
  selected:input.selected,
  record_count:rows.length,role_count:roles.length,records:rows,
  required_complete_external_records:required,
  scope:{current_roles:49,unique_current_bodies:47,changed_roles:35,literal_roles:14,whole_pairs:35,forward_spans:35,inverse_spans:35,
   runtime_changes:"Only validate_full_progress changes in each consumer core; 251 other top-level runtime functions remain exact.",
   current_fixture_methods:{consumer19:19,Final11_fresh14:14,Final11_progress17:17},
   extended_methods:"The same2 existing negative methods extend in consumer19 and progress17, plus synthetic setup; all names and fresh14 complete source remain literal.",
   frozen_native_counts:input.frozen_native_counts,measured_discovery:input.measured_discovery},
  author_checks:{checker:input.checker,complete_result:input.checker_result,conditions:1087,failed:0,qualification:"Whole-source/static correspondence only; no Python/native/runtime execution."},
  fixture_interface:input.fixture_interface,
  manifest:input.manifest,recipe:input.recipe,reproducer:input.reproducer,package_assembler:input.assembler,
  reuse:{predecessors:input.predecessors,previous_actual31:input.previous_actual31,source_mechanism_acceptance:input.mechanism_review,
   current_native_producer:input.selected.producer_SOURCE,qualification:"Accepted bytes and observations are reused only at exact identity. No old SOURCE or actual fixture approval transfers to current integration afterimages."},
  authorship:{current:"/root/portable_final_gate_context",retained_predecessors:"Prior producer/consumer/Final11 sources and inherited AUTHOR literals retain their original provenance.",independent_review:null},
  qualification:{donor:"Exact failed52441574576/a1 and complete58-member DATA only. Cache receipt is not a restored cache observation.",current_count:"Canonical discovery1016 is fixed and separate from frozen native7492/8181/8185.",metadata_scope:"Current fixture interface qualifies inherited earlier fixture descriptions; changed current19/17 methods are not claimed literal.",large_objects:"Whole component and35-pair correspondence are reconstructed from seven bounded whole-readback parts; their standalone blobs have not been created by this author.",runtime:"All current consumer19 and Final11 14+17 actual results remain null; producer40 execution is separately governed."},
  actual_syntax:null,actual_current_tests:null,actual_consumer:null,actual_Final11:null,actual_cache_restore:null,actual_native:null,actual_INPUT:null,actual_authority:null,actual_controller:null,actual_run:null,actual_final_acceptance:null,
  operations:{immutable_SOURCE_blobs_only:true,original_endpoint_requests:0,Python_executions:0,native_executions:0,controller_creations:0,ref_updates:0,main_updated:false}
 };
 const sourceRaw=JSON.stringify(source,null,2)+"\n",sourcePin=H.pin(sourceRaw);
 const index={schema:"p196.chained-progress.integration-current-index.v1",status:"COMPLETE_FINITE_SOURCE_INDEX",source:sourcePin,
  inline_record_count:rows.length,inline_role_count:roles.length,required_external_count:required.length,
  records:rows.map((r,n)=>({identity:r.identity,roles:r.roles,source_pointer:"/records/"+n+"/complete_utf8",required:true})),
  required_complete_external_records:required,
  selected:input.selected,component:input.component,correspondence:input.correspondence,
  runtime:null,qualification:"Every required complete external byte sequence is explicit. Previously authenticated held bodies may be reused without a new provider fetch; component/741f wholes use exact bounded parts."};
 const indexRaw=JSON.stringify(index,null,2)+"\n";
 return {SOURCE:{identity:sourcePin,complete_utf8:sourceRaw},INDEX:{identity:H.pin(indexRaw),complete_utf8:indexRaw},checks:{schema:"p196.current-integration.package-checks.v1",status:"PASS_SOURCE_ASSEMBLY_ONLY",count:checks.length,failed:0,rows:checks}};
};