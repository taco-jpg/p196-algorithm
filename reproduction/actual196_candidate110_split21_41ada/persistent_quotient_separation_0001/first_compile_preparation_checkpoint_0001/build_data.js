return function buildGuardedData(I,H,T) {
"use strict";
const c=I.config,D=I.donor,J=x=>JSON.stringify(x,null,2)+"\n",pin=H.pinText,clone=x=>JSON.parse(JSON.stringify(x));
const s={files:{},raw:{},program_derivations:[]};
const put=(p,r)=>{s.raw[p]=r;s.files[p]={path:p,mode:"100644",...pin(r)};return s.files[p];};
const alias=(p,r)=>{s.files[p]={path:p,mode:"100644",bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob};};
const desc=p=>({path:p,bytes:s.files[p].bytes,sha256:s.files[p].sha256});
function names(v){
 if(typeof v==="string")return v.split(c.template.prefix).join(c.new_prefix)
 .split("reproduction/actual196_candidate110_split21_41ada/new_negative_probe_0001/bool_projection_repair_0001/source_preparation").join(c.target.source_prefix)
 .split("Agent104.DFASafety.NativeRefinements.NewNegativeConstraints0001").join(c.target.namespace)
 .split("Candidate110NewNegativeConstraints").join(c.target.short_name)
 .split("candidate110_new_negative22").join("guarded_horn_separation_0001")
 .split("candidate110-new-negative22").join("guarded-horn-separation-0001")
 .split("CANDIDATE110_NEW_NEGATIVE_CONSTRAINTS_BOOL_PROJECTION_REPAIR_SOURCE_API").join("GUARDED_HORN_SEPARATION_0001_SOURCE_API")
 .split("CANDIDATE110_NEW_NEGATIVE_CONSTRAINTS").join("GUARDED_HORN_SEPARATION_0001");
 if(Array.isArray(v))return v.map(names);
 return v&&typeof v==="object"?Object.fromEntries(Object.entries(v).map(([k,x])=>[k,names(x)])):v;
}
for(const f of I.donorFiles)alias("history/reviewed_NN22_template/"+f.path,f);
alias("history/reviewed_NN22_template/source_manifest.json",I.donorManifestPin);
for(const f of I.donorFiles.filter(x=>x.path.startsWith("reference/accepted_")&&!x.path.includes("source_inventory")))alias(f.path,f);
for(const p of ["accepted_imports.json","reference/native_cnf_verification.json","reference/native_cnf_canonical_summary.json","reference/current_custody_inventory.json","helpers/download_bootstrap_artifacts.py","helpers/restore_runtime_portable.py","download_bootstrap_artifacts.py","restore_runtime_portable.py"]){const f=I.donorFiles.find(x=>x.path===p);if(!f)throw Error(p);alias(p,f);if(D[p])s.raw[p]=D[p];}
put("compile_source/"+c.target.short_name+".lean.txt",I.source);
put("compile_source/independent_source_API_review.json",I.peer);
put("reference/current_Root_source_API_review.json",I.root);
put("reference/current_mathematical_review_request.json",I.request);
put("reference/current_exact_collision.json",I.collision);
put("reference/reviewed_NN22_operations_peer.json",I.NN22peer);
put("reference/reviewed_NN22_decoder_peer.json",I.NN22decoderPeer);
const si=names(JSON.parse(D["reference/accepted_source_inventory.json"]));
Object.assign(si,{module:c.target.module,source_sha256:c.target.source.sha256,source_bytes:c.target.source.bytes,source_review_commit:c.independent_source_API.commit,Root_source_API_commit:c.current_Root_source_API.commit,donor_source_inventory:{commit:c.template.commit,...pin(D["reference/accepted_source_inventory.json"])}});
put("reference/accepted_source_inventory.json",J(si));
const inv=names(JSON.parse(D["compile_source/harness/import_inventory.json"]));
Object.assign(inv,{module:c.target.module,source_sha256:c.target.source.sha256,source_bytes:c.target.source.bytes,source_inventory_sha256:s.files["reference/accepted_source_inventory.json"].sha256});
put("compile_source/harness/import_inventory.json",J(inv));
const ep=names(JSON.parse(D["compile_source/harness/endpoint_plan.json"]));
Object.assign(ep,{module:c.target.module,namespace:c.target.namespace,source:c.target.source,endpoint_count:2,endpoints:c.target.endpoints.map(q=>({name:q.slice(c.target.namespace.length+1),qualified_name:q,compiled:false,official_audited:false}))});
put("compile_source/harness/endpoint_plan.json",J(ep));
const old=JSON.parse(D["requirements.json"]),req=names(clone(old));
req.compile_preparation_commit=c.target.source_commit;req.new_runtime_destination="/workspace/scratch/41adaf5a294f/"+c.runtime_relative+"/hosted_runtime";
req.destinations=clone(old.destinations.slice(0,28));req.contents={};
for(const r of req.destinations)req.contents[r.content_key]=clone(old.contents[r.content_key]);
const evidence=[["accepted_imports.json","accepted_imports.json"],["accepted_dependencies/accepted_source_inventory.json","reference/accepted_source_inventory.json"],["accepted_dependencies/native_cnf_verification.json","reference/native_cnf_verification.json"],["accepted_dependencies/native_cnf_canonical_summary.json","reference/native_cnf_canonical_summary.json"],["source_api_review.json","compile_source/independent_source_API_review.json"],["source_Root_API_review.json","reference/current_Root_source_API_review.json"],["reviewed_input/"+c.target.short_name+".lean.txt","compile_source/"+c.target.short_name+".lean.txt"]];
for(const [relative,p]of evidence){const f=s.files[p];req.destinations.push({path:"/workspace/scratch/41adaf5a294f/"+c.runtime_relative+"/"+relative,sha256:f.sha256,bytes:f.bytes,content_key:f.sha256});req.contents[f.sha256]={kind:"git_blob",repository:c.repository,blob:f.git_blob,bytes:f.bytes,sha256:f.sha256,origin:"EXACT_CURRENT_REVIEWED_GUARDED_HORN_METADATA",package_path:p};}
req.required_paths=req.destinations.length;req.distinct_payloads=Object.keys(req.contents).length;
req.required_bytes=req.destinations.reduce((n,r)=>n+r.bytes,0);req.unique_bytes=Object.values(req.contents).reduce((n,r)=>n+r.bytes,0);put("requirements.json",J(req));
const fixture=names(JSON.parse(D["compile_source/harness/execution_inputs.json"]));
Object.assign(fixture,{module:c.target.module,source_sha256:c.target.source.sha256,source_bytes:c.target.source.bytes,import_inventory_sha256:s.files["compile_source/harness/import_inventory.json"].sha256,requirements_sha256:s.files["requirements.json"].sha256,protected_files:req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes}))});
put("compile_source/harness/execution_inputs.json",J(fixture));
const idx=names(JSON.parse(D["checkout_payload_index.json"]));
idx.entries=Object.values(req.contents).filter(x=>x.kind==="git_blob").map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
idx.entry_count=idx.entries.length;idx.total_payload_bytes=idx.entries.reduce((n,r)=>n+r.bytes,0);idx.maximum_payload_bytes=Math.max(...idx.entries.map(x=>x.bytes));
idx.git_tree=T(idx.entries.map(x=>({path:x.sha256,mode:"100644",git_blob:x.git_blob})),H).tree;
idx.requirements_sha256=s.files["requirements.json"].sha256;
idx.origin_requirements={path:"requirements.json",bytes:s.files["requirements.json"].bytes,sha256:s.files["requirements.json"].sha256};
idx.direct_content_bytes=idx.total_payload_bytes;
if(idx.origin)idx.origin={...idx.origin,requirements_sha256:s.files["requirements.json"].sha256,requirements_bytes:s.files["requirements.json"].bytes,requirements_git_blob:s.files["requirements.json"].git_blob};
put("checkout_payload_index.json",J(idx));for(const r of idx.entries)alias("checkout_payloads/"+r.sha256,r);
const tr=names(JSON.parse(D["checkout_transport_contract.json"]));tr.checkout={...tr.checkout,git_tree:idx.git_tree,unique_payloads:idx.entry_count,total_payload_bytes:idx.total_payload_bytes,maximum_payload_bytes:idx.maximum_payload_bytes,index:desc("checkout_payload_index.json")};tr.requirements={path:"requirements.json",...pin(s.raw["requirements.json"])};put("checkout_transport_contract.json",J(tr));
const peer=JSON.parse(I.peer),root=JSON.parse(I.root),ac=names(JSON.parse(D["acceptance_contracts.json"]));
const keys=["schema","status","reviewed_commit","module","source","source_bytes","source_sha256","source_git_blob","ordered_endpoints","endpoint_count","accepted_dependencies","complete_target_closure","pending_dependencies","all_width_Closed_preserved","all_width_Safe_preserved","same_M_preserved","original_seed_acceptance_preserved","input_acceptance_is_explicit_premise","conditional_disjunction_preserved","unconditional_successor_separation_claimed","concrete_safe_seed_accepting_witness_constructed","source_changed","unproved_axioms_or_placeholders_added","source_status","compilation_status","actual_compile","actual_object","full_kernel_acceptance"];
for(const k of keys)if(!(k in peer))throw Error("Missing peer field "+k);
ac.source_api={required_status:peer.status,required_subject_commit:c.target.source_commit,actual_review:desc("compile_source/independent_source_API_review.json"),required_fields:Object.fromEntries(keys.map(k=>[k,peer[k]]))};
ac.Root_source_api={accepted_commit:c.current_Root_source_API.commit,actual_review:desc("reference/current_Root_source_API_review.json"),required_fields:root};
ac.source_inventory=desc("reference/accepted_source_inventory.json");put("acceptance_contracts.json",J(ac));
const b=names(JSON.parse(D["dependency_binding.json"]));Object.assign(b,{source_commit:c.target.source_commit,module:c.target.module,source_sha256:c.target.source.sha256,source_bytes:c.target.source.bytes,source_api_review:desc("compile_source/independent_source_API_review.json"),protected_paths:req.required_paths,distinct_payloads:req.distinct_payloads,original_source_inventory_sha256:s.files["reference/accepted_source_inventory.json"].sha256,runtime_inventory_sha256:s.files["compile_source/harness/import_inventory.json"].sha256,Root_source_api_review:desc("reference/current_Root_source_API_review.json"),Root_source_API_commit:c.current_Root_source_API.commit});put("dependency_binding.json",J(b));
const core=I.donorFiles.find(x=>x.path==="checkout_payloads/b0f93556db2b4dbf8674b9c9789b5052a537dc00f726cfe89db0f64a29148150");if(!core)throw Error("Exact Core alias missing");
const pi={schema:"p196-exact-current-source-preparation-inventory-v1",commit:c.target.source_commit,prefix:c.target.source_prefix,files:[{path:"GuardedHornSeparation0001.lean",...pin(I.source)},{path:"review_request.json",...pin(I.request)},{path:"exact_collision.json",...pin(I.collision)},{path:"accepted/Core.lean",bytes:core.bytes,sha256:core.sha256,git_blob:core.git_blob}]};put("history/parent_source_inventory.json",J(pi));
const budget={schema:"p196.guarded_horn.first_attempt_budget.v1",status:"SOURCE_ONLY_UNMEASURED_BOUNDED_FIRST_ATTEMPT",source:c.target.source,retained_workload:{new_physical_rows:1,bad_literal_checks:1,ordered_public_endpoints:2},first_compile_timeout_seconds:60,same_object_kernel_timeout_seconds:60,fresh_two_endpoint_audit_timeout_seconds:60,scheduled_proof_stage_budget_seconds:180,compile_child_outer_timeout_seconds:180,official_child_outer_timeout_seconds:180,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true,source_maxHeartbeats_unchanged:4000000,source_maxRecDepth_unchanged:10000,rationale:"Retain the accepted small-source60-second bounds for one2749-byte source with one physical-row check and one Bad-word check. No timing was measured and success is not asserted. Same-object kernel and fresh two-endpoint audit each have a separate60-second bound.",profiling_calls:0,prior_proof_replays:0,source_execution_calls:0,actual_duration:null};put("metadata/first_attempt_budget.json",J(budget));put("metadata/current_configuration.json",J(c));
Object.assign(s,{requirements:req,fixture,index:idx,transport:tr,source_inventory:si,inventory:inv,endpoint:ep,contracts:ac,binding:b,parent_inventory:pi,evidence,budget,counts:{accepted_dependencies:13,target_closure:14,protected_paths:req.required_paths,distinct_payloads:req.distinct_payloads,compile_protections:req.required_paths+1,official_protections:req.required_paths+23,checkout_count:idx.entry_count,checkout_bytes:idx.total_payload_bytes,checkout_maximum:idx.maximum_payload_bytes,checkout_tree:idx.git_tree}});
return s;
}