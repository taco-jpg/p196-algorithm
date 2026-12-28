return function inspectCurrentParityMetadata(s, donor, prepared, H, Tree) {
const F=s.files, p=s.plan, C=s.cfg, out=[], D=x=>F[x].data||JSON.parse(F[x].raw);
const canon=x=>x===undefined?"<undefined>":JSON.stringify(x);
const small=x=>{const z=canon(x);return z.length>320?{json_identity:H.pinText(z)}:x===undefined?"<undefined>":x;};
function eq(id,a,b){out.push({id,pass:canon(a)===canon(b),actual:small(a),expected:small(b)});}
function yes(id,a){eq(id,!!a,true);}
function contains(path,text,id){yes(id,F[path].raw.includes(text));}
function subset(id,a,b){for(const k of Object.keys(b))eq(id+"."+k,a[k],b[k]);}
function pin(x){return {bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob};}
try {
for(const [path,f] of Object.entries(F).filter(([x])=>!x.startsWith("history/")&&!x.startsWith("construction/"))){
 if(typeof f.raw==="string")eq("raw."+path,H.pinText(f.raw),f.pin);
}
const parent=D("history/parent_source_inventory.json"), inv=D("compile_source/harness/import_inventory.json"),
 original=D("reference/accepted_source_inventory.json"), imports=D("accepted_imports.json"),
 req=D("requirements.json"), exec=D("compile_source/harness/execution_inputs.json"),
 idx=D("checkout_payload_index.json"), ep=D("compile_source/harness/endpoint_plan.json"),
 contracts=D("acceptance_contracts.json"), binding=D("dependency_binding.json"),
 api=D("compile_source/independent_source_API_review.json"), root=D("reference/current_Root_source_API_review.json"),
 shape=D("expected_official_protection_shape.json"), role=D("owned_decoder/role_projection.json"),
 stdout=D("stdout_export_contract.json"), dec=D("owned_decoder/binding_contract.json"),
 intake=D("original_intake_contract.json"), compile=D("compile_source/first_compile_contract.json");
subset("current.plan",p,{source_bytes:4595,source_sha256:C.source.sha256,source_git_blob:C.source.git_blob,
 accepted_dependencies:13,required_dependencies:13,pending_full_dependencies:0,target_closure:14,physical_import_paths:26,
 protected_paths:35,distinct_payloads:35,prospective_compile_protection_entries:36,prospective_official_protection_entries:58,
 endpoint_count:4,endpoints:C.endpoints,module:C.module,module_count:1,
 first_timeout_seconds:120,kernel_timeout_seconds:120,fresh_axiom_timeout_seconds:60,
 compiler_timeout_seconds:120,same_object_kernel_timeout_seconds:120,fresh_imported_axiom_timeout_seconds:60,
 address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true,
 compile_child_outer_timeout_seconds:240,official_child_outer_timeout_seconds:300,workflow_timeout_minutes:45,
 source_api_review_pending:false,direct_full_acceptance_pending:false,source_API_git_publication_pending:false,
 planned_new_target_compiles:1,planned_same_object_kernel_replays:1,planned_fresh_imported_axiom_audits:1,
 planned_fresh_endpoint_count:4,old_import_compiles:0,old_proof_replays:0,
 target_source_modified_for_audit:false,execution_authorized:false,target_compiled:false,full_kernel_acceptance:false,
 actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_object:null,resource_measurements:null});
eq("source.alias",F["compile_source/"+C.name+".lean.txt"].pin,C.source);
eq("source.parent.alias",F["prepared_source/source/"+C.name+".lean"].pin,C.source);
eq("parent.commit",parent.commit,C.source_commit);eq("parent.source_commit",parent.source_commit,C.source_commit);
eq("parent.prefix",parent.prefix,C.source_prefix);eq("parent.count",parent.files.length,7);
eq("parent.owned",Tree(parent.files.map(r=>({path:r.path,mode:"100644",git_blob:r.git_blob})),H).tree,C.source_owned_tree);
for(const r of parent.files)eq("parent.alias."+r.path,F["prepared_source/"+r.path].pin,pin(r));
eq("parent.pin",p.parent_source_inventory_sha256,F["history/parent_source_inventory.json"].pin.sha256);
eq("parent.workflow.sparse",F["workflow.yml.draft"].raw.includes("            "+parent.prefix+"\n"),true);
const prior=donor["compile_source/harness/import_inventory.json"].data||JSON.parse(donor["compile_source/harness/import_inventory.json"].raw);
eq("closure.exact13retained",inv.modules,prior.modules);
eq("closure.reference13",original.modules,inv.modules);
eq("closure.direct",inv.direct_p196_imports,["P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"]);
eq("closure.count",inv.modules.length,13);
const map=new Map(inv.modules.map(r=>[r.module,r])), reached=new Set(), todo=inv.direct_p196_imports.slice();
while(todo.length){const name=todo.pop();if(reached.has(name))continue;yes("closure.member."+name,map.has(name));if(!map.has(name))break;reached.add(name);todo.push(...map.get(name).direct_p196_imports);}
eq("closure.transitive",Array.from(reached).sort(),Array.from(map.keys()).sort());
const core=map.get("P196.FoldedDFAMonitor.FinitePrefixCertificate.Core");
subset("closure.Core8142",core,{source_bytes:8142,source_git_blob:"e2f8778a589af0f6ff302d2490cbb5a00c8d3ade",source_sha256:"b0f93556db2b4dbf8674b9c9789b5052a537dc00f726cfe89db0f64a29148150"});
const pairRows=inv.modules.flatMap(r=>[{path:"/workspace/scratch/41adaf5a294f/"+r.source,sha256:r.source_sha256,bytes:r.source_bytes},{path:"/workspace/scratch/41adaf5a294f/"+r.object,sha256:r.object_sha256,bytes:r.object_bytes}]);
eq("closure.import.protection26",imports.protected_files,pairRows);
eq("closure.receipt.inventory",imports.source_inventory_sha256,F["reference/accepted_source_inventory.json"].pin.sha256);
eq("closure.runtime.inventory",inv.source_inventory_sha256,F["reference/accepted_source_inventory.json"].pin.sha256);
eq("closure.source.inventory",p.accepted_import_source_inventory_sha256,F["reference/accepted_source_inventory.json"].pin.sha256);
eq("requirements.paths",req.destinations.length,35);eq("requirements.unique",new Set(req.destinations.map(r=>r.path)).size,35);
eq("requirements.contents",Object.keys(req.contents).length,35);eq("requirements.status",req.status,"BOUND_EXACT_ACCEPTED_CORE_INPUTS");
eq("requirements.pending",req.source_api_review_pending,false);
eq("requirements.protection.map",exec.protected_files,req.destinations.map(r=>({path:r.path,sha256:r.sha256,bytes:r.bytes})));
eq("requirements.bytes",req.required_bytes,req.destinations.reduce((a,r)=>a+r.bytes,0));
for(const row of req.destinations){const body=req.contents[row.content_key];yes("requirements.locator."+row.path,!!body);if(body)subset("requirements.body."+row.path,body,{sha256:row.sha256,bytes:row.bytes});}
for(const row of pairRows)yes("requirements.accepted.pair."+row.path,exec.protected_files.some(x=>canon(x)===canon(row)));
const bodies=Object.values(req.contents).filter(r=>r.kind==="git_blob").map(r=>({sha256:r.sha256,git_blob:r.blob,bytes:r.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
eq("checkout.exact",idx.entries,bodies);eq("checkout.count",idx.entries.length,20);
eq("checkout.total",idx.entries.reduce((n,r)=>n+r.bytes,0),1260531);eq("checkout.max",Math.max(...idx.entries.map(r=>r.bytes)),800836);
eq("checkout.tree",Tree(idx.entries.map(r=>({path:r.sha256,mode:"100644",git_blob:r.git_blob})),H).tree,p.checkout_payload_tree);
eq("checkout.required",idx.origin_requirements.sha256,F["requirements.json"].pin.sha256);
for(const r of idx.entries)eq("checkout.alias."+r.sha256,F["checkout_payloads/"+r.sha256].pin,pin(r));
eq("protection.35.fixed",shape.original_fixed_files,exec.protected_files);eq("protection.35.count",shape.original_fixed_count,35);
eq("protection.23.new",shape.newly_bound_paths.length,23);eq("protection.58",shape.expected_complete_count,58);
eq("protection.allunique",new Set(shape.original_fixed_files.concat(shape.newly_bound_paths).map(x=>x.path)).size,58);
eq("sourceAPI.peer.pin",H.pinText(F["compile_source/independent_source_API_review.json"].raw),pin(C.source_API));
} catch(e){out.push({id:"checker_exception",pass:false,error:e.message});}
return {schema:"p196.parity4595.current_metadata_checks.v1",scope:"Metadata and exact source-byte correspondence only; no subject function or mathematical predicate is invoked.",checks:out,successful:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass),subject_calls:0,source_API_checks_replayed:0};
};