
eq("request/field_count",Object.keys(request.required_review_fields).length,106);
eq("decoder_request/field_count",Object.keys(decoderRequest.required_review_fields).length,49);
eq("source/Root_API",api.source,request.source);eq("source/unchanged",H.describe(load("rootPersistentSourceRaw")),api.source);
eq("source/Root_record_pin",H.describe(load("rootPersistentFile:reference/current_Root_source_API_review.jsonRaw")),pin("reference/current_Root_source_API_review.json"));
typed("source_API",peer,contract.source_api.required_fields);typed("Root_API",api,contract.Root_source_api.required_fields);
eq("source/generic_selector",plan.source_API_target_selector,"generic_donor");eq("source/peer_generic_source",peer.generic_donor.source,api.source);
eq("source/no_pending_imports",plan.mathematical_pending_imports,0);
eq("imports/count",inv.modules.length,13);eq("imports/unique",new Set(inv.modules.map(x=>x.module)).size,13);eq("imports/source_inventory",g("reference/accepted_source_inventory.json").modules,inv.modules);
const by=new Map(inv.modules.map(x=>[x.module,x])),reached=new Set(),todo=inv.direct_p196_imports.slice();
while(todo.length){const name=todo.pop();if(reached.has(name))continue;const r=by.get(name);eq("imports/closed/"+name,!!r,true);if(!r)continue;reached.add(name);todo.push(...r.direct_p196_imports);}
eq("imports/exact_closure",Array.from(reached).sort(),Array.from(by.keys()).sort());eq("imports/target_excluded",reached.has(plan.module),false);
eq("imports/accepted_count",g("accepted_imports.json").accepted_dependency_modules,13);
const protectedRows=req.destinations.map(x=>({path:x.path,sha256:x.sha256,bytes:x.bytes})),byDest=new Map(req.destinations.map(x=>[x.path,x]));
eq("requirements/destinations",req.destinations.length,35);eq("requirements/unique",byDest.size,35);eq("requirements/contents",Object.keys(req.contents).length,35);
eq("requirements/accepted",req.accepted_dependencies,13);eq("requirements/closure",req.target_closure,14);eq("requirements/protected_execution",inputs.protected_files,protectedRows);eq("requirements/protected_official",shape.original_fixed_files,protectedRows);
eq("requirements/required_bytes",req.destinations.reduce((n,x)=>n+x.bytes,0),req.required_bytes);eq("requirements/unique_bytes",Object.values(req.contents).reduce((n,x)=>n+x.bytes,0),req.unique_bytes);
for(const r of req.destinations){const x=req.contents[r.content_key];eq("requirements/content/"+r.path,!!x&&x.bytes===r.bytes&&x.sha256===r.sha256,true);}
for(const r of inv.modules)for(const role of ["source","object"]){const path="/workspace/scratch/41adaf5a294f/"+r[role],v=byDest.get(path);eq("imports/protected/"+r.module+"/"+role,v?{path:v.path,bytes:v.bytes,sha256:v.sha256}:null,{path,bytes:r[role+"_bytes"],sha256:r[role+"_sha256"]});}
for(const r of g("accepted_imports.json").protected_files){const v=byDest.get(r.path);eq("imports/accepted_exact/"+r.path,v?{path:v.path,bytes:v.bytes,sha256:v.sha256}:null,r);}
eq("requirements/new_object_absent",req.new_target_object_in_inputs,false);eq("protections/compile",plan.prospective_compile_protection_entries,36);eq("protections/official",shape.expected_complete_count,58);eq("protections/newly_bound",shape.newly_bound_paths.length,23);eq("protections/unique_total",new Set([...protectedRows,...shape.newly_bound_paths].map(x=>x.path)).size,58);
eq("checkout/count",idx.entries.length,20);eq("checkout/unique",new Set(idx.entries.map(x=>x.sha256)).size,20);eq("checkout/bytes",idx.entries.reduce((n,x)=>n+x.bytes,0),1245675);eq("checkout/max",Math.max(...idx.entries.map(x=>x.bytes)),800836);
for(const r of idx.entries)eq("checkout/manifest/"+r.sha256,pin("checkout_payloads/"+r.sha256),r);
eq("checkout/tree",idx.git_tree,"d542749f6456c9bd54eb41ec99847d4112806ec1");eq("checkout/network",g("checkout_transport_contract.json").network_fallback,false);eq("checkout/http",g("checkout_transport_contract.json").git_payload_HTTP_calls,0);
eq("endpoints/ordered",ep.endpoints.map(x=>x.qualified_name),api.public_endpoints.map(x=>api.namespace+"."+x));eq("endpoints/count",ep.endpoint_count,5);eq("endpoints/pending",ep.endpoints.every(x=>x.compiled===false&&x.official_audited===false),true);
eq("endpoints/fresh_query",plan.fresh_imported_audit_query,"import "+plan.module+"\n"+plan.endpoints.map(x=>"#print axioms "+x+"\n").join(""));
eq("resources",[plan.first_timeout_seconds,plan.same_object_kernel_timeout_seconds,plan.fresh_imported_axiom_audit_timeout_seconds,plan.address_space_limit_bytes,plan.lean_threads,plan.stack_kib,plan.warning_as_error],[120,120,60,8589934592,1,262144,true]);
eq("resources/planned_calls",[plan.planned_new_target_compiles,plan.planned_same_object_kernel_replays,plan.planned_fresh_imported_axiom_audits,plan.old_import_compiles,plan.old_proof_replays],[1,1,1,0,0]);
