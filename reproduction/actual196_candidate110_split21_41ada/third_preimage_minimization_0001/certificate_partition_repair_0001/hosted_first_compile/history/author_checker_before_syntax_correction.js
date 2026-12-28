function checkThirdPartitionCurrentSourceData(s,donor,inputs,parent,H){
 const f=s.files,c=s.config,o=s.objects,rows=[],J=p=>o[p]||JSON.parse(f[p].raw),stable=x=>JSON.stringify(x);
 const eq=(name,a,b)=>rows.push({name,pass:stable(a)===stable(b),actual:a,expected:b});
 const yes=(name,a)=>eq(name,!!a,true),pin=p=>f[p].pin,contains=(p,t)=>yes(p+" contains "+t,f[p].raw.includes(t));
 eq("source/operations exact pin",pin("compile_source/"+c.name+".lean.txt"),c.source);
 eq("peer/current source exact pin",pin("compile_source/independent_source_API_review.json"),c.source_API);
 eq("Root/current source exact pin",pin("reference/current_Root_source_API_review.json"),c.Root_source_API);
 const peer=JSON.parse(inputs.source_API.raw),root=JSON.parse(inputs.Root_source_API.raw);
 for(const [role,actual,expected]of[["peer",peer,c.source_API_selectors],["Root",root,c.Root_source_API_selectors]])for(const[k,v]of Object.entries(expected)){eq(role+"/selector/"+k,actual[k],v);eq(role+"/type/"+k,Array.isArray(actual[k])?"array":actual[k]===null?"null":typeof actual[k],Array.isArray(v)?"array":v===null?"null":typeof v);}
 eq("parent/commit",parent.commit,c.source_commit);eq("parent/prefix",parent.prefix,c.source_prefix);eq("parent/file count",parent.files.length,19);eq("parent/unique paths",new Set(parent.files.map(r=>r.path)).size,19);
 const p=J("plan.json"),contracts=J("acceptance_contracts.json"),req=J("requirements.json"),idx=J("checkout_payload_index.json"),trans=J("checkout_transport_contract.json"),exe=J("compile_source/harness/execution_inputs.json"),inv=J("compile_source/harness/import_inventory.json"),srcInv=J("reference/accepted_source_inventory.json"),accepted=J("accepted_imports.json");
 for(const[k,path]of Object.entries(s.digest_paths)){eq("plan/digest/"+k,p[k],pin(path).sha256);}
 for(const r of p.compile_source_files){const current=pin("compile_source/"+r.path);for(const k of ["bytes","sha256","git_blob"])eq("compile-source/"+r.path+"/"+k,r[k],current[k]);}
 eq("plan/source commit",p.compile_preparation_commit,c.source_commit);eq("plan/peer commit",p.source_api_review_commit,c.source_API_commit);eq("plan/Root commit",p.Root_source_API_commit,c.Root_source_API_commit);yes("plan/distinct source and peer commits",p.compile_preparation_commit!==p.source_api_review_commit);
 for(const[k,v]of Object.entries({source_bytes:c.source.bytes,source_sha256:c.source.sha256,source_git_blob:c.source.git_blob,parent_source_files:19,accepted_dependencies:13,target_closure:14,physical_import_paths:26,protected_paths:35,distinct_payloads:35,prospective_compile_protection_entries:36,prospective_official_protection_entries:58,checkout_payload_count:20,checkout_payload_bytes:c.checkout.bytes,checkout_maximum_payload_bytes:c.source.bytes,checkout_payload_tree:c.checkout.tree,endpoint_count:2,target_axiom_print_commands:2,source_certificate_blocks:31,source_progress_markers:32,current_source_attempts:0,old_target_attempts:1,prior_target_execution_known:true,prior_target_failure_claimed:true,execution_authorized:false,actual_object:null})))eq("plan/current/"+k,p[k],v);
 eq("plan/endpoints",p.endpoints,c.endpoints);eq("plan/fresh audit",p.fresh_imported_audit_query,"import "+c.module+"\n"+c.endpoints.map(x=>"#print axioms "+x+"\n").join(""));
 for(const[k,v]of Object.entries(s.resources))eq("plan/resource/"+k,p[k],v);
 eq("plan/compiler seconds",p.compiler_command[p.compiler_command.indexOf("--seconds")+1],"600");
 eq("plan/compiler stack",p.compiler_command[p.compiler_command.indexOf("--stack-kib")+1],"262144");
 eq("requirements/source commit",req.compile_preparation_commit,c.source_commit);
 eq("requirements/restoration rows",req.destinations.length,35);eq("requirements/contents",Object.keys(req.contents).length,35);
 eq("requirements/unique destinations",new Set(req.destinations.map(x=>x.path)).size,35);
 eq("requirements/byte total",req.required_bytes,req.destinations.reduce((n,x)=>n+x.bytes,0));
 eq("requirements/unique bytes",req.unique_bytes,Object.values(req.contents).reduce((n,x)=>n+x.bytes,0));
 for(const r of req.destinations){const x=req.contents[r.content_key];yes("requirements/content present "+r.path,!!x);if(x){eq("requirements/bytes "+r.path,x.bytes,r.bytes);eq("requirements/SHA "+r.path,x.sha256,r.sha256);}}
 const dest=req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes}));
 eq("execution/protection map",exe.protected_files,dest);eq("shape/original map",J("expected_official_protection_shape.json").original_fixed_files,dest);
 eq("shape/complete count",J("expected_official_protection_shape.json").expected_complete_count,58);
 eq("shape/new controls count",J("expected_official_protection_shape.json").newly_bound_paths.length,23);
 const paths=[...dest.map(x=>x.path),...J("expected_official_protection_shape.json").newly_bound_paths.map(x=>x.path)];eq("shape/no duplicate protections",new Set(paths).size,58);
 eq("current thirteen literal import rows",inv.modules,srcInv.modules);eq("inherited thirteen import rows",inv.modules,donor["compile_source/harness/import_inventory.json"].data.modules);
 eq("current accepted module count",inv.modules.length,13);eq("current accepted source protection count",accepted.protected_files.length,26);
 for(const row of inv.modules){for(const role of ["source","object"]){const a=accepted.protected_files.find(x=>x.path==="/workspace/scratch/41adaf5a294f/"+row[role]);yes("import/"+row.module+"/"+role+"/present",!!a);if(a){eq("import/"+row.module+"/"+role+"/bytes",a.bytes,row[role+"_bytes"]);eq("import/"+row.module+"/"+role+"/sha",a.sha256,row[role+"_sha256"]);}}}
 eq("checkout/count",idx.entries.length,20);eq("checkout/bytes",idx.entries.reduce((n,x)=>n+x.bytes,0),c.checkout.bytes);eq("checkout/max",Math.max(...idx.entries.map(x=>x.bytes)),1455537);
 for(const row of idx.entries){eq("checkout/part/"+row.sha256,pin("checkout_payloads/"+row.sha256),{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob});const content=req.contents[row.sha256];eq("checkout/locator/"+row.sha256,content.blob,row.git_blob);}
 eq("checkout/contract tree",trans.checkout.git_tree,c.checkout.tree);eq("checkout/contract total",trans.checkout.total_payload_bytes,c.checkout.bytes);eq("checkout/contract max",trans.checkout.maximum_payload_bytes,c.checkout.maximum);
 const treeBytes=[];for(const r of idx.entries){treeBytes.push(...H.utf8Bytes("100644 "+r.sha256+"\0"));for(let i=0;i<40;i+=2)treeBytes.push(parseInt(r.git_blob.slice(i,i+2),16));}eq("checkout/tree identity",H.sha1Bytes(H.utf8Bytes("tree "+treeBytes.length+"\0").concat(treeBytes)),c.checkout.tree);
 for(const d of s.derivations){let text=donor[d.path].raw;eq("derivative/"+d.path+"/donor",donor[d.path].pin,d.donor);for(let i=0;i<d.operations.length;i++){const e=d.operations[i];eq("derivative/"+d.path+"/"+i+"/before",H.pinText(text),e.before);eq("derivative/"+d.path+"/"+i+"/matches",text.split(e.from).length-1,e.count);const next=text.split(e.from).join(e.to);eq("derivative/"+d.path+"/"+i+"/after",H.pinText(next),e.after);let back=next;for(let j=e.result_offsets.length-1;j>=0;j--)back=back.slice(0,e.result_offsets[j])+e.from+back.slice(e.result_offsets[j]+e.to.length);eq("derivative/"+d.path+"/"+i+"/inverse",H.pinText(back),e.before);text=next;}eq("derivative/"+d.path+"/result",H.pinText(text),pin(d.path));yes("derivative/"+d.path+"/body exact",text===f[d.path].raw);}
 const guard="require_actual_dependencies.py";
 for(const str of ["source_review['source_commit']","root_review['peer_publication']['commit']","root_review['peer_review']['sha256']","root_review['accepted_dependencies']","source_review['pending_FULL_imports']","root_review['accepted_consumer']['progress_markers'] == 32","root_review['proposed_limits'] == source_review['proposed_limits']","source_review['axiom_policy']['policy_is_allowance_not_exact_prediction'] is True","root_review['old_actual_scope_permanently_closed'] is True"])contains(guard,str);
 for(const [key,value]of Object.entries(contracts.source_api.required_fields))eq("consumed peer selector/"+key,peer[key],value);
 for(const [key,value]of Object.entries(contracts.Root_source_api.required_fields))eq("consumed Root selector/"+key,root[key],value);
 for(const [p2,str]of [
 ["compile_source/harness/compile_new_module.py",'ap.add_argument("--seconds",type=int,default=600)'],
 ["restore_inputs.py","index['total_payload_bytes'] == "+c.checkout.bytes],
 ["restore_inputs.py","index['maximum_payload_bytes'] == "+c.source.bytes],
 ["run_first_compile.py","len(parent_inventory['files']) == 19"],
 ["run_first_compile.py","'target_axiom_print_commands': 2"],
 ["run_first_compile.py","STATE / 'compile_helper.log', 660,"],
 ["run_first_compile.py","STATE / 'official_wrapper.log', 720,"],
 ["official/replay_owned_module.py","TIMEOUTS={'official_kernel_replay':600,'imported_axiom_audit':60}"],
 ["official/run_same_object.py","ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}"],
 ["official/replay_owned_module.py","if 'sorryAx'in text or 'Lean.ofReduceBool'in text:raise RuntimeError('forbidden axiom')"],
 ["official/run_same_object.py","need(order == endpoints"],
 ["workflow.yml.draft","timeout-minutes: 75"],
 ["workflow.yml.draft","branches: ["+c.branch+"]"],
 ["workflow.yml.draft",c.package],["workflow.yml.draft",c.source_prefix],
 ["owned_decoder/decode_owned_original.js","function "+c.decoder_function+"(log)"],
 ["owned_decoder/decode_owned_original.js","original_proof_stage_status:'NOT_INFERRED',proof_acceptance:false"]
 ])contains(p2,str);
 for(const d of s.derivations)for(const value of ["1442482",donor["metadata/current_construction_config.json"].data.source.sha256,donor["metadata/current_construction_config.json"].data.runtime,donor["metadata/current_construction_config.json"].data.staging,"target_axiom_print_commands': 4"])eq("no stale operative literal/"+d.path+"/"+value,f[d.path].raw.includes(value),false);
 const ep=J("compile_source/harness/endpoint_plan.json");eq("endpoint plan/foundational allowance",ep.expected_axioms_policy,s.axiom_policy.allowed_axioms);eq("endpoint plan/no exact prediction",ep.exact_predicted_axiom_lists,null);eq("endpoint plan/no actual axiom list",ep.actual_axioms,null);
 for(const path of ["plan.json","original_intake_contract.json","owned_decoder/binding_contract.json","stdout_export_contract.json","compile_source/first_compile_contract.json"]){eq("diagnostics/partial policy/"+path,J(path).diagnostic_progress_policy,s.diagnostic_progress_policy);}
 const dec=f["owned_decoder/decode_owned_original.js"].raw,prod=f["print_retained_diagnostics.py"].raw;
 yes("decoder/compiler log opaque",!dec.includes("transitionMaskRow")&&!dec.includes("transitionMaskBlock")&&!dec.includes("#check"));
 yes("producer/compiler log opaque",!prod.includes("transitionMaskRow")&&!prod.includes("transitionMaskBlock")&&!prod.includes("#check"));
 eq("diagnostics/37 roles",J("owned_decoder/role_projection.json").roles?.length??J("owned_decoder/role_projection.json").role_count,37);
 for(const row of J("metadata/named_dispatch_fields.json").bindings){if(row.path!=="source_manifest.json")eq("dispatch/"+row.field,row.identity,pin(row.path));}
 eq("dispatch/27fields",J("metadata/named_dispatch_fields.json").bindings.length,27);
 for(const [k,v]of Object.entries(s.resources))eq("required/resource/"+k,s.required_operations_fields[k],v);
 eq("required/source",s.required_operations_fields.source_bytes,c.source.bytes);eq("required/parent",s.required_operations_fields.parent_source_files,19);eq("required/old target",s.required_operations_fields.old_target_attempts,1);eq("required/new target",s.required_operations_fields.current_source_attempts,0);
 eq("required/operations status",s.required_operations_fields.status,c.operations_status);eq("required/decoder status",s.required_decoder_fields.status,c.decoder_status);
 for(const [key,value]of [["partial_progress_preserved_as_raw",true],["all_progress_markers_required",false],["progress_marker_failure_localization_claimed",false],["axiom_allowance_is_not_exact_prediction",true]]){eq("required/operations/"+key,s.required_operations_fields[key],value);eq("required/decoder/"+key,s.required_decoder_fields[key],value);}
 return{schema:c.base_schema+"-current-source-data-checks-v1",status:rows.every(x=>x.pass)?"PASS_NEW_CURRENT_SOURCE_BINDINGS":"CURRENT_FINDING",checks:rows,total:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),subject_calls:0,old_validators_replayed:0,old_proof_calls:0};
}
return checkThirdPartitionCurrentSourceData;
