function checkLengthFiveCurrent(state, context, H) {
 const f=state.files,o=state.objects,c=state.config,rows=[];
 const equal=(a,b)=>{if(a===b)return true;if(a===null||b===null||typeof a!==typeof b)return false;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((v,i)=>equal(v,b[i]));if(typeof a==="object"){const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();return equal(ak,bk)&&ak.every(k=>equal(a[k],b[k]));}return false;};
 const check=(label,actual,expected=true)=>rows.push({id:"L5CURRENT-"+String(rows.length+1).padStart(4,"0"),label,status:equal(actual,expected)?"PASS":"FAIL",actual,expected});
 const has=(p,fragment,label)=>check(label||p+" literal "+fragment,f[p].raw.includes(fragment));
 const P=o["plan.json"],R=o["requirements.json"],I=o["compile_source/harness/import_inventory.json"],A=o["accepted_imports.json"],S=o["reference/accepted_source_inventory.json"],E=o["compile_source/harness/execution_inputs.json"],B=o["dependency_binding.json"],C=o["acceptance_contracts.json"],F=context.full.data,EP=o["compile_source/harness/endpoint_plan.json"],ST=o["source_only_boundary.json"];
 try {
 check("current target source",f["compile_source/"+c.name+".lean.txt"].pin,c.source);
 check("current accepted source API",f["compile_source/independent_source_API_review.json"].pin,c.source_API);
 check("current Root API",f["reference/current_Root_source_API_review.json"].pin,c.Root_source_API);
 check("actual source API records distinct",c.source_API.git_blob!==c.Root_source_API.git_blob);
 check("actual Root FULL immutable raw",f["reference/generic_length_Root_FULL.json"].pin,context.full.pin);
 check("actual Root FULL current schema",F.schema,"p196.root.generic_length_modulo_memory0001.repair1.FULL_acceptance.v1");
 check("actual Root FULL current status",F.status,"ACCEPTED_FULL_ORIGINAL_STRICT_COMPILE_SAME_OBJECT_KERNEL_AND_FRESH_AXIOM_AUDIT");
 check("actual Root FULL flag",F.full_kernel_acceptance,true);
 const FS={bytes:F.source_bytes,sha256:F.source_sha256,git_blob:F.source_git_blob},FO={bytes:F.object_bytes,sha256:F.object_sha256,git_blob:F.object_git_blob};
 check("repaired source installed",f["reference/generic_length_source.lean"].pin,FS);
 check("saved actual dependency object alias",f["reference/generic_length_object.olean"].pin,FO);
 check("genuine dependency actual tuple",c.generic_length_FULL.actual,F.actual);
 check("genuine dependency source count",F.accepted_imports,13);check("genuine dependency closure",F.total_closure,14);
 check("genuine closed dependency original",F.original_requests,1);check("genuine closed dependency decoder",F.decoder_invocations,1);check("genuine dependency archive",F.archive_requests,0);check("closed immutable scopes",F.original_and_decoder_permanently_closed,true);
 check("genuine dependency new target compile",F.new_target_compilations,1);check("genuine dependency kernel",F.same_object_kernel_replays,1);check("genuine dependency fresh invocation",F.fresh_imported_axiom_audits,1);check("genuine dependency endpoint count",F.endpoint_count,5);
 check("complete FULL schema selector field set",Object.keys(C.additional_FULL_dependencies[0].required_fields).sort(),Object.keys(F).sort());
 for(const [key,value] of Object.entries(F))check("current FULL exact typed field "+key,C.additional_FULL_dependencies[0].required_fields[key],value);
 for(const [role,key,source] of [["source_api","independent_source_API",context.peer.data],["Root_source_api","Root_source_API",context.root.data]])for(const[k,v]of Object.entries(C[role].required_fields))check("current "+role+" selector "+k,source[k],v);
 check("historical API pending preserved",context.root.data.pending_imports,1);check("current operations dependency resolved",P.pending_full_dependencies,0);
 check("all target actual values remain null",Object.values(c.actual).every(v=>v===null));
 check("exact source direct import",f["compile_source/"+c.name+".lean.txt"].raw.match(/^import\s+(P196\.[^\s]+)$/gm),["import "+c.direct_import]);
 check("inventory direct import",I.direct_p196_imports,[c.direct_import]);check("source inventory direct import",S.direct_p196_imports,[c.direct_import]);
 check("current source inventory count",S.modules.length,14);check("current harness inventory count",I.modules.length,14);
 check("matching two inventory rows",I.modules,S.modules);
 const prior=context.donorInventory.modules, priorBy=Object.fromEntries(prior.map(x=>[x.module,x]));
 for(const row of S.modules){if(row.module!==c.direct_import)check("unchanged accepted pair "+row.module,row,priorBy[row.module]);
 check("accepted FULL closure member "+row.module,F.complete_closure[row.module],{source:row.source_sha256,object:row.object_sha256});
 for(const role of ["source","object"]){const path="/workspace/scratch/41adaf5a294f/"+row[role],item={path,sha256:row[role+"_sha256"],bytes:row[role+"_bytes"]};
 check("pair accepted receipt "+row.module+" "+role,A.protected_files.find(x=>x.path===path),item);
 const d=R.destinations.find(x=>x.path===path);check("pair destination "+row.module+" "+role,d?{path:d.path,sha256:d.sha256,bytes:d.bytes}:null,item);
 check("pair content "+row.module+" "+role,d?{sha256:R.contents[d.content_key]?.sha256,bytes:R.contents[d.content_key]?.bytes}:null,{sha256:item.sha256,bytes:item.bytes});
 }}
 const by=Object.fromEntries(S.modules.map(x=>[x.module,x])),seen=new Set(),todo=[c.direct_import];
 while(todo.length){const name=todo.pop();if(seen.has(name))continue;if(!by[name]){check("closed import edge "+name,false);continue;}seen.add(name);todo.push(...by[name].direct_p196_imports);}
 check("exact current graph closure",Array.from(seen).sort(),Object.keys(by).sort());
 check("physical accepted source/object paths",A.protected_files.length,28);
 const vals=[["accepted_dependencies",14],["target_closure",15],["required_paths",38],["distinct_payloads",38]];
 for(const[k,v]of vals)check("requirements "+k,R[k],v);
 check("strict current requirements status",R.status,"BOUND_EXACT_ACCEPTED_CORE_AND_GENERIC_LENGTH_FULL_INPUTS");
 check("current source API pending flag",R.source_api_review_pending,false);check("current direct FULL pending flag",R.direct_full_acceptance_pending,false);
 check("restoration exact destination cardinality",R.destinations.length,38);check("restoration unique destination cardinality",new Set(R.destinations.map(x=>x.path)).size,38);check("content map cardinality",Object.keys(R.contents).length,38);
 check("current protected execution shape",E.protected_files,R.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes})));
 check("current runtime tool contract",R.runtime,P.runtime);
 for(const row of R.destinations){const b=R.contents[row.content_key];check("content digest binding "+row.path,b?.sha256,row.content_key);check("content size binding "+row.path,b?.bytes,row.bytes);check("allowed content locator "+row.path,["git_blob","artifact_member","runtime_manifest_field"].includes(b?.kind));if(b?.kind==="git_blob"){const alias=f["checkout_payloads/"+b.sha256];check("immutable checkout alias "+row.path,alias?.pin,{bytes:b.bytes,sha256:b.sha256,git_blob:b.blob});}}
 const index=o["checkout_payload_index.json"],git=Object.values(R.contents).filter(x=>x.kind==="git_blob").map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
 check("all current checkout entries",index.entries,git);check("checkout count",git.length,23);check("checkout sum",git.reduce((n,x)=>n+x.bytes,0),1388689);check("checkout max",Math.max(...git.map(x=>x.bytes)),800836);
 const tb=[];for(const r of git){tb.push(...H.utf8Bytes("100644 "+r.sha256+"\0"));for(let i=0;i<40;i+=2)tb.push(parseInt(r.git_blob.slice(i,i+2),16));}
 check("actual checkout tree",H.sha1Bytes([...H.utf8Bytes("tree "+tb.length+"\0"),...tb]),P.checkout_payload_tree);
 check("checkout requirements source",index.requirements_sha256,f["requirements.json"].pin.sha256);
 check("checkout descriptor occurrence definition",o["checkout_transport_contract.json"].current_records.payloads_definition,"Distinct content bodies keyed by SHA256");
 const shape=o["expected_official_protection_shape.json"];check("official original shape",shape.original_fixed_files,E.protected_files);check("original protection paths",shape.original_fixed_paths,E.protected_files.map(x=>x.path));check("official additional paths",shape.newly_bound_paths.length,23);check("total official protections",shape.expected_complete_count,61);check("all distinct official paths",new Set([...shape.original_fixed_paths,...shape.newly_bound_paths.map(x=>x.path)]).size,61);
 const parent=o["history/parent_source_inventory.json"];check("exact parent commit key",parent.commit,c.source_commit);check("exact parent prefix",parent.prefix,c.source_prefix);check("six source parent files",parent.files.length,6);check("parent inventory digest",P.parent_source_inventory_sha256,f["history/parent_source_inventory.json"].pin.sha256);
 for(const row of parent.files)check("exact source parent row "+row.path,row,context.parent.data.files.find(x=>x.path===row.path));
 for(const p of ["download_bootstrap_artifacts.py","restore_runtime_portable.py"])check("both bootstrap aliases "+p,f[p].pin,f["helpers/"+p].pin);
 const workflow=f["workflow.yml.draft"].raw,sparse=workflow.split("sparse-checkout: |")[1].split("\n      -")[0];check("sparse exact current source prefix",sparse.split("\n").some(x=>x.trim()===c.source_prefix));check("sparse exact package",sparse.split("\n").some(x=>x.trim()===c.package));
 has("run_first_compile.py","parent_inventory['commit'] == plan['compile_preparation_commit']","consumed parent commit key");
 has("run_first_compile.py","len(parent_inventory['files']) == 6","consumed parent file count");
 has("run_first_compile.py",'["'+c.direct_import+'"]',"operative direct-import literal");
 has("compile_source/harness/compile_new_module.py",'if sha(rp)!="'+f["accepted_imports.json"].pin.sha256+'"',"operative current accepted receipt SHA");
 has("compile_source/harness/compile_new_module.py",'if len(rows)!=28 or len({row["path"] for row in rows})!=28',"operative28 import paths");
 has("compile_source/harness/compile_new_module.py",'if sha(extra_path)!="'+f["compile_source/harness/execution_inputs.json"].pin.sha256+'"',"operative current execution-input SHA");
 has("compile_source/harness/compile_new_module.py",'if len(rows)!=38 or len({row["path"] for row in rows})!=38',"operative38 original protections");
 has("restore_inputs.py","requirements['status'] == '"+R.status+"'","restorer exact status consumer");
 has("restore_inputs.py","requirements['source_api_review_pending'] is False","restorer pending flag strict");
 has("restore_inputs.py","len(contents) == int('38')","restorer content cardinality");
 has("restore_inputs.py","REQUIREMENTS_SHA = '"+f["requirements.json"].pin.sha256+"'","restorer actual requirements digest");
 has("restore_inputs.py","CHECKOUT_INDEX_SHA = '"+f["checkout_payload_index.json"].pin.sha256+"'","restorer actual checkout digest");
 has("restore_inputs.py","CHECKOUT_TREE = '"+P.checkout_payload_tree+"'","restorer actual checkout tree");
 has("install_new_source.py","contract['status']=='"+o["compile_source/first_compile_contract.json"].status+"'","installer contract status");
 has("install_new_source.py","hexdigest()=='"+f["compile_source/first_compile_contract.json"].pin.sha256+"'","installer exact contract digest");
 has("install_new_source.py","contract['source_boundary_commit']=='"+c.source_commit+"'","installer exact current source commit");
 for(const[field,path]of Object.entries(state.digest_paths))check("plan current digest "+field,P[field],f[path].pin.sha256);
 check("current plan source/API commit",P.source_api_review_commit,c.source_API_commit);check("current plan Root source/API commit",P.Root_source_API_commit,c.Root_source_API_commit);
 has("run_first_compile.py","PLAN_SHA = '"+f["plan.json"].pin.sha256+"'","operative current plan digest");
 const schemaChecks=[["restore_inputs.py","index['schema'] == '"+index.schema+"'"],["run_first_compile.py","plan['status'] == '"+P.status+"'"],["require_actual_dependencies.py","binding['schema'] == '"+B.schema+"'"],["require_actual_dependencies.py","binding['status'] == '"+B.status+"'"],["require_actual_dependencies.py","contracts['schema'] == '"+C.schema+"'"],["require_actual_dependencies.py","source_inventory['schema'] == '"+S.schema+"'"],["require_actual_dependencies.py","full['schema'] == '"+F.schema+"'"],["require_actual_dependencies.py","full['status'] == '"+F.status+"'"],["compile_source/harness/compile_new_module.py",'data["schema"]!="'+A.schema+'"'],["compile_source/harness/compile_new_module.py",'data["status"]!="'+A.status+'"'],["compile_source/harness/compile_new_module.py",'extra["status"]!="'+E.status+'"']];
 for(const[p,fragment]of schemaChecks)has(p,fragment,"consumed current discriminator "+fragment);
 for(const [k,v] of [["accepted_dependencies",14],["required_dependencies",14],["target_closure",15],["physical_import_paths",28],["protected_paths",38],["distinct_payloads",38],["prospective_compile_protection_entries",39],["prospective_official_protection_entries",61],["endpoint_count",6],["parent_source_files",6],["planned_fresh_endpoint_count",6],["planned_new_target_compiles",1],["planned_same_object_kernel_replays",1],["planned_fresh_imported_axiom_audits",1],["first_timeout_seconds",60],["official_timeout_per_step",60],["address_space_limit_bytes",8589934592],["lean_threads",1],["stack_kib",262144],["warning_as_error",true],["pending_full_dependencies",0],["source_api_review_pending",false],["direct_full_acceptance_pending",false]])check("operative plan "+k,P[k],v);
 check("target endpoint order",P.endpoints,c.endpoints);check("target endpoint plan order",EP.endpoints.map(x=>x.qualified_name),c.endpoints);check("uncompiled endpoint flags",EP.endpoints.every(x=>x.compiled===false&&x.official_audited===false));check("fresh six endpoint query",P.fresh_imported_audit_query,"import "+c.module+"\n"+c.endpoints.map(x=>"#print axioms "+x).join("\n")+"\n");
 has("official/run_same_object.py","fresh_endpoint_audits=6","invocation exact six endpoint receipt");has("official/run_same_object.py","'fresh_endpoint_audits': 6","official report exact six endpoints");has("run_first_compile.py","official['fresh_endpoint_audits'] == 6","coordinator six endpoint gate");has("official/run_same_object.py","len(before) == int('61')","official operative61 protections");
 const named=o["metadata/named_dispatch_fields.json"];check("dispatch cardinality",named.bindings.length,27);check("dispatch identity distinct",new Set(named.bindings.map(x=>x.field)).size,27);
 for(const row of named.bindings){if(row.path==="source_manifest.json"){check("manifest runtime self-hash exclusion",row.identity,null);continue;}check("current named dispatch pin "+row.field,row.identity,f[row.path].pin);has("run_first_compile.py","'"+row.field+"': "+row.expression,"actual dispatch expression "+row.field);}
 check("dispatch contract aliases",o["activation_dispatch_contract.json"].bindings,named.bindings);
 const d=o["owned_decoder/binding_contract.json"],rp=o["owned_decoder/role_projection.json"],stdout=o["stdout_export_contract.json"],intake=o["original_intake_contract.json"];
 for(const [k,v]of [["maximum_file_bytes",4194304],["maximum_total_bytes",16777216],["chunk_bytes",3072],["maximum_original_utf8_bytes",67108864],["role_count",37]]){check("decoder limit "+k,d[k],v);check("stdout limit "+k,stdout[k],v);check("intake limit "+k,intake[k],v);}
 check("decoder current source pin",d.decoder.sha256,f["owned_decoder/decode_owned_original.js"].pin.sha256);check("decoder current producer pin",d.producer.sha256,f["print_retained_diagnostics.py"].pin.sha256);check("decoder actual workspace unbound",d.actual_provider_workspace,null);
 check("decoder current protocol",d.protocol,c.protocol);check("producer/decoder role projection count",rp.roles.length,37);check("producer/decoder unique roles",new Set(rp.roles.map(x=>x.role)).size,37);
 for(const r of rp.roles){check("literal decoder expression "+r.role,f["owned_decoder/decode_owned_original.js"].raw.includes(r.javascript_expression));check("literal producer expression "+r.role,f["print_retained_diagnostics.py"].raw.includes(r.python_expression));}
 check("decoder source unchanged from strict checkpoint",f["owned_decoder/decode_owned_original.js"].pin,context.templates.templates["owned_decoder/decode_owned_original.js"].pin);
 check("producer source unchanged from strict checkpoint",f["print_retained_diagnostics.py"].pin,context.templates.templates["print_retained_diagnostics.py"].pin);
 check("original intake request budget",intake.original_log_request_budget,1);check("original intake decoder budget",intake.decoder_invocation_budget,1);check("original intake archive budget",intake.archive_read_budget,0);check("two bounded headers",intake.bounded_predecoder_metadata_gate.maximum_headers,2);check("8192 bytes each",intake.bounded_predecoder_metadata_gate.maximum_header_bytes_each,8192);check("whole custody precedes header parse",intake.bounded_predecoder_metadata_gate.whole_original_UTF8_bytes_SHA256_Git_before_headers,true);
 check("current exact source theorem count",c.endpoint_count,6);
 for(const[k,v]of Object.entries(state.required_operations_fields)){if(k in P&&k!=="status"&&k!=="source_manifest_sha256")check("operations required field agrees plan "+k,v,P[k]);}
 check("target remains uncompiled",ST.source_status,"UNCOMPILED");check("target activation not authorized",ST.execution_authorized,false);
 for(const k of ["compiler_calls","kernel_calls","original_requests","decoder_invocations","old_import_recompiles","old_accepted_proof_replays"])check("current zero subject scope "+k,ST[k],0);
 check("all final executable placeholders resolved",state.binding_derivations.every(r=>!/__LENGTHFIVE_[A-Z_0-9]+__|BEGIN_UNBOUND_GENERIC_LENGTH_FULL_GUARD/.test(f[r.path].raw)));
 check("unmodified old Core pair count",prior.length,13);
 } catch(error){rows.push({id:"L5CURRENT-"+String(rows.length+1).padStart(4,"0"),label:"reviewer exception retained",status:"FAIL",error_class:error.name,message:error.message});}
 return {schema:"p196.lengthfive398.current_bound_data_comparisons.v1",status:rows.every(r=>r.status==="PASS")?"PASS":"BLOCKED_REVIEW_REQUIRED",rows,passed:rows.filter(r=>r.status==="PASS").length,failed:rows.filter(r=>r.status==="FAIL").length,source_program_calls:0,old_checks_replayed:0};
}
return checkLengthFiveCurrent;