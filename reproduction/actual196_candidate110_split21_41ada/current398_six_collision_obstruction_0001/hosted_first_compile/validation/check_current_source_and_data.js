return (function checkCurrentSixCollision(s, H, donorInputs, parentInputs, rootAPI, sourceRaw, treeHelper) {
  const rows=[], errors=[];
  const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
  const same=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
  const compact=x=>{const t=JSON.stringify(x);return t&&t.length>1800?{json_bytes:H.utf8Bytes(t).length,sha256:H.pinText(t).sha256}:x===undefined?{missing:true}:x;};
  const eq=(id,a,b)=>rows.push({id,status:same(a,b)?"PASS":"FAIL",observed:compact(a),expected:compact(b)});
  const ok=(id,b,detail)=>rows.push({id,status:b?"PASS":"FAIL",observed:!!b,expected:true,...(detail?{detail}: {})});
  const group=(id,f)=>{try{f();}catch(e){errors.push({group:id,error:String(e)});rows.push({id:id+".selector_exception",status:"FAIL",observed:String(e),expected:"Completed data-only selector"});}};
  const f=s.files,o=s.objects,c=s.config,p=o["plan.json"],req=o["requirements.json"],inv=o["compile_source/harness/import_inventory.json"],si=o["reference/accepted_source_inventory.json"],ac=o["accepted_imports.json"],ex=o["compile_source/harness/execution_inputs.json"],contracts=o["acceptance_contracts.json"],binding=o["dependency_binding.json"],shape=o["expected_official_protection_shape.json"],index=o["checkout_payload_index.json"],transport=o["checkout_transport_contract.json"],par=o["history/parent_source_inventory.json"],dc=o["owned_decoder/binding_contract.json"],rp=o["owned_decoder/role_projection.json"],st=o["stdout_export_contract.json"],intake=o["original_intake_contract.json"];
  const code=x=>f[x].raw,contains=(path,id,fragment)=>ok(id,code(path).includes(fragment),{path,fragment});
  const canonPath=r=>"/workspace/scratch/41adaf5a294f/"+r;
  group("current_identity",()=>{
    for(const [path,x]of Object.entries(f)) if(typeof x.raw==="string") eq("raw."+path,H.pinText(x.raw),x.pin);
    for(const [path,x]of Object.entries(o))eq("parsed."+path,JSON.parse(f[path].raw),x);
    eq("target.source_exact",f["compile_source/"+c.name+".lean.txt"].raw,sourceRaw);
    eq("target.source_pin",H.pinText(sourceRaw),c.source);
    eq("target.direct_import",[...sourceRaw.matchAll(/^import (P196\.[^\s]+)\s*$/gm)].map(m=>m[1]),[c.direct_import]);
    const prints=[...sourceRaw.matchAll(/^#print axioms (.+)\s*$/gm)].map(m=>m[1].trim());
    eq("target.existing_print_order",prints,c.endpoints);
    eq("target.API_pin",H.pinText(rootAPI.raw),c.source_API);
    eq("target.API_dual_alias",f["compile_source/independent_source_API_review.json"].raw,f["reference/current_Root_source_API_review.json"].raw);
    eq("target.API_fields",Object.keys(c.source_API_required_fields).length,48);
    for(const [k,v]of Object.entries(c.source_API_required_fields))eq("target.API."+k,rootAPI.data[k],v);
    eq("target.current_pending",c.pending_FULL_dependencies,0);
    eq("target.historical_pending",rootAPI.data.pending_imports,2);
    eq("target.inherited_source_attempts",p.current_source_attempts,0);
  });
  group("dependency_data",()=>{
    eq("imports.count",inv.modules.length,15);eq("imports.unique",new Set(inv.modules.map(x=>x.module)).size,15);
    eq("imports.source_rows",si.modules,inv.modules);
    eq("imports.direct",inv.direct_p196_imports,[c.direct_import]);
    eq("imports.no_aliases",inv.source_path_aliases,[]);
    eq("imports.required",inv.required_dependency_modules,15);
    eq("imports.accepted",inv.accepted_dependency_modules,15);
    eq("imports.pending",inv.pending_full_dependency_modules,0);
    eq("imports.closure",inv.prospective_total_module_closure,16);
    const old=donorInputs["reference/accepted_source_inventory.json"].data;
    for(const r of old.modules)eq("imports.retained."+r.module,inv.modules.find(z=>z.module===r.module),r);
    const by=Object.fromEntries(inv.modules.map(x=>[x.module,x])),seen=new Set(),todo=[c.direct_import];
    while(todo.length){const n=todo.pop();if(seen.has(n))continue;ok("imports.graph_known."+n,!!by[n]);if(!by[n])continue;seen.add(n);todo.push(...by[n].direct_p196_imports);}
    eq("imports.graph_all",Array.from(seen).sort(),Object.keys(by).sort());ok("imports.target_absent",!by[c.module]);
    const pairs=[];
    for(const r of inv.modules)for(const role of["source","object"]){
      const path=canonPath(r[role]),row={path,sha256:r[role+"_sha256"],bytes:r[role+"_bytes"]};pairs.push(row);
      eq("pair.receipt."+r.module+"."+role,ac.protected_files.find(z=>z.path===path),row);
      const d=req.destinations.find(z=>z.path===path);eq("pair.restoration."+r.module+"."+role,d&&{path:d.path,sha256:d.sha256,bytes:d.bytes},row);
    }
    eq("pairs.count",pairs.length,30);eq("pairs.receipt_exact",ac.protected_files,pairs);
    eq("pairs.receipt_counts",[ac.accepted_dependency_modules,ac.target_closure_modules],[15,16]);
    eq("pairs.inventory_hash",ac.source_inventory_sha256,f["reference/accepted_source_inventory.json"].pin.sha256);
    eq("FULL.number",contracts.additional_FULL_dependencies.length,2);
    for(let i=0;i<2;i++){
      const e=[c.generic_length_FULL,c.length_five_FULL][i],ct=contracts.additional_FULL_dependencies[i],b=binding.additional_FULL_dependencies[i],fr=f["reference/"+e.alias+"_Root_FULL.json"],full=JSON.parse(fr.raw);
      eq("FULL."+e.alias+".whole_pin",H.pinText(fr.raw),e.record);
      eq("FULL."+e.alias+".field_set",Object.keys(full).sort(),Object.keys(ct.required_fields).sort());
      for(const[k,v]of Object.entries(ct.required_fields))eq("FULL."+e.alias+".selector."+k,full[k],v);
      eq("FULL."+e.alias+".contract_commit",ct.accepted_commit,e.commit);
      eq("FULL."+e.alias+".bound_commit",b.commit,e.commit);
      eq("FULL."+e.alias+".plan_commit",p[e.alias+"_Root_FULL_commit"],e.commit);
      eq("FULL."+e.alias+".plan_pin",p[e.alias+"_Root_FULL_sha256"],fr.pin.sha256);
      eq("FULL."+e.alias+".source",{bytes:full.source_bytes,sha256:full.source_sha256,git_blob:full.source_git_blob},e.source);
      eq("FULL."+e.alias+".object",{bytes:full.object_bytes,sha256:full.object_sha256,git_blob:full.object_git_blob},e.object);
      eq("FULL."+e.alias+".actual",full.actual,e.actual);
      eq("FULL."+e.alias+".counts",[full.accepted_imports,full.total_closure,full.physical_import_paths,full.compile_protection_entries,full.official_protection_entries,full.endpoint_count],[e.accepted_imports,e.total_closure,e.physical_import_paths,e.compile_protections,e.official_protections,e.endpoint_count]);
      eq("FULL."+e.alias+".closed",[full.original_requests,full.decoder_invocations,full.archive_requests,full.original_and_decoder_permanently_closed],[1,1,0,true]);
      const subset=new Set(),queue=[e.module];while(queue.length){const n=queue.pop();if(subset.has(n))continue;subset.add(n);queue.push(...by[n].direct_p196_imports);}
      eq("FULL."+e.alias+".closure_names",Object.keys(full.complete_closure).sort(),Array.from(subset).sort());
      for(const n of subset)eq("FULL."+e.alias+".closure_pair."+n,full.complete_closure[n],{source:by[n].source_sha256,object:by[n].object_sha256});
      eq("FULL."+e.alias+".accepted_row",ct.accepted_module_row,by[e.module]);
    }
    eq("restore.status",req.status,c.requirements_status);
    eq("restore.pending",[req.source_api_review_pending,req.direct_full_acceptance_pending],[false,false]);
    eq("restore.counts",[req.required_paths,req.destinations.length,new Set(req.destinations.map(x=>x.path)).size,req.distinct_payloads,Object.keys(req.contents).length],[41,41,41,40,40]);
    for(const r of req.destinations){
      const q=req.contents[r.content_key];eq("restore.content."+r.path,q&&{sha256:q.sha256,bytes:q.bytes},{sha256:r.sha256,bytes:r.bytes});
      eq("restore.content_key."+r.path,r.content_key,r.sha256);
      ok("restore.locator_kind."+r.path,["git_blob","artifact_member","runtime_manifest_field"].includes(q?.kind));
      eq("restore.compile_protection."+r.path,ex.protected_files.find(z=>z.path===r.path),{path:r.path,sha256:r.sha256,bytes:r.bytes});
    }
    eq("restore.required_bytes",req.required_bytes,req.destinations.reduce((a,r)=>a+r.bytes,0));
    eq("restore.unique_bytes",req.unique_bytes,Object.values(req.contents).reduce((a,r)=>a+r.bytes,0));
    eq("compile.protection_count",[ex.protected_files.length,new Set(ex.protected_files.map(x=>x.path)).size],[41,41]);
    eq("compile.protection_requirements_hash",ex.requirements_sha256,f["requirements.json"].pin.sha256);
    eq("compile.protection_inventory_hash",ex.import_inventory_sha256,f["compile_source/harness/import_inventory.json"].pin.sha256);
    eq("compile.target_source",[ex.source_sha256,ex.source_bytes],[c.source.sha256,c.source.bytes]);
    ok("compile.no_target_object_input",!req.destinations.some(x=>x.path.endsWith(c.name+".olean")));
    eq("official.fixed_shape",shape.original_fixed_files,ex.protected_files);
    eq("official.new_count",shape.newly_bound_paths.length,23);
    eq("official.counts",[shape.original_fixed_count,shape.newly_bound_count,shape.expected_complete_count],[41,23,64]);
    eq("official.unique_union",new Set([...shape.original_fixed_files,...shape.newly_bound_paths].map(x=>x.path)).size,64);
    for(const r of shape.newly_bound_paths)eq("official.future_identity."+r.path,[r.sha256,r.bytes],[null,null]);
    eq("checkout.count",[index.entries.length,index.entry_count,transport.checkout.unique_payloads],[25,25,25]);
    for(const r of index.entries){const q=req.contents[r.sha256];eq("checkout.locator."+r.sha256,{sha256:q.sha256,git_blob:q.blob,bytes:q.bytes},r);eq("checkout.alias."+r.sha256,f["checkout_payloads/"+r.sha256].pin,{sha256:r.sha256,git_blob:r.git_blob,bytes:r.bytes});}
    eq("checkout.bytes",index.entries.reduce((a,r)=>a+r.bytes,0),1681145);
    eq("checkout.max",Math.max(...index.entries.map(r=>r.bytes)),800836);
    eq("checkout.tree",treeHelper(Object.fromEntries(index.entries.map(r=>[r.sha256,{pin:r}])),H).root,index.git_tree);
    eq("checkout.plan_tree",p.checkout_payload_tree,index.git_tree);
    eq("checkout.transport_tree",transport.checkout.git_tree,index.git_tree);
    eq("checkout.descriptive_counts",transport.current_records,{paths:41,payloads:40,payloads_definition:"Distinct content bodies keyed by SHA256; two source/API destination paths alias one exact Root record.",prospective_compile_protection_entries:42,prospective_official_protection_entries:64});
    eq("restore.runtime",req.runtime,p.runtime);
    eq("restore.only_declared_artifacts",req.artifacts.map(x=>x.artifact_id),[17786433755,17789011542]);
  });
  group("parent_and_plan",()=>{
    eq("parent.commit",par.commit,c.source_commit);eq("parent.source_commit",par.source_commit,c.source_commit);eq("parent.prefix",par.prefix,c.source_prefix);eq("parent.count",par.files.length,31);
    for(const r of par.files)eq("parent.pin."+r.path,parentInputs[r.path].pin,{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob});
    eq("parent.inventory_pin",p.parent_source_inventory_sha256,f["history/parent_source_inventory.json"].pin.sha256);
    contains("run_first_compile.py","parent.commit_consumer","parent_inventory['commit'] == plan['compile_preparation_commit']");
    contains("run_first_compile.py","parent.prefix_consumer","parent_inventory['prefix'] == plan['parent_source_prefix'] and len(parent_inventory['files']) == 31");
    contains("workflow.yml.draft","parent.sparse_checkout",c.source_prefix);
    contains("workflow.yml.draft","package.sparse_checkout",c.package);
    for(const name of["download_bootstrap_artifacts.py","restore_runtime_portable.py"])eq("bootstrap.alias."+name,f[name].pin,f["helpers/"+name].pin);
    for(const[k,path]of Object.entries(s.digest_paths))eq("plan.digest."+k,p[k],f[path].pin.sha256);
    for(const r of p.compile_source_files)eq("plan.compile_source."+r.path,{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob},f["compile_source/"+r.path].pin);
    eq("plan.source",[p.source_sha256,p.source_bytes,p.source_git_blob],[c.source.sha256,c.source.bytes,c.source.git_blob]);
    eq("plan.counts",[p.accepted_dependencies,p.target_closure,p.physical_import_paths,p.protected_paths,p.distinct_payloads,p.prospective_compile_protection_entries,p.prospective_official_protection_entries,p.endpoint_count],[15,16,30,41,40,42,64,3]);
    eq("plan.future_tuple",[p.actual_source_commit,p.actual_run_id,p.actual_job_id,p.actual_object,p.actual_compile_receipt,p.actual_kernel_receipt,p.actual_axiom_receipt],[null,null,null,null,null,null,null]);
    eq("plan.no_execution",[p.compiler_calls,p.checker_calls,p.decoder_calls,p.original_requests,p.workflow_activations,p.ref_mutations],[0,0,0,0,0,0]);
    eq("plan.query",p.fresh_imported_audit_query,"import "+c.module+"\n"+c.endpoints.map(e=>"#print axioms "+e+"\n").join(""));
    eq("plan.endpoints",p.endpoints,c.endpoints);
    eq("plan.limits",[p.first_timeout_seconds,p.kernel_timeout_seconds,p.fresh_axiom_timeout_seconds,p.official_timeout_per_step,p.scheduled_proof_stage_budget_seconds,p.address_space_limit_bytes,p.lean_threads,p.stack_kib,p.warning_as_error],[120,120,60,120,300,8589934592,1,262144,true]);
    const nd=o["metadata/named_dispatch_fields.json"];eq("dispatch.count",nd.fields.length,27);
    for(const r of nd.fields){if(r.path==="source_manifest.json"){eq("dispatch.manifest_runtime_bound",r.identity,null);ok("dispatch.manifest_rule",/RUNTIME|SELF|EXCLUDED/.test(r.binding));}else eq("dispatch.current."+r.field,r.identity,f[r.path].pin);}
  });
  group("current_source_consumers",()=>{
    const specs=[
      ["restore_inputs.py","restorer.status",`requirements['status'] == '${c.requirements_status}'`],
      ["restore_inputs.py","restorer.no_pending","requirements['source_api_review_pending'] is False"],
      ["restore_inputs.py","restorer.counts","int('41') and len(contents) == int('40')"],
      ["restore_inputs.py","restorer.requirements_hash",f["requirements.json"].pin.sha256],
      ["restore_inputs.py","restorer.checkout_hash",f["checkout_payload_index.json"].pin.sha256],
      ["compile_source/harness/compile_new_module.py","harness.operative_import_hash",f["accepted_imports.json"].pin.sha256],
      ["compile_source/harness/compile_new_module.py","harness.operative_execution_hash",f["compile_source/harness/execution_inputs.json"].pin.sha256],
      ["compile_source/harness/compile_new_module.py","harness.operative_30",'len(rows)!=30 or len({row["path"] for row in rows})!=30'],
      ["compile_source/harness/compile_new_module.py","harness.operative_41",'len(rows)!=41 or len({row["path"] for row in rows})!=41'],
      ["compile_source/harness/compile_new_module.py","harness.scope_15_16",'data["accepted_dependency_modules"]!=15 or data["target_closure_modules"]!=16'],
      ["compile_source/harness/compile_new_module.py","harness.scope_ex15_16",'extra["dependency_count"]!=15 or extra["complete_closure_count"]!=16'],
      ["install_new_source.py","installer.contract_hash",f["compile_source/first_compile_contract.json"].pin.sha256],
      ["install_new_source.py","installer.current_status",`contract['status']=='${c.plan_status}'`],
      ["install_new_source.py","installer.source_parent",`contract['source_boundary_commit']=='${c.source_commit}'`],
      ["install_new_source.py","installer.source_hash",c.source.sha256],
      ["install_new_source.py","installer.no_existing_target","assert not target.exists() and not target.with_suffix('.olean').exists()"],
      ["run_first_compile.py","coordinator.plan_hash",`PLAN_SHA = '${f["plan.json"].pin.sha256}'`],
      ["run_first_compile.py","coordinator.direct_import",`["${c.direct_import}"], 'Exact new direct imports'`],
      ["run_first_compile.py","coordinator.status",`plan['status'] == '${c.plan_status}'`],
      ["run_first_compile.py","coordinator.guard_return",`dependency_readback['status'] == '${c.dependency_readback_status}'`],
      ["run_first_compile.py","coordinator.source_API_pin",c.source_API.sha256],
      ["run_first_compile.py","coordinator.compiled_closure","len(new_closure) == 16"],
      ["run_first_compile.py","coordinator.official_count","official['fresh_endpoint_audits'] == 3"],
      ["run_first_compile.py","coordinator.completion_count","'fresh_endpoint_audits': 3"],
      ["official/run_same_object.py","wrapper.protections","len(before) == int('64')"],
      ["official/run_same_object.py","wrapper.compile_protections","len(original) == int('42')"],
      ["official/run_same_object.py","wrapper.invocation_count","fresh_endpoint_audits=3"],
      ["official/run_same_object.py","wrapper.report_count","'fresh_endpoint_audits': 3"],
      ["official/run_same_object.py","wrapper.no_recompile","'source_recompile': False"],
      ["official/run_same_object.py","wrapper.helper_pin",f["official/replay_owned_module.py"].pin.sha256],
      ["official/run_same_object.py","wrapper.exact_target_only","helper.TARGETS = {NAME:"],
      ["official/run_same_object.py","wrapper.endpoint_tuple",JSON.stringify(c.short_endpoints).replaceAll(",",", ")],
      ["official/replay_owned_module.py","helper.per_stage_timeout","timeout=(120 if kind == 'official_kernel_replay' else 60)"],
      ["official/replay_owned_module.py","helper.receipt_timeout","'timeout_seconds':(120 if kind == 'official_kernel_replay' else 60)"],
      ["official/run_same_object.py","wrapper.separate_receipt_timeout","'timeout_seconds': (120 if kind == 'official_kernel_replay' else 60)"],
      ["official/run_same_object.py","wrapper.fresh_source_exact","(rp.parent / 'AxiomAudit.lean').read_text() == query"],
      ["require_actual_dependencies.py","guard.current_API_schema",c.source_API_schema],
      ["require_actual_dependencies.py","guard.current_API_subject","source_review['reviewed_commit'] == plan['compile_preparation_commit']"],
      ["require_actual_dependencies.py","guard.current_dependency_status",c.dependency_binding_status],
      ["require_actual_dependencies.py","guard.FULL_fields","set(full) == set(full_contract['required_fields'])"],
      ["require_actual_dependencies.py","guard.two_FULLs","len(binding['additional_FULL_dependencies']) == 2"],
      ["require_actual_dependencies.py","guard.full_closure","set(full['complete_closure']) == needed"],
      ["require_actual_dependencies.py","guard.current_count","len(rows) == len(by_name) == 15"],
      ["require_actual_dependencies.py","guard.destinations41","len(destinations) == len({row['path'] for row in destinations}) == 41"],
      ["require_actual_dependencies.py","guard.contents40","len(contents) == 40"],
      ["require_actual_dependencies.py","guard.checkout25","len(index['entries']) == 25"]
    ];
    for(const [path,id,fragment]of specs)contains(path,id,fragment);
    for(const path of["run_first_compile.py","restore_inputs.py"]){ok("hexwidth."+path,!/\[0-9a-f\]\{(?:15|41|64|87)\}.*(?:head|expected_parent|git_blob|blob)/.test(code(path)));contains(path,"hexwidth40."+path,"[0-9a-f]{40}");}
    for(const path of["run_first_compile.py","official/run_same_object.py"])ok("no_stale_endpoint6."+path,!/fresh_endpoint_audits['"]?\s*[:=]\s*6/.test(code(path))&&!/fresh_endpoint_audits'\]\s*==\s*6/.test(code(path)));
    for(const[alias,e]of[["generic_length",c.generic_length_FULL],["length_five",c.length_five_FULL]])for(const[key,val]of[["commit",e.commit],["record",e.record.sha256],["source",e.source.sha256],["object",e.object.sha256]])contains("require_actual_dependencies.py","guard."+alias+"."+key,val);
  });
  group("decoder_source_only",()=>{
    const producer=code("print_retained_diagnostics.py"),decoder=code("owned_decoder/decode_owned_original.js"),old=donorInputs["owned_decoder/decode_owned_original.js"].raw;
    eq("decoder.role_counts",[rp.roles.length,dc.roles.length,st.roles.length],[37,37,37]);eq("decoder.role_unique",new Set(rp.roles.map(x=>x.role)).size,37);
    for(let i=0;i<rp.roles.length;i++){const r=rp.roles[i];eq("role.ordinal."+r.role,r.index,i);eq("role.contract."+r.role,dc.roles[i],{role:r.role,javascript_path_expression:r.javascript_expression});eq("role.stdout."+r.role,st.roles[i],{role:r.role,python_path_expression:r.python_expression,python_root:r.python_root});
      contains("owned_decoder/decode_owned_original.js","role.decoder_literal."+r.role,"['"+r.role+"',"+r.javascript_expression+"]");
      contains("print_retained_diagnostics.py","role.producer_literal."+r.role,"('"+r.role+"', "+r.python_expression+", "+r.python_root+")");
      const m=r.javascript_expression.match(/^([A-Z]+)\+'([^']+)'$/);eq("role.path."+r.role,m&&rp.variables[m[1]]+m[2],r.canonical_expected_path);
    }
    eq("decoder.function",dc.function_name,c.decoder_function);contains("owned_decoder/decode_owned_original.js","decoder.function_literal","function "+c.decoder_function+"(log)");
    for(const d of[dc,st,intake])eq("decoder.bounds."+d.schema,[d.maximum_original_utf8_bytes,d.maximum_file_bytes,d.maximum_total_bytes,d.chunk_bytes],[67108864,4194304,16777216,3072]);
    for(const path of["owned_decoder/binding_contract.json","original_intake_contract.json","stdout_export_contract.json"])eq("decoder.producer_pin."+path,o[path].producer,{path:"print_retained_diagnostics.py",...f["print_retained_diagnostics.py"].pin});
    for(const path of["owned_decoder/binding_contract.json","original_intake_contract.json"])eq("decoder.source_pin."+path,o[path].decoder,{path:"owned_decoder/decode_owned_original.js",...f["owned_decoder/decode_owned_original.js"].pin});
    for(const marker of["function sha256Bytes(input)","  function encode(bytes)","  function decode(value)","  function sameObject(","  function header("]){
      const take=(txt)=>{let start=txt.indexOf(marker);if(start<0)return null;let end=txt.indexOf("\n  }",start);if(marker.startsWith("function sha"))end=txt.indexOf("\n}",start);return txt.slice(start,end+ (marker.startsWith("function sha")?2:4));};
      eq("decoder.unchanged_byte_helper."+marker,take(decoder),take(old));ok("decoder.helper_present."+marker,take(decoder)!==null);
    }
    const gate=txt=>txt.slice(txt.indexOf("  const MAX_ORIGINAL_LOG_UTF8_BYTES"),txt.indexOf("  const alphabet="));
    eq("decoder.whole_UTF8_gate",gate(decoder),gate(old));eq("decoder.whole_UTF8_gate_bytes",H.utf8Bytes(gate(decoder)).length,566);
    eq("decoder.protocol",[dc.protocol,rp.protocol,st.protocol,intake.protocol],[c.protocol,c.protocol,c.protocol,c.protocol]);
    eq("decoder.future_actual",["actual_provider_workspace","actual_source_commit","actual_run_id","actual_job_id","actual_attempt","actual_log_sha256","actual_log_bytes","actual_original_binding_review"].map(k=>dc[k]),Array(8).fill(null));
    eq("intake.budgets",[intake.original_log_request_budget,intake.decoder_invocation_budget,intake.archive_read_budget],[1,1,0]);
    eq("intake.header_bounds",[intake.bounded_predecoder_metadata_gate.maximum_headers,intake.bounded_predecoder_metadata_gate.maximum_header_bytes_each,intake.bounded_predecoder_metadata_gate.kind_key_order_independent],[2,8192,true]);
    eq("intake.payload_excluded",intake.bounded_predecoder_metadata_gate.payload_chunks_or_terminal_inspected,false);
  });
  group("derivative_record_binding",()=>{
    eq("derivatives.count",s.derivations.length,10);
    eq("derivatives.operations",s.derivations.reduce((a,r)=>a+r.operations.length,0),137);
    eq("derivatives.substitutions",s.derivations.reduce((a,r)=>a+r.operations.reduce((b,z)=>b+z.count,0),0),226);
    eq("delta.operations",s.delta_derivations.reduce((a,r)=>a+r.operations.length,0),6);
    eq("delta.substitutions",s.delta_derivations.reduce((a,r)=>a+r.operations.reduce((b,z)=>b+z.count,0),0),7);
    for(const d of s.derivations){eq("derivative.donor."+d.path,d.donor,donorInputs[d.path].pin);const last=s.delta_derivations.find(z=>z.path===d.path);eq("derivative.current."+d.path,last?.result||d.result,f[d.path].pin);eq("derivative.prior_constructed_exact."+d.path,[d.exact_forward_and_inverse,d.subject_executed],[true,false]);if(last)eq("delta.chain."+d.path,last.donor,d.result);
      for(let i=1;i<d.operations.length;i++)eq("derivative.chain."+d.path+"."+i,d.operations[i].before,d.operations[i-1].after);
    }
    eq("source.program_evaluations",s.source_program_evaluations,0);
    eq("old.donor_checks_replayed",c.donor.checks_replayed,0);
    eq("ops.field_count",Object.keys(s.required_operations_fields).length,119);
    eq("decoder.field_count",Object.keys(s.required_decoder_fields).length,49);
    for(const[k,v]of Object.entries(s.required_operations_fields)){if(k in p&&k!=="status")eq("consumer.ops_plan."+k,v,p[k]);}
    eq("consumer.ops_status",s.required_operations_fields.status,p.required_review_status);
    eq("consumer.decoder_status",s.required_decoder_fields.status,p.required_decoder_status);
    eq("consumer.required_source_only",[s.required_operations_fields.source_only,s.required_decoder_fields.source_only],[true,true]);
    eq("consumer.no_execution",[s.required_operations_fields.execution_authorized,s.required_decoder_fields.execution_authorized],[false,false]);
    eq("consumer.pending_manifest",[s.required_operations_fields.source_manifest_sha256,s.required_decoder_fields.source_manifest_sha256],[null,null]);
  });
  return {schema:"p196.current398.six_collision.current_static_checks.v1",status:rows.every(r=>r.status==="PASS")?"PASS":"CURRENT_STATIC_FINDINGS_RETAINED",checks:rows,passed:rows.filter(r=>r.status==="PASS").length,failed:rows.filter(r=>r.status==="FAIL").length,errors,subject_program_evaluations:0,compiler_calls:0,decoder_calls:0,producer_calls:0,original_calls:0,old_validator_calls:0,scope:"New current source/data/consumer comparisons only. No target, guard, fixture, producer, decoder or prior proof evaluated."};
});
