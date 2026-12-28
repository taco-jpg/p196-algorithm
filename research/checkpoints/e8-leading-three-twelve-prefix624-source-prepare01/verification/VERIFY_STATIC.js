async function verifyLeading312(inputs, readText, H, G) {
 const checks=[],canon=x=>JSON.stringify(x===undefined?null:Array.isArray(x)?x.map(y=>JSON.parse(canon(y))):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,JSON.parse(canon(x[k]))])):x);
 const check=(id,ok,detail=null)=>{checks.push({id,pass:!!ok,...(detail===null?{}:{detail})});};
 const equal=(id,a,b)=>check(id,canon(a)===canon(b),canon(a)===canon(b)?null:{actual:a,expected:b});
 const pin=p=>({git_blob:p.git_blob,sha256:p.sha256,bytes:p.bytes});
 const files={};
 for(const[name,p]of Object.entries(inputs.pins)){const text=await readText(p.git_blob);equal("full-pin:"+name,G.textPin(text),pin(p));files[name]={text,value:(text.trim().startsWith("{")||text.trim().startsWith("["))?JSON.parse(text):null,pin:p};}
 const v=n=>files[n].value,t=n=>files[n].text;
 const cfg=inputs.config,outer=v("outer"),sourceplan=v("proofplan"),stage=outer.staging,staticFiles=v("static"),spec=v("descriptor"),api=v("source_api"),deps=v("source_deps"),peer=v("source_review"),actual=v("admission"),req=v("required"),accepted=v("input_map"),parent=v("parent_map"),prefix=v("prefix_root"),receipt=v("input_receipt"),inputPlan=v("input_plan"),target=sourceplan.modules[cfg.module];
 equal("target-order",sourceplan.target_order,[cfg.module]);equal("target-endpoints",target.endpoints,api.public_types.map(x=>x.name));
 equal("source-hash",G.textPin(t("source")),pin(spec.targets[0]));equal("all-target-fields",Object.fromEntries(Object.keys(target).map(k=>[k,spec.targets[0][k]])),target);
 equal("scope-counts",sourceplan.target_counts,{modules:1,restoration_modules:0,new_proof_modules:1,literal_data_modules:0,printed_endpoints:1,restored_endpoints:0,new_endpoints:1});
 equal("current-input",sourceplan.native_input,outer.accepted_input);equal("required-input",req.input,outer.accepted_input);
 equal("actual-map-pin",actual.actual.map,pin(files.input_map.pin));equal("actual-receipt-pin",actual.actual.receipt,pin(files.input_receipt.pin));equal("actual-plan-pin",actual.actual.plan,pin(files.input_plan.pin));
 equal("actual-required",actual.actual.required102,pin(files.required.pin));equal("actual-proof-root",actual.actual.accepted_theorem_root,pin(files.prefix_root.pin));
 equal("actual-status",actual.status,"ACCEPTED_ACTUAL624_EXACT_CROP623_PLUS_PREVIOUSLY_ACCEPTED_PREFIX_CLOCK");
 equal("actual-checks",actual.verification.total,2943);equal("actual-failures",actual.verification.failed,0);
 equal("actual-serial-depth",[actual.transport.serial_native_edges,actual.transport.maximum_effective_ancestry_depth],[2,18]);
 equal("accepted-counts",[Object.keys(parent).length,Object.keys(accepted).length,Object.keys(req.records).length],[623,624,102]);
 const prefixModule=stage.accepted_prefix_module;equal("sole-added-module",Object.keys(accepted).filter(k=>!Object.hasOwn(parent,k)),[prefixModule]);
 for(const[k,r]of Object.entries(parent))equal("preserved-parent-record:"+k,accepted[k],r);
 for(const[k,r]of Object.entries(req.records))equal("required-complete-record:"+k,accepted[k],r);
 const seen=new Set(),active=new Set(),order=[];function dfs(n){if(active.has(n))throw Error("Cycle "+n);if(seen.has(n))return;const r=accepted[n];if(!r)throw Error("Missing dependency "+n);active.add(n);for(const ch of r.imports)if(ch.startsWith("P196."))dfs(ch);active.delete(n);seen.add(n);order.push(n);}
 for(const n of target.imports)dfs(n);
 equal("exact-DFS-order",order,req.order);equal("exact-sorted102",[...seen].sort(),stage.required_project_dependency_names);equal("required-keys",[...seen].sort(),Object.keys(req.records).sort());equal("target-absent",Object.hasOwn(accepted,cfg.module),false);
 equal("historical-record-count",deps.complete_original_required_records.length,101);for(const r of deps.complete_original_required_records)equal("historical-record:"+r.module,parent[r.module],r.complete_accepted_record);
 equal("historical-plus-Prefix",[...deps.complete_original_required_records.map(x=>x.module),prefixModule].sort(),[...seen].sort());
 equal("Prefix-source",deps.separate_accepted_prefix_clock.source,prefix.source);equal("Prefix-object-metadata",deps.separate_accepted_prefix_clock.object,prefix.object);
 equal("Prefix-root-pin",deps.separate_accepted_prefix_clock.root_adoption,pin(files.prefix_root.pin));
 equal("Prefix-record-source",accepted[prefixModule].source_sha256,prefix.source.sha256);equal("Prefix-record-object",accepted[prefixModule].object_sha256,prefix.object.sha256);
 equal("Prefix-record-endpoint",accepted[prefixModule].endpoints,[prefix.endpoint]);equal("Prefix-not-target",sourceplan.target_order.includes(prefixModule),false);
 equal("input-parent-master",receipt.parent_master_status,"passed");equal("plan-master",inputPlan.transport_artifact.master_status,"passed");
 equal("input-plan-status",inputPlan.status,"ORIGINAL_PREFIX_CLOCK_PASSED_NATIVE_BATCH_INPUT_PLAN");
 equal("input-exclusions",receipt.unaccepted_objects_preserved_but_excluded,{});
 equal("receipt-retained-pairs",[receipt.accepted_target_count,receipt.reused_existing_pair_count,receipt.pairs],[1,623,624]);
 equal("receipt-proof-actions",[receipt.compilers_invoked,receipt.checkers_invoked,receipt.graph_queries_invoked,receipt.new_mathematical_results_in_this_intake],[0,0,0,0]);
 equal("source-genuine-status",peer.status,"PASS_GENUINE_SOURCE_API_AND_CUSTODY_UNCOMPILED");equal("source-genuine-source",peer.source,pin(files.source.pin));
 equal("source-genuine-counts",[peer.total_checks,peer.findings_count],[1949,13]);equal("source-genuine-no-blockers",[peer.source_blockers,peer.source_changes_requested],[[],[]]);
 equal("public-types-peer",peer.public_types,api.public_types);equal("public-types-packet",v("source_packet").public_types,api.public_types);
 equal("new-source-uncompiled",[spec.actual_source_freeze,spec.native_result],[null,null]);
 equal("source-historical-inputs",[v("source_packet").runtime_inputs.admitted_combined_map,v("source_packet").runtime_inputs.admitted_combined_intake,deps.runtime_input_map,deps.runtime_input_intake],[null,null,null,null]);
 equal("source-counts",[api.declarations.length,api.public_types.length,api.supplier_sources.length,api.consumed_supplier_spans.length,api.exact_private_aliases.length],[18,1,12,39,27]);
 equal("source-imports",[...t("source").matchAll(/^import (\S+)$/gm)].map(x=>x[1]),target.imports);
 equal("source-options",[...t("source").matchAll(/^set_option .+$/gm)].map(x=>x[0]),target.options);
 equal("source-namespace",[...t("source").matchAll(/^namespace (\S+)$/gm)].map(x=>x[1]),[spec.targets[0].namespace]);
 equal("source-end-namespace",[...t("source").matchAll(/^end (\S+)$/gm)].map(x=>x[1]),[spec.targets[0].namespace]);
 const printIndex=t("source").indexOf("#print axioms "),endIndex=t("source").lastIndexOf("end "+spec.targets[0].namespace);
 check("source-print-inside-exact-namespace",printIndex>=0&&printIndex<endIndex);
 equal("source-print-selector",[...t("source").matchAll(/^#print axioms (\S+)$/gm)].map(x=>spec.targets[0].namespace+"."+x[1]),target.endpoints);
 check("source-raw-forbidden-token-preflight",!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(t("source")));
 for(const d of api.declarations){equal("source-header:"+d.name,t("source").slice(d.start_utf16,d.type_end_utf16),d.header);equal("source-body:"+d.name,t("source").slice(d.start_utf16,d.end_utf16),d.definition);equal("source-header-pin:"+d.name,G.textPin(d.header),d.header_pin);equal("source-body-pin:"+d.name,G.textPin(d.definition),d.definition_pin);}
 const bodies={};for(const s of api.supplier_sources){bodies[s.module]=t("supplier:"+s.module);equal("supplier-source:"+s.module,G.textPin(bodies[s.module]),s.source);equal("supplier-accepted-record:"+s.module,accepted[s.module].source_sha256,s.source.sha256);}
 const spans={};for(const d of api.consumed_supplier_spans){const id=d.module+"."+d.name;equal("supplier-header:"+id,bodies[d.module].slice(d.start_utf16,d.type_end_utf16),d.header);equal("supplier-body:"+id,bodies[d.module].slice(d.start_utf16,d.end_utf16),d.definition);equal("supplier-header-pin:"+id,G.textPin(d.header),d.header_pin);equal("supplier-body-pin:"+id,G.textPin(d.definition),d.definition_pin);spans[d.module+"|"+d.name]=d;}
 for(const a of api.exact_private_aliases){const d=spans[a.module+"|"+a.supplier_declaration];equal("private-alias-once:"+a.alias,t("source").split(a.macro_text).length-1,1);equal("private-alias-pin:"+a.alias,G.textPin(a.macro_text),a.macro_pin);equal("private-provider-definition:"+a.alias,a.supplier_definition_pin,d.definition_pin);check("private-field:"+a.alias,a.generated_projection===null||new RegExp("^\\s+"+a.generated_projection+"\\s*:","m").test(d.definition));}
 const base=v("base_proofplan");
 equal("original465-preserved",sourceplan.evidence.slice(0,465),base.evidence.slice(0,465));equal("original21-preserved",sourceplan.support_files.slice(0,21),base.support_files.slice(0,21));
 equal("evidence-inventory",sourceplan.evidence.slice(465),[...stage.evidence_copies,...stage.actual_metadata].map(x=>({path:x.path,sha256:x.sha256,bytes:x.bytes})));
 equal("support-inventory",sourceplan.support_files.slice(21),stage.source_control_bindings.map(x=>({path:x.path,sha256:x.sha256,bytes:x.bytes})));
 equal("complete-counts",[staticFiles.bundle_file_count,sourceplan.evidence.length,sourceplan.support_files.length,stage.fresh_data_write_count,stage.fresh_write_count],[17,483,29,20,28]);
 equal("data-write-inventory",stage.target_count+1+stage.evidence_copies.length+stage.actual_metadata.length,20);
 equal("all-control-write-inventory",20+stage.source_control_bindings.length,28);
 for(const k of ["runtime","limits","runner_path","runner_sha256","utility_path","utility_sha256"])equal("preserved-proof-control:"+k,sourceplan[k],base[k]);
 equal("mandatory-c458-installed",stage.source_control_bindings.filter(x=>x.path.endsWith("intake_after_scalar_moving622_c458_history.py")).map(x=>[x.sha256,x.bytes]),[[files.c458.pin.sha256,files.c458.pin.bytes]]);
 equal("df79-current",stage.native_result_intake.sha256,files.df79.pin.sha256);equal("restore6c-current",outer.helpers.delta_content.sha256,files.transport.pin.sha256);
 const restore=t("driver");check("control-install-before-recovered",restore.includes('    install_input_controls(c)\n    intake_plan(c)'));check("controller-exact-passed-parent",restore.includes('receipt["parent_master_status"] == "passed"'));
 check("current-one-target-guard",restore.includes('stage["endpoint_counts"] == [1]'));check("fixed-source-checkout",restore.includes('controls / "'+cfg.checkout+'"'));
 equal("outer-runner-pin",[outer.runner.sha256,outer.runner.bytes],[files.driver.pin.sha256,files.driver.pin.bytes]);
 check("workflow-exact-plan",t("workflow").includes(files.outer.pin.sha256));check("workflow-correct-checkout",t("workflow").includes("path: "+cfg.checkout));
 check("workflow-no-accepted-proof-run",!/\blake (?:build|env lean)|lean4checker|download-artifact/.test(t("workflow")));
 const counts=v("control_api");equal("driver-count",counts.driver_function_count,42);equal("driver-identical-count",counts.comparison.filter(x=>x.baseline_equal).length,31);
 for(const src of counts.sources){const text=await readText(src.source.git_blob);equal("control-source-pin:"+src.role,G.textPin(text),pin(src.source));for(const d of src.declarations){const id=src.role+":"+d.name;equal("control-header:"+id,text.slice(d.start_utf16,d.header_end_utf16),d.header);equal("control-definition:"+id,text.slice(d.start_utf16,d.end_utf16),d.definition);check("control-header-contained:"+id,d.start_utf16<d.header_end_utf16&&d.header_end_utf16<=d.end_utf16&&d.definition.startsWith(d.header));equal("control-header-pin:"+id,G.textPin(d.header),d.header_pin);equal("control-definition-pin:"+id,G.textPin(d.definition),d.definition_pin);}}
 for(const x of counts.comparison){const before=counts.sources[1].declarations.find(d=>d.name===x.name),after=counts.sources[0].declarations.find(d=>d.name===x.name);equal("exact-signature:"+x.name,before.header,after.header);equal("body-comparison:"+x.name,x.baseline_equal,before.definition===after.definition);}
 const inverse=v("inverse");
 for(const family of inverse.text_families){let before=await readText(family.before.git_blob),after=await readText(family.after.git_blob),forward=before,reverse=after;for(const g of [...family.groups].reverse()){equal("inverse-before:"+family.label+":"+g.index,forward.slice(g.before_start_utf16,g.before_end_utf16),g.before);equal("inverse-after:"+family.label+":"+g.index,reverse.slice(g.after_start_utf16,g.after_end_utf16),g.after);forward=forward.slice(0,g.before_start_utf16)+g.after+forward.slice(g.before_end_utf16);reverse=reverse.slice(0,g.after_start_utf16)+g.before+reverse.slice(g.after_end_utf16);}equal("forward:"+family.label,forward,after);equal("reverse:"+family.label,reverse,before);}
 for(const family of inverse.json_families){const b=JSON.parse(await readText(family.before.git_blob)),a=JSON.parse(await readText(family.after.git_blob));const f=JSON.parse(JSON.stringify(b)),r=JSON.parse(JSON.stringify(a));for(const g of family.roots){equal("json-before:"+family.label+":"+g.key,Object.hasOwn(b,g.key)?b[g.key]:null,g.before);equal("json-after:"+family.label+":"+g.key,Object.hasOwn(a,g.key)?a[g.key]:null,g.after);if(g.after_present)f[g.key]=g.after;else delete f[g.key];if(g.before_present)r[g.key]=g.before;else delete r[g.key];}equal("json-forward:"+family.label,f,a);equal("json-reverse:"+family.label,r,b);}
 const paths=inputs.checkout.exact_paths;const parsed=[...t("workflow").matchAll(/^            \/([^\n]+)$/gm)].map(x=>x[1]);equal("workflow-checkout-exact",parsed,paths);
 equal("checkout-no-duplicates",new Set(paths).size,paths.length);equal("checkout-count",paths.length,121);
 for(const p of inputs.checkout.inherited){const got=inputs.parent_resolution.resolved[p.path];equal("inherited-leaf:"+p.path,got&&got.sha,p.git_blob);}
 equal("original-graft-absent-in-fixed-parent",inputs.parent_resolution.resolved[cfg.input_prefix],null);
 for(const p of inputs.checkout.graft){const found=v("input_whole").entries.find(e=>e.path===p.path);equal("graft-original-leaf:"+p.path,found&&found.sha,p.git_blob);}
 const whole=v("input_whole");equal("root-original-whole-status",whole.status,"PASS");equal("root-original-whole-count",whole.entries.length,151);
 for(const node of whole.complete_nodes){equal("root-original-canonical:"+node.path,G.treeHash(node.actual_entries),node.actual_sha);equal("root-original-complete:"+node.path,[...node.actual_entries].sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0),[...node.expected_entries].sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0));}
 const fresh=inputs.fresh_input_subtree;equal("exact-input-subtree-hash",G.treeHash(fresh.tree),cfg.input_subtree);
 const rootNode=whole.complete_nodes.find(n=>n.path===cfg.input_prefix);equal("same-saved-original-subtree",rootNode.actual_sha,fresh.sha);equal("same-complete-original-root",rootNode.actual_entries,fresh.tree.map(e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha})));
 return{schema:"p196.e8-leading312-prefix624-static-checks.v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,compiler_calls:0,original_requests:0,opaque_body_reads:0,accepted_proof_replays:0};
}
