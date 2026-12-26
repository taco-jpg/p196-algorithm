function validateOfficialSource(raw, descriptors, H) {
  const counts = {}; const checks = []; const selections = [];
  const check = (category, condition, detail) => {
    counts[category] = (counts[category] || 0) + 1;
    if (!condition) throw new Error(category + ": " + detail);
  };
  const canon = v => v && typeof v === "object" ? (Array.isArray(v) ? "[" + v.map(canon).join(",") + "]" : "{" + Object.keys(v).sort().map(k => JSON.stringify(k)+":"+canon(v[k])).join(",") + "}") : JSON.stringify(v);
  const eq = (a,b) => canon(a) === canon(b);
  const J = p => { check("fixture", typeof raw[p] === "string", p); return JSON.parse(raw[p]); };
  const pin = p => { check("fixture", descriptors[p] && typeof raw[p] === "string", p); const x=H(raw[p]); check("raw_hash",x.sha256===descriptors[p].sha256&&x.bytes===descriptors[p].bytes,p); return x; };
  const root="/workspace/scratch/41adaf5a294f", d="profile_existing_pool_key_bridge/compile_repair_0001_checkout";
  const module="P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileExistingPoolKeyBridge";
  const original="original_hosted_compile_source/";
  const p=J("plan.json"), s=J("expected/plan.json"), seed=J("plan_seed.json"), f=J("frozen_inputs.json"), r=J("requirements.json");
  const previous=J(original+"requirements.json"), originalPlan=J(original+"plan.json");
  const inp=J(original+"compile_source/harness/execution_inputs.json"), inv=J(original+"compile_source/harness/import_inventory.json"), ep=J(original+"compile_source/harness/endpoint_plan.json");
  const cr=J("original_compile_evidence/compiler_stage_receipt.json"), report=J("original_compile_evidence/compiled_only_report.json");
  const acceptance=J("original_compile_evidence/independent_strict_review.json"), binding=J("actual_compile_acceptance.json");
  const checkout=J("checkout_payload_index.json"), oldCheckout=J(original+"checkout_payload_index.json");
  const decoder=J("stdout_export_contract.json");
  const currentByPath=new Map(r.destinations.map(x=>[x.path,x]));
  check("preservation",previous.destinations.length===2356&&Object.keys(previous.contents).length===1384,"original counts");
  check("preservation",currentByPath.size===r.destinations.length&&r.destinations.length===2832,"current unique paths");
  for (const row of previous.destinations) check("original_path",eq(row,currentByPath.get(row.path)),row.path);
  for (const [key,row] of Object.entries(previous.contents)) check("original_locator",eq(row,r.contents[key]),key);
  check("preservation",eq(previous.runtime,r.runtime)&&eq(previous.artifacts,r.artifacts),"original runtime artifacts");
  check("preservation",r.new_runtime_destination===root+"/"+d+"/hosted_official_runtime","fresh runtime path");
  check("preservation",!r.destinations.some(x=>x.path.startsWith(r.new_runtime_destination+"/")),"runtime disjoint");
  let total=0;
  for (const row of r.destinations) {
    check("destination",row.path.startsWith(root+"/")&&!row.path.includes("/../"),row.path);
    const content=r.contents[row.content_key];
    check("destination",content&&row.content_key===row.sha256&&row.sha256===content.sha256&&row.bytes===content.bytes,row.path);
    const relative=row.path.slice(root.length+1);
    check("strict_protection",eq(s.files[relative],{sha256:row.sha256,bytes:row.bytes}),relative);
    total+=row.bytes;
  }
  check("counts",r.required_paths===2832&&r.distinct_payloads===1590&&Object.keys(r.contents).length===1590,"restoration counts");
  check("counts",r.required_bytes===total&&r.unique_bytes===Object.values(r.contents).reduce((n,x)=>n+x.bytes,0),"byte sums");
  check("counts",Object.keys(s.files).length===2832&&p.official_plan_files===2832&&p.actual_official_expected_protection_entries===3004,"official protection counts");
  const originals={};
  for (const row of inp.protected_files) { check("original_compile",!Object.hasOwn(originals,row.path),row.path); originals[row.path]=row.sha256; }
  check("original_compile",Object.keys(originals).length===2356,"original input count");
  originals[root+"/"+s.modules[0].source]=s.modules[0].source_sha256;
  check("original_compile",eq(originals,cr.protected_inputs_before)&&eq(originals,cr.protected_inputs_after)&&Object.keys(originals).length===2357,"exact before and after");
  for(const [path,value] of Object.entries(originals)) check("original_compile",s.files[path.slice(root.length+1)]?.sha256===value,path);
  check("original_compile",cr.status==="COMPILER_SUCCESS"&&cr.returncode===0&&cr.module===module&&cr.protected_inputs_unchanged===true,"genuine receipt status");
  check("original_compile",cr.object_sha256===p.object_sha256&&cr.object_bytes===508408&&cr.source_sha256===p.source_sha256,"genuine same object");
  check("original_compile",cr.timeout_seconds===60&&cr.virtual_memory_limit_bytes===8589934592&&cr.official_replay===false&&cr.old_import_build===false,"original proof limits");
  check("original_compile",report.source_commit===p.original_compile_source&&report.run_id===p.original_compile_run&&report.run_attempt===1&&report.status==="COMPILED_ONLY_OFFICIAL_PENDING","original report provenance");
  check("original_compile",report.object_sha256===p.object_sha256&&report.compile_receipt_sha256===p.compile_receipt_sha256&&report.official_replays===0&&report.fresh_imported_axiom_audits===0,"official still pending");
  for (const x of binding.independent_acceptance.assertions) {
    let v=acceptance; for (const part of x.path) { check("actual_acceptance_selector",v!==null&&typeof v==="object"&&Object.hasOwn(v,part),x.path.join(".")); v=v[part]; }
    check("actual_acceptance_value",eq(v,x.equals),x.path.join("."));
  }
  check("actual_acceptance",binding.source_commit===p.original_compile_source&&binding.run_id===p.original_compile_run&&binding.job_id===p.original_compile_job&&binding.object_sha256===p.object_sha256,"binding provenance");
  const pairs=Object.fromEntries(inv.modules.map(x=>[x.module,{source:x.source_sha256,object:x.object_sha256}]));
  check("closure",inv.modules.length===86&&Object.keys(pairs).length===86&&inv.accepted_dependency_modules===86&&inv.prospective_total_module_closure===87,"86 accepted, 87 complete");
  check("closure",eq(s.accepted_module_pins,pairs)&&!Object.hasOwn(pairs,module),"all exact accepted pairs");
  const closure={...pairs,[module]:{source:p.source_sha256,object:p.object_sha256}};
  check("closure",eq(s.closures,{ProfileExistingPoolKeyBridge:closure})&&eq(report.complete_closure,closure),"same original full closure");
  const byName=Object.fromEntries(inv.modules.map(x=>[x.module,x])), reached=new Set(), todo=[...inv.direct_imports];
  while(todo.length){const n=todo.pop();if(reached.has(n))continue;check("closure_graph",byName[n]!==undefined,n);reached.add(n);todo.push(...byName[n].direct_p196_imports);if(reached.size>86)throw Error("Bounded graph");}
  check("closure_graph",reached.size===86&&Object.keys(byName).every(n=>reached.has(n)),"complete graph");
  const full={...Object.fromEntries(Object.entries(s.files).map(([key,v])=>[key,v.sha256]))};
  for (const row of inv.modules) {
    for (const [path,sha,bytes] of [[row.source,row.source_sha256,row.source_bytes],[row.object,row.object_sha256,row.object_bytes]]) {
      check("import_protection",eq(s.files[path],{sha256:sha,bytes}),path);full[root+"/"+path]=sha;
    }
  }
  check("import_protection",Object.keys(full).length===3004,"relative protections plus 172 absolute aliases");
  check("endpoint",p.endpoints.length===3&&eq(p.endpoints,ep.endpoints),"hosted qualified endpoints");
  check("endpoint",eq(s.modules[0].endpoints,ep.endpoints.map(n=>n.slice(ep.namespace.length+1)))&&s.modules[0].namespace===ep.namespace,"strict unqualified endpoints");
  check("endpoint",p.source_sha256===ep.source_sha256&&inv.source_bytes===12160&&ep.module===module,"exact source");
  const targetBindings=[...raw["run_first_replay.py.template"].matchAll(/helper\.TARGETS = \{args\.name: \('([^']+)', row\['endpoints'\], row\['source_sha256'\], row\['object_sha256'\]\)\}/g)];
  const namespaceBindings=[...raw["run_first_replay.py.template"].matchAll(/helper\.NS = '([^']+)'/g)];
  check("helper_endpoint_construction",targetBindings.length===1&&namespaceBindings.length===1,"unique consumed helper namespace and TARGETS tuple");
  const suffix=targetBindings[0][1], modulePrefix=namespaceBindings[0][1];
  const helperNames=s.modules[0].endpoints.map(e=>"Agent104.DFASafety."+suffix+"."+e);
  const helperModule=modulePrefix+s.modules[0].name;
  check("helper_endpoint_construction",raw["replay_owned_module.py"].includes("space,eps,sp,op=TARGETS[name];m=NS+name;before=closure(m)"),"exact helper tuple and module expression");
  check("helper_endpoint_construction",raw["replay_owned_module.py"].includes("names=['Agent104.DFASafety.'+space+'.'+e for e in eps]"),"exact helper endpoint expression");
  check("helper_endpoint_construction",helperModule===ep.module&&helperModule===module,"helper imported module is the pinned target");
  check("helper_endpoint_construction","Agent104.DFASafety."+suffix===ep.namespace,"helper namespace matches original inventory");
  check("helper_endpoint_construction",eq(helperNames,ep.endpoints)&&eq(helperNames,p.endpoints),"helper ordered audit names match original and hosted endpoints");
  const helperNameCheck=J("validation/helper_audit_name_check.json");
  check("helper_endpoint_construction",eq(helperNameCheck.helper_constructed_endpoints,helperNames)&&helperNameCheck.helper_constructed_module===helperModule,"retained source-derived audit-name comparison");
  check("helper_endpoint_construction",helperNameCheck.template.sha256===H(raw["run_first_replay.py.template"]).sha256&&helperNameCheck.helper_sha256===pin("replay_owned_module.py").sha256,"comparison binds current exact source bytes");
  check("helper_endpoint_construction",raw["expected/run_first_replay.py"].includes("helper.TARGETS = {args.name: ('"+suffix+"', row['endpoints'], row['source_sha256'], row['object_sha256'])}"),"rendered wrapper retains the same exact consumed tuple");
  const fi=Object.fromEntries(f.files.map(x=>[x.path,{sha256:x.sha256,bytes:x.bytes}]));
  check("freeze",f.files.length===2830&&Object.keys(fi).length===2830,"frozen explicit rows");
  fi[d+"/official_gate/frozen_inputs.json"]=pin("frozen_inputs.json");
  fi[d+"/official_gate/freeze_actual_plan.py"]=pin("freeze_actual_plan.py");
  const derived={...seed,files:Object.fromEntries(Object.keys(fi).sort().map(k=>[k,fi[k]]))};
  check("freeze",JSON.stringify(derived,null,2)+"\n"===raw["expected/plan.json"],"exact source-derived Python JSON serialization (ASCII data)");
  check("freeze",raw["expected/run_first_replay.py"]===raw["run_first_replay.py.template"].replace("__ACTUAL_PLAN_SHA__",H(raw["expected/plan.json"]).sha256),"exact one-token wrapper");
  check("freeze",raw["run_first_replay.py.template"].split("__ACTUAL_PLAN_SHA__").length-1===1&&raw["run_first_replay.py.template"].includes(raw["source_scope.py.inc"]),"one slot and exact scope");
  const ready=root+"/"+d+"/hosted_runtime/NATIVE_RUNTIME_READY.json";
  check("ready",currentByPath.get(ready)?.sha256===p.original_runtime_ready.sha256&&currentByPath.get(ready)?.bytes===4173,"original READY preserved");
  check("ready",H(raw["original_compile_evidence/native_runtime_ready.json"]).sha256===p.original_runtime_ready.sha256,"actual READY bytes");
  const actualCheckout=Object.fromEntries(checkout.entries.map(x=>[x.sha256,x])), requiredCheckout={};
  function include(x){const row={sha256:x.sha256,git_blob:x.blob,bytes:x.bytes};check("checkout",x.repository==="taco-jpg/p196-algorithm"&&/^[a-f0-9]{40}$/.test(x.blob)&&/^[a-f0-9]{64}$/.test(x.sha256),"canonical repository identity");check("checkout",!requiredCheckout[x.sha256]||eq(requiredCheckout[x.sha256],row),"same content identity");requiredCheckout[x.sha256]=row;}
  for(const x of Object.values(r.contents)){if(x.kind==="git_blob")include(x);else if(["gzip_decode","zip_member","base64_zip_member"].includes(x.kind))include(x.carrier);}
  check("checkout",eq(actualCheckout,requiredCheckout)&&checkout.entries.length===1477&&Object.keys(actualCheckout).length===1477,"complete direct and nested checkout");
  for(const x of oldCheckout.entries)check("checkout_preservation",eq(x,actualCheckout[x.sha256]),x.sha256);
  check("checkout",checkout.total_payload_bytes===118619528&&checkout.maximum_payload_bytes===5361593,"exact bounded payload sums");
  check("checkout",checkout.entries.reduce((n,x)=>n+x.bytes,0)===checkout.total_payload_bytes&&Math.max(...checkout.entries.map(x=>x.bytes))===checkout.maximum_payload_bytes,"sum recomputation");
  check("checkout",checkout.origin_requirements.sha256===H(raw["requirements.json"]).sha256&&checkout.origin_requirements.bytes===H(raw["requirements.json"]).bytes,"actual new requirements identity");
  const named={"workflow_sha256":"workflow_draft.yml","requirements_sha256":"requirements.json","restorer_sha256":"restore_inputs.py","freezer_sha256":"freeze_actual_plan.py","official_plan_sha256":"expected/plan.json","wrapper_sha256":"expected/run_first_replay.py","helper_sha256":"replay_owned_module.py","template_sha256":"run_first_replay.py.template","source_scope_sha256":"source_scope.py.inc","plan_seed_sha256":"plan_seed.json","frozen_input_inventory_sha256":"frozen_inputs.json","actual_compile_binding_sha256":"actual_compile_acceptance.json","diagnostic_printer_sha256":"print_retained_diagnostics.py","parent_source_inventory_sha256":"history/parent_source_inventory.json","checkout_payload_index_sha256":"checkout_payload_index.json"};
  for(const [key,path] of Object.entries(named))check("named_file",p[key]===pin(path).sha256,key);
  const constants=Object.fromEntries([...raw["restore_inputs.py"].matchAll(/^([A-Z_]+) = '([^']+)'$/gm)].map(x=>[x[1],x[2]]));
  check("restorer_constants",constants.REQUIREMENTS_SHA===H(raw["requirements.json"]).sha256&&constants.ORIGINAL_REQUIREMENTS_SHA===H(raw["requirements.json"]).sha256,"requirements constants");
  check("restorer_constants",constants.CHECKOUT_INDEX_SHA===H(raw["checkout_payload_index.json"]).sha256&&constants.CHECKOUT_TREE===checkout.git_tree,"index constants");
  check("restorer_constants",raw["restore_inputs.py"].includes("CHECKOUT_INDEX_BYTES = "+H(raw["checkout_payload_index.json"]).bytes),"index length");
  check("coordinator_constants",raw["run_first_official.py"].includes("PLAN_SHA = '"+H(raw["plan.json"]).sha256+"'"),"actual plan literal");
  check("coordinator_constants",raw["run_first_official.py"].includes("EXACT_2832_SOURCE_BOUND_INPUTS_RESTORED")&&raw["restore_inputs.py"].includes("EXACT_2832_SOURCE_BOUND_INPUTS_RESTORED"),"writer consumer status");
  check("coordinator_constants",raw["run_first_official.py"].includes("review['metadata_freezer_source_reviewed'] is True")&&raw["run_first_official.py"].includes("review['actual_compiled_inputs_reviewed'] is True"),"combined review gate");
  const originalGuard=raw[original+"require_actual_dependencies.py"];
  check("guard",H(originalGuard).sha256==="c6863db4205016fffa71dadb09b410ae11efff57460cd34dce68ed3dab8b8dba"&&raw["source_scope.py.inc"].includes("guard.require_dependencies(package, original)"),"unchanged accepted dependency guard");
  check("guard",H(raw[original+"plan.json"]).sha256==="e589a8d0e3d7e94f33fd1d8f5182547d74cb6f7fdd844afdc4b7a422ee1e69ac","original guard gets original plan");
  const parentInventory=J("history/parent_source_inventory.json");
  check("source_history",parentInventory.files.length===1690&&parentInventory.commit===p.compile_preparation_commit&&parentInventory.prefix===p.parent_source_prefix,"exact original packet identity");
  for(const x of parentInventory.files.filter(x=>!x.path.startsWith("checkout_payloads/"))) {
    const a=descriptors[original+x.path];check("source_history",a&&a.git_blob===x.git_blob&&a.sha256===x.sha256&&a.bytes===x.bytes,x.path);
    check("source_history",eq(s.files[d+"/"+original.slice(0,-1)+"/"+x.path],{sha256:x.sha256,bytes:x.bytes}),x.path);
  }
  const derivePairs=[
    ["history/stage1_scope_source_parent.py.inc","source_scope.py.inc","derivations/source_scope.py.inc.json"],
    ["history/stage1_wrapper_source_parent.py.template","run_first_replay.py.template","derivations/run_first_replay.py.template.json"],
    ["history/accepted_stage1_freezer.py","freeze_actual_plan.py","derivations/freeze_actual_plan.py.json"],
    ["history/accepted_checkout_restorer.py","restore_inputs.py","derivations/restore_inputs.py.json"],
    ["history/stage1_printer_source_parent.py","print_retained_diagnostics.py","derivations/print_retained_diagnostics.py.json"],
    ["history/stage1_workflow_source_parent.yml","workflow_draft.yml","derivations/workflow_draft.yml.json"]
  ];
  function verifyDerivation(before,after,record,label) {
    check("derivation",H(before).sha256===record.parent_sha256&&H(after).sha256===record.output_sha256,label+" hashes");
    let value=before,count=0;
    for(const op of record.operations){check("derivation",value.split(op.from).length-1===op.count,label+" count");value=value.split(op.from).join(op.to);count+=op.count;check("derivation",H(value).sha256===op.output_sha256,label+" step");}
    check("derivation",value===after&&count===record.replacement_count&&record.operation_count===record.operations.length,label+" forward");
    for(const op of [...record.operations].reverse()){
      let result=value;const positions=op.positions_in_output;
      for(const at of [...positions].reverse()){check("derivation",result.slice(at,at+op.to.length)===op.to,label+" inverse segment");result=result.slice(0,at)+op.from+result.slice(at+op.to.length);}
      value=result;check("derivation",H(value).sha256===op.input_sha256,label+" inverse hash");
    }
    check("derivation",value===before&&record.forward_exact&&record.inverse_exact,label+" inverse exact");
  }
  for(const [before,after,record] of derivePairs)verifyDerivation(raw[before],raw[after],J(record),after);
  verifyDerivation(raw["history/accepted_stage1_coordinator.py"],raw["run_first_official.py"],J("derivations/run_first_official.py.json"),"coordinator cumulative");
  function functions(text){const result={};const lines=text.split("\n");for(let n=0;n<lines.length;n++){const m=/^(\s*)def (\w+)\(/.exec(lines[n]);if(!m)continue;let end=n+1;for(;end<lines.length;end++){if(lines[end].trim()==="")continue;const spaces=lines[end].match(/^\s*/)[0].length;if(spaces<=m[1].length)break;}result[m[2]]=lines.slice(n,end).join("\n").replace(/\n+$/,"");}return result;}
  const unchanged=[];
  for(const [parent,current] of [["history/stage1_wrapper_source_parent.py.template","run_first_replay.py.template"],["history/accepted_stage1_freezer.py","freeze_actual_plan.py"],["history/accepted_checkout_restorer.py","restore_inputs.py"],["history/accepted_stage1_coordinator.py","run_first_official.py"],["history/stage1_printer_source_parent.py","print_retained_diagnostics.py"]]){
    const old=functions(raw[parent]),now=functions(raw[current]);
    for(const [name,body] of Object.entries(old))if(now[name]===body){check("unchanged_body",H(now[name]).sha256===H(body).sha256,current+":"+name);unchanged.push({parent,current,name,...H(body)});}
  }
  function selectors(sourcePath, variables) {
    const text=raw[sourcePath];
    for(const [variable,fixture] of Object.entries(variables)) {
      const re=new RegExp("\\b"+variable+"((?:\\[(?:'[^']+'|\\x22[^\\x22]+\\x22|[0-9]+)\\])+)", "g");
      for(const m of text.matchAll(re)) {
        const path=[...m[1].matchAll(/\[(?:'([^']+)'|"([^"]+)"|([0-9]+))\]/g)].map(x=>x[1]??x[2]??Number(x[3]));
        let value=fixture;
        for(const key of path){check("actual_json_selector",value!==null&&typeof value==="object"&&Object.hasOwn(value,key),sourcePath+":"+variable+"."+path.join("."));value=value[key];}
        selections.push({source:sourcePath,variable,path,type:Array.isArray(value)?"array":value===null?"null":typeof value});
      }
    }
  }
  selectors("freeze_actual_plan.py",{inventory:f,seed,binding,accepted:binding.independent_acceptance,descriptor:binding.independent_acceptance.descriptor,compiled:cr,inputs:inp,imports_inventory:inv,endpoint:ep,report});
  selectors("source_scope.py.inc",{original:originalPlan,endpoint:ep,inventory:inv,inputs:inp,plan:s,compiled:cr});
  check("derived_runtime_field",raw["run_first_official.py"].includes("plan[\'_package\'] = str(package)"),"package is assigned by the same coordinator before result validation");
  selectors("run_first_official.py",{plan:{...p,_package:"DERIVED_CURRENT_PACKAGE_PATH"},inputs:inp,inventory:inv,original:report,frozen:s,requirements:r});
  selectors("restore_inputs.py",{requirements:r,index:checkout});

  const rest=J("reference/accepted_import_restoration.json");
  check("accepted_restoration",rest.status==="PASS_42_SOURCE_BOUND_CANONICAL_IMPORTS"&&rest.module_count===42&&rest.compile_calls===0&&rest.kernel_replays===0&&rest.ledger_writes===0,"exact existing metadata receipt");
  for(const x of rest.protected_files){
    check("accepted_restoration",x.path.startsWith(root+"/")&&eq(s.files[x.path.slice(root.length+1)],{sha256:x.sha256,bytes:x.bytes}),x.path);
  }
  const allowed={...pairs,[module]:{source:p.source_sha256,object:p.object_sha256}};
  for(const x of rest.modules){const objects=x.files.filter(f=>f.path.endsWith(".olean"));check("accepted_restoration",objects.length===1,"one retained object for "+x.module);check("accepted_restoration",eq(allowed[x.module],{source:x.source_sha256,object:objects[0].sha256}),x.module);}
  const namedConstants={
    SOURCE:p.source_sha256,OBJECT:p.object_sha256,RECEIPT:p.compile_receipt_sha256,COMPILED_REPORT:p.compiled_report_sha256,
    INPUTS:p.execution_inputs_sha256,IMPORTS:p.inventory_sha256,ENDPOINTS:p.endpoint_plan_sha256,HARNESS:p.harness_sha256,
    COMPILER:p.runtime.compiler_sha256,CHECKER:p.runtime.checker_sha256,HELPER:p.helper_sha256,TEMPLATE:p.template_sha256,
    SCOPE:p.source_scope_sha256,INPUT_INVENTORY:p.frozen_input_inventory_sha256,PLAN_SEED:p.plan_seed_sha256,
    ACCEPTANCE_BINDING:p.actual_compile_binding_sha256,ORIGINAL_READY:p.original_runtime_ready.sha256
  };
  const freezerConstants=Object.fromEntries([...raw["freeze_actual_plan.py"].matchAll(/^([A-Z_]+) = '([^']+)'$/gm)].map(x=>[x[1],x[2]]));
  for(const [key,value]of Object.entries(namedConstants))check("freezer_named_constant",freezerConstants[key]===value,key);
  check("freezer_named_constant",raw["freeze_actual_plan.py"].includes("OBJECT_BYTES = "+p.object_bytes)&&raw["freeze_actual_plan.py"].includes("source.stat().st_size == "+p.source_bytes),"both exact byte consumers");
  check("runtime_named_constant",constants.DOWNLOADER_SHA===descriptors["helpers/download_bootstrap_artifacts.py"].sha256&&constants.RUNTIME_RESTORER_SHA===descriptors["helpers/restore_runtime_portable.py"].sha256,"unchanged runtime helper pins");
  for(const x of inv.modules){
    for(const key of ["module","source","source_sha256","source_bytes","object","object_sha256","object_bytes","direct_p196_imports"])check("import_row_schema",Object.hasOwn(x,key),x.module+":"+key);
    check("import_row_schema",Array.isArray(x.direct_p196_imports)&&x.direct_p196_imports.every(n=>typeof n==="string"),x.module+" direct imports");
  }
  selectors("run_first_replay.py.template",{plan:s,cr,rest});
  check("writer_consumer",raw["restore_inputs.py"].includes("'original_protected_paths': 2356, 'actual_compile_protected_paths': 2357")&&raw["restore_inputs.py"].includes("'compiled_target_restored_without_recompile': True"),"restorer writes every additional coordinator field");
  check("writer_consumer",raw["run_first_official.py"].includes("invocation['fresh_endpoint_audits'] == 3")&&raw["run_first_replay.py.template"].includes("fresh_endpoint_audits=len(eps)")&&p.endpoints.length===3,"actual three-endpoint audit counter");
  check("writer_consumer",raw["run_first_official.py"].includes("'hosted_checkout_compile/compiled_only_report.json'")&&raw["freeze_actual_plan.py"].includes("'hosted_checkout_compile/compiled_only_report.json'"),"same original compiled report location");
  check("held_original",!r.artifacts.some(x=>x.artifact_id===p.original_compile_artifact)&&p.original_compile_archive_downloaded===false,"original target artifact remains unread");
  check("held_original",p.new_target_compile_ordinal===2&&p.changed_source_compile_ordinal===1&&p.prior_original_compiler_calls===1&&p.old_failed_source_recompiled===false,"actual original compile history");
  check("stdout",decoder.maximum_file_bytes===4194304&&decoder.maximum_total_bytes===16777216&&decoder.chunk_bytes===3072&&decoder.fixed_roles.length===25,"accepted bounded producer scope");
  const roleNames=[...raw["print_retained_diagnostics.py"].matchAll(/^\s*\('([^']+)', (?:package|STATE|D|GATE|ATTEMPT) \/ /gm)].map(x=>x[1]);
  check("stdout",eq(roleNames,decoder.fixed_roles.map(x=>x.role)),"25 exact ordered roles");
  check("stdout",decoder.producer_sha256===H(raw["print_retained_diagnostics.py"]).sha256&&decoder.original_source_commit===null&&decoder.original_run_id===null,"actual official binding unfilled");
  check("future",p.actual_official_run===null&&p.actual_official_job===null&&p.actual_official_receipt===null&&p.actual_freezer_receipt===null,"no invented original future success");
  check("future",p.source_recompiles===0&&p.old_import_compiles===0&&p.old_proof_replays===0&&p.original_compile_decodes===1&&p.original_compile_intake_closed===true,"scope counts");
  return {schema:"p196-existing-pool-key-bridge-first-official-source-metadata-checks-v1",status:"PASS_SOURCE_METADATA_ONLY",checks:Object.values(counts).reduce((a,b)=>a+b,0),categories:counts,actual_json_selectors:selections,unchanged_functions:unchanged,full_expected_protected_keys:3004,subject_calls:0,freezer_calls:0,compiler_calls:0,checker_calls:0,proof_calls:0,original_log_calls:0,original_archive_calls:0,decoder_calls:0,source_only:true};
}
