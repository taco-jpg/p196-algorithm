function auditFamilyFreezerMetadata(raw, originalFreezer, repairedFreezer, template, parentTemplate, shaText) {
  const checks=[], failures=[];
  const ck=(name,ok,detail=null)=>{checks.push({name,pass:ok===true,...(detail===null?{}:{detail})});if(ok!==true)failures.push(name);return ok===true;};
  const eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b));
  function sort(v){return Array.isArray(v)?v.map(sort):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])])):v;}
  const obj=v=>v!==null&&typeof v==="object"&&!Array.isArray(v);
  const int=v=>typeof v==="number"&&Number.isSafeInteger(v);
  const pin=v=>typeof v==="string"&&/^[0-9a-f]{64}$/.test(v);
  const canonical=p=>typeof p==="string"&&p.length>0&&!p.startsWith("/")&&!p.includes("\\")&&!p.split("/").some(x=>x===""||x==="."||x==="..");
  const J={};for(const [k,v]of Object.entries(raw)){try{J[k]=JSON.parse(v);}catch(e){ck("JSON parses: "+k,false);}}
  const ROOT="/workspace/scratch/41adaf5a294f",D=ROOT+"/profile_compact_clause_characterization/first_compile",G=D+"/official_gate",I=D+"/original_compile_evidence";
  const vars={ROOT,D,G,INTAKE:I,RC:ROOT+"/profile_rc_least_witness",REVERSE:ROOT+"/collector_reverse_correspondence",PROFILE:ROOT+"/inactive_tail_concrete_witness",NATIVE:ROOT+"/inactive_tail_canonicalization/native_witness",OLD:ROOT+"/inactive_tail_canonicalization",BRIDGE_ROOT:ROOT+"/anchored_reachable_constructor",REACH:ROOT+"/anchored_reachable_normalization",A:ROOT+"/anchored_successor_normalization"};
  vars.B=vars.A+"/native/lean";
  const constants=Object.fromEntries([...repairedFreezer.matchAll(/^([A-Z_]+) = '([^']*)'$/gm)].map(m=>[m[1],m[2]]));
  const C=constants, req=J.requirements, oldPlan=J.expected_plan, cr=J.compile;
  const dest=new Map(req.destinations.map(x=>[x.path,x]));
  ck("Exact original restoration counts",req.required_paths===2194&&req.distinct_payloads===1327&&dest.size===2194&&Object.keys(req.contents).length===1327);
  for(const r of req.destinations){
    ck("Canonical destination "+r.path,r.path.startsWith(ROOT+"/")&&canonical(r.path.slice(ROOT.length+1)));
    ck("Destination metadata "+r.path,pin(r.sha256)&&int(r.bytes)&&r.bytes>=0&&r.content_key===r.sha256);
    const c=req.contents[r.content_key];ck("Payload descriptor "+r.path,obj(c)&&c.sha256===r.sha256&&c.bytes===r.bytes);
  }
  function file(p,expected=null,bytes=null,label=p){const r=dest.get(p);ck("Available pinned path "+label,!!r);if(!r)return null;
    if(expected!==null)ck("Expected path hash "+label,r.sha256===expected);
    if(bytes!==null)ck("Expected path bytes "+label,r.bytes===bytes);
    return r;
  }
  const literalBlock=originalFreezer.slice(originalFreezer.indexOf("    for path, pin in ["),originalFreezer.indexOf("        need(sha(path) == pin"));
  const literalRows=[...literalBlock.matchAll(/\(([A-Z_]+)\s*\/\s*'([^']+)',\s*(?:'([0-9a-f]{64})'|([A-Z_]+))\)/g)];
  ck("All 41 literal file reads enumerated",literalRows.length===41);
  for(const m of literalRows)file(vars[m[1]]+"/"+m[2],m[3]||C[m[4]]);
  const runtimeKeys=["compiler_sha256","checker_sha256"];
  for(const [name,count,endpoints]of [["bridge",1,3],["reachable",3,7],["anchored",4,16],["inactive",1,14],["native",1,5],["profile",1,9],["reverse",1,4],["rc",1,8]]){
    const r=J[name];ck("Accepted base report "+name,r.status==="PASS"&&r.module_count===count&&r.fresh_kernel_replays===count&&r.fresh_endpoint_audits===endpoints&&r.incomplete_modules===0);
    ck("Accepted runtime "+name,r.compiler_sha256===C.COMPILER&&r.checker_sha256===C.CHECKER);
    ck("Accepted module rows "+name,Array.isArray(r.modules)&&r.modules.every(x=>typeof x.module==="string"&&pin(x.source_sha256)&&pin(x.object_sha256)));
  }
  let allowed={...J.reachable.accepted_module_pins};
  const addRows=(rows,label)=>{for(const r of rows){const p={source:r.source_sha256,object:r.object_sha256};ck("Nonconflicting module "+label+":"+r.module,!allowed[r.module]||eq(allowed[r.module],p));allowed[r.module]=p;}};
  addRows([...J.reachable.modules,...J.anchored.modules],"old");
  ck("Accepted49 exact Bridge",Object.keys(allowed).length===49&&eq(allowed,J.bridge.accepted_module_pins));
  addRows(J.bridge.modules,"bridge");ck("Accepted50 exact InactiveTail",Object.keys(allowed).length===50&&eq(allowed,J.inactive.accepted_module_pins));
  addRows(J.inactive.modules,"inactive");ck("Accepted51",Object.keys(allowed).length===51);
  for(const [name,n,before,after]of [["recovery",15,51,66],["extra",9,67,76]]){
    const r=J[name];ck("Original restoration status "+name,r.status==="PASS_EXACT_SOURCE_OBJECT_RESTORATION"&&r.module_count===n&&new Set(r.modules).size===n&&r.protected_files.length===n*2);
    ck("Original restoration unchanged "+name,eq(r.prior_protected_inputs_before,r.prior_protected_inputs_after)&&r.prior_protected_inputs_unchanged===true);
    const zeros=name==="recovery"?["source_compilations","official_replays","accepted_proof_replays","ledger_writes"]:["source_compilations","official_replays","finite_table_rechecks","solver_queries","ledger_writes"];
    ck("Original restoration zero calls "+name,zeros.every(k=>r[k]===0));
    ck("Original restoration history "+name,(name==="recovery"?r.historical_traces_or_acceptance_keys_reassigned:r.historical_keys_or_traces_reassigned)===false);
    if(name==="extra")ck("Original additional scope",r.complete_dependency_count===76&&r.complete_closure_count===77&&Object.keys(r.prior_protected_inputs_before).length===182);
    ck("Original restoration input count "+name,Object.keys(allowed).length===before);
    const pairs={};for(const e of r.protected_files){ck("Restored pair entry "+name+":"+e.module+":"+e.kind,r.modules.includes(e.module)&&["source","object"].includes(e.kind)&&pin(e.sha256)&&!(pairs[e.module]&&Object.hasOwn(pairs[e.module],e.kind)));(pairs[e.module]??={})[e.kind]=e.sha256;}
    for(const [m,p]of Object.entries(pairs)){ck("Restored disjoint complete pair "+m,eq(Object.keys(p).sort(),["object","source"])&&!Object.hasOwn(allowed,m));allowed[m]=p;}
    ck("Restored complete set "+name,eq(Object.keys(pairs).sort(),[...r.modules].sort())&&Object.keys(allowed).length===after);
    if(name==="recovery"){ck("Accepted66 exact Native",eq(allowed,J.native.accepted_module_pins));addRows(J.native.modules,"native");}
    else ck("Accepted76 extra identities",eq(allowed,r.accepted_dependency_identities));
  }
  for(const [name,n,next]of [["profile",76,"reverse"],["reverse",77,"rc"],["rc",78,null]]){
    ck("Ancestor import equality "+name,Object.keys(allowed).length===n&&eq(allowed,J[name].accepted_module_pins));addRows(J[name].modules,name);
    if(next)ck("Next accepted scope "+next,eq(allowed,J[next].accepted_module_pins));
  }
  ck("79 accepted ancestors",Object.keys(allowed).length===79);
  const ancestor={...allowed},contracts=J.contracts;
  ck("Two-parent contract",contracts.status==="BOUND_ACTUAL_CHARACTERIZATION_COMPACT_ACCEPTANCE"&&contracts.module===C.MOD&&contracts.source_sha256===C.SOURCE&&contracts.dependency_count===86&&contracts.target_closure===87&&eq(Object.keys(contracts.groups).sort(),["characterization","compact"]));
  const normalized={};let common=null,targets={};
  for(const group of ["characterization","compact"]){
    const o=J[group+"_primary"],a=J[group+"_review"],c=contracts.groups[group];
    ck("Original parent schema "+group,o.schema===c.primary_schema&&o.status===c.primary_status&&Array.isArray(o.modules)&&o.modules.length===1);
    ck("Original parent raw pins "+group,shaText(raw[group+"_primary"]).sha256===c.primary_sha256&&shaText(raw[group+"_review"]).sha256===c.independent_review_sha256);
    let r={...o},row={...o.modules[0]};
    if(group==="characterization"){
      ck("Characterization acceptance",o.status==="PASS"&&a.status==="PASS_PROFILE_SEPARATOR_CHARACTERIZATION_ORIGINAL_FULL_ACCEPTANCE");
      r.plan_sha256=row.plan_sha256;r.wrapper_sha256=row.wrapper_sha256;
    }else{
      ck("Compact full acceptance",o.status===row.status&&o.status==="FULL_KERNEL_PASS"&&o.full_kernel_acceptance===true&&o.source_recompile===false&&eq(o.incomplete_official_modules,[])&&a.status==="PASS_PROFILE_COMPACT_TRANSITION_SEPARATOR_ORIGINAL_FULL_ACCEPTANCE");
      ck("Compact complete protection maps",int(o.complete_recovery_protected_key_count)&&o.complete_recovery_protected_key_count===Object.keys(o.complete_recovery_protected_inputs).length&&o.complete_recovery_protected_key_count===a.recovery_protected_paths&&o.original_official_protected_key_count===Object.keys(o.protected_inputs).length&&o.original_official_protected_key_count===a.original_official_protection_entries);
      Object.assign(r,{status:"PASS",accepted_dependency_modules:o.accepted_import_module_count,accepted_dependency_compiles:o.old_import_compiles,accepted_dependency_replays:o.old_proof_replays,source_recompiles_during_official_gate:0,incomplete_modules:0,protected_file_count:o.original_official_protected_key_count,plan_sha256:a.original_plan_sha256,wrapper_sha256:a.recovery_wrapper_sha256,additional_protected_inputs:o.complete_recovery_protected_inputs});
      row.endpoints=row.endpoints.map(n=>row.namespace+"."+n);row.invocation_receipt_sha256=row.official_invocation_sha256;
    }
    r.modules=[row];normalized[group]=r;
    ck("Normalized accepted parent "+group,r.status==="PASS"&&r.module_count===1&&r.fresh_kernel_replays===1&&r.fresh_endpoint_audits===c.endpoints.length&&["incomplete_modules","accepted_dependency_compiles","accepted_dependency_replays","source_recompiles_during_official_gate"].every(k=>r[k]===0)&&r.compiler_sha256===C.COMPILER&&r.checker_sha256===C.CHECKER&&r.plan_sha256===c.plan_sha256&&r.wrapper_sha256===c.wrapper_sha256&&Object.keys(r.accepted_module_pins).length===84&&c.accepted_dependencies===84);
    ck("Ancestor subset "+group,Object.entries(ancestor).every(([m,p])=>eq(r.accepted_module_pins[m],p)));
    if(common===null)common={...r.accepted_module_pins};else ck("Exact common84",eq(common,r.accepted_module_pins));
    ck("Exact original parent row "+group,row.module===c.module&&!common[c.module]&&!targets[c.module]&&eq(row.endpoints,c.endpoints)&&["source_sha256","source_bytes","object_sha256","object_bytes","compile_receipt_sha256"].every(k=>row[k]===c[k]));
    targets[c.module]={source:row.source_sha256,object:row.object_sha256};
  }
  allowed={...common,...targets};ck("Accepted union86",Object.keys(common).length===84&&Object.keys(targets).length===2&&Object.keys(allowed).length===86);
  const inventory=J.inventory,spec=J.endpoint;
  ck("Inventory 86/87",inventory.accepted_dependency_modules===86&&inventory.prospective_total_module_closure===87&&inventory.old_import_compiles===0&&inventory.old_import_replays===0&&inventory.module===C.MOD&&inventory.modules.length===86);
  ck("One exact endpoint",spec.module===C.MOD&&spec.source_sha256===C.SOURCE&&spec.namespace===C.NS&&spec.module_count===1&&spec.endpoint_count===1&&spec.endpoints.length===1&&spec.endpoints.every(e=>typeof e==="string"&&e.length>0&&!e.includes(".")));
  ck("Exact accepted inventory modules",eq(inventory.modules.map(r=>r.module).sort(),Object.keys(allowed).sort()));
  const originalMap=Object.fromEntries(J.inputs.protected_files.map(r=>[r.path,r.sha256]));
  ck("Original1895 entries",J.inputs.protected_files.length===1895&&Object.keys(originalMap).length===1895);
  const source=vars.B+"/"+C.MOD.replaceAll(".","/")+".lean",object=source.replace(/\.lean$/,".olean");
  file(source,C.SOURCE,2761);file(object,C.OBJECT,40872);
  const targetMap={...originalMap,[source]:C.SOURCE};
  ck("Original compile protected map1896",Object.keys(targetMap).length===1896&&eq(cr.protected_inputs_before,targetMap)&&eq(cr.protected_inputs_after,targetMap)&&cr.protected_inputs_unchanged===true);
  ck("Strict compile original status",cr.module===C.MOD&&cr.source_sha256===C.SOURCE&&cr.status==="COMPILER_SUCCESS"&&cr.returncode===0&&cr.object_sha256===C.OBJECT&&cr.object_bytes===40872&&cr.harness_sha256===C.HARNESS&&cr.compiler_sha256===C.COMPILER&&cr.official_replay===false&&cr.old_import_build===false&&cr.virtual_memory_limit_bytes===8589934592&&cr.timeout_seconds===60);
  const graph={},closure={};
  for(const r of inventory.modules){
    const sp=vars.B+"/"+r.module.replaceAll(".","/")+".lean",op=sp.replace(/\.lean$/,".olean");
    ck("Canonical module pair "+r.module,ROOT+"/"+r.source===sp&&ROOT+"/"+r.object===op&&eq(allowed[r.module],{source:r.source_sha256,object:r.object_sha256})&&Array.isArray(r.direct_p196_imports));
    file(sp,r.source_sha256,r.source_bytes);file(op,r.object_sha256,r.object_bytes);
    ck("Compile-time import pair "+r.module,cr.protected_inputs_before[sp]===r.source_sha256&&cr.protected_inputs_before[op]===r.object_sha256);
    graph[r.module]=r.direct_p196_imports;closure[r.module]=allowed[r.module];
  }
  graph[C.MOD]=inventory.direct_p196_imports;closure[C.MOD]={source:C.SOURCE,object:C.OBJECT};
  const reached=new Set(),todo=[C.MOD];while(todo.length){const n=todo.pop();if(reached.has(n))continue;reached.add(n);if(!Array.isArray(graph[n])){ck("Known import node "+n,false);continue;}todo.push(...graph[n]);}
  ck("Exact graph closure87",reached.size===87&&eq([...reached].sort(),Object.keys(closure).sort()));
  const derivation=J.wrapper_derivation;
  ck("Genuine wrapper derivation schema",derivation.schema==="p196-compact-clause-characterization-official-template-exact-derivation-v1"&&derivation.parent_sha256===C.PARENT_TEMPLATE&&derivation.template_sha256===C.TEMPLATE&&derivation.template_bytes===shaText(template).bytes&&derivation.forward_exact===true&&derivation.inverse_exact===true&&derivation.operations.length===11);
  let inverse=template;
  for(let i=derivation.operations.length-1;i>=0;i--){const e=derivation.operations[i];ck("Inverse intermediate "+i,shaText(inverse).sha256===e.after_sha256);ck("Inverse operation shape "+i,int(e.count)&&e.count>0&&Array.isArray(e.new_positions)&&e.new_positions.length===e.count&&eq(e.new_positions,[...new Set(e.new_positions)].sort((a,b)=>a-b))&&e.new_positions.every(int)&&typeof e.old==="string"&&typeof e.new==="string");
    for(const p of [...e.new_positions].reverse()){ck("Inverse exact segment "+i+":"+p,inverse.slice(p,p+e.new.length)===e.new);inverse=inverse.slice(0,p)+e.old+inverse.slice(p+e.new.length);}
    ck("Inverse parent hash "+i,shaText(inverse).sha256===e.before_sha256);
  }
  ck("Exact whole wrapper inverse",inverse===parentTemplate&&shaText(parentTemplate).sha256===C.PARENT_TEMPLATE);
  let forward=parentTemplate;
  for(let i=0;i<derivation.operations.length;i++){const e=derivation.operations[i];ck("Forward intermediate "+i,shaText(forward).sha256===e.before_sha256&&e.old_positions.length===e.count);
    for(const p of [...e.old_positions].reverse()){ck("Forward exact segment "+i+":"+p,forward.slice(p,p+e.old.length)===e.old);forward=forward.slice(0,p)+e.new+forward.slice(p+e.old.length);}
    ck("Forward output hash "+i,shaText(forward).sha256===e.after_sha256);
  }
  ck("Exact whole wrapper forward",forward===template&&shaText(template).sha256===C.TEMPLATE);
  const report=J.report,readback=J.readback,decode=J.decode,review=J.compiled_review,sr=J.scope_review;
  ck("Original compiled-only report values",report.status==="COMPILED_ONLY_OFFICIAL_PENDING"&&report.source_commit==="c97a4fb0b2809452ba760c1c2bd03193efd26707"&&report.run_id===51846866627&&report.run_attempt===1&&report.compile_receipt_sha256===C.COMP&&report.source_sha256===C.SOURCE&&report.object_sha256===C.OBJECT&&report.object_bytes===40872&&eq(report.complete_closure,closure)&&report.accepted_dependencies===86&&report.compile_helper_invocations===1&&report.new_target_compilations===1&&["old_import_compiles","old_proof_replays","official_replays","fresh_imported_axiom_audits"].every(k=>report[k]===0)&&report.full_kernel_acceptance===false&&report.original_source_boundary==="SOURCE_ONLY_PREPARATION_HISTORY_PRESERVED");
  ck("Original byte-readback values",readback.status==="PASS_ORIGINAL_STRICT_COMPILE_BYTE_READBACK_OFFICIAL_PENDING"&&readback.original_run_id===51846866627&&readback.original_job_id===160290331312&&readback.original_source_commit===report.source_commit&&readback.source_sha256===C.SOURCE&&readback.compile_receipt_sha256===C.COMP&&readback.object_sha256===C.OBJECT&&readback.object_bytes===40872&&readback.compiled_only_report_sha256===C.COMPILED_REPORT&&readback.compiler_log_sha256===cr.compiler_log_sha256&&readback.original_inputs===1895&&readback.original_protection_entries===1896&&readback.accepted_dependencies===86&&readback.target_closure===87&&["artifact_downloads","archive_scans","compiler_calls_here","checker_calls_here","official_replays","fresh_imported_axiom_audits"].every(k=>readback[k]===0)&&readback.full_kernel_acceptance===false);
  ck("Original decode values",decode.status==="PASS_EXACT_ORIGINAL_DIAGNOSTIC_CUSTODY"&&decode.original_run_id===51846866627&&decode.original_job_id===160290331312&&decode.original_source_commit===report.source_commit&&decode.decoder_invocations===1&&decode.original_log_fetches===1&&decode.artifact_downloads===0&&decode.archive_scans===0&&decode.proof_calls===0&&decode.files_exported===20&&decode.planned_roles===23&&decode.frames===1254&&decode.records.length===23&&decode.original_log_sha256===C.ORIGINAL_STDOUT);
  ck("Original Root compiled-only review values",review.status==="ACCEPTED_ORIGINAL_STRICT_COMPILE_BYTES_OFFICIAL_PENDING"&&review.reviewed_commit==="13f3f36cf7569285b671d76199bf744e5b9bcf8e"&&review.readback_commit==="ce69bf87251f95f42c0536a0e0b6d8089104f169"&&review.source.sha256===C.SOURCE&&review.source.bytes===2761&&review.object.sha256===C.OBJECT&&review.object.bytes===40872&&review.compile_receipt.sha256===C.COMP&&review.original_compile.source_commit===report.source_commit&&review.original_compile.run_id===51846866627&&review.original_compile.job_id===160290331312&&review.original_compile.attempt===1&&review.current_before_after_1896_exact===true&&review.original_1895_protection_keys_and_values_retained===true&&review.accepted_dependencies===86&&review.complete_closure===87&&review.official_replays===0&&review.fresh_imported_endpoint_audits===0&&review.full_kernel_acceptance===false);
  ck("Exact accepted scope review values",sr.status==="PASS_PROFILE_COMPACT_CLAUSE_CHARACTERIZATION_FIRST_OFFICIAL_SCOPE_TEMPLATE_SOURCE"&&sr.scope_sha256===C.SCOPE&&sr.template_sha256===C.TEMPLATE&&sr.helper_sha256===C.HELPER&&sr.source_sha256===C.SOURCE&&sr.module_count===1&&sr.endpoint_count===1&&sr.actual_plan_bound===false&&sr.proof_calls===0);
  const ready=D+"/hosted_runtime/NATIVE_RUNTIME_READY.json",fresh=D+"/hosted_official_runtime";
  ck("Original READY and fresh runtime separate",!Object.hasOwn(originalMap,ready)&&![...dest.keys()].some(p=>p===fresh||p.startsWith(fresh+"/")));
  file(ready,C.ORIGINAL_RUNTIME_READY,4093);file(I+"/original_stdout/native_runtime_ready.json",C.ORIGINAL_RUNTIME_READY,4093);
  const files={};
  function keep(p,hash=null,bytes=null){const r=file(p,hash,bytes);if(!r)return;const key=p.slice(ROOT.length+1),value={sha256:r.sha256,bytes:r.bytes};ck("No conflicting kept path "+key,!files[key]||eq(files[key],value));files[key]=value;}
  for(const [p,h]of Object.entries(targetMap))keep(p,h);
  for(const rep of [J.reverse,J.rc,...Object.values(normalized)])for(const [p,h]of Object.entries(rep.protected_inputs))keep(p.startsWith("/")?p:ROOT+"/"+p,h);
  for(const rep of Object.values(normalized))for(const [p,h]of Object.entries(rep.additional_protected_inputs||{}))keep(p.startsWith("/")?p:ROOT+"/"+p,h);
  for(const row of J.reverse_manifest.files){ck("Reverse manifest path "+row.path,canonical(row.path));keep(vars.REVERSE+"/accepted_result/"+row.path,row.sha256);}
  keep(vars.REVERSE+"/accepted_result/accepted_result_manifest.json");
  const custody=J.custody;
  ck("Original custody schema values",custody.status==="ORIGINAL_STRICT_COMPILE_SUCCESS_PENDING_ROOT_ACCEPTANCE_AND_OFFICIAL_GATE"&&custody.source_commit===report.source_commit&&custody.run_id===51846866627&&custody.job_id===160290331312&&custody.attempt===1&&custody.artifact_downloads===0&&custody.archive_scans===0&&custody.original_body_count===20&&custody.original_role_count===23&&custody.files.length===41&&custody.file_count===41);
  const seen=new Set(),selected={};
  for(const e of custody.files){ck("Original custody entry "+e.path,canonical(e.path)&&!seen.has(e.path)&&pin(e.sha256)&&int(e.bytes)&&e.bytes>=0);seen.add(e.path);keep(I+"/"+e.path,e.sha256,e.bytes);
    const parts=e.path.split("/");if(parts.length===2&&parts[0]==="original_stdout"){const role=parts[1].split(".")[0];ck("Unique selected role "+role,!Object.hasOwn(selected,role));selected[role]=e;}}
  const records=J.stdout_inventory.records,present=new Set(),absent=new Set();
  ck("Original role counts",Object.keys(selected).length===20&&records.length===23&&new Set(records.map(r=>r.role)).size===23);
  for(const r of records){if(r.status==="EXACT_RAW_BYTES"){ck("Original present role "+r.role,!!selected[r.role]&&!present.has(r.role)&&selected[r.role].sha256===r.sha256&&selected[r.role].bytes===r.bytes);present.add(r.role);}else{ck("Original absent role "+r.role,r.status==="ABSENT_FROM_THIS_EXECUTION");absent.add(r.role);}}
  ck("Complete original role observations",eq([...present].sort(),Object.keys(selected).sort())&&eq([...absent].sort(),["coordinator_failure","native_runtime_failed","restoration_failure"]));
  ck("Original selected receipt/log/object identities",selected.compiler_stage_receipt.sha256===C.COMP&&selected.compiler_workspace_receipt.sha256===C.COMP&&selected.compiler_stage_log.sha256===cr.compiler_log_sha256&&selected.compiler_workspace_log.sha256===cr.compiler_log_sha256&&selected.compiler_stage_source_snapshot.sha256===C.SOURCE&&selected.compiler_stage_object.sha256===C.OBJECT&&selected.compiler_stage_object.bytes===40872);
  for(const [name,base,n,h]of [["scope_manifest",G+"/history/accepted_scope_preparation",33,C.SCOPE_MANIFEST],["phase_manifest",D+"/original_hosted_compile_source",88,C.PHASE_MANIFEST]]){
    const m=J[name],seen=new Set();ck("Complete manifest count "+name,Array.isArray(m.files)&&m.files.length===n);
    for(const e of m.files){ck("Source manifest path "+name+":"+e.path,canonical(e.path)&&!seen.has(e.path)&&pin(e.sha256)&&int(e.bytes)&&e.bytes>0);seen.add(e.path);keep(base+"/"+e.path,e.sha256,e.bytes);}
    keep(base+"/source_manifest.json",h);
  }
  for(const m of Object.keys(closure)){keep(vars.B+"/"+m.replaceAll(".","/")+".lean",closure[m].source);keep(vars.B+"/"+m.replaceAll(".","/")+".olean",closure[m].object);}
  for(const p of dest.keys()){
    const inDirs=[D+"/compile_preparation_history/",D+"/compile_history/",D+"/source_packet/",D+"/harness/history/",D+"/prepared_source/",D+"/hosted_first_compile/",D+"/original_hosted_compile_source/",I+"/",D+"/actual_dependency_evidence/",G+"/history/"].some(dir=>p.startsWith(dir));
    if(inDirs)keep(p);
  }
  const explicit=originalFreezer.slice(originalFreezer.indexOf("    for path in [REVERSE"),originalFreezer.indexOf("    for directory in ["));
  for(const m of explicit.matchAll(/([A-Z_]+)\s*\/\s*'([^']+)'/g))keep(vars[m[1]]+"/"+m[2]);
  keep(G+"/freeze_actual_plan.py");
  keep(I+"/custody_manifest.json",C.EVIDENCE_MANIFEST);keep(I+"/root_compiled_only_review.json",C.COMPILED_REVIEW);keep(ready,C.ORIGINAL_RUNTIME_READY,4093);
  for(const suffix of ["compiled_result_publication_readback.json","publication_history/git_log_readback_transport_incident.json","publication_history/object_helper_return_shape_incident.json","publication_history/git_identity_checks.json","publication_history/git_identity_helper.js"])keep(I+"/"+suffix);
  ck("Independently selected exact2131 strict files",Object.keys(files).length===2131&&eq(files,oldPlan.files));
  ck("Expected strict original module and closure",oldPlan.module_count===1&&oldPlan.endpoint_count===1&&oldPlan.accepted_import_module_count===86&&eq(oldPlan.accepted_module_pins,allowed)&&eq(oldPlan.closures.ProfileCompactClauseCharacterization,closure));
  const failure=J.original_failure;
  ck("Original failure zero-proof boundary",failure.phase==="ACTUAL_METADATA_ONLY_FREEZE"&&failure.metadata_freezer_invocations===1&&failure.official_wrapper_invocations===0&&failure.target_source_compilations===0&&failure.old_import_compiles===0&&failure.old_proof_replays===0&&failure.no_automatic_retry===true);
  return {schema:"p196-family-repaired-freezer-json-consumer-audit-v1",status:failures.length?"FAIL_METADATA_AUDIT":"PASS_DATA_ONLY_CONSUMER_AND_PATH_AUDIT",checks:checks.length,failures,results:checks,allowed,closure,normalized,selected_files:files,subject_program_calls:0,freezer_calls:0,AST_calls:0,proof_calls:0,original_log_calls:0,archive_calls:0};
}
