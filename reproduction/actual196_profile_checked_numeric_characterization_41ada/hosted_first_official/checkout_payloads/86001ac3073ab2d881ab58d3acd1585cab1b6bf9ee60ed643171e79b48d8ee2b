function renderFixedNumericCertificateBatch(actual, source, hash, bytes) {
  "use strict";
  const need=(ok,message)=>{if(!ok)throw Error(message);};
  const dump=value=>JSON.stringify(value,null,2)+"\n";
  const normalized=value=>Array.isArray(value)?value.map(normalized):value&&typeof value==="object"?Object.fromEntries(Object.keys(value).sort().map(k=>[k,normalized(value[k])])):value;
  const same=(a,b,message)=>need(JSON.stringify(normalized(a))===JSON.stringify(normalized(b)),message);
  const parse=name=>{need(typeof actual[name]==="string","Actual original "+name+" bytes required");return JSON.parse(actual[name]);};
  need(actual.status==="ACTUAL_ORIGINAL_NUMERIC_CLAUSE_FULL_ACCEPTANCE_BOUND_SOURCE_ONLY" &&
       actual.target_compiler_calls===0 && actual.old_proof_replays===0,
       "Only genuine accepted dependency data, no target execution");
  const original=JSON.parse(source["plan.unbound.json"]);
  need(original.status==="INERT_PENDING_GENUINE_NUMERIC_CLAUSE_ACCEPTANCE" &&
       original.module_count===2 && original.endpoint_count===4,"Exact fixed inert batch");
  for(const row of original.frozen_source_files)
    need(typeof source[row.path]==="string" && hash(source[row.path])===row.sha256 &&
         bytes(source[row.path])===row.bytes,"Reviewed source bytes "+row.path);
  const primary=parse("primary"), compile=parse("compile"), official=parse("official"),
        invocation=parse("invocation"), review=parse("independent_review"), strict=parse("strict_acceptance"),
        binding=parse("base_binding"), inventory=parse("base_import_inventory"),
        inputs=parse("base_execution_inputs"), requirements=parse("requirements");
  const loop="P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNumericClause";
  const loopSource="396c21e61a45a61dd83653d2dac86168980e19267f67b09e250a467e86b42848";
  const known=JSON.parse(source["reference/known_85_import_inventory.json"]);
  const sortedPins=obj=>Object.fromEntries(Object.entries(obj).sort(([a],[b])=>a.localeCompare(b)));
  const eighty=Object.fromEntries(known.modules.map(r=>[r.module,{source:r.source_sha256,object:r.object_sha256}]));
  need(known.modules.length===85 && Object.keys(eighty).length===85 && !(loop in eighty),"Exact existing accepted eighty-five");
  same(sortedPins(primary.accepted_module_pins),sortedPins(eighty),"Original accepted NumericClause dependency identities");
  need(primary.status==="PASS" && primary.module_count===1 && primary.fresh_kernel_replays===1 &&
       primary.fresh_endpoint_audits===6 && (primary.incomplete_modules===0 || (Array.isArray(primary.incomplete_modules) && primary.incomplete_modules.length===0)) &&
       primary.modules.length===1,"Genuine NumericClause full original six-endpoint acceptance");
  const target=primary.modules[0];
  need(target.module===loop && target.source_sha256===loopSource &&
       /^[0-9a-f]{64}$/.test(target.object_sha256) && Number.isSafeInteger(target.object_bytes) &&
       target.object_bytes===391976 && target.object_sha256==="bd8bd67c01460d02da556ec74a62217d0aa3c2eb12c2f52b75d347c13bd3ed77" &&
       target.compile_receipt_sha256==="ddd04bc65345db60bb2411666c61ca28d6cf597fbfe78695d8dcd27b7f7c10d3","Original accepted NumericClause source/object");
  need(compile.status==="COMPILER_SUCCESS" && compile.returncode===0 &&
       compile.module===loop && compile.source_sha256===loopSource &&
       compile.object_sha256===target.object_sha256 && compile.object_bytes===target.object_bytes &&
       compile.protected_inputs_unchanged===true && compile.old_import_build===false &&
       compile.official_replay===false,"Original strict NumericClause compile");
  same(sortedPins(compile.protected_inputs_before),sortedPins(compile.protected_inputs_after),"Original compile protections");
  const base={...eighty,[loop]:{source:loopSource,object:target.object_sha256}};
  same(sortedPins(official.before),sortedPins(base),"Original same-object closure before");
  same(sortedPins(official.after),sortedPins(base),"Original same-object closure after");
  same(sortedPins(invocation.expected_closure),sortedPins(base),"Original wrapper closure");
  need(official.status==="PASS" && invocation.status==="PASS" &&
       official.module===loop && invocation.module===loop && official.source_recompile===false &&
       invocation.source_recompile===false && invocation.official_replays===1 &&
       invocation.fresh_endpoint_audits===6 && invocation.accepted_import_replays===0 &&
       invocation.official_receipt_sha256===hash(actual.official),"Genuine same-object official result");
  same(sortedPins(invocation.protected_before),sortedPins(invocation.protected_after),"Original official protections");
  need(typeof review.status==="string" && review.status.startsWith("PASS_") &&
       /^[0-9a-f]{40}$/.test(actual.root_acceptance_commit) &&
       /^[0-9a-f]{40}$/.test(actual.original_result_commit),"Actual independent acceptance and original result");
  need(hash(actual.strict_acceptance)==="95b82b2dacd6123ffc77dd24f7bc4a154f7dc5936cfa39132065140390a14b93" &&
       strict.status==="ROOT_ACCEPTED_ORIGINAL_STRICT_COMPILATION_OFFICIAL_PENDING" &&
       strict.source.sha256===loopSource && strict.source.bytes===12883 &&
       strict.object.sha256===target.object_sha256 && strict.object.bytes===target.object_bytes &&
       strict.compile_receipt.sha256===hash(actual.compile),"Original accepted strict bytes retained");
  const compiler="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023";
  const checker="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9";
  need(primary.compiler_sha256===compiler && primary.checker_sha256===checker &&
       compile.compiler_sha256===compiler && official.compiler_sha256===compiler &&
       official.checker_sha256===checker,"Same retained exact tools");
  need(target.compile_receipt_sha256===hash(actual.compile) &&
       target.official_receipt_sha256===hash(actual.official) &&
       target.invocation_receipt_sha256===hash(actual.invocation),"Exact original primary receipt roles");
  need(binding.status==="BOUND_ACTUAL_ORIGINAL_NUMERIC_CLAUSE_FULL_ACCEPTANCE" &&
       binding.accepted_dependency_count===86,"Actual base binding, not a candidate");
  for(const role of ["primary","compile","official","invocation","independent_review","strict_acceptance"])
    need(binding.roles[role].sha256===hash(actual[role]) && binding.roles[role].bytes===bytes(actual[role]),
         "Exact original acceptance role "+role);
  need(inventory.accepted_dependency_modules===86 && inventory.modules.length===86,
       "Actual eighty-six original accepted source/object pairs");
  const actualPins=Object.fromEntries(inventory.modules.map(r=>[r.module,{source:r.source_sha256,object:r.object_sha256}]));
  same(sortedPins(actualPins),sortedPins(base),"All and only actual accepted pairs");
  need(inputs.status==="FROZEN_ACCEPTED_IMPORTS_ONLY" && inputs.dependency_count===86 &&
       inputs.complete_closure_count===87 && Array.isArray(inputs.protected_files),
       "Exact first-stage accepted-only input map");
  const byPath={};
  for(const row of inputs.protected_files) {
    need(typeof row.path==="string" && row.path.startsWith("/workspace/scratch/41adaf5a294f/") &&
         !row.path.includes("/../") && !(row.path in byPath) &&
         /^[0-9a-f]{64}$/.test(row.sha256) && Number.isSafeInteger(row.bytes) && row.bytes>=0,
         "Canonical complete protected destination");
    byPath[row.path]=row;
  }
  const root="/workspace/scratch/41adaf5a294f/";
  const absolute=name=>name.startsWith("/")?name:root+name;
  const prior=JSON.parse(source["reference/known_2340_official_execution_inputs.json"]);
  need(prior.protected_files.length===2340,"Exact original retained input rows");
  for(const row of prior.protected_files)need(byPath[row.path]?.sha256===row.sha256,"No original input omitted");
  for(const map of [compile.protected_inputs_before,invocation.protected_before])
    for(const [path,pin]of Object.entries(map))need(byPath[absolute(path)]?.sha256===pin,"No original protection changed");
  need(requirements.workspace_root===root.slice(0,-1) && requirements.accepted_dependencies===86 &&
       requirements.target_closure===87 && requirements.required_paths===inputs.protected_files.length &&
       requirements.distinct_payloads===Object.keys(requirements.contents).length &&
       requirements.execution_inputs_sha256===hash(actual.base_execution_inputs),
       "Complete actual restoration scope and input binding");
  need(requirements.destinations.length===Object.keys(byPath).length,"One destination per protected row");
  const seen=new Set();
  for(const row of requirements.destinations) {
    need(!seen.has(row.path),"No duplicate restoration destination");seen.add(row.path);
    const expected=byPath[row.path], payload=requirements.contents[row.content_key];
    need(expected && expected.sha256===row.sha256 && expected.bytes===row.bytes &&
         row.sha256===row.content_key && payload?.sha256===row.sha256 && payload.bytes===row.bytes,
         "Exact source/object/evidence custody for every restoration destination");
  }
  for(const stage of original.stages) {
    const stem=root+"anchored_successor_normalization/native/lean/"+stage.module.replaceAll(".","/");
    need(!(stem+".lean" in byPath) && !(stem+".olean" in byPath),"No new-stage target exists among accepted imports");
    for(const key of ["actual_compile_receipt","actual_object","actual_official_receipt","actual_invocation","actual_stage_verification"])
      need(stage[key]===null,"Never invent a future stage pin");
  }
  const files={...source,"base_binding.json":actual.base_binding,
    "base_import_inventory.json":actual.base_import_inventory,
    "base_execution_inputs.json":actual.base_execution_inputs,"requirements.json":actual.requirements};
  for(const [role,row]of Object.entries(binding.roles))
    need(byPath[row.path]?.sha256===row.sha256 && byPath[row.path]?.bytes===row.bytes,"Original accepted evidence restored: "+role);
  const inheritedRequirements=JSON.parse(source["reference/known_2340_official_requirements.json"]);
  need(hash(source["reference/known_2340_official_requirements.json"])==="df5e935d9d740e372632fbaf654363e4a101df366c8df115a8ae326e2e60773a",
       "Exact original accepted NumericClause restoration custody");
  for(const [key,value]of Object.entries(inheritedRequirements.contents))
    same(requirements.contents[key],value,"No accepted original payload locator changed");
  same(requirements.artifacts,inheritedRequirements.artifacts,"Exact original artifact custody");
  same(requirements.runtime,inheritedRequirements.runtime,"Exact retained SDK/checker runtime");
  const edits=[];
  function render(from,to,bindings) {
    let text=source[from];need(typeof text==="string","Reviewed template "+from);
    for(const [token,value,count]of bindings) {
      const positions=[];for(let at=0;;){const p=text.indexOf(token,at);if(p<0)break;positions.push(p);at=p+token.length;}
      need(positions.length===count,"Exact binding token count "+token);
      const next=String(value),before=text;
      text=text.split(token).join(next);
      edits.push({template:from,output:to,token,value:next,positions,
        result_positions:positions.map((p,i)=>p+i*(next.length-token.length)),
        before_sha256:hash(before),after_sha256:hash(text)});
    }
    let inverse=text;
    for(const e of edits.filter(e=>e.output===to).reverse())
      for(const p of [...e.result_positions].reverse()) {
        need(inverse.slice(p,p+e.value.length)===e.value,"Literal inverse binding");
        inverse=inverse.slice(0,p)+e.token+inverse.slice(p+e.value.length);
      }
    need(inverse===source[from],"Full exact original template inverse");
    files[to]=text;
  }
  render("templates/restore_inputs.py.template","restore_inputs.py",[
    ["__BOUND_BASE_REQUIREMENTS_SHA256__",hash(actual.requirements),1],
    ["__BOUND_BASE_PROTECTED_PATHS__",inputs.protected_files.length,2],
    ["__BOUND_BASE_DISTINCT_PAYLOADS__",requirements.distinct_payloads,1]]);
  const stages=JSON.parse(JSON.stringify(original.stages));
  const plan={...original,status:"BOUND_NUMERIC_CLAUSE_ACCEPTANCE_PENDING_ROOT_ACTIVATION",
    actual_numeric_acceptance:{binding_sha256:hash(actual.base_binding),
      original_result_commit:actual.original_result_commit,root_acceptance_commit:actual.root_acceptance_commit,
      accepted_role_sha256:Object.fromEntries(["primary","official","invocation","independent_review"].map(k=>[k,hash(actual[k])]))},
    base_binding_sha256:hash(actual.base_binding),
    predecessor_full_acceptance_pending:false,
    base_execution_inputs_sha256:hash(actual.base_execution_inputs),
    base_inventory_sha256:hash(actual.base_import_inventory),
    actual_primary_schema:primary.schema,
    requirements_sha256:hash(actual.requirements),restorer_sha256:hash(files["restore_inputs.py"]),
    base_protected_paths:inputs.protected_files.length,base_distinct_payloads:requirements.distinct_payloads,
    binding_guard_sha256:hash(source["batch_binding.py"]),
    workflow_sha256:hash(source["workflow.yml.draft"]),helper_sha256:hash(source["replay_owned_module.py"]),
    stages,actual_run_id:null,actual_job_id:null,actual_source_commit:null,actual_artifact:null,
    independent_execution_review:null};
  delete plan.frozen_source_files;
  files["plan.json"]=dump(plan);
  render("templates/run_fixed_batch.py.template","run_fixed_batch.py",[
    ["__BOUND_FIXED_BATCH_PLAN_SHA256__",hash(files["plan.json"]),1]]);
  files["binding/actual_dependency_binding.json"]=dump({
    schema:"p196-fixed-numeric-certificate-chain-original-dependency-binding-v1",
    status:"ACTUAL_NUMERIC_CLAUSE_ACCEPTANCE_BOUND_SOURCE_ONLY",
    root_acceptance_commit:actual.root_acceptance_commit,original_result_commit:actual.original_result_commit,
    accepted_role_sha256:plan.actual_numeric_acceptance.accepted_role_sha256,
    base_dependencies:86,stage_closures:[87,88],substitutions:edits,exact_inverse:true,
    actual_new_stage_objects:[null,null],actual_new_stage_receipts:[null,null],
    restoration_calls:0,compiler_calls:0,official_replays:0,old_proof_replays:0,
    native_queries:0,activations:0,independent_execution_review:null});
  delete files["source_manifest.json"];
  files["source_manifest.json"]=dump({
    schema:"p196-fixed-numeric-certificate-chain-source-manifest-v1",
    status:"ACTUAL_NUMERIC_CLAUSE_ACCEPTANCE_BOUND_PENDING_ROOT_EXECUTION_REVIEW",
    files:Object.keys(files).sort().map(path=>({path,sha256:hash(files[path]),bytes:bytes(files[path])}))});
  return {files,status:plan.status,plan_sha256:hash(files["plan.json"]),
    coordinator_sha256:hash(files["run_fixed_batch.py"]),
    source_manifest_sha256:hash(files["source_manifest.json"]),
    protected_paths:inputs.protected_files.length,distinct_payloads:requirements.distinct_payloads,
    stages:2,endpoints:4,old_import_compiles:0,old_proof_replays:0,
    target_calls:0,activations:0};
}
