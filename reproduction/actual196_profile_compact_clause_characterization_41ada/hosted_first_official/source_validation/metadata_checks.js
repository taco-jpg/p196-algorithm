function auditHostedStaticInterfaces(packet,descriptors,fixtures,shaText) {
 const results=[],failures=[],future=[],get=p=>JSON.parse(packet[p]);
 const check=(name,pass,details)=>{results.push({name,pass:pass===true,...(details?{details}: {})});if(pass!==true)failures.push(name);};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),int=x=>typeof x==="number"&&Number.isSafeInteger(x),hash=x=>typeof x==="string"&&/^[0-9a-f]{64}$/.test(x);
 const plan=get("plan.json"),req=get("requirements.json"),strict=get("expected/plan.json"),manifest=get("source_manifest.json"),parent=get("history/parent_source_inventory.json"),inventory=JSON.parse(fixtures.inventory),inputs=JSON.parse(fixtures.inputs),report=JSON.parse(fixtures.report);
 const coordinator=packet["run_first_official.py"],restorer=packet["restore_inputs.py"],wrapper=packet["expected/run_first_replay.py"];
 const byPath=new Map(descriptors.map(r=>[r.path,r])),dest=new Map(req.destinations.map(r=>[r.path,r]));
 const named={
 "requirements_sha256":"requirements.json","restorer_sha256":"restore_inputs.py","freezer_sha256":"reference/freezer.py","official_plan_sha256":"expected/plan.json","wrapper_sha256":"expected/run_first_replay.py","template_sha256":"reference/run_first_replay.py.template","workflow_sha256":"workflow.yml.draft","diagnostic_printer_sha256":"print_retained_diagnostics.py","runtime_restorer_sha256":"helpers/restore_runtime_portable.py","artifact_downloader_sha256":"helpers/download_bootstrap_artifacts.py","parent_source_inventory_sha256":"history/parent_source_inventory.json","freezer_source_review_sha256":"independent_freezer_source_review.json","original_intake_review_sha256":"independent_compiled_evidence_review.json","scope_template_review_sha256":"independent_scope_template_review.json"
 };
 for(const [key,path]of Object.entries(named)){const d=byPath.get(path);check("Named plan digest "+key,!!d&&hash(plan[key])&&plan[key]===d.sha256);if(typeof packet[path]==="string")check("Named raw bytes "+path,shaText(packet[path]).sha256===d?.sha256&&shaText(packet[path]).bytes===d?.bytes);}
 const constants=(s)=>Object.fromEntries([...s.matchAll(/^([A-Z_]+) = '([0-9a-f]{64})'$/gm)].map(m=>[m[1],m[2]]));
 const cc=constants(coordinator),rc=constants(restorer),wc=constants(wrapper);
 check("Coordinator literal current plan",cc.PLAN_SHA===shaText(packet["plan.json"]).sha256);
 check("Restorer literal current requirements",rc.REQUIREMENTS_SHA===shaText(packet["requirements.json"]).sha256);
 check("Restorer exact runtime helper",rc.RUNTIME_RESTORER_SHA===plan.runtime_restorer_sha256);
 check("Restorer exact downloader",rc.DOWNLOADER_SHA===plan.artifact_downloader_sha256);
 check("Wrapper literal strict plan",wc.PLAN_SHA===shaText(packet["expected/plan.json"]).sha256);
 check("Wrapper helper pin",wc.HELPER_SHA===plan.helper_sha256);
 check("Source manifest schema",manifest.schema==="p196-hosted-compact-clause-characterization-official-source-manifest-v1"&&Array.isArray(manifest.files)&&new Set(manifest.files.map(r=>r.path)).size===manifest.files.length);
 for(const r of manifest.files){const d=byPath.get(r.path);check("Current source manifest member "+r.path,!!d&&d.sha256===r.sha256&&d.bytes===r.bytes);}
 check("Exact inherited89 source files",parent.commit===plan.compile_preparation_commit&&parent.prefix===plan.parent_source_prefix&&parent.files.length===89&&parent.files.every(r=>typeof r.path==="string"&&hash(r.sha256)&&int(r.bytes)&&r.bytes>=0));
 check("Fixed scope and counts",plan.accepted_dependencies===86&&plan.target_closure===87&&plan.original_protected_paths===1895&&plan.original_compile_protection_entries===1896&&plan.protected_paths===2194&&plan.distinct_payloads===1327&&plan.official_plan_files===2131&&plan.actual_official_expected_protection_entries===2303);
 check("Exact current restoration shape",req.destinations.length===2194&&dest.size===2194&&Object.keys(req.contents).length===1327&&req.required_paths===2194&&req.accepted_dependencies===86&&req.target_closure===87);
 check("Original strict same-object pin",plan.source_sha256===strict.modules[0].source_sha256&&plan.object_sha256===strict.modules[0].object_sha256&&plan.object_bytes===40872&&plan.compile_receipt_sha256===strict.modules[0].compile_receipt_sha256&&report.object_sha256===plan.object_sha256&&report.compile_receipt_sha256===plan.compile_receipt_sha256);
 check("Exact qualified endpoint",same(plan.endpoints,strict.modules[0].endpoints.map(e=>strict.modules[0].namespace+"."+e))&&plan.endpoints.length===1);
 check("Actual inventory direct imports",same(inventory.direct_p196_imports,["P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileSeparatorCharacterization","P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactTransitionSeparator"])&&inventory.accepted_dependency_modules===86&&inventory.prospective_total_module_closure===87);
 const root="/workspace/scratch/41adaf5a294f/",gate=root+"profile_compact_clause_characterization/first_compile/official_gate/";
 for(const [key,path]of Object.entries({harness_sha256:"harness/compile_new_module.py",execution_inputs_sha256:"harness/execution_inputs.json",inventory_sha256:"harness/import_inventory.json",endpoint_plan_sha256:"harness/endpoint_plan.json",compiled_report_sha256:"hosted_first_compile/compiled_only_report.json"})){
  const p=root+"profile_compact_clause_characterization/first_compile/"+path,d=dest.get(p);check("Runtime named plan file "+key,!!d&&plan[key]===d.sha256);
 }
 check("Runtime corrected freezer",dest.get(gate+"freeze_actual_plan.py")?.sha256===plan.freezer_sha256);
 check("Strict files and restored descriptors",Object.entries(strict.files).every(([p,r])=>dest.get(root+p)?.sha256===r.sha256&&dest.get(root+p)?.bytes===r.bytes));
 const typeFields=(o,keys)=>o&&keys.every(k=>Object.hasOwn(o,k));
 for(const [key,c]of Object.entries(req.contents)){
   check("Payload identity "+key,key===c.sha256&&hash(c.sha256)&&int(c.bytes)&&c.bytes>=0);
   if(c.kind==="git_blob")check("Git payload schema "+key,typeFields(c,["repository","blob","sha256","bytes"])&&c.repository==="taco-jpg/p196-algorithm"&&/^[0-9a-f]{40}$/.test(c.blob));
   else if(c.kind==="runtime_manifest_field")check("Runtime field schema "+key,["lean_path","checker_path"].includes(c.field));
   else if(c.kind==="artifact_member"){
    const a=req.artifacts.find(a=>a.artifact_id===c.artifact_id);check("Artifact payload schema "+key,!!a&&a.sha256===c.artifact_sha256&&(typeof c.member==="string"||typeFields(c,["manifest_name","manifest_sha256","member_relative_to_manifest"])));
   }else if(["gzip_decode","zip_member","base64_zip_member"].includes(c.kind)){
    check("Carrier payload schema "+key,typeFields(c,["carrier"])&&c.carrier.repository==="taco-jpg/p196-algorithm"&&/^[0-9a-f]{40}$/.test(c.carrier.blob)&&hash(c.carrier.sha256)&&int(c.carrier.bytes)&&c.carrier.bytes>=0&&(c.kind==="gzip_decode"||typeof c.member==="string"));
   }else check("Known payload kind "+key,false,c.kind);
 }
 for(const d of req.destinations){const c=req.contents[d.content_key];check("Every destination payload pair "+d.path,!!c&&d.sha256===c.sha256&&d.bytes===c.bytes);}
 check("Restoration byte aggregates",req.required_bytes===req.destinations.reduce((n,r)=>n+r.bytes,0)&&req.unique_bytes===Object.values(req.contents).reduce((n,r)=>n+r.bytes,0));
 for(const a of req.artifacts)check("Artifact metadata schema "+a.artifact_id,typeFields(a,["artifact_id","file_name","sha256","bytes"])&&int(a.artifact_id)&&hash(a.sha256)&&int(a.bytes));
 check("Exact runtime data schema",typeFields(req.runtime,["manifest_sha256","bundle_sha256","compiler_sha256","checker_sha256"])&&req.runtime.compiler_sha256===strict.compiler_sha256&&req.runtime.checker_sha256===strict.checker_sha256);
 const roleFixture={plan,requirements:req,inputs,inventory,original:report,parent_inventory:parent,manifest,frozen:strict};
 const producerFields={
  freeze:["status","plan_sha256","wrapper_sha256","object_sha256","compile_receipt_sha256","compiler_calls","checker_calls","old_proof_replays"],
  restored:["status","requirements_sha256","p196_compilations","p196_replays","original_protected_paths","actual_compile_protected_paths","compiled_target_restored_without_recompile","restored_files"],
  invocation:["status","module","plan_sha256","wrapper_sha256","helper_sha256","expected_closure","protected_before","protected_after","source_recompile","accepted_import_replays","official_replays","fresh_endpoint_audits","official_receipt","official_receipt_sha256","ordered_axiom_audit"],
  official:["status","module","before","after","source_recompile","address_space_limit_bytes","timeout_per_step","endpoints","steps"],
  step:["stage","returncode","log_sha256"],
  review:["reviewed_commit","status","module","accepted_dependencies","protected_paths","original_protected_paths","source_recompiles","hosted_status","old_import_compiles","old_proof_replays"],
  dispatch:["independent_review_sha256","schema","mode","expected_parent"],
  commit:["sha","parents"],run:["id","run_attempt","head_sha","head_branch","path","event","repository"],listing:["total_count","workflow_runs"],provenance:["original_run"]
 };
 const rawReads=[];
 for(const m of coordinator.matchAll(/\b([A-Za-z_][A-Za-z0-9_]*)((?:\[(?:'[^']*'|[0-9]+)\])+)/g)){
  const line=coordinator.slice(0,m.index).split("\n").length,chain=[...m[2].matchAll(/\[(?:'([^']*)'|([0-9]+))\]/g)].map(x=>x[1]!==undefined?x[1]:Number(x[2]));
  if(/^\s*=(?!=)/.test(coordinator.slice(m.index+m[0].length)))continue;
  if(m[1]==="plan"&&chain[0]==="_package"){future.push({line,access:m[0],producer:"same coordinator assigns before validate_official_result",actual_value_asserted:false});continue;}
  let sets=roleFixture[m[1]]?[roleFixture[m[1]]]:null;
  if(m[1]==="row"){
   if(line<=121)sets=inputs.protected_files;
   else if(line<=154)sets=inventory.modules;
   else if(line>=216&&line<=218)sets=manifest.files;
   else if(line>=224&&line<=226)sets=parent.files;
   else if(line===230||line>=241&&line<=244){future.push({line,access:m[0],producer:"GitHub original metadata",actual_value_asserted:false});continue;}
   else if(line===402)sets=req.destinations;
   else sets=strict.modules;
  }
  if(m[1]==="entry")sets=req.destinations;
  if(m[1]==="pin")sets=Object.values(strict.files);
  if(sets){let ok=true;for(const item of sets){let v=item;for(const k of chain){if(v===null||typeof v!=="object"||!Object.hasOwn(v,k)){ok=false;break;}v=v[k];}}check("Coordinator raw JSON field "+line+":"+m[0],ok);rawReads.push({line,access:m[0],fixtures:sets.length,pass:ok});}
  else if(producerFields[m[1]]){const ok=producerFields[m[1]].includes(chain[0]);check("Future producer field contract "+line+":"+m[0],ok);future.push({line,access:m[0],producer:m[1],actual_value_asserted:false});}
  else if(["env","state","report","error","args","bindings","result","values"].includes(m[1]))future.push({line,access:m[0],producer:"environment or same-program local result",actual_value_asserted:false});
  else check("Unmapped coordinator JSON read "+line+":"+m[0],false);
 }
 const literalKeys=(s,name)=>new Set([...s.matchAll(new RegExp("\\b"+name+"\\['([^']+)'\\]","g"))].map(m=>m[1]));
 for(const key of literalKeys(coordinator,"freeze"))check("Freezer produced field "+key,new RegExp("'"+key+"'\\s*:").test(packet["reference/freezer.py"].slice(packet["reference/freezer.py"].indexOf("    receipt ="))));
 for(const key of literalKeys(coordinator,"restored"))check("Restorer produced field "+key,new RegExp("'"+key+"'\\s*:").test(restorer.slice(restorer.indexOf("dump(STATE / 'restored_inputs.json'"))));

 const restorationReads=[],allContents=Object.values(req.contents),gitRows=allContents.filter(r=>r.kind==="git_blob").concat(allContents.filter(r=>r.carrier).map(r=>r.carrier));
 const originalReady=JSON.parse(fixtures.original_ready);
 const restorerFuture={data:["sha","size","encoding","content"],ready:["status","manifest_sha256","bundle_sha256","lean_sha256","checker_sha256","p196_compilations","p196_replays","checker","tool_probes"],manifest:["files"],runtime_row:["path","type","target"]};
 for(const m of restorer.matchAll(/\b([A-Za-z_][A-Za-z0-9_]*)((?:\[(?:'[^']*'|[0-9]+)\])+)/g)){
  const line=restorer.slice(0,m.index).split("\n").length,chain=[...m[2].matchAll(/\[(?:'([^']*)'|([0-9]+))\]/g)].map(x=>x[1]!==undefined?x[1]:Number(x[2]));
  if(/^\s*=(?!=)/.test(restorer.slice(m.index+m[0].length)))continue;
  let sets=null,producer=null;
  if(m[1]==="requirements")sets=[req];
  if(m[1]==="expected")sets=[req.runtime];
  if(m[1]==="item")sets=allContents;
  if(m[1]==="artifact"||m[1]==="x"&&line<294)sets=req.artifacts;
  if(m[1]==="x"&&line>=294)sets=req.destinations;
  if(m[1]==="row"){
   if(line>=101&&line<=127)sets=gitRows;
   else if(line<=168)sets=allContents;
   else if(line<=220){
    if(["sha256","bytes","kind"].includes(chain[0]))sets=allContents;
    else if(chain[0]==="field")sets=allContents.filter(r=>r.kind==="runtime_manifest_field");
    else if(["artifact_id","artifact_sha256"].includes(chain[0]))sets=allContents.filter(r=>r.kind==="artifact_member");
    else if(["manifest_name","manifest_sha256","member_relative_to_manifest"].includes(chain[0]))sets=allContents.filter(r=>r.kind==="artifact_member"&&r.member_relative_to_manifest);
    else if(chain[0]==="member")sets=allContents.filter(r=>["artifact_member","zip_member","base64_zip_member"].includes(r.kind)&&!r.member_relative_to_manifest);
    else if(chain[0]==="carrier")sets=allContents.filter(r=>r.carrier);
   }else if(line<258)sets=req.artifacts;
   else if(line<=274)producer="runtime_row";
   else sets=req.destinations;
  }
  if(m[1]==="ready"){sets=[originalReady];producer="ready";}
  else if(restorerFuture[m[1]])producer=m[1];
  if(sets){let ok=true;for(const item of sets){let v=item;for(const k of chain){if(v===null||typeof v!=="object"||!Object.hasOwn(v,k)){ok=false;break;}v=v[k];}}check("Restorer raw JSON field "+line+":"+m[0],ok);restorationReads.push({line,access:m[0],fixtures:sets.length,pass:ok,...(producer?{fresh_value_asserted:false,original_schema_exemplar:true}:{})});}
  else if(producer){check("Restorer future schema contract "+line+":"+m[0],restorerFuture[producer].includes(chain[0]));future.push({line,access:m[0],producer:"restorer:"+producer,actual_value_asserted:false});}
  else if(["result","values","parts","env","args","matches"].includes(m[1]))future.push({line,access:m[0],producer:"restorer same-program local value",actual_value_asserted:false});
  else check("Unmapped restorer JSON read "+line+":"+m[0],false);
 }
 check("Optional blob repository field",gitRows.every(r=>Object.hasOwn(r,"repository")&&r.repository==="taco-jpg/p196-algorithm"));
 check("Exact fresh runtime separation",req.destinations.every(r=>!r.path.startsWith(plan.new_official_runtime_directory+"/")));
 check("Exact preserved original READY",dest.get(plan.original_runtime_ready.path)?.sha256===plan.original_runtime_ready.sha256&&dest.get(plan.original_runtime_ready.path)?.bytes===plan.original_runtime_ready.bytes);

 const failure=JSON.parse(packet["schema_repair_original_failure.json"]);
 check("Actual prior failure preserved",failure.phase==="ACTUAL_METADATA_ONLY_FREEZE"&&failure.metadata_freezer_invocations===1&&failure.official_wrapper_invocations===0&&failure.target_source_compilations===0&&failure.old_proof_replays===0);
 check("No old operational approval reused",!byPath.has("dispatch.json")&&!byPath.has("independent_hosted_review.json")&&!byPath.has("root_execution_review.json"));
 return{schema:"p196-family-hosted-schema-repair-static-interface-audit-v1",status:failures.length?"FAIL":"PASS_ALL_CURRENT_INPUTS_AND_DECLARED_FUTURE_INTERFACES",checks:results.length,failures,results,coordinator_raw_json_reads:rawReads,restorer_raw_json_reads:restorationReads,future_fields:future,future_actual_values_asserted:false,subject_program_calls:0,freezer_calls:0,restorations:0,compiler_calls:0,checker_calls:0,proof_calls:0,original_log_reads:0,archive_reads:0,ref_actions:0};
}
