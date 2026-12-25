function buildController37(p,b,s,api) {
 const pending=(v,key)=>v===null||v===undefined?"PENDING_"+key:String(v);
 const count=(v)=>v===null||v===undefined?0:Number(v);
 const rep=(text,oldValue,newValue,n=1)=>{
   const parts=text.split(oldValue);
   if(parts.length-1!==n)throw Error("Expected "+n+" occurrences: "+oldValue.slice(0,100)+"; got "+(parts.length-1));
   return parts.join(newValue);
 };
 const rename=(text)=>text.replaceAll("completion36","completion37").replaceAll("Completion36","Completion37")
   .replaceAll("COMPLETION36","COMPLETION37").replaceAll("completion35","completion36")
   .replaceAll("accepted501","accepted506").replaceAll("CORE501","CORE506").replaceAll("core501","core506")
   .replaceAll("exact501","exact506").replaceAll("EXACT501","EXACT506").replaceAll("Reuse501","Reuse506").replaceAll("Reviewed501","Reviewed506")
   .replaceAll("reuse501","reuse506").replace(/\b501\b/g,"506");
 const pyString=(value)=>JSON.stringify(value);
 const jsonLiteral=(value)=>"json.loads("+JSON.stringify(JSON.stringify(value))+")";
 const setGlobal=(text,key,value)=>{
   const re=new RegExp("^"+key+" = .*","m");
   const hits=text.match(new RegExp("^"+key+" = .*","gm"))||[];
   if(hits.length!==1)throw Error("Global missing or duplicated: "+key);
   return text.replace(re,key+" = "+value);
 };
 const extract=(text,name)=>{
   const start=text.search(new RegExp("^def "+name+"\\(","m"));
   if(start<0)throw Error("Missing function "+name);
   const next=text.slice(start+1).search(/\n(?:def |if __name__)/);
   return next<0?text.slice(start):text.slice(start,start+1+next);
 };
 let runner=b.runner;
 for(const key of ["ACCEPTED_CONTEXT","TARGET_SCOPE","REVIEWED_TARGET_ROWS"])runner=setGlobal(runner,key,"None");
 runner=rename(runner);
 const globals={
  INTAKE_ADAPTER_SHA:pending(p.intakeAdapterSha,"INTAKE_ADAPTER_SHA256"),
  INTAKE_REVIEW_SHA:pending(p.intakeReviewSha,"INTAKE_REVIEW_SHA256"),
  SOURCE_REVIEW_SHA:api.sha256(s.aggregateText),
  MANIFEST_SHA:api.sha256(s.manifestText),REGISTRY_SHA:api.sha256(s.registryText),
  SOURCE_TREE_BINDING_SHA:pending(p.sourceBindingSha,"SOURCE_TREE_BINDING_SHA256"),
  SOURCE_COMMIT:pending(p.sourceCommit,"SOURCE_COMMIT"),SOURCE_TREE:pending(p.sourceTree,"SOURCE_TREE"),
  SOURCE_PREFIX:p.sourcePrefix
 };
 for(const [key,value] of Object.entries(globals))runner=setGlobal(runner,key,pyString(value));
 runner=setGlobal(runner,"ACCEPTED_CONTEXT",jsonLiteral(s.manifest.accepted_context));
 runner=setGlobal(runner,"TARGET_SCOPE",jsonLiteral(s.manifest.scope));
 runner=setGlobal(runner,"REVIEWED_TARGET_ROWS",jsonLiteral(s.manifest.targets));
 runner=rep(runner,"ACCEPTED_COUNT,NEW_MODULES,NEW_ENDPOINTS = 506,24,61",
  "ACCEPTED_COUNT,NEW_MODULES,NEW_ENDPOINTS = 506,"+p.moduleCount+","+p.endpointCount);
 runner=rep(runner,"check24 pending sources and61 endpoints","check"+p.moduleCount+" pending sources and"+p.endpointCount+" endpoints");
 runner=rep(runner,"Exact61 registry differs","Exact"+p.endpointCount+" registry differs");
 runner=rep(runner,"d09bdad80832015b913fd8dea0dc1172ee7bd391f2a50cc8146eb9e2b8f613fb",
  pending(p.originalBindingsSha,"ORIGINAL36_BINDINGS_SHA256"),2);
 runner=rep(runner,'"ALL952_EXACT_ACTUAL_TREE_BINDINGS_PASS"','"ALL'+p.sourceFileCount+'_EXACT_ACTUAL_TREE_BINDINGS_PASS"');
 runner=rep(runner,'["cabcae1a481ac31387b957c66f718aa6b26928e5"]',
  JSON.stringify(p.sourceParents||["PENDING_SOURCE_PARENT"]));
 runner=rep(runner,"53b7eb0a94976bcd4c5c65b5f071ec7a676b6c84",pending(p.sourceBaseTree,"SOURCE_BASE_TREE"));
 runner=rep(runner,'len(b["new_registry_roots"]) == 5','len(b["new_registry_roots"]) == '+p.rootCount);
 runner=rep(runner,'len(b["accepted_direct_dependencies"]) == 13','len(b["accepted_direct_dependencies"]) == '+p.directAcceptedCount);
 runner=rep(runner,'len(direct) == 13','len(direct) == '+p.directAcceptedCount);
 runner=rep(runner,'len(b["actual_tree_file_readbacks"]) == 952','len(b["actual_tree_file_readbacks"]) == '+p.sourceFileCount);
 runner=rep(runner,'== b["source_packet_utf8_bytes"] == 13769288','== b["source_packet_utf8_bytes"] == '+p.sourceBytes);
 runner=rep(runner,'len({f["path"] for f in b["actual_tree_file_readbacks"]}) == 952',
  'len({f["path"] for f in b["actual_tree_file_readbacks"]}) == '+p.sourceFileCount);
 for(const name of ["gate_targets","read_plan","main"])
  if(extract(runner,name)!==extract(b.runner,name))throw Error("Protected function changed: "+name);

 const every=(text,oldValue,newValue)=>{
  const n=text.split(oldValue).length-1;
  if(n<1)throw Error("Missing literal "+oldValue.slice(0,100));
  return rep(text,oldValue,newValue,n);
 };
 const optionalSuffix=rename(b.optionalSuffix);
 const optionalSuffixSha=api.sha256(optionalSuffix);
 let validator=rename(b.validator);
 validator=rep(validator,"==1966","=="+count(p.executionPins));
 validator=rep(validator,"len(targets)==24","len(targets)=="+p.moduleCount);
 validator=rep(validator,'sum(len(r["endpoints"]) for r in targets)==61',
  'sum(len(r["endpoints"]) for r in targets)=='+p.endpointCount);
 validator=rep(validator,"len(intake_rows)==1004","len(intake_rows)=="+count(p.intakeFiles));
 validator=rep(validator,'"intake_files":1004','"intake_files":'+count(p.intakeFiles));
 validator=rep(validator,'"new_modules":24,"endpoints":61',
  '"new_modules":'+p.moduleCount+',"endpoints":'+p.endpointCount);
 const previous={
  artifactId:"17855232578",artifactBytes:"541178142",
  artifactSha:"ea9295528ce3d92458a297970f12b2c38cf4d89a51083725ea66362c3deacc6a",
  gateSha:"ef4491c5587ffdd19d157fe715fcfc81e1e99d5a4e68d742aa179c604b7ad3ca",
  coreSha:"794da0de6b5bf1c1d96c03126efac2d193aa9aa392c320143209a982d6a61f77",
  originalBindingsSha:"d09bdad80832015b913fd8dea0dc1172ee7bd391f2a50cc8146eb9e2b8f613fb"
 };
 for(const [key,oldValue] of Object.entries(previous))
  validator=every(validator,oldValue,pending(p[key],key==="originalBindingsSha"?"ORIGINAL36_BINDINGS_SHA256":key));
 validator=rep(validator,b.parserRelative,pending(p.parserRelative,"INTAKE506_PARSER_RELATIVE"));
 validator=rep(validator,b.optionalSuffixSha,optionalSuffixSha);
 if(!validator.includes("suffix="+JSON.stringify(optionalSuffix)))
  throw Error("Validator does not contain the exact renamed optional suffix literal");
 let workflow=rename(b.workflow);
 workflow=rep(workflow,"the exact24 source cohort","the exact"+p.moduleCount+" source cohort");
 workflow=rep(workflow,'control["new_modules"]==24 and control["new_endpoint_audits"]==61',
  'control["new_modules"]=='+p.moduleCount+' and control["new_endpoint_audits"]=='+p.endpointCount);
 workflow=rep(workflow,"Verify24 new modules and61 endpoints",
  "Verify"+p.moduleCount+" new modules and"+p.endpointCount+" endpoints");
 for(const key of ["artifactId","artifactBytes","artifactSha"])
  workflow=every(workflow,previous[key],String(p[key]));
 workflow=rep(workflow,b.controlManifestSha,pending(p.controlManifestSha,"CONTROL_MANIFEST_SHA256"));
 if(!workflow.endsWith(optionalSuffix))throw Error("Optional workflow suffix differs");
 const marker="      - name: Save original closure and all proof and failure records\n";
 const identifier="        id: original_proof_artifact\n";
 const prefix=workflow.slice(0,-optionalSuffix.length);
 if(prefix.split(marker+identifier).length!==2||prefix.split(identifier).length!==2)
  throw Error("Original proof artifact identifier differs");
 const baseWorkflow=rep(prefix,marker+identifier,marker);
 if(baseWorkflow.includes("continue-on-error"))throw Error("Baseline failure rule weakened");
 if((baseWorkflow.match(/        if: always\(\)\n/g)||[]).length!==2)
  throw Error("Original always preservation changed");
 if(!baseWorkflow.includes("          compression-level: 6\n"))throw Error("Original evidence compression changed");
 if(!optionalSuffix.includes("          compression-level: 0\n"))throw Error("Gzip runtime transport changed");

 if(s.manifest.new_module_count!==p.moduleCount||s.manifest.endpoint_audit_count!==p.endpointCount
   ||s.manifest.accepted_count!==506||s.manifest.targets.length!==p.moduleCount)
  throw Error("Frozen source scope differs");
 if(s.manifest.accepted_context.original_artifact_id!==p.artifactId
   ||s.manifest.accepted_context.original_artifact_sha256!==p.artifactSha
   ||s.manifest.accepted_context.original_artifact_bytes!==p.artifactBytes
   ||s.manifest.accepted506_core_sha256!==p.coreSha)
  throw Error("Original evidence identity differs");
 if(s.manifest.accepted_context.original_completion36_bindings_sha256!==p.originalBindingsSha)
  throw Error("Source and controller original-binding contexts differ");
 const pendingKeys=["originalBindingsSha","intakeAdapterSha","intakeReviewSha","intakeFiles",
  "parserRelative","executionPins","sourceBindingSha","sourceCommit","sourceTree","sourceParents",
  "sourceBaseTree","controlManifestSha"].filter(k=>p[k]===null||p[k]===undefined);
 const checks=[
  ["full_target_rows_literal_exact",runner.includes("REVIEWED_TARGET_ROWS = "+jsonLiteral(s.manifest.targets))],
  ["full_scope_literal_exact",runner.includes("TARGET_SCOPE = "+jsonLiteral(s.manifest.scope))],
  ["full_accepted_context_literal_exact",runner.includes("ACCEPTED_CONTEXT = "+jsonLiteral(s.manifest.accepted_context))],
  ...["gate_targets","read_plan","main"].map(n=>[n+"_byte_identical",extract(runner,n)===extract(b.runner,n)]),
  ["exact_optional_suffix",workflow.endsWith(optionalSuffix)],
  ["base_continue_on_error_prohibition",validator.includes('assert "continue-on-error" not in wf')&&!baseWorkflow.includes("continue-on-error")],
  ["original_always_preservation",(baseWorkflow.match(/        if: always\(\)\n/g)||[]).length===2],
  ["source_modules_excluded_from_accepted",s.manifest.targets.every(r=>!s.acceptedNames.includes(r.module))],
  ["source_scope_36_83",p.moduleCount===36&&p.endpointCount===83],
  ["original36_once_identity",p.artifactId===17860712870&&p.gateSha==="089ed8565bcc1be7507d16f4af4c8c7661e47c16afd892f6550922797ddacd94"],
  ["no_original36_new_branch",!baseWorkflow.includes("research/ffba-completion36-20261224")]
 ];
 if(checks.some(x=>!x[1]))throw Error("Controller data checks failed "+JSON.stringify(checks.filter(x=>!x[1])));
 return {
  runner,validator,workflow,baseWorkflow,optionalSuffix,optionalSuffixSha,pendingKeys,
  report:{
   schema:"p196-completion37-controller-generation-text-validation/v1",
   status:pendingKeys.length?"PASS_TEXT_ONLY_DRAFT_BINDINGS_PENDING":"PASS_TEXT_ONLY_FINAL_BINDINGS",
   execution_context:"CLOUD_V8_TEXT_DATA_ONLY",baseline_cohort:36,accepted_count:506,
   source_modules:p.moduleCount,endpoint_audits:p.endpointCount,
   source_file_count:p.sourceFileCount,intake_file_count:p.intakeFiles,execution_input_count:p.executionPins,
   accepted_direct_dependencies:p.directAcceptedCount,registry_roots:p.rootCount,
   checks:checks.map(([name,pass])=>({name,pass})),pending_fields:pendingKeys,
   runner_sha256:api.sha256(runner),validator_sha256:api.sha256(validator),
   workflow_sha256:api.sha256(workflow),base_workflow_sha256:api.sha256(baseWorkflow),
   optional_suffix_sha256:optionalSuffixSha,optional_exporter_sha256:b.optionalExporterSha,
   python_ast_executed:false,general_yaml_parser_executed:false,
   adapter_imports:0,prepare_calls:0,read_intake_calls:0,compiler_calls:0,
   checker_calls:0,numeric_queries:0,artifact_downloads:0,ref_actions:0,p196_decided:false
  }
 };
}
function buildCompletion37ControlManifest(p) {
 const rows=[...p.sourceRows,...p.intakeRows,...p.controlRows,p.downloader].sort((a,b)=>a.path.localeCompare(b.path));
 if(new Set(rows.map(x=>x.path)).size!==rows.length)throw Error("Duplicate execution input");
 if(p.sourceRows.length!==p.sourceCount||p.intakeRows.length!==p.intakeCount||p.controlRows.length!==9)
  throw Error("Partition differs");
 if(p.controlRows.filter(r=>r.path===p.optionalToolkit.path&&r.sha256===p.optionalToolkit.sha256&&r.bytes===p.optionalToolkit.bytes).length!==1)
  throw Error("Missing exact optional exporter execution input");
 if(rows.some(r=>!/^([0-9a-f]{64})$/.test(r.sha256)||!Number.isInteger(r.bytes)||r.bytes<0))
  throw Error("Incomplete execution pin");
 return {
  schema:"p196-exact506-completion37-controls/v1",
  status:p.final?"STATIC_INPUTS_ONLY_PROOF_GATE_PENDING":"DRAFT_UNBOUND_INTAKE_AND_PUBLICATION_PINS",
  prior_terminal_run:51818078399,prior_gate_receipt_sha256:"089ed8565bcc1be7507d16f4af4c8c7661e47c16afd892f6550922797ddacd94",
  scope:p.moduleCount+" reviewed sources and"+p.endpointCount+" imported endpoints; exact506 original accepted source/object/import tuples reused with no accepted proof execution",
  accepted_pairs:506,new_modules:p.moduleCount,new_endpoint_audits:p.endpointCount,
  accepted_source_compilations:0,accepted_object_replays:0,new_queries:0,
  source_commit:p.sourceCommit,source_tree:p.sourceTree,source_tree_binding_sha256:p.sourceBindingSha,
  blocking_hosted_static_validation:true,hosted_static_validator_sha256:p.validatorSha,
  native_validator_execution:"FIRST_CURRENT_CONTROLLER_EXECUTION_IN_BLOCKING_HOSTED_COMPLETION37_STATIC_STEP",
  files:rows,p196_decided:false
 };
}
