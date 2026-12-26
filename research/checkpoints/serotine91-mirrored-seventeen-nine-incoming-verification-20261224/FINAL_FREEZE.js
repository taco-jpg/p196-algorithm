function finalizeE17R2(H,inputs,built,author,programs,harnessHistory) {
 const P=x=>H.pinText(x),J=x=>JSON.stringify(x,null,2)+"\n",eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const baseline=JSON.parse(inputs.baseline_raw),files={...built.files},checks=[];
 const require=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);};
 function put(path,raw){
  if(baseline.files[path]&&baseline.files[path].content!==raw)files[built.history_prefix+path]=baseline.files[path].content;
  files[path]=raw;
 }
 require("completed current author checks",author.all_checks_pass===true&&author.checks_passed===author.checks.length&&author.checks.every(x=>x.pass===true));
 put("AUTHOR_CHECKS.json",J(author));
 put("AUTHOR_HARNESS_HISTORY.json",J({schema:"p196-e17-r2-author-harness-history-v1",records:harnessHistory,controller_or_source_correction_requested:false}));
 if(programs.failed_verifier)put("history/author-harness/first_full_header_assertion.js",programs.failed_verifier);
 put("FINAL_FREEZE.js",programs.freezer);
 const origin=JSON.parse(files["FOUNDATION_ORIGIN.json"]);
 function simulate(payload,input,extraReview) {
  const staged={},textBodies={};const body=p=>typeof payload[p]==="string"?payload[p]:payload[p].content;
  const stage=(path,value)=>{require("unique prepared path "+(extraReview?"R2 ":"original ")+path,!Object.hasOwn(staged,path));const pin=typeof value==="string"?P(value):value;staged[path]={bytes:pin.bytes,sha256:pin.sha256};if(typeof value==="string")textBodies[path]=value;};
  for(const name of [baseline.driver,"successor_gate.py","consumer_runtime_hydrate.py","lean_source.py"])stage(name,body(name));
  for(const row of input.modules){
   const short=row.module.split(".").pop();stage("work/"+row.module.replaceAll(".","/")+".lean",body("sources/"+short+".lean.txt"));
   stage(row.audit_path,body(row.audit_path));
   for(const name of ["SOURCE_PACKET.json","ENDPOINTS.json","support_source_review.json",...(extraReview?["original_full_source_review.json"]:[])])
    stage("provenance/targets/"+short+"/"+name,body("targets/"+short+"/"+name));
  }
  const material=JSON.parse(body("FOUNDATION_ORIGIN.json")),copied=[];
  for(const suffix of [".lean",".olean",".trace"]){
   const p=material.material[suffix];stage("work/P196/Foundations/LychrelDigitSums"+suffix,p);
   copied.push({suffix,bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
  }
  for(const name of ["input.json","FOUNDATION_ORIGIN.json"])stage("provenance/"+name,body(name));
  const receipt={status:"EXACT_ORIGINAL_FOUNDATION_GIT_BLOBS_COPIED_NO_NATIVE",carrier:material.carrier,files:copied,native_processes:0,dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0};
  const receiptRaw=J(receipt);stage("provenance/FOUNDATION_COPY_RECEIPT.json",receiptRaw);
  const control={schema:"p196-r91-mirrored-seventeen-nine-incoming-control-v1",status:input.status,modules:input.modules,dependencies:input.dependencies,toolchain:input.toolchain,checker_commit:input.checker_commit,runtime:input.runtime,source_origins:input.source_origins,dependency_compilations:0,dependency_replays:0,
   files:Object.fromEntries(Object.keys(staged).sort().map(k=>[k,staged[k]]))};
  const raw=J(control);return{control,raw,pin:P(raw),files:control.files,textBodies,foundationReceipt:{value:receipt,raw:receiptRaw,pin:P(receiptRaw)}};
 }
 const original=simulate(baseline.files,JSON.parse(baseline.files["input.json"].content),false);
 const actualControl=inputs.failure_files["original/r91-mirrored-seventeen-nine-incoming-prepare/packet/control.json"].content;
 const actualCopy=inputs.failure_files["original/r91-mirrored-seventeen-nine-incoming-prepare/packet/provenance/FOUNDATION_COPY_RECEIPT.json"].content;
 require("independent data-only original preparation equals actual control",original.raw===actualControl&&actualControl===baseline.expected_prepared_control.content);
 require("independent data-only original Foundation receipt equals actual receipt",original.foundationReceipt.raw===actualCopy);
 const preparation=simulate(files,built.input,true);
 require("current Foundation copied receipt unchanged",preparation.foundationReceipt.raw===actualCopy);
 require("current prepared membership exactly 16",Object.keys(preparation.files).length===16);
 require("current prepared membership adds only original full source review",Object.keys(preparation.files).filter(x=>!Object.hasOwn(original.files,x)).length===1&&Object.hasOwn(preparation.files,"provenance/targets/"+built.facts.short+"/original_full_source_review.json"));
 for(const suffix of [".lean",".olean",".trace"]){
  const path="work/P196/Foundations/LychrelDigitSums"+suffix;
  require("exact already-approved Foundation material "+suffix,eq(preparation.files[path],original.files[path])&&eq(preparation.files[path],{bytes:origin.material[suffix].bytes,sha256:origin.material[suffix].sha256}));
 }
 require("prepared control no unresolved PENDING marker",!preparation.raw.includes("PENDING"));
 require("prepared target source exact",preparation.files["work/"+built.facts.module.replaceAll(".","/")+".lean"].sha256===built.source_pin.sha256);
 require("prepared target audit exact",preparation.files[built.input.modules[0].audit_path].sha256===built.audit_pin.sha256);
 require("prepared fixed runtime exact",eq(preparation.control.runtime,original.control.runtime)&&preparation.control.toolchain===original.control.toolchain&&preparation.control.checker_commit===original.control.checker_commit);
 const retention={schema:"p196-e17-r2-baseline-retention-v1",baseline:built.baseline_pin,original_file_count:159,files:{}};
 for(const [path,record] of Object.entries(baseline.files)){
  if(path==="BASELINE_RETENTION.json"||path==="payload_manifest.json")files[built.history_prefix+path]=record.content;
  const retainedPath=files[path]===record.content&&!["BASELINE_RETENTION.json","payload_manifest.json"].includes(path)?path:built.history_prefix+path;
  require("final original body preserved "+path,files[retainedPath]===record.content);
  retention.files[path]={retained_path:retainedPath,bytes:record.bytes,sha256:record.sha256,git_blob:record.git_blob};
 }
 put("BASELINE_RETENTION.json",J(retention));
 const oldManifest=JSON.parse(baseline.files["payload_manifest.json"].content);
 const pins={};for(const path of Object.keys(files).filter(x=>x!=="payload_manifest.json").sort())pins[path]=P(files[path]);
 const manifest={schema:oldManifest.schema,status:"EXACT_R2_SOURCE_AND_DUAL_REVIEW_PAYLOAD_READY_FOR_INDEPENDENT_CONTROLLER_REVIEW",
  scope:built.input.scope,files:pins,baseline:built.baseline_pin,source_packet:built.source_packet_pin,source_delta_review:built.delta_review_pin,original_full_source_review:built.original_full_review_pin,
  required_primary_parent:built.facts.required_primary_parent,expected_failed_branch_head:built.facts.expected_failed_branch_head,
  native_executions:0,provider_original_acquisitions:0,ref_mutations:0};
 const manifestRaw=J(manifest);put("payload_manifest.json",manifestRaw);
 require("strict manifest exact complete membership",eq(Object.keys(manifest.files).sort(),Object.keys(files).filter(x=>x!=="payload_manifest.json").sort()));
 const manifestPin=P(manifestRaw),template=files["workflow.template.yml"];
 const workflow=template.replace("__PAYLOAD_MANIFEST_SHA256__",manifestPin.sha256).replaceAll("__PREPARED_CONTROL_SHA256__",preparation.pin.sha256);
 const originalWorkflow=template.replace("__PAYLOAD_MANIFEST_SHA256__",baseline.manifest.sha256).replaceAll("__PREPARED_CONTROL_SHA256__",baseline.expected_prepared_control.sha256);
 require("unchanged workflow template reconstructs original rendered bytes",originalWorkflow===baseline.workflow.content);
 require("new workflow inverse changes only four binding literals",workflow.replace(manifestPin.sha256,baseline.manifest.sha256).replaceAll(preparation.pin.sha256,baseline.expected_prepared_control.sha256)===baseline.workflow.content);
 require("new workflow has no placeholder",!workflow.includes("__PAYLOAD_MANIFEST_SHA256__")&&!workflow.includes("__PREPARED_CONTROL_SHA256__"));
 const wrapped={};for(const path of Object.keys(files).sort())wrapped[path]={content:files[path],...P(files[path])};
 const tree=H.computeGitTrees(Object.fromEntries(Object.entries(wrapped).map(([p,f])=>[p,{bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob}])));
 require("one manifest with all frozen files",Object.keys(wrapped).length===Object.keys(manifest.files).length+1);
 require("final original custody count remains 32",Object.keys(wrapped).filter(p=>p.startsWith(built.failure_prefix)).length===32);
 require("Root remains exclusive independent review activation and collection owner",built.facts.controller_independent_reviewer==="/root"&&built.facts.activation_and_original_custody_owner==="/root");
 const freeze={schema:"p196-e17-r2-final-freeze-checks-v1",status:"PASS_COMPLETE_DATA_ONLY_PREPARATION_AND_PAYLOAD_FREEZE",
  check_count:checks.length,checks,all_checks_pass:true,prepared_control:preparation.pin,prepared_file_count:Object.keys(preparation.files).length,
  actual_original_control:P(actualControl),actual_original_foundation_copy:P(actualCopy),foundation_copy:preparation.foundationReceipt.pin,
  payload_file_count:Object.keys(wrapped).length,payload_tree:tree.root,tree_count:Object.keys(tree.trees).length,manifest:manifestPin,workflow:P(workflow),
  no_binary_reacquisition:true,generated_python_executed:false,host_executed:false,native_executions:0,provider_original_acquisitions:0,ref_mutations:0};
 const proposal={schema:"p196-mirrored-seventeen-nine-r2-controller-proposal-v1",status:"READY_FOR_INDEPENDENT_CONTROLLER_REVIEW_INACTIVE",
  repository:baseline.repository,directory:baseline.directory,branch:baseline.branch,workflow_path:baseline.workflow_path,driver:baseline.driver,preparer:baseline.preparer,scope:built.input.scope,
  files:wrapped,payload_file_count:Object.keys(wrapped).length,manifest:manifestPin,expected_prepared_control:{...preparation.pin,content:preparation.raw},expected_foundation_copy_receipt:preparation.foundationReceipt.pin,
  workflow:{...P(workflow),content:workflow},computed_payload_tree:tree.root,computed_trees:tree.trees,
  source_authorities:{[built.facts.module]:{source_packet:built.source_packet_pin,independent_delta_review:built.delta_review_pin,original_full_source_review:built.original_full_review_pin}},
  source_inventory:[{module:built.facts.module,source:built.source_pin,audit:built.audit_pin,endpoints:built.input.modules[0].endpoints,imports:built.input.modules[0].imports,full_endpoints:1,current_source_native_executions:0}],
  source_author:"/root",source_independent_reviewer:"/root/support_witness_lean",controller_author:"/root/verification_route",independent_controller_review_required:true,independent_controller_review:null,independent_controller_review_owner:"/root",
  activation_and_original_custody_owner:"/root",author_checks:P(J(author)),author_program:P(programs.verifier),reproducible_builder:P(programs.builder),reproducible_inputs:programs.reproduction_pin,
  final_freeze_program:P(programs.freezer),final_freeze_checks:freeze,baseline:built.baseline_pin,baseline_controller_independent_review:P(inputs.baseline_controller_review_raw),
  baseline_actual_prepared_control:P(actualControl),baseline_actual_foundation_copy:P(actualCopy),
  preserved_native:baseline.preserved_native,preserved_original_failure:{commit:built.facts.required_primary_parent,candidate:built.facts.expected_failed_branch_head,run:51940486598,job:160589671444,attempt:1,prefix:"reports/research/Direct196Nongrowth/MirroredSeventeenNineIncoming/51940486598_1",file_count:32,explicit_absent_members:7,manifest:P(inputs.failure_files["MANIFEST.json"].content),report:P(inputs.failure_files["FAILURE.json"].content),original_intake:{log:1,archive:0,status:"CLOSED"}},
  candidate:null,required_primary_parent:built.facts.required_primary_parent,proposed_additional_commit_parents:[],expected_existing_branch_head:built.facts.expected_failed_branch_head,
  branch_created:false,new_workflow_revision_installed:false,existing_failed_parent_workflow_preserved:true,activated:false,
  native_executions:0,old_native_executions:0,provider_proof_archives_acquired:0,provider_log_acquisitions:0,host_executed:false,python_ast_executed:false,generated_controller_executed:false,
  strict_payload_note:"Independent review reports and Root candidate/binding/activation metadata must be outside the strict payload directory. Current rendered workflow is frozen but not installed until Root publishes the reviewed candidate.",
  author_harness_history:harnessHistory,
  limitations:["The repaired source and generated controller have not run. All current author checks are pure JavaScript text/data reconstruction.","Foundation material is copied from unchanged already-approved Git descriptors only; no old native or provider-original work occurs.","Original failure and absent outcomes remain historical evidence. No current native result or canonical acceptance is asserted."]};
 return{proposal,raw:J(proposal),pin:P(J(proposal)),freeze,preparation,manifestRaw,workflow,files:wrapped};
}
