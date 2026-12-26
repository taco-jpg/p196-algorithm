function finalizeE17R3(H,inputs,built,author,programs,harnessHistory,harnessCorrection) {
 const P=x=>H.pinText(x),J=x=>JSON.stringify(x,null,2)+"\n",same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const baseline=JSON.parse(inputs.baseline_raw),files={...built.files},checks=[];
 const check=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);};
 const put=(path,raw)=>{
  if(typeof raw!=="string")throw Error("Exact text required "+path);
  const prior=baseline.files[path];
  if(prior&&prior.content!==raw){
   const history=built.history_prefix+path;
   if(Object.hasOwn(files,history)&&files[history]!==prior.content)throw Error("Historical collision "+history);
   files[history]=prior.content;
  }
  files[path]=raw;
 };
 check("Completed pure JavaScript author validation",author.all_checks_pass===true&&author.checks_passed===724&&author.checks.length===724&&author.checks.every(x=>x.pass===true)&&author.findings_count===10);
 put("AUTHOR_CHECKS.json",J(author));
 put("AUTHOR_HARNESS_HISTORY.json",J({schema:"p196-e17-r3-author-harness-history-v1",records:harnessHistory,correction:harnessCorrection,controller_or_source_correction_requested:false}));
 put("FINAL_FREEZE.js",programs.freezer);
 put("reproduce_author_checks.js",programs.node);
 put("reproduction/freeze_hash_program.js",programs.hash);
 put("reproduction/freeze_tree_program.js",programs.tree);
 put("reproduction/INPUT_MANIFEST.json",J({schema:"p196-e17-r3-reproduction-input-manifest-v1",complete_input_package:programs.reproduction_pin,builder:P(programs.builder),verifier:P(programs.verifier),freezer:P(programs.freezer),node_entry:P(programs.node),input_format:"Exact baseline proposal and current source/review/failure raw strings; pure JavaScript only."}));
 check("Current exact builder source installed",files["build_controls.js"]===programs.builder);
 check("Current exact author verifier source installed",files["AUTHOR_CHECKS.js"]===programs.verifier);
 check("Exact current review guards installed",files["reproduction/current_review_guards.py.txt"]===programs.guards);
 const body=(payload,p)=>typeof payload[p]==="string"?payload[p]:payload[p].content;
 function simulate(payload,input,label) {
  const staged={},textBodies={};
  const stage=(path,value)=>{check("Unique "+label+" prepared path "+path,!Object.hasOwn(staged,path));const pin=typeof value==="string"?P(value):value;staged[path]={bytes:pin.bytes,sha256:pin.sha256};if(typeof value==="string")textBodies[path]=value;};
  for(const name of [baseline.driver,"successor_gate.py","consumer_runtime_hydrate.py","lean_source.py"])stage(name,body(payload,name));
  for(const row of input.modules){
   const short=row.module.split(".").pop();stage("work/"+row.module.replaceAll(".","/")+".lean",body(payload,"sources/"+short+".lean.txt"));stage(row.audit_path,body(payload,row.audit_path));
   for(const name of ["SOURCE_PACKET.json","ENDPOINTS.json","support_source_review.json","original_full_source_review.json"]){const path="targets/"+short+"/"+name;stage("provenance/"+path,body(payload,path));}
  }
  const origin=JSON.parse(body(payload,"FOUNDATION_ORIGIN.json")),copied=[];
  for(const suffix of [".lean",".olean",".trace"]){const pin=origin.material[suffix];stage("work/P196/Foundations/LychrelDigitSums"+suffix,pin);copied.push({suffix,bytes:pin.bytes,sha256:pin.sha256,git_blob:pin.git_blob});}
  for(const path of ["input.json","FOUNDATION_ORIGIN.json"])stage("provenance/"+path,body(payload,path));
  const receipt={status:"EXACT_ORIGINAL_FOUNDATION_GIT_BLOBS_COPIED_NO_NATIVE",carrier:origin.carrier,files:copied,native_processes:0,dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0};
  const receiptRaw=J(receipt);stage("provenance/FOUNDATION_COPY_RECEIPT.json",receiptRaw);
  const sorted=Object.fromEntries(Object.keys(staged).sort().map(p=>[p,staged[p]]));
  const control={schema:"p196-r91-mirrored-seventeen-nine-incoming-control-v1",status:input.status,modules:input.modules,dependencies:input.dependencies,toolchain:input.toolchain,checker_commit:input.checker_commit,runtime:input.runtime,source_origins:input.source_origins,dependency_compilations:0,dependency_replays:0,files:sorted};
  const raw=J(control);return {control,raw,pin:P(raw),files:sorted,textBodies,foundationReceipt:{value:receipt,raw:receiptRaw,pin:P(receiptRaw)}};
 }
 const original=simulate(baseline.files,JSON.parse(baseline.files["input.json"].content),"original R2"),preparation=simulate(files,built.input,"current R3");
 const stem="original/r91-mirrored-seventeen-nine-incoming-",actualControl=inputs.failure_files[stem+"prepare/packet/control.json"].content,actualCopy=inputs.failure_files[stem+"prepare/packet/provenance/FOUNDATION_COPY_RECEIPT.json"].content;
 check("R2 independent preparation reproduces actual original raw control",original.raw===actualControl&&actualControl===baseline.expected_prepared_control.content);
 check("R2 independent preparation reproduces actual Foundation receipt",original.foundationReceipt.raw===actualCopy&&same(original.foundationReceipt.pin,baseline.expected_foundation_copy_receipt));
 check("R3 Foundation receipt is actual original byte-for-byte",preparation.foundationReceipt.raw===actualCopy);
 check("R3 keeps the exact sixteen-file prepared membership",Object.keys(preparation.files).length===16&&same(Object.keys(preparation.files),Object.keys(original.files)));
 const helper=new Function(programs.hash+"\n"+files["reproduce_preparation.js"]+";return reproduceSeventeenFoundationPreparation;")();
 const projected=helper(files,built.input,baseline.driver,"p196-r91-mirrored-seventeen-nine-incoming-control-v1");
 check("Unchanged standalone simulator agrees with independent projection",projected.raw===preparation.raw&&projected.foundationReceipt.raw===actualCopy);
 const allowedChanges=[baseline.driver,"provenance/input.json","provenance/targets/"+built.facts.short+"/ENDPOINTS.json","provenance/targets/"+built.facts.short+"/SOURCE_PACKET.json","provenance/targets/"+built.facts.short+"/support_source_review.json","work/"+built.facts.module.replaceAll(".","/")+".lean"].sort();
 check("Exactly six prepared file pins change",same(Object.keys(preparation.files).filter(p=>!same(preparation.files[p],original.files[p])).sort(),allowedChanges));
 for(const suffix of [".lean",".olean",".trace"]){const p="work/P196/Foundations/LychrelDigitSums"+suffix;check("Exact original Foundation copy descriptor "+suffix,same(preparation.files[p],original.files[p]));}
 for(const key of ["schema","status","dependencies","toolchain","checker_commit","runtime","dependency_compilations","dependency_replays"])check("Unchanged prepared control field "+key,same(preparation.control[key],original.control[key]));
 check("Current source/audit staged exactly",preparation.files["work/"+built.facts.module.replaceAll(".","/")+".lean"].sha256===built.source_pin.sha256&&preparation.files[built.input.modules[0].audit_path].sha256===built.audit_pin.sha256);
 check("No unresolved current prepared-control marker",!preparation.raw.includes("PENDING"));
 put("EXPECTED_PREPARED_CONTROL.json",preparation.raw);
 put("EXPECTED_FOUNDATION_COPY_RECEIPT.json",preparation.foundationReceipt.raw);
 const retention={schema:"p196-e17-r3-baseline-retention-v1",baseline:built.baseline_pin,original_file_count:217,files:{}};
 for(const [path,record] of Object.entries(baseline.files)){
  if(["BASELINE_RETENTION.json","payload_manifest.json"].includes(path))files[built.history_prefix+path]=record.content;
  const retained=files[path]===record.content&&!["BASELINE_RETENTION.json","payload_manifest.json"].includes(path)?path:built.history_prefix+path;
  check("Exact retained R2 body "+path,files[retained]===record.content);
  retention.files[path]={retained_path:retained,bytes:record.bytes,sha256:record.sha256,git_blob:record.git_blob};
 }
 put("BASELINE_RETENTION.json",J(retention));
 const pins=Object.fromEntries(Object.keys(files).filter(p=>p!=="payload_manifest.json").sort().map(p=>[p,P(files[p])]));
 const manifest={schema:JSON.parse(baseline.files["payload_manifest.json"].content).schema,status:"EXACT_R3_PRIVATE_PROOF_AND_CURRENT_ORIGINAL_REVIEW_PAYLOAD_READY_FOR_INDEPENDENT_CONTROLLER_REVIEW",scope:built.input.scope,files:pins,baseline:built.baseline_pin,source_packet:built.source_packet_pin,source_delta_review:built.delta_review_pin,original_full_source_review:built.original_full_review_pin,prior_r2_delta_review:built.prior_review_pin,required_primary_parent:built.facts.required_primary_parent,expected_failed_branch_head:built.facts.expected_failed_branch_head,native_executions:0,provider_original_acquisitions:0,ref_mutations:0};
 const manifestRaw=J(manifest);put("payload_manifest.json",manifestRaw);const manifestPin=P(manifestRaw);
 check("Manifest has exact strict payload membership",same(Object.keys(manifest.files).sort(),Object.keys(files).filter(p=>p!=="payload_manifest.json").sort()));
 const template=files["workflow.template.yml"],workflow=template.replace("__PAYLOAD_MANIFEST_SHA256__",manifestPin.sha256).replaceAll("__PREPARED_CONTROL_SHA256__",preparation.pin.sha256);
 check("Unchanged template reconstructs actual R2 rendered workflow",template.replace("__PAYLOAD_MANIFEST_SHA256__",baseline.manifest.sha256).replaceAll("__PREPARED_CONTROL_SHA256__",baseline.expected_prepared_control.sha256)===baseline.workflow.content);
 check("Rendered workflow differs only in four exact binding literals",workflow.replace(manifestPin.sha256,baseline.manifest.sha256).replaceAll(preparation.pin.sha256,baseline.expected_prepared_control.sha256)===baseline.workflow.content);
 check("Rendered workflow has all concrete values",!workflow.includes("__PAYLOAD_MANIFEST_SHA256__")&&!workflow.includes("__PREPARED_CONTROL_SHA256__"));
 const wrapped=Object.fromEntries(Object.keys(files).sort().map(p=>[p,{content:files[p],...P(files[p])}]));
 const tree=H.computeGitTrees(Object.fromEntries(Object.entries(wrapped).map(([p,r])=>[p,{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}])));
 check("Exactly one self-excluded strict manifest",Object.keys(wrapped).length===Object.keys(pins).length+1);
 check("All32 original R2 custody bodies preserved",Object.keys(wrapped).filter(p=>p.startsWith(built.failure_prefix)).length===32&&Object.entries(inputs.failure_files).every(([p,r])=>wrapped[built.failure_prefix+p]?.content===r.content));
 check("All32 prior R1 custody bodies remain inherited",Object.keys(wrapped).filter(p=>p.startsWith("history/e17-original-51940486598/")).length===32);
 check("Required actual failure primary and expected failed head",built.facts.required_primary_parent==="c564fb1a6421a38458389f75999a7eb38b91c5a8"&&built.facts.expected_failed_branch_head==="cc49db774255cb4c03688f5c28c845a69a65e079");
 check("Root specified current checkpoint custody",built.facts.last_known_canonical_checkpoint==="9ede711ab49022776f3e741e1684490542206ee6");
 check("Root retains independent review activation and original collection",built.facts.controller_independent_reviewer==="/root"&&built.facts.activation_and_original_custody_owner==="/root");
 const freeze={schema:"p196-e17-r3-final-freeze-checks-v1",status:"PASS_COMPLETE_DATA_ONLY_PREPARATION_AND_PAYLOAD_FREEZE",check_count:checks.length,checks,all_checks_pass:true,prepared_control:preparation.pin,prepared_file_count:16,prepared_changed_files:allowedChanges,actual_original_control:P(actualControl),actual_original_foundation_copy:P(actualCopy),foundation_copy:preparation.foundationReceipt.pin,payload_file_count:Object.keys(wrapped).length,payload_tree:tree.root,tree_count:Object.keys(tree.trees).length,manifest:manifestPin,workflow:P(workflow),no_binary_reacquisition:true,generated_python_executed:false,python_ast_executed:false,host_executed:false,native_executions:0,provider_original_acquisitions:0,ref_mutations:0};
 const proposal={schema:"p196-mirrored-seventeen-nine-r3-controller-proposal-v1",status:"READY_FOR_INDEPENDENT_CONTROLLER_REVIEW_INACTIVE",repository:baseline.repository,directory:baseline.directory,branch:baseline.branch,workflow_path:baseline.workflow_path,driver:baseline.driver,preparer:baseline.preparer,scope:built.input.scope,files:wrapped,payload_file_count:Object.keys(wrapped).length,manifest:manifestPin,expected_prepared_control:{...preparation.pin,content:preparation.raw},expected_foundation_copy_receipt:preparation.foundationReceipt.pin,workflow:{...P(workflow),content:workflow},computed_payload_tree:tree.root,computed_trees:tree.trees,source_authorities:{[built.facts.module]:{source_packet:built.source_packet_pin,independent_delta_review:built.delta_review_pin,original_full_source_review:built.original_full_review_pin,prior_r2_delta_review:built.prior_review_pin}},source_inventory:[{module:built.facts.module,source:built.source_pin,audit:built.audit_pin,endpoints:built.input.modules[0].endpoints,imports:built.input.modules[0].imports,full_endpoints:1,current_source_native_executions:0}],source_author:"/root",source_independent_reviewer:"/root/support_witness_lean",controller_author:"/root/verification_route",independent_controller_review_required:true,independent_controller_review:null,independent_controller_review_owner:"/root",activation_and_original_custody_owner:"/root",author_checks:P(J(author)),author_program:P(programs.verifier),reproducible_builder:P(programs.builder),reproducible_inputs:programs.reproduction_pin,reproduction_entry:P(programs.node),final_freeze_program:P(programs.freezer),final_freeze_checks:freeze,baseline:built.baseline_pin,baseline_controller_independent_review:P(inputs.baseline_controller_review_raw),baseline_actual_prepared_control:P(actualControl),baseline_actual_foundation_copy:P(actualCopy),preserved_native:baseline.preserved_native,preserved_original_failure:{commit:built.facts.required_primary_parent,candidate:built.facts.expected_failed_branch_head,run:51944433947,job:160602121003,attempt:1,prefix:"reports/research/Direct196Nongrowth/MirroredSeventeenNineIncomingR2/51944433947_1",file_count:32,explicit_absent_members:7,manifest:P(inputs.failure_files["MANIFEST.json"].content),report:P(inputs.failure_files["FAILURE.json"].content),original_intake:{log:1,archive:0,status:"CLOSED"},prior_failure:baseline.preserved_original_failure},candidate:null,required_primary_parent:built.facts.required_primary_parent,proposed_additional_commit_parents:[built.facts.last_known_canonical_checkpoint],expected_existing_branch_head:built.facts.expected_failed_branch_head,branch_created:false,new_workflow_revision_installed:false,existing_failed_parent_workflow_preserved:true,activated:false,native_executions:0,old_native_executions:0,provider_proof_archives_acquired:0,provider_log_acquisitions:0,host_executed:false,python_ast_executed:false,generated_controller_executed:false,strict_payload_note:"Independent review reports and Root candidate/binding/activation metadata must remain outside the strict payload directory. The concrete rendered workflow is frozen here and will be installed only when Root publishes the independently reviewed candidate.",author_harness_history:{records:harnessHistory,correction:harnessCorrection},limitations:["This is an inactive source/controller proposal; the R3 source has not run and no performance improvement is claimed.","All current construction and verification are pure JavaScript text/data operations; Python/AST, Lean, checker, native processes, provider original acquisition and refs remain unexecuted.","Only original accepted Foundation descriptors are copied. Both prior original E17 failures remain separately preserved; no old target is rerun."]};
 const raw=J(proposal);return {proposal,raw,pin:P(raw),freeze,preparation,manifestRaw,workflow,files:wrapped};
}