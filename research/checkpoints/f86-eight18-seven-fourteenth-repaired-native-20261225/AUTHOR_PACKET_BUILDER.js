function buildRepairedFiveCore(I,H) {
 const B=I.basefiles,F={},R=Object.fromEntries(I.baseRows.map(r=>[r.path,{...r}]));
 const pretty=o=>JSON.stringify(o,null,2)+"\n",copy=o=>JSON.parse(JSON.stringify(o)),P=s=>H.pins(s);
 const prior="prior/failed_seven_first/",changed=[];
 function put(path,text) {
  const old=R[path];
  if(old&&old.git_blob_sha1!==P(text).git_blob_sha1&&!R[prior+path]){
   R[prior+path]={...old,path:prior+path};
   if(B[path]!==undefined)F[prior+path]=B[path];
   changed.push(path);
  }
  F[path]=text;R[path]={path,mode:"100644",...P(text)};
 }
 for(const row of I.repairRows)R["repair_source/"+row.path]={...row,path:"repair_source/"+row.path};
 for(const row of I.failureRows)R["original_failure/"+row.path]={...row,path:"original_failure/"+row.path};
 const labels={seven:"Seven",zero:"TwelfthZero",thirteenth:"Thirteenth",exclusion:"FourteenthExclusion",joint:"FourteenthJoint"};
 const originalPins=JSON.parse(B["gate_pins.json"]),pins=copy(originalPins),authority={};
 for(const t of I.targets){
  const label=labels[t.name],reviewPath="source_authorities/"+label+"/INDEPENDENT_SOURCE_REVIEW.json",publicPath="source_authorities/"+label+"/PUBLIC_TYPES.json";
  const review=I.reviewFiles["reviews/"+t.name+"/INDEPENDENT_SOURCE_REVIEW.json"],publicText=I.repairFiles["contracts/"+t.name+".json"],rp=P(review),pub=P(publicText);
  put(t.source.file,I.repairFiles[t.source.file]);put(t.audit.file,I.repairFiles[t.audit.file]);put(reviewPath,review);put(publicPath,publicText);
  authority[t.module]={review_commit:I.config.source_review,file:reviewPath,bytes:rp.bytes,sha256:rp.sha256,candidate_commit:I.config.source_candidate,public_file:publicPath,public_sha256:pub.sha256,check_count:JSON.parse(review).static_verification.check_count,exact_source_scope:JSON.parse(review).exact_source_scope};
 }
 const controllerGroups=[],workflowGroups=[];
 function edit(text,old,value,name,groups,all=false){const n=text.split(old).length-1;if(n<1||(!all&&n!==1))throw Error("Exact delta occurrence: "+name+" "+n);if(text.includes(value)&&old!==value)throw Error("Replacement already exists: "+name);groups.push({name,old,new:value,occurrences:n});return all?text.split(old).join(value):text.replace(old,value);}
 const schema="p196-r64-eight18-seven-fourteenth-repaired-native-v1",status="PASS_EIGHT18_SEVEN_FOURTEENTH_REPAIRED47_SOURCE_CONTROL_REVIEW_INACTIVE";
 let controller=B["run_gate.py"];
 controller=edit(controller,"SCHEMA = 'p196-r64-eight18-seven-fourteenth-native-v1'","SCHEMA = '"+schema+"'","current_receipt_schema",controllerGroups);
 const oldTargets=controller.slice(controller.indexOf("EXACT_TARGETS = ("),controller.indexOf("EXACT_ENDPOINTS = "));
 const newTargets="EXACT_TARGETS = (\n"+I.targets.map(t=>'    ("'+t.module+'", "'+t.source.sha256+'", "'+t.audit.sha256+'"),').join("\n")+"\n)\n";
 controller=edit(controller,oldTargets,newTargets,"four_repaired_source_hashes_same_order_audits",controllerGroups);
 const oldAuthorities=controller.match(/^EXACT_SOURCE_AUTHORITIES = .*$/m)[0];
 controller=edit(controller,oldAuthorities,"EXACT_SOURCE_AUTHORITIES = "+JSON.stringify(authority),"genuine_current_five_source_receipts",controllerGroups);
 controller=edit(controller,"TASK = 'p196-r64-eight18-seven-fourteenth-native-47-5-5'","TASK = '"+I.claim.task.taskId+"'","new_owned_task",controllerGroups);
 controller=edit(controller,"BRANCH = 'research/f86-eight18-seven-fourteenth-native-20261225'","BRANCH = '"+I.config.branch+"'","fresh_repaired_branch",controllerGroups);
 controller=edit(controller,'".github/workflows/research-f86-eight18-seven-fourteenth-native-20261225.yml"','"'+I.config.workflow+'"',"fresh_workflow_guard",controllerGroups);
 controller=edit(controller,'"PASS_EIGHT18_SEVEN_FOURTEENTH47_SOURCE_CONTROL_REVIEW_INACTIVE"','"'+status+'"',"current_independent_control_status",controllerGroups);
 controller=edit(controller,'claim["fence"] == pins.get("native_task_fence") == 2','claim["fence"] == pins.get("native_task_fence") == '+I.claim.task.fence,"actual_new_task_fence",controllerGroups);
 let workflow=B["WORKFLOW.yml"];
 workflow=edit(workflow,"f86-eight18-seven-fourteenth-native","f86-eight18-seven-fourteenth-repaired-native","new_workflow_name_route_packet",workflowGroups,true);
 workflow=edit(workflow,"p196-r64-eight18-seven-fourteenth-native-v1",schema,"bootstrap_exact_schema",workflowGroups);
 for(const t of I.targets){const old=originalPins.targets.find(r=>r.module===t.module);if(old.source_sha256!==t.source.sha256)workflow=edit(workflow,JSON.stringify({bytes:old.source_bytes,sha256:old.source_sha256}),JSON.stringify({bytes:t.source.bytes,sha256:t.source.sha256}),"sealed_projection_"+t.name,workflowGroups);}
 put("run_gate.py",controller);put("WORKFLOW.yml",workflow);
 put("ACTUAL_NATIVE_CLAIM.json",pretty(I.claim));
 put("INDEPENDENT_CONTROL_REVIEW.json",pretty({schema:1,status:"PENDING_GENUINE_CURRENT_INDEPENDENT_CONTROL_REVIEW",candidate_scope:I.config.scope,approved_scope:null,approved_limits:null,approved_code_sha256:null,approved_immutable_input_sha256:null,approved_workflow_sha256:null,approved_input_handoff_sha256:null,approved_operative_closure:null,author_cannot_approve_current_controls:true,native_execution:0}));
 pins.schema=schema;pins.enabled=false;pins.native_task_fence=I.claim.task.fence;
 pins.activation_blockers=["Genuine independent current repaired controls review","Root finalization, live exact task/fence and unused route check"];
 pins.proposed_branch=I.config.branch;pins.proposed_workflow=I.config.workflow;pins.source_authorities=authority;
 pins.new_source_commits=[I.config.source_candidate];pins.new_source_review_commits=[I.config.source_review];
 pins.targets=pins.targets.map(old=>{const t=I.targets.find(t=>t.module===old.module);return{...old,source_sha256:t.source.sha256,source_bytes:t.source.bytes};});
 pins.control_review={file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:P(F["INDEPENDENT_CONTROL_REVIEW.json"]).sha256};
 const endpoints=JSON.parse(B["ENDPOINTS.json"]);for(const row of endpoints.endpoints){const t=I.targets.find(t=>t.module===row.module);row.source_sha256=t.source.sha256;row.source_authority=authority[t.module];}put("ENDPOINTS.json",pretty(endpoints));
 const binding=JSON.parse(B["SOURCE_REVIEW_BINDING.json"]);binding.source_authorities=authority;put("SOURCE_REVIEW_BINDING.json",pretty(binding));
 const handoff=JSON.parse(B["ACCEPTED47_HANDOFF.json"]);handoff.source_authorities=authority;put("ACCEPTED47_HANDOFF.json",pretty(handoff));
 const contracts=JSON.parse(B["TARGET_CONTRACTS.json"]);for(const c of contracts.targets){const t=I.targets.find(t=>t.module===c.module),a=authority[c.module];c.prefix="repair_source";c.review_commit=a.review_commit;c.candidate_commit=a.candidate_commit;c.review_pin=P(F[a.file]);c.source=P(I.repairFiles[t.source.file]);c.audit=P(I.repairFiles[t.audit.file]);c.review_file=a.file;c.public_file=a.public_file;c.public_pin=P(F[a.public_file]);c.review_static_count=a.check_count;}put("TARGET_CONTRACTS.json",pretty(contracts));
 const readiness=JSON.parse(B["READINESS.json"]);readiness.source_reviews=authority;readiness.actual_task=I.claim;readiness.status="DISABLED_REPAIRED_FIVE_SOURCE_APPROVED_CONTROLS_PENDING";readiness.gate_enabled=false;readiness.current_control_review=null;readiness.new_native_attempts=0;readiness.original_failure={commit:I.config.failure,run:51985392957,new_objects:0,original_LOG:1,original_ART:0};put("READINESS.json",pretty(readiness));
 const scope=JSON.parse(B["PREPARATION_SCOPE.json"]);scope.status="INACTIVE_REPAIRED_FIVE_TARGET_SCOPE";scope.base={commit:I.config.baseline,root:I.config.baseline_root,packet_tree:I.config.baseline_packet,genuine_control_review:I.config.baseline_review};scope.proposed_branch=I.config.branch;scope.proposed_workflow=I.config.workflow;scope.pending_requirements=["Genuine current independent controls","Root finalization/live claim/unused route"];put("PREPARATION_SCOPE.json",pretty(scope));
 const native=JSON.parse(B["NATIVE_BODY_BINDING.json"]);native.baseline_commit=I.config.baseline;native.baseline_file=prior+"run_gate.py";put("NATIVE_BODY_BINDING.json",pretty(native));
 put("CONTROLLER_DELTA.json",pretty({schema:1,baseline:I.config.baseline,before:P(B["run_gate.py"]),after:P(controller),groups:controllerGroups,whole_forward_inverse:true,unchanged_native_body:native.body,accepted_input_and_restoration_code_changed:false}));
 put("WORKFLOW_DELTA.json",pretty({schema:1,baseline:I.config.baseline,before:P(B["WORKFLOW.yml"]),after:P(workflow),groups:workflowGroups,whole_forward_inverse:true,internal_native_prefix_retained:"r64-eight18-seven-fourteenth",upload_label_retained:"f86-eight18-zero-tail-"+"$"+"{{ github.run_id }}-"+"$"+"{{ github.run_attempt }}",helpers_cache_transport_resources_unchanged:true}));
 const pg=[];for(const k of Object.keys(pins))if(k!=="files"&&H.canon(pins[k])!==H.canon(originalPins[k]))pg.push({key:k,old:originalPins[k],new:pins[k]});
 put("CONFIG_DELTA.json",pretty({schema:1,baseline:I.config.baseline,groups:pg,files_map_separately_bound:true,whole_nonfile_inverse:true}));
 put("BASELINE47_CONTRACT.json",pretty({schema:1,commit:I.config.baseline,tree:I.config.baseline_tree,packet_root:I.config.baseline_root,packet_tree:I.config.baseline_packet,files:I.baseRows.length,genuine_prior_control_review:I.config.baseline_review,prior_control_body:P(B["INDEPENDENT_CONTROL_REVIEW.json"]),prior_pins:P(B["gate_pins.json"]),prior_accepted_imports:P(B["accepted_imports.json"]),original_native_result:"FAILED_AFTER_SEVEN_COMPILE_NO_NEW_OBJECT",preservation_file:"BASELINE47_PRESERVATION.json",all_accepted_inputs_and_runtime_unchanged:true}));
 put("CURRENT_REPAIR_BINDING.json",pretty({schema:1,source_candidate:I.config.source_candidate,genuine_review_commit:I.config.source_review,review_root:I.sourceRoot,packet_tree:I.sourcePacket,prefix:"repair_source/",files:I.repairRows.length,rows:I.repairRows,source_authorities:authority,original17_binders:17,original14_premises:14,conclusion_implications:5,all5_audits_unchanged:true,exact_source_repair_groups:[4,4,0,3,3],native_acceptance:null}));
 put("ORIGINAL_FAILURE_BINDING.json",pretty({schema:1,commit:I.config.failure,root:I.config.failure_root,prefix:"original_failure/",packet_tree:I.failurePacket,files:I.failureRows.length,rows:I.failureRows,original_run:51985392957,original_job:160731166023,original_head:I.config.baseline,original_log_requests:1,original_artifact_requests:0,artifact_id:17926457716,no_original_reacquisition:true,first_module_failed_compile:true,new_objects:0,replays:0,audits:0,selected_custody_only:true}));
 put("PREPARATION_NOTES.md","# Repaired five-target preparation\n\nThis inactive gate selects the genuinely reviewed fourteen-span source repair after the failed original Seven compile. The accepted-input restoration helpers, all47 admitted records/providers/modes/nulls, complete runtime inventory and3921-byte native unit stay unchanged. All five literal audits and original17/14/five contracts stay exact. The new task, route, source hashes, genuine source authorities and sealed source projection identities are explicitly rebound. The failed packet and complete selected failure custody remain preserved. Current independent controls approval is pending; Root alone may finalize and activate.\n\nInternal r64-eight18-seven-fourteenth paths and the historical f86-eight18-zero-tail upload label remain exact. No old accepted proof is compiled or replayed. No controller/helper/Lean/model/original/ref action is performed by preparation.\n");
 put("README.md","# Inactive Seven-to-Fourteenth repaired native gate\n\nScope:47 accepted inputs,5 new modules,5 full endpoints,15 sequential stages. Source approval: "+I.config.source_review+". Order: Seven, TwelfthZero, Thirteenth, FourteenthExclusion, FourteenthJoint. Every first failure stops the chain; earlier outputs and diagnostics remain retained without implying acceptance. All47 accepted objects are restore-only.\n\nSee the complete inverse files, CURRENT_REPAIR_BINDING.json, ORIGINAL_FAILURE_BINDING.json and CONTROL_REVIEW_REQUIREMENTS.json. Only a separate genuine current controls review can authorize Root finalization.\n");
 return{files:F,rows:R,pins,changed_existing:changed,authority,controllerGroups,workflowGroups,configGroups:pg,status,schema,prior_prefix:prior};
}
