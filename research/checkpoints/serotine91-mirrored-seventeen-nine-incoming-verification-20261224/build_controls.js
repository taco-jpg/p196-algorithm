function buildE17R3(H,inputs,programs) {
 const J=x=>JSON.stringify(x,null,2)+"\n",C=x=>JSON.parse(JSON.stringify(x)),P=s=>H.pinText(s);
 const baseline=JSON.parse(inputs.baseline_raw),packet=JSON.parse(inputs.source_packet_raw),review=JSON.parse(inputs.delta_review_raw);
 const bpin=P(inputs.baseline_raw),ppin=P(inputs.source_packet_raw),rpin=P(inputs.delta_review_raw);
 const module=packet.module,short=module.split(".").pop(),prefix="targets/"+short+"/";
 const files=Object.fromEntries(Object.entries(baseline.files).map(([path,entry])=>[path,entry.content]));
 const history="history/e17-r2-controller/",failurePrefix="history/e17-r2-original-51944433947/",recipes=[];
 function put(path,raw){
  if(typeof raw!=="string")throw Error("Exact text required: "+path);
  if(Object.hasOwn(baseline.files,path)&&baseline.files[path].content!==raw){
   const retained=history+path;
   if(Object.hasOwn(files,retained)&&files[retained]!==baseline.files[path].content)throw Error("Historical collision: "+retained);
   files[retained]=baseline.files[path].content;
  }
  files[path]=raw;
 }
 function replace(path,before,after,label){
  const raw=files[path];if(raw.split(before).length-1!==1)throw Error("Unique exact replacement: "+label);
  const changed=raw.replace(before,after);
  if(changed.split(after).length-1!==1||changed.replace(after,before)!==raw)throw Error("Exact replacement inverse: "+label);
  recipes.push({path,label,before,after,count:1,input:P(raw),output:P(changed)});put(path,changed);
 }
 const source=packet.files[short+".lean.txt"].content,audit=packet.files["ImportedAudit.lean.txt"].content;
 const priorSource=packet.files["context/R2_SOURCE.lean.txt"].content,priorReviewRaw=packet.files["context/R2_SOURCE_REVIEW.json"].content;
 const originalPacketRaw=packet.files["context/ORIGINAL_SOURCE_PACKET.json"].content;
 const originalReviewRaw=packet.files["context/ORIGINAL_FULL_SOURCE_REVIEW.json"].content;
 const repair=JSON.parse(packet.files["SOURCE_REPAIR.json"].content);
 if(P(originalPacketRaw).git_blob!=="7ac333aebbff616dfea0911360ac7abb58027f00"||P(originalReviewRaw).git_blob!=="32102c161a6b7ba73e30409a1ff00097ecf84257")throw Error("Exact original full source authorities");
 if(priorSource!==baseline.files["sources/"+short+".lean.txt"].content||priorReviewRaw!==baseline.files[prefix+"support_source_review.json"].content)throw Error("Exact baseline R2 source/delta authority");
 if(audit!==baseline.files["audits/"+short+".lean.txt"].content||originalReviewRaw!==baseline.files[prefix+"original_full_source_review.json"].content)throw Error("Unchanged public audit/original full review");
 if(priorSource.split(repair.before).length!==2||priorSource.replace(repair.before,repair.after)!==source||source.replace(repair.after,repair.before)!==priorSource)throw Error("Whole private-proof source inverse");
 if(review.packet.git_blob!==ppin.git_blob||review.source.sha256!==P(source).sha256||review.audit.sha256!==P(audit).sha256)throw Error("Current independent source authority");
 const previousAuthority=baseline.source_authorities[module];
 for(const path of[baseline.driver,baseline.preparer]){
  replace(path,previousAuthority.source_packet.git_blob,ppin.git_blob,"current_R3_source_packet_literal");
  replace(path,previousAuthority.independent_delta_review.git_blob,rpin.git_blob,"current_R3_source_delta_review_literal");
 }
 const prep=baseline.preparer;
 const begin=files[prep].indexOf("            require(review['status']=='PASS_INDEPENDENT_EXACT_SOURCE_DELTA_API_REVIEW_NATIVE_PENDING'");
 const end=files[prep].indexOf("            require(metadata['schema']=='p196-complete-literal-full1-source-review-derived-metadata-v1'",begin);
 if(begin<0||end<=begin)throw Error("Current prior-delta guard boundaries");
 replace(prep,files[prep].slice(begin,end),programs.guards,"bind_current126_plus12_private_proof_delta_and_prior_review_history");
 const beforeMeta="            require(metadata['metadata_origin']==dict(kind='EXACT_UNCHANGED_FULL1_AUDIT_ORIGINAL_REVIEW_AND_R2_DELTA',source_packet=pin(raw_packet),independent_source_review=pin(raw_review),original_source_packet=pin(original_packet_raw),original_full_source_review=pin(original_review_raw),full_example_field='full_expanded_example',full_audit_field='full_audit'),'Exact derived R2 metadata authorities differ')";
 const afterMeta="            require(metadata['metadata_origin']==dict(kind='EXACT_UNCHANGED_FULL1_AUDIT_ORIGINAL_REVIEW_AND_R3_DELTA',source_packet=pin(raw_packet),independent_source_review=pin(raw_review),original_source_packet=pin(original_packet_raw),original_full_source_review=pin(original_review_raw),prior_r2_source=pin(prior_source),prior_r2_delta_review=pin(prior_review_raw),full_example_field='full_expanded_example',full_audit_field='full_audit'),'Exact derived R3 metadata authorities differ')";
 replace(prep,beforeMeta,afterMeta,"bind_current_original_and_prior_R2_metadata_authorities");
 const metadata=C(JSON.parse(files[prefix+"ENDPOINTS.json"]));metadata.source=P(source);metadata.audit=P(audit);
 metadata.metadata_origin={kind:"EXACT_UNCHANGED_FULL1_AUDIT_ORIGINAL_REVIEW_AND_R3_DELTA",source_packet:ppin,independent_source_review:rpin,
  original_source_packet:P(originalPacketRaw),original_full_source_review:P(originalReviewRaw),
  prior_r2_source:P(priorSource),prior_r2_delta_review:P(priorReviewRaw),full_example_field:"full_expanded_example",full_audit_field:"full_audit"};
 put(prefix+"ENDPOINTS.json",J(metadata));put(prefix+"SOURCE_PACKET.json",inputs.source_packet_raw);
 put(prefix+"support_source_review.json",inputs.delta_review_raw);put("sources/"+short+".lean.txt",source);
 const spec=C(JSON.parse(files["input.json"])),row=spec.modules[0];
 row.source_bytes=P(source).bytes;row.source_sha256=P(source).sha256;
 const origin={kind:"EXACT_IMMUTABLE_R3_SOURCE_PACKET_WITH_ORIGINAL_FULL1_AND_CURRENT_DELTA_REVIEWS",
  packet_blob:ppin.git_blob,packet_bytes:ppin.bytes,packet_sha256:ppin.sha256,
  review_blob:rpin.git_blob,review_bytes:rpin.bytes,review_sha256:rpin.sha256,
  original_packet_blob:P(originalPacketRaw).git_blob,original_full_review_blob:P(originalReviewRaw).git_blob,
  original_full_review_bytes:P(originalReviewRaw).bytes,original_full_review_sha256:P(originalReviewRaw).sha256,
  prior_r2_source_blob:P(priorSource).git_blob,prior_r2_delta_review_blob:P(priorReviewRaw).git_blob,
  source_blob:P(source).git_blob,audit_blob:P(audit).git_blob,source_owner_commit:null};
 row.source_origin=origin;spec.source_origins[module]=origin;put("input.json",J(spec));
 for(const[path,entry]of Object.entries(inputs.failure_files))put(failurePrefix+path,entry.content);
 put(history+"INDEPENDENT_CONTROLLER_REVIEW.json",inputs.baseline_controller_review_raw);
 put(history+"EXPECTED_PREPARED_CONTROL.json",baseline.expected_prepared_control.content);
 put(history+"ACTUAL_FOUNDATION_COPY_RECEIPT.json",inputs.failure_files["original/r91-mirrored-seventeen-nine-incoming-prepare/packet/provenance/FOUNDATION_COPY_RECEIPT.json"].content);
 put("CURRENT_SOURCE_REPAIR.json",packet.files["SOURCE_REPAIR.json"].content);
 put("reproduction/current_review_guards.py.txt",programs.guards);
 const facts={repository:baseline.repository,directory:baseline.directory,branch:baseline.branch,workflow_path:baseline.workflow_path,
  driver:baseline.driver,preparer:baseline.preparer,module,short,revision:"R3_PRIVATE_SCALAR_PROOF_RETRY",
  scope:baseline.scope,baseline_controller:bpin,baseline_controller_review:P(inputs.baseline_controller_review_raw),
  source_packet:ppin,source_delta_review:rpin,original_full_source_review:P(originalReviewRaw),
  prior_r2_source:P(priorSource),prior_r2_delta_review:P(priorReviewRaw),
  required_primary_parent:"c564fb1a6421a38458389f75999a7eb38b91c5a8",
  expected_failed_branch_head:"cc49db774255cb4c03688f5c28c845a69a65e079",
  last_known_canonical_checkpoint:"9ede711ab49022776f3e741e1684490542206ee6",
  original_run:51944433947,original_job:160602121003,original_attempt:1,
  prior_original_run:51940486598,source_author:"/root",source_independent_reviewer:"/root/support_witness_lean",
  controller_author:"/root/verification_route",controller_independent_reviewer:"/root",
  activation_and_original_custody_owner:"/root",native_executions:0,old_native_executions:0,
  provider_original_acquisitions:0,ref_mutations:0};
 put("BUILD_FACTS.json",J(facts));
 put("build_controls.js",programs.builder);put("AUTHOR_CHECKS.js",programs.verifier);
 put("CONTROLLER_DERIVATION.json",J({schema:"p196-e17-r3-exact-controller-delta-v1",baseline:bpin,recipes,
  native_controller_recipe_count:recipes.length,simulation_recipe_count:0,
  source_delta:{private_declaration:repair.declaration,byte_delta:P(source).bytes-P(priorSource).bytes,
   exact_forward_inverse:true,public_statement_changed:false,public_proof_changed:false,audit_changed:false,resource_limits_changed:false},
  inherited_branch:true,workflow_template_unchanged:true,engine_runtime_policy_native_unchanged:true,
  required_primary_parent:facts.required_primary_parent,expected_failed_branch_head:facts.expected_failed_branch_head}));
 put("REPRODUCTION.json",J({schema:"p196-e17-r3-controller-reproduction-v1",
  method:"Reconstruct from the exact217-file R2 proposal, current Root source packet, actual Support126+12 review, complete32-file R2 original failure and actual Root1037+15 controller review. Execute the saved pure JavaScript builder/verifier and unchanged preparation simulation; no Python, native or provider acquisition.",
  baseline:bpin,current_source_packet:ppin,current_delta_review:rpin,prior_review:P(priorReviewRaw),
  original_full_review:P(originalReviewRaw),complete_original_failures:[51940486598,51944433947]}));
 put("README.md",[
  "# Mirrored E17/A9 incoming: private scalar proof retry",
  "",
  "One repaired new module, one complete endpoint audit, three new native stages. The only old import is the exact accepted Foundation; original source/object/trace are copied with zero old native.",
  "",
  "Root replaced only scalar_mirrored_seven_rows private proof. The full public type, public proof, complete audit 和 resource limits remain exact. The preparer binds the original210+17 full review, current126+12 delta review 和 prior74+8 review history.",
  "",
  "Both original E17 failures are retained. Original run51940486598 failed with seven explicit folded-predicate goals. R2 run51944433947 exhausted the unchanged4,000,000-heartbeat cap; no object/replay/audit exists. Both original intakes are closed LOG1/archive0. No performance improvement or acceptance is claimed before native.",
  "",
  "All217 baseline payload bodies 和 all32 actual R2 failure-custody files remain exact, including seven explicit absent members. Current Root review metadata must stay outside the strict payload directory.",
  "",
  "Root alone reviews/binds/publishes the candidate, checks fresh expected branch headcc49db774255cb4c03688f5c28c845a69a65e079, activates once 和 collects original outcomes. Required primary is actual failure-custody commitc564fb1a6421a38458389f75999a7eb38b91c5a8.",
  "",
  "Author validation uses pure JavaScript text/data checks only. Generated Python/AST, Lean, checker, provider original acquisition 和 ref mutation remain unexecuted. The whole stage engine/native block/runtime/policy/exporter/workflow template 和 unchanged preparation simulator are retained.",
  ""
 ].join("\n"));
 return {files,input:spec,metadata,recipes,facts,baseline_pin:bpin,source_packet_pin:ppin,delta_review_pin:rpin,
  source_pin:P(source),audit_pin:P(audit),original_full_review_pin:P(originalReviewRaw),prior_review_pin:P(priorReviewRaw),
  failure_prefix:failurePrefix,history_prefix:history,expected_baseline_control:baseline.expected_prepared_control};
}
