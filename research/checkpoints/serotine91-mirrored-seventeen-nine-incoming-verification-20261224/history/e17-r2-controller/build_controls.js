function buildE17R2(H,inputs,programs) {
 const J=x=>JSON.stringify(x,null,2)+"\n",C=x=>JSON.parse(JSON.stringify(x)),P=s=>H.pinText(s);
 const baseline=JSON.parse(inputs.baseline_raw),packet=JSON.parse(inputs.source_packet_raw),review=JSON.parse(inputs.delta_review_raw);
 const bpin=P(inputs.baseline_raw),ppin=P(inputs.source_packet_raw),rpin=P(inputs.delta_review_raw);
 const module=packet.module,short=module.split(".").pop(),prefix="targets/"+short+"/";
 const files=Object.fromEntries(Object.entries(baseline.files).map(([p,v])=>[p,v.content]));
 const recipes=[],history="history/e17-original-controller/";
 function put(path,raw) {
  if(typeof raw!=="string")throw Error("Nontext payload "+path);
  if(Object.hasOwn(baseline.files,path)&&baseline.files[path].content!==raw) {
   const hp=history+path;if(Object.hasOwn(files,hp)&&files[hp]!==baseline.files[path].content)throw Error("History collision "+hp);
   files[hp]=baseline.files[path].content;
  }
  files[path]=raw;
 }
 function replace(path,before,after,label) {
  const body=files[path];if(body.split(before).length-1!==1)throw Error("Unique replacement "+label);
  const result=body.replace(before,after);
  if(result.split(after).length-1!==1||result.replace(after,before)!==body)throw Error("Inverse replacement "+label);
  recipes.push({path,label,before,after,count:1,input:P(body),output:P(result)});put(path,result);
 }
 const originalPacketRaw=packet.files["context/ORIGINAL_SOURCE_PACKET.json"].content;
 const originalReviewRaw=packet.files["context/ORIGINAL_FULL_SOURCE_REVIEW.json"].content;
 const originalPacket=JSON.parse(originalPacketRaw),originalReview=JSON.parse(originalReviewRaw);
 const source=packet.files[short+".lean.txt"].content,audit=packet.files["ImportedAudit.lean.txt"].content;
 if(P(originalPacketRaw).git_blob!=="7ac333aebbff616dfea0911360ac7abb58027f00"||
    P(originalReviewRaw).git_blob!=="32102c161a6b7ba73e30409a1ff00097ecf84257")throw Error("Original source authorities");
 if(review.packet.git_blob!==ppin.git_blob||review.source.sha256!==P(source).sha256||review.audit.sha256!==P(audit).sha256)throw Error("Current source authority");
 const inserted="  all_goals unfold MirroredSeventeenRows\n";
 if(source.split(inserted).length!==2||source.replace(inserted,"")!==originalPacket.files[short+".lean.txt"].content)throw Error("One-line source inverse");
 if(audit!==baseline.files["audits/"+short+".lean.txt"].content)throw Error("Unchanged audit");
 const oldAuthority=baseline.source_authorities[module];
 for(const path of [baseline.driver,baseline.preparer]) {
  replace(path,oldAuthority.source_packet.git_blob,ppin.git_blob,"current_source_packet_literal");
  replace(path,oldAuthority.independent_review.git_blob,rpin.git_blob,"current_source_delta_review_literal");
 }
 const prep=baseline.preparer;
 const oldStart="            require(review['status']=='PASS_INDEPENDENT_SOURCE_API_REVIEW_CURRENT_R1_NATIVE_PENDING'";
 const oldEnd="            require(metadata['schema']=='p196-complete-literal-full1-source-review-derived-metadata-v1'";
 const start=files[prep].indexOf(oldStart),end=files[prep].indexOf(oldEnd);
 if(start<0||end<=start)throw Error("Original full review guard boundaries");
 const newGuards=String.raw`            original_packet_raw=file_body(packet['files']['context/ORIGINAL_SOURCE_PACKET.json']).encode()
            original_review_raw=payload[prefix+'original_full_source_review.json']
            require(original_review_raw==file_body(packet['files']['context/ORIGINAL_FULL_SOURCE_REVIEW.json']).encode(),'Original full source review bytes differ')
            require(pin(original_packet_raw)['git_blob']=='7ac333aebbff616dfea0911360ac7abb58027f00' and pin(original_review_raw)['git_blob']=='32102c161a6b7ba73e30409a1ff00097ecf84257','Exact original full source authorities required')
            original_packet=json.loads(original_packet_raw); original_review=json.loads(original_review_raw)
            original_source=file_body(original_packet['files'][source_name]).encode()
            require(file_body(original_packet['files']['ImportedAudit.lean.txt']).encode()==audit,'Original complete full1 audit changed')
            require(original_review['status']=='PASS_INDEPENDENT_SOURCE_API_REVIEW_CURRENT_R1_NATIVE_PENDING' and original_review['reviewer']=='/root/support_witness_lean' and original_review['source_author']=='/root','Original independent full1 source review required')
            require(original_review['check_count']==210 and len(original_review['checks'])==210 and original_review['all_checks_pass'] is True and all(item['pass'] is True for item in original_review['checks']),'Original complete source checks required')
            require(original_review['mathematical_finding_count']==17 and len(original_review['findings'])==17 and original_review['source_correction_requested'] is False,'Original mathematical findings differ')
            require(original_review['module']==row['module'] and original_review['endpoints']==row['endpoints'] and original_review['packet']==pin(original_packet_raw),'Original source/API authority differs')
            require(original_review['source']==pin(original_source) and original_review['audit']==pin(audit),'Original reviewed source/audit identities differ')
            require(all(original_review['execution'][key]==0 for key in ('lean_invocations','checker_invocations','old_native_invocations','new_native_invocations','provider_original_acquisitions','ref_mutations')),'Original source-only review scope differs')
            require(review['status']=='PASS_INDEPENDENT_EXACT_SOURCE_DELTA_API_REVIEW_NATIVE_PENDING' and review['reviewer']=='/root/support_witness_lean' and review['source_author']=='/root','Exact current independent R2 delta review required')
            require(review['check_count']==74 and len(review['checks'])==74 and review['all_checks_pass'] is True and all(item['pass'] is True for item in review['checks']),'Complete current delta checks required')
            require(review['finding_count']==8 and len(review['findings'])==8,'Complete current delta findings required')
            require(all(review['execution'][key]==0 for key in ('lean_invocations','checker_invocations','old_native_invocations','new_native_invocations','provider_original_acquisitions','ref_mutations')),'Current source-only review scope differs')
            require(review['module']==row['module'] and review['endpoints']==row['endpoints'] and review['packet']==pin(raw_packet),'Exact current source authority differs')
            require(all(review['original_full_source_review'][key]==pin(original_review_raw)[key] for key in ('bytes','sha256','git_blob')) and review['original_full_source_review']['packet']==pin(original_packet_raw),'Current delta does not bind the original full source review')
            require(review['original_full_source_review']['source']==pin(original_source) and review['original_full_source_review']['audit']==pin(audit),'Current delta original byte identities differ')
            inserted='  all_goals unfold MirroredSeventeenRows\n'
            require(source.decode().count(inserted)==1 and source.decode().replace(inserted,'',1)==original_source.decode(),'Exact sole unfolding insertion required')
            require(review['delta']['inserted_line']==inserted and review['delta']['added_bytes']==41 and review['delta']['occurrences']==1,'Reviewed unfolding delta differs')
            require(all(review['delta'][key] is False for key in ('public_statement_changed','public_proof_changed','full_audit_changed')),'Public endpoint or audit changed')
            require(review['full_audit']==original_review['full_audit']==audit.decode() and metadata['type_examples']==[review['full_expanded_example']]==[original_review['full_expanded_example']],'Exact unchanged full audit and expanded example differ')
`;
 replace(prep,files[prep].slice(start,end),newGuards,"retain_original_full_review_and_bind_exact_R2_delta");
 const oldMeta="            require(metadata['metadata_origin']==dict(kind='EXACT_UNCHANGED_AUDIT_AND_INDEPENDENT_REVIEW',source_packet=pin(raw_packet),independent_source_review=pin(raw_review),full_example_field='full_expanded_example',full_audit_field='full_audit'),'Exact derived metadata authority differs')";
 const newMeta="            require(metadata['metadata_origin']==dict(kind='EXACT_UNCHANGED_FULL1_AUDIT_ORIGINAL_REVIEW_AND_R2_DELTA',source_packet=pin(raw_packet),independent_source_review=pin(raw_review),original_source_packet=pin(original_packet_raw),original_full_source_review=pin(original_review_raw),full_example_field='full_expanded_example',full_audit_field='full_audit'),'Exact derived R2 metadata authorities differ')";
 replace(prep,oldMeta,newMeta,"bind_both_metadata_authorities");
 replace(prep,"            for name in ('SOURCE_PACKET.json','ENDPOINTS.json','support_source_review.json'):",
              "            for name in ('SOURCE_PACKET.json','ENDPOINTS.json','support_source_review.json','original_full_source_review.json'):",
              "stage_original_full_source_review");
 const md=C(JSON.parse(files[prefix+"ENDPOINTS.json"]));md.source=P(source);md.audit=P(audit);
 md.metadata_origin={kind:"EXACT_UNCHANGED_FULL1_AUDIT_ORIGINAL_REVIEW_AND_R2_DELTA",source_packet:ppin,independent_source_review:rpin,original_source_packet:P(originalPacketRaw),original_full_source_review:P(originalReviewRaw),full_example_field:"full_expanded_example",full_audit_field:"full_audit"};
 put(prefix+"ENDPOINTS.json",J(md));put(prefix+"SOURCE_PACKET.json",inputs.source_packet_raw);
 put(prefix+"support_source_review.json",inputs.delta_review_raw);put(prefix+"original_full_source_review.json",originalReviewRaw);
 put("sources/"+short+".lean.txt",source);
 const spec=C(JSON.parse(files["input.json"])),row=spec.modules[0];
 row.source_bytes=P(source).bytes;row.source_sha256=P(source).sha256;
 const origin={kind:"EXACT_IMMUTABLE_R2_SOURCE_PACKET_WITH_ORIGINAL_FULL1_AND_DELTA_REVIEWS",
  packet_blob:ppin.git_blob,packet_bytes:ppin.bytes,packet_sha256:ppin.sha256,
  review_blob:rpin.git_blob,review_bytes:rpin.bytes,review_sha256:rpin.sha256,
  original_packet_blob:P(originalPacketRaw).git_blob,original_full_review_blob:P(originalReviewRaw).git_blob,
  original_full_review_bytes:P(originalReviewRaw).bytes,original_full_review_sha256:P(originalReviewRaw).sha256,
  source_blob:P(source).git_blob,audit_blob:P(audit).git_blob,source_owner_commit:null};
 row.source_origin=origin;spec.source_origins[module]=origin;put("input.json",J(spec));
 const failurePrefix="history/e17-original-51940486598/";
 for(const [path,record] of Object.entries(inputs.failure_files))put(failurePrefix+path,record.content);
 put("history/e17-original-controller/INDEPENDENT_CONTROLLER_REVIEW.json",inputs.baseline_controller_review_raw);
 put("history/e17-original-controller/EXPECTED_PREPARED_CONTROL.json",baseline.expected_prepared_control.content);
 put("history/e17-original-controller/EXPECTED_FOUNDATION_COPY_RECEIPT.json",inputs.failure_files["original/r91-mirrored-seventeen-nine-incoming-prepare/packet/provenance/FOUNDATION_COPY_RECEIPT.json"].content);
 put("CURRENT_SOURCE_REPAIR.json",packet.files["SOURCE_REPAIR.json"].content);
 const facts={repository:baseline.repository,directory:baseline.directory,branch:baseline.branch,workflow_path:baseline.workflow_path,
  driver:baseline.driver,preparer:baseline.preparer,module,short,revision:"R2_EXPLICIT_UNFOLDING_RETRY",
  scope:baseline.scope,baseline_controller:bpin,baseline_controller_review:P(inputs.baseline_controller_review_raw),
  source_packet:ppin,source_delta_review:rpin,original_full_source_review:P(originalReviewRaw),
  required_primary_parent:"d98927d625282d8a49329ebec7c886810a0fb6eb",
  expected_failed_branch_head:"dc3228a793e6d297925c73be0557c37d8326ec10",
  original_run:51940486598,original_job:160589671444,original_attempt:1,
  source_author:"/root",source_independent_reviewer:"/root/support_witness_lean",
  controller_author:"/root/verification_route",controller_independent_reviewer:"/root",
  activation_and_original_custody_owner:"/root",native_executions:0,old_native_executions:0,provider_original_acquisitions:0,ref_mutations:0};
 put("BUILD_FACTS.json",J(facts));
 const reproBefore='["SOURCE_PACKET.json","ENDPOINTS.json","support_source_review.json"]';
 const reproAfter='["SOURCE_PACKET.json","ENDPOINTS.json","support_source_review.json","original_full_source_review.json"]';
 replace("reproduce_preparation.js",reproBefore,reproAfter,"data_only_simulation_add_original_full_review");
 put("build_controls.js",programs.builder);
 put("AUTHOR_CHECKS.js",programs.verifier);
 put("reproduce_author_checks.js",String.raw`const fs=require("fs"),vm=require("vm");
const input=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
const context={TextEncoder};vm.createContext(context);
vm.runInContext(input.hash_program+"\n"+input.tree_program+"\n"+input.builder_program+"\n"+input.verifier_program,context);
context.inputs=input.inputs;context.programs={builder:input.builder_program,verifier:input.verifier_program};
vm.runInContext("globalThis.built=buildE17R2({pinText,computeGitTrees},inputs,programs); globalThis.report=verifyE17R2({pinText,computeGitTrees},inputs,built);",context);
process.stdout.write(JSON.stringify(context.report,null,2)+"\n");
`);
 put("CONTROLLER_DERIVATION.json",J({schema:"p196-e17-r2-exact-controller-delta-v1",baseline:bpin,recipes,
  native_controller_recipe_count:recipes.filter(x=>x.path.endsWith(".py")).length,
  simulation_recipe_count:recipes.filter(x=>x.path==="reproduce_preparation.js").length,
  source_delta:{inserted_line:inserted,bytes:41,audit_unchanged:true},
  inherited_branch:true,workflow_template_unchanged:true,engine_runtime_policy_native_unchanged:true,
  required_primary_parent:facts.required_primary_parent,expected_failed_branch_head:facts.expected_failed_branch_head}));
 put("REPRODUCTION.json",J({schema:"p196-e17-r2-controller-reproduction-v1",method:"Build from the exact original proposal, current source packet and current independent delta report, all 32 original failure-custody files, and the original independent controller report. Run the saved pure JavaScript verifier. Finalize by adding its report, regenerating retention and the strict payload manifest, then render the unchanged workflow template with the exact manifest/control hashes.",baseline:bpin,current_source_packet:ppin,current_delta_review:rpin,host_execution_required:false,native_execution_required:false,provider_original_acquisition_required:false}));
 put("README.md",[
  "# Mirrored E17/A9 incoming: explicit unfolding retry",
  "",
  "One repaired new module, one complete endpoint audit, three new native stages. The sole old dependency is the exact accepted Foundation, copied from pinned Git blobs with zero old native stages.",
  "",
  "The source adds exactly one 41-byte unfolding line in a private scalar helper. The public statement, public proof and full audit are unchanged. The original 210-check/17-finding source review and the current 74-check/8-finding delta review are both bound by the preparer.",
  "",
  "The failed original candidate dc3228a793e6d297925c73be0557c37d8326ec10 and run 51940486598 remain in history, including all 32 custody files and seven explicit absent members. Original provider intake is closed (log 1, archive 0). No object, replay, audit or acceptance is inferred from that failure.",
  "",
  "Root alone publishes the inactive candidate, independently binds it, updates the existing branch after a fresh expected-head check, and acquires the next original outcome. The required primary is the actual failure-custody commit d98927d625282d8a49329ebec7c886810a0fb6eb. All independent controller reviews and Root binding metadata must be outside the strict payload directory.",
  "",
  "Preparation is simulated from exact text and already-accepted Foundation descriptors. The author does not execute generated Python, Lean, a checker, a provider acquisition, or a ref update. Runtime, 8 GiB/1200-second/one-thread limits, native command block, audit parser, console exporter and workflow template retain their exact baseline bytes.",
  ""
 ].join("\n"));
 return {files,input:spec,metadata:md,recipes,facts,baseline_pin:bpin,source_packet_pin:ppin,delta_review_pin:rpin,
  source_pin:P(source),audit_pin:P(audit),original_full_review_pin:P(originalReviewRaw),
  failure_prefix:failurePrefix,history_prefix:history,expected_baseline_control:baseline.expected_prepared_control};
}
