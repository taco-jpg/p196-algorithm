function stageB(load,store,H){
 const U=Function(load("CST:constructorHelper"))()(load,store,H),{C,D,raw,put,check,need}=U;
 const derivatives=load("CST:derivations")||[];
 const pairs=[["NativeSampleFactsCertificate","NativeCertifiedSeededLearnerTrace"],["native_sample_facts_certificate","native_certified_seeded_learner_trace"],["native-sample-facts-certificate","native-certified-seeded-learner-trace"],["NATIVE_SAMPLE_FACTS_CERTIFICATE","NATIVE_CERTIFIED_SEEDED_LEARNER_TRACE"]];
 const derive=(path,target,extra=[])=>{
   const old=raw("donor/"+path);let current=old;const operations=[];
   for(const [from,to] of [...pairs,...extra]){const count=current.split(from).length-1;if(!count)continue;current=U.replace(current,from,to,count);operations.push({from,to,occurrences:count});}
   let inverse=current;for(const op of operations.slice().reverse())inverse=U.replace(inverse,op.to,op.from,op.occurrences);
   check("B forward/inverse "+path,inverse===old,{operations:operations.length,substitutions:operations.reduce((n,x)=>n+x.occurrences,0)},null);
   const pin=put(target,current,true);derivatives.push({parent_commit:D.commit,parent_path:path,parent:load("CST:pin:donor/"+path),current_path:target,current:pin,operations,exact_forward:true,exact_inverse:true,source_only:true,invocations:0});return pin;
 };
 const producer=derive("print_retained_diagnostics.py","templates/print_retained_diagnostics.py");
 const decoder=derive("owned_decoder/decode_owned_original.js","templates/owned_decoder/decode_owned_original.js");
 const workflow=derive("workflow.yml.draft","templates/workflow.yml.draft");
 const harness=derive("compile_source/harness/compile_new_module.py","templates/compile_source/harness/compile_new_module.py",[
  ["FROZEN_39_FULL_ACCEPTED_SOURCE_OBJECT_IMPORTS","FROZEN_44_FULL_ACCEPTED_SOURCE_OBJECT_IMPORTS"],["!=39","!=44"],["!=40","!=45"],["!=78","!=88"],["!=126","!=int('__CST_PROTECTED_COUNT__')"],
  ["e900c3c706343cfbbefaacbd818a45015d08abb49708b12c02c1223836dbc653","__CST_ACCEPTED_IMPORTS_SHA256__"],
  ["ad5e723b5a1c1f16252529c9965ee44e8fb471776922c2b02e5c8730c4bd04b4","__CST_EXECUTION_INPUTS_SHA256__"],
  ["def main():\n","def main():\n    raise RuntimeError('INERT Certified preparation: genuine Seeded and Mixed FULL bindings and independent operations acceptance are required')\n"]
 ]);
 const installer=derive("install_new_source.py","templates/install_new_source.py",[
  ["28bd226e2f6b0237532b367f6c29a279d4ca812f1b57d7969627fcba645e85ba","__CST_COMPILE_CONTRACT_SHA256__"],
  ["3f7f3d9510f6aff7924ca999ab9d5855449264bb",C.source_commit],
  ["10747b7597474b4a09742b631e9dd053f68a0bb37b7579a6625ab17b0ce38bc1",load("CST:pin:source").sha256],
  ["FROZEN_REVIEWED_SAMPLE_FACTS_CERTIFICATE_SOURCE_ALL_IMPORTS_FULL","FROZEN_REVIEWED_CERTIFIED_SEEDED_LEARNER_TRACE_SOURCE_ALL_IMPORTS_FULL"],
  ["contract['protected_paths']==126","contract['protected_paths']==int('__CST_PROTECTED_COUNT__')"],
  ["contract_path=P/'first_compile_contract.json'","raise RuntimeError('INERT Certified preparation: no installer execution before genuine pending FULL bindings')\ncontract_path=P/'first_compile_contract.json'"]
 ]);
 const helperPin=load("CST:pin:donor/official/replay_owned_module.py");
 put("templates/official/replay_owned_module.py",raw("donor/official/replay_owned_module.py"),true);
 check("B exact accepted official helper unchanged",load("CST:new:templates/official/replay_owned_module.py")===raw("donor/official/replay_owned_module.py"),helperPin,helperPin);
 const oldContract=JSON.parse(raw("donor/owned_decoder/binding_contract.json"));
 const rename=x=>typeof x==="string"?pairs.reduce((s,[a,b])=>s.split(a).join(b),x):Array.isArray(x)?x.map(rename):x&&typeof x==="object"?Object.fromEntries(Object.entries(x).map(([k,v])=>[k,rename(v)])):x;
 const contract=rename(oldContract);
 contract.status="INERT_DECODER_SOURCE_PREPARATION_FINAL_OPERATIONS_AND_ACTUAL_BINDING_PENDING";
 contract.decoder={path:"owned_decoder/decode_owned_original.js",bytes:decoder.bytes,sha256:decoder.sha256,git_blob:decoder.git_blob};
 contract.producer={path:"print_retained_diagnostics.py",bytes:producer.bytes,sha256:producer.sha256,git_blob:producer.git_blob};
 contract.scope={module:C.module,source:load("CST:pin:source"),endpoint_count:1,endpoints:C.endpoints,current_accepted_dependencies:42,required_dependencies:44,pending_FULL_dependencies:2,total_closure:45};
 contract.parent_decoder={commit:D.commit,source:load("CST:pin:donor/owned_decoder/decode_owned_original.js"),contract:load("CST:pin:donor/owned_decoder/binding_contract.json"),accepted_review:load("CST:pin:donor_activation/independent_hosted_review.json"),actual_donor_FULL:load("CST:pin:facts_FULL"),old_checks_replayed:0};
 contract.current_operations_commit=null;contract.current_operations_plan=null;contract.current_source_manifest=null;contract.current_pending_FULLs=["NativeSeededEdgeTrace","NativeSeededLearnerTrace"];contract.independent_decoder_source_review=null;contract.full_kernel_acceptance=false;
 const contractPin=put("templates/owned_decoder/binding_contract.json",contract);
 const producerText=load("CST:new:templates/print_retained_diagnostics.py"),decoderText=load("CST:new:templates/owned_decoder/decode_owned_original.js");
 check("B 37 fixed role descriptors retained",contract.role_count===37&&JSON.stringify(contract.roles)===JSON.stringify(oldContract.roles),contract.role_count,37);
 check("B unchanged byte/protocol bounds",["maximum_file_bytes","maximum_total_bytes","chunk_bytes","maximum_original_utf8_bytes"].every(k=>contract[k]===oldContract[k]),Object.fromEntries(["maximum_file_bytes","maximum_total_bytes","chunk_bytes","maximum_original_utf8_bytes"].map(k=>[k,contract[k]])),null);
 check("B current decoder function declared",decoderText.includes("function decodeNativeCertifiedSeededLearnerTraceOwnedCompileAndOfficialDiagnostics(log)"),true,true);
 check("B current diagnostic paths declared",producerText.includes("native_certified_seeded_learner_trace/first_compile")&&decoderText.includes("native_certified_seeded_learner_trace/first_compile")&&!producerText.includes("native_sample_facts_certificate/first_compile")&&!decoderText.includes("native_sample_facts_certificate/first_compile"),true,true);
 store("CST:derivations",derivatives);store("CST:protocolPins",{producer,decoder,workflow,helper:helperPin,contract:contractPin,harness,installer});
 put("metadata/current_program_derivations.json",{schema:"p196-certified-seeded-current-program-derivations-v1",source_only:true,derivatives,all_subject_calls:0,accepted_validator_replays:0});
 return {producer,decoder,workflow,harness,installer,contract:contractPin,derivatives:derivatives.length,checks:load("CST:newChecks").length};
}return stageB;