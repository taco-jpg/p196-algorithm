function constructCertifiedStageC(load,store,H){
 const U=Function(load("CST:constructorHelper"))()(load,store,H),{C,D,raw,put,check,need}=U;
 const renames=[["NativeSampleFactsCertificate","NativeCertifiedSeededLearnerTrace"],["native_sample_facts_certificate","native_certified_seeded_learner_trace"],["native-sample-facts-certificate","native-certified-seeded-learner-trace"],["NATIVE_SAMPLE_FACTS_CERTIFICATE","NATIVE_CERTIFIED_SEEDED_LEARNER_TRACE"]];
 const derivations=load("CST:derivations")||[];
 function derive(path,changes){
  const original=raw("donor/"+path);let value=original;const operations=[];
  function edit(from,to,required=true){const n=value.split(from).length-1;need(!required||n>0,"Missing expected Stage C literal "+path+": "+from);if(n){value=U.replace(value,from,to,n);operations.push({from,to,occurrences:n});}}
  for(const [a,b]of renames)edit(a,b,false);
  for(const [a,b]of changes)edit(a,b);
  let inverse=value;for(const op of [...operations].reverse())inverse=U.replace(inverse,op.to,op.from,op.occurrences);
  check("C exact forward/inverse "+path,inverse===original,{operations:operations.length,substitutions:operations.reduce((s,x)=>s+x.occurrences,0)},null);
  const current=put("templates/"+path,value,true),row={parent_commit:D.commit,parent_path:path,parent:H.pinText(original),current_path:current.path,current,operations,exact_forward:true,exact_inverse:true,source_only:true,invocations:0};
  derivations.push(row);store("CST:derivations",derivations);return current;
 }
 const sourcePin=load("CST:pin:source"),peerPin=load("CST:pin:peer_API");
 const restorer=derive("restore_inputs.py",[
  ["b08ac12d7467465d66f0fc758e4f9f49aa7ecf1cd025251bcecdedb237bd4bae","__CST_REQUIREMENTS_SHA256__"],
  ["da0a65e071c1f9b58d4198fce23c7d0f3ef631ba9c08cb005a4919ff94adfad9","__CST_CHECKOUT_INDEX_SHA256__"],
  ["CHECKOUT_INDEX_BYTES = 17475","CHECKOUT_INDEX_BYTES = int('__CST_CHECKOUT_INDEX_BYTES__')"],
  ["828038f2a72c2b53f7b264cd51eca7dc6c6c5cb1","__CST_CHECKOUT_TREE__"],
  ["== 92","== int('__CST_CHECKOUT_COUNT__')"],
  ["<= 3154488","<= int('__CST_CHECKOUT_MAXIMUM_BYTES__')"],
  ["== 3154488","== int('__CST_CHECKOUT_MAXIMUM_BYTES__')"],
  ["== 10095051","== int('__CST_CHECKOUT_TOTAL_BYTES__')"],
  ["int('126')","int('__CST_PROTECTED_COUNT__')"],
  ["int('122')","int('__CST_PAYLOAD_COUNT__')"],
  ["'source_object_import_pairs': 39","'source_object_import_pairs': 44"],
  ["== 39","== 44"],["== 40","== 45"],
  ["def main():\n","def main():\n    raise RuntimeError('INERT Certified preparation: no restoration before genuine pending FULL bindings and final reviewed controls')\n"]
 ]);
 const wrapper=derive("official/run_same_object.py",[
  ["audit two endpoints","audit one endpoint"],
  ["10747b7597474b4a09742b631e9dd053f68a0bb37b7579a6625ab17b0ce38bc1",sourcePin.sha256],
  ["SOURCE_BYTES = 6779","SOURCE_BYTES = 3436"],
  ["['checked_sample_facts_sound', 'checked_certified_sample_trace']","['checked_certified_seeded_learner_trace']"],
  ["['endpoint_count'] == 2","['endpoint_count'] == 1"],
  ["Exactly the accepted two endpoint statements","Exactly the accepted single endpoint statement"],
  ["== 39","== 44"],["== 40","== 45"],
  ["Exactly the accepted 38 imports and additive 39-module closure","Exactly the accepted 44 imports and additive 45-module closure"],
  ["== 126","== int('__CST_PROTECTED_COUNT__')"],
  ["== 127","== int('__CST_COMPILE_PROTECTION_COUNT__')"],
  ["All 126 original inputs plus the untouched target source","All frozen original inputs plus the untouched target source"],
  ["== 149","== int('__CST_OFFICIAL_PROTECTION_COUNT__')"],
  ["Exact 126 prior and 23 current original/source verification protections","Exact frozen prior and current original/source verification protections"],
  ["fresh_endpoint_audits=2","fresh_endpoint_audits=1"],
  ["'fresh_endpoint_audits': 2","'fresh_endpoint_audits': 1"],
  ["def main():\n","def main():\n    raise RuntimeError('INERT Certified preparation: no official stage before final reviewed dependency bindings and a genuine successful current compile')\n"]
 ]);
 const coordinator=derive("run_first_compile.py",[
  ["fresh two-endpoint audit","fresh one-endpoint audit"],
  ["6d07058f75af3c8959bf0fe2a38fe765688b73c408550d802600abbe1460657f","__CST_PLAN_SHA256__"],
  ["int('126')","int('__CST_PROTECTED_COUNT__')"],
  ["== 39","== 44"],["== 40","== 45"],
  ["'accepted_dependencies': 39","'accepted_dependencies': 44"],
  ["['endpoint_count'] == 2","['endpoint_count'] == 1"],
  ["Actual 38-pair inventory with genuine NativeFiniteLabel and CacheTrace FULL records","Actual 44-pair inventory with genuine Seeded, Mixed and SampleFacts FULL records"],
  ['["P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSampleUnitContinuation"]',JSON.stringify(["P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSeededLearnerTrace","P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSampleFactsCertificate"])],
  ["BOUND_39_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION","BOUND_44_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION"],
  ['["Agent104.DFASafety.NativeCNF.NativeCertifiedSeededLearnerTrace.checked_sample_facts_sound","Agent104.DFASafety.NativeCNF.NativeCertifiedSeededLearnerTrace.checked_certified_sample_trace"]',JSON.stringify(C.endpoints)],
  ["55b14fe815b0d00a5eb393881eeab41239605260155299e9a712f9844afd94ae",peerPin.sha256],
  ["10747b7597474b4a09742b631e9dd053f68a0bb37b7579a6625ab17b0ce38bc1",sourcePin.sha256],
  ["6779","3436"],
  ["sample_facts_current_accepted_dependencies","certified_seeded_current_accepted_dependencies"],
  ["PASS_EXACT_ACCEPTED_SAMPLE_UNIT_FULL_SAMPLE_FACTS_IMPORT_BINDING","PASS_EXACT_ACCEPTED_SEEDED_MIXED_SAMPLE_FACTS_CERTIFIED_IMPORT_BINDING"],
  ["Installed pairs equal all 38 actual accepted pairs","Installed pairs equal all 44 actual accepted pairs"],
  ["the two exact endpoints","the single exact endpoint"],
  ["['fresh_endpoint_audits'] == 2","['fresh_endpoint_audits'] == 1"],
  ["'fresh_endpoint_audits': 2","'fresh_endpoint_audits': 1"],
  ["        'restoration_additions_sha256': plan['restoration_additions_sha256'],","        'native_finite_trace_label_full_acceptance_sha256': plan['native_finite_trace_label_full_acceptance_sha256'],\n        'native_seed_constructor_full_acceptance_sha256': plan['native_seed_constructor_full_acceptance_sha256'],\n        'native_sample_facts_full_acceptance_sha256': plan['native_sample_facts_full_acceptance_sha256'],\n        'native_seeded_edge_full_acceptance_sha256': plan['native_seeded_edge_full_acceptance_sha256'],\n        'native_mixed_seeded_full_acceptance_sha256': plan['native_mixed_seeded_full_acceptance_sha256'],\n        'restoration_additions_sha256': plan['restoration_additions_sha256'],"],
  ["def execute(package, evidence, state):\n","def execute(package, evidence, state):\n    raise RuntimeError('INERT Certified preparation: all pending FULL records and final exact data bindings are required before provider context')\n"],
  ["def main():\n","def main():\n    raise RuntimeError('INERT Certified preparation: source templates are not an authorized hosted invocation')\n"]
 ]);
 const endpointName=C.endpoints[0].split(".").pop(),wr=load("CST:new:templates/official/run_same_object.py"),co=load("CST:new:templates/run_first_compile.py"),rr=load("CST:new:templates/restore_inputs.py");
 check("C exact namespace and one helper endpoint",wr.includes("'NativeCNF."+C.name+"'")&&wr.includes("['"+endpointName+"']"),C.endpoints,null);
 check("C wrapper and coordinator required status identical",wr.includes(C.required_ops_status),C.required_ops_status,null);
 check("C strict stage resource literals retained",[wr,co,load("CST:new:templates/compile_source/harness/compile_new_module.py")].every(x=>x.includes("8589934592")&&x.includes("262144")),true,true);
 check("C complete current source identity in both consumers",wr.includes(sourcePin.sha256)&&co.includes(sourcePin.sha256)&&!wr.includes("6779")&&!co.includes("6779"),sourcePin,null);
 check("C inert entrypoint blocks present",[wr,co,rr].every(x=>x.includes("raise RuntimeError('INERT Certified preparation:")),true,true);
 put("metadata/current_program_derivations.json",{schema:"p196-certified-source-only-program-derivations-v1",source_only:true,subject_invocations:0,derivatives:derivations});
 return {restorer,wrapper,coordinator,derivatives:derivations.length,checks:load("CST:newChecks").length};
}return constructCertifiedStageC;