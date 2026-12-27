function concrete21ProgramScope(c,states,donor,api,counts,apply){
 const numeric={42:19,43:20,84:38,135:counts.protected_paths,136:counts.compile_protections,158:counts.official_protections,131:counts.distinct_payloads,101:counts.checkout_payloads,11984167:counts.checkout_bytes,3154488:counts.checkout_maximum,9239:c.source.bytes};
 for(const p of ["run_first_compile.py","restore_inputs.py","install_new_source.py","compile_source/harness/compile_new_module.py","official/run_same_object.py"]){
  for(const line of [...new Set(states[p].raw.split("\n"))]){
   let changed=line.replace(/\b(42|43|84|135|136|158|131|101|11984167|3154488|9239)\b/g,x=>String(numeric[x]));
   changed=changed.replace(/(endpoint_count'\] == |fresh_endpoint_audits'\] == |fresh_endpoint_audits': )3\b/g,(m,prefix)=>prefix+"5").replace(/fresh_endpoint_audits=3\b/g,"fresh_endpoint_audits=5");
   if(changed!==line)apply(states,p,line+"\n",changed+"\n");
  }
 }
 const old=JSON.parse(donor["plan.json"].raw);
 for(const p of ["run_first_compile.py","install_new_source.py","official/run_same_object.py"])if(states[p].raw.includes(old.source_sha256))apply(states,p,old.source_sha256,c.source.sha256);
 apply(states,"install_new_source.py",old.compile_preparation_commit,c.source_commit,1);
 apply(states,"install_new_source.py","PASS_CANDIDATE110_CONCRETE21_CHECKPOINT_CLOSED_NAMESPACE_SOURCE_API",JSON.parse(api.raw).source_review_status,1);
 apply(states,"run_first_compile.py",old.source_api_review_sha256,api.pin.sha256,1);
 apply(states,"compile_source/harness/compile_new_module.py","FROZEN_42_FULL_ACCEPTED_SOURCE_OBJECT_IMPORTS","FROZEN_19_FULL_ACCEPTED_SOURCE_OBJECT_IMPORTS",1);
 apply(states,"run_first_compile.py","BOUND_42_FULL_IMPORTS","BOUND_19_FULL_IMPORTS",1);
 apply(states,"compile_source/harness/compile_new_module.py","FROZEN_FULL_IMPORTS_AND_SAME_LABEL_SOURCE","FROZEN_FULL_IMPORTS_AND_CONCRETE21_SOURCE",1);
 const direct=["P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSeededEdgeTrace","P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSampleUnitContinuation"];
 apply(states,"run_first_compile.py",JSON.stringify(direct),JSON.stringify(c.direct),1);
 const oldFull=old.endpoints.map(x=>c.namespace+"."+x.split(".").pop());
 apply(states,"run_first_compile.py",JSON.stringify(oldFull),JSON.stringify(c.endpoints),1);
 const list=x=>"["+x.map(v=>JSON.stringify(v)).join(", ")+"]";
 apply(states,"official/run_same_object.py",list(old.endpoints.map(x=>x.split(".").pop())),list(c.endpoints.map(x=>x.split(".").pop())),2);
 apply(states,"official/run_same_object.py","helper.NS = 'P196.FoldedDFAMonitor.NativeEncodingCompleteness.'","helper.NS = 'P196.FoldedDFAMonitor.NativeRefinements.'",1);
 apply(states,"run_first_compile.py","len(parent_inventory['files']) == 8","len(parent_inventory['files']) == 3",1);
 apply(states,"run_first_compile.py","All eight exact Root namespace-repair source and reference paths","Three exact published mathematical-source custody inputs",1);
 apply(states,"run_first_compile.py","PASS_EXACT_ACCEPTED_SEEDED_AND_SAMPLE_UNIT_FULL_MIXED_LEARNER_IMPORT_BINDING","PASS_EXACT_ACCEPTED_19_IMPORT_CONCRETE21_SOURCE_BINDING",1);
 apply(states,"run_first_compile.py","mixed_seeded_learner_trace_current_accepted_dependencies","concrete21_current_accepted_dependencies",1);
 for(const [from,to]of [["seeded_full_acceptance_sha256","accepted_donor_FULL_sha256"],["sample_unit_full_acceptance_sha256","accepted_donor_inventory_sha256"],["restoration_additions_sha256","accepted_donor_requirements_sha256"],["dependency_union_sha256","dependency_projection_sha256"]])apply(states,"run_first_compile.py",from,to);
 for(const p of ["run_first_compile.py","official/run_same_object.py"])for(const[from,to]of [["three-endpoint","five-endpoint"],["three endpoints","five endpoints"],["three exact endpoints","five exact endpoints"],["three endpoint statements","five endpoint statements"],["genuine Seeded and SampleUnit FULL records","the exact accepted Mixed FULL subset"]])if(states[p].raw.includes(from))apply(states,p,from,to);
 return states;
}
