function replayObservationSixCurrent14(map,textsByGit,identityOf) {
 const memo=new Map(),H=s=>{if(!memo.has(s))memo.set(s,identityOf(s));return memo.get(s);};
 const equal=(a,b)=>{if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();return JSON.stringify(ak)===JSON.stringify(bk)&&ak.every(k=>equal(a[k],b[k]));};
 function textOf(pin){const t=textsByGit[pin.git_blob];if(typeof t!=="string"||!equal(H(t),pin))throw Error("Missing complete immutable text or identity mismatch: "+pin.git_blob);return t;}
 const parsed=pin=>JSON.parse(textOf(pin));
 const current=map.current,bases=map.bases,R=map.record_sets;
 const t=name=>textOf(current[name]),b=name=>textOf(bases[name]);
 const U=Function(t("source_utils")+";return {pythonFunctionSpans,pythonJSONConstant};")();
 const run=(name,fn,I)=>Function(t(name)+";return "+fn+";")()(I,H,U);
 const controller=t("controller"),catalog=parsed(current.catalog),providers=parsed(current.providers),manifest=parsed(current.manifest),policy=parsed(current.policy);
 const constant=name=>U.pythonJSONConstant(controller,name).value;
 const specs=constant("TARGET_SPECS"),drivers=constant("IMPORTED_DRIVERS"),sourceReview=constant("SOURCE_REVIEW"),
 cacheSpecs=parsed(current.cache_specs),cacheEvidencePins=parsed(current.cache_evidence_pins),
 cachePhysicalPins=parsed(current.cache_physical_pins),cacheExecutions=parsed(current.cache_transport_executions);
 const texts=pins=>Object.fromEntries(Object.entries(pins).map(([k,p])=>[k,textOf(p)]));
 for(const p of Object.values(current))textOf(p);
 for(const p of Object.values(bases))textOf(p);
 textOf(map.utilities.identity);
 const originalTexts=texts(R.cache_original),zeroTexts=texts(R.zero_entry),physicalTexts=R.cache_physical.map(texts);
 const reports={};
 reports.cache_original=run("cache_original_checker","checkObservationCacheOriginals",{pins:cacheEvidencePins,texts:originalTexts,current:{providers,cache_specs:cacheSpecs}});
 reports.cache_physical=run("cache_physical_checker","checkObservationCachePhysicalRecords",{pinGroups:cachePhysicalPins,textGroups:physicalTexts,executions:cacheExecutions,copies:cacheSpecs,evidencePins:cacheEvidencePins,originalTexts:Object.fromEntries(["Root_adoption","cache_terminal_receipt","cache_middle_receipt","cache_start_receipt"].map(k=>[k,originalTexts[k]])),providers,helper:t("cache_physical_helper")});
 reports.zero=run("zero_checker","checkObservationFiveZeroEntry",{policy,texts:zeroTexts,current:{providers,catalog,specs,manifest,cache_specs:cacheSpecs,source_review:sourceReview}});
 const delta=parsed(current.delta);
 reports.integration=run("integration_checker","checkObservationSixIntegration",{controller,basis:b("original_controller"),mixed:b("mixed_controller"),catalog,providers,manifest,policy,renderer:t("renderer"),workflow:t("workflow"),specs,drivers,source_review:sourceReview,cache_specs:cacheSpecs,cache_evidence_pins:cacheEvidencePins,cache_physical_pins:cachePhysicalPins,cache_executions:cacheExecutions,admission_schema:map.literal_data.admission_schema,stem:map.literal_data.stem,prefix:map.literal_data.prefix,spans:delta.spans});
 reports.typed=run("typed_checker","observationSixTypedFixture",{renderer:t("renderer"),manifest,catalog,providers,stem:map.literal_data.stem,admissionSchema:map.literal_data.admission_schema,controller});
 const exactReports={};
 for(const [name,report]of Object.entries(reports)){
  const pin=current[name+"_checks"],body=JSON.stringify(report,null,2)+"\n";
  if(body!==textOf(pin))throw Error("Report reproduction differs: "+name);
  const failed=report.failures||report.failed||[];
  if(failed.length||report.checks.some(q=>q.passed!==true))throw Error("Actual predicate rejected: "+name);
  exactReports[name]={identity:H(body),positive:report.total,rejected:report.rejected||0};
 }
 const built=run("controller_builder","buildObservationContinuationController",{utilities:U,base:b("original_controller"),mixed:b("mixed_controller"),catalog,providers,stem:map.literal_data.stem,claim:map.literal_data.claim,admissionSchema:map.literal_data.admission_schema,specs,drivers,sourceReview,cacheSpecs,cacheEvidencePins,cachePhysicalPins,cacheExecutions,policyIdentity:current.policy,policy,cacheOriginalHelper:t("cache_original_helper"),cachePhysicalHelper:t("cache_physical_helper"),zeroHelper:t("zero_helper")});
 if(built.controller!==controller||!equal(built.spans,delta.spans))throw Error("Controller generator or exact spans differ");
 const rendered=run("renderer_builder","buildObservationSixRenderer",{base:b("original_renderer"),stem:map.literal_data.stem,catalog,sourceReview,providers,admissionSchema:map.literal_data.admission_schema});
 if(rendered!==t("renderer"))throw Error("Renderer generator differs");
 let forward=b("original_controller");
 for(const s of delta.spans){if(forward.slice(s.offset_utf16,s.offset_utf16+s.before.length)!==s.before)throw Error("Forward span differs");forward=forward.slice(0,s.offset_utf16)+s.after+forward.slice(s.offset_utf16+s.before.length);}
 let inverse=controller;
 for(const s of [...delta.spans].reverse()){if(inverse.slice(s.offset_utf16,s.offset_utf16+s.after.length)!==s.after)throw Error("Inverse span differs");inverse=inverse.slice(0,s.offset_utf16)+s.before+inverse.slice(s.offset_utf16+s.after.length);}
 if(forward!==controller||inverse!==b("original_controller"))throw Error("Whole forward/inverse differs");
 return {schema:"P196_OBSERVATION_SIX_CURRENT14_COMPLETE_STATIC_REPLAY_V1",status:"PASS_EXACT_REPORTS_AND_GENERATORS",reports:exactReports,controller_generator_exact:true,renderer_generator_exact:true,forward_inverse_spans:delta.spans.length,source_math_rechecked:false,Python_executed:false,native_processes:0,original_endpoints:0,payload_acquisition:0,source_claims:0,ref_mutations:0,qualification:"Static JavaScript replay of the complete immutable records and literal executable predicates. Root's distinct assembled review and actual runtime qualification remain separate."};
}
