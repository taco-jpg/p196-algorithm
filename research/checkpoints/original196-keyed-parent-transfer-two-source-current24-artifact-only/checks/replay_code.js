function replayKeyedParentCore(T,H,U){
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[],ck=(name,v)=>{checks.push({name,passed:v===true});if(v!==true)throw Error(name);};
 const pin=n=>H(T[n]),J=n=>JSON.parse(T[n]),call=(text,name)=>Function(text+";return "+name+";")();
 const dataRoles=["original_providers","original_catalog","basis_manifest","Bad_receipt","Bad_corrected_adoption","Bad_transport","Bad_physical","Bad_reconstruction","original_authority","Bad_metadata_peer","original_summary","terminal_metadata","Bad_descriptor","b87_custody","aecf_source","aecf_driver","aecf_peer","aecf_api","aecf_index"];
 const D=call(T.data_generator,"buildData")(Object.fromEntries(dataRoles.map(n=>[n,{text:T[n],identity:pin(n)}])),H);
 ck("data/provider-regeneration",JSON.stringify(D.providers,null,2)+"\n"===T.providers);
 ck("data/catalog-regeneration",JSON.stringify(D.catalog,null,2)+"\n"===T.catalog);
 const P=D.providers,C=D.catalog,M=J("manifest"),Z=J("policy");
 const core=call(T.controller_generator,"buildController")({basis:T.basis_controller,data:D,catalogPin:pin("catalog"),policyPin:pin("policy"),policy:Z,zeroHelper:T.zero_helper,originalHelper:T.bad_original_helper,physicalHelper:T.bad_physical_helper},U,H);
 ck("controller/exact-generation",core.text===T.controller);
 ck("controller/28-span-delta",eq(core.delta,J("controller_delta"))&&core.delta.operations.length===28);
 ck("controller/function-inventory",eq(core.inventory,J("controller_inventory")));
 const rr=call(T.renderer_generator,"buildRenderer")(T.basis_renderer,D,Z);
 ck("renderer/exact-generation",rr.text===T.renderer&&rr.operations.length===20);
 ck("renderer/20-span-delta",eq(rr.operations,J("renderer_delta").operations));
 const mi=J("manifest_generator_inputs");
 for(const[n,p]of Object.entries(mi))ck("manifest-input/"+n,eq(pin(n),p));
 const m=call(T.manifest_generator,"buildManifest")({basis_manifest:T.basis_manifest,data:D,policy:Z,controller:T.controller,excluded:core.excluded,pins:mi},U);
 ck("manifest/exact-generation",JSON.stringify(m,null,2)+"\n"===T.manifest);
 const byPin=new Map(Object.keys(T).map(n=>[pin(n).git_blob,T[n]])),texts=p=>Object.fromEntries(Object.entries(p).map(([n,k])=>{const s=byPin.get(k.git_blob);if(s===undefined)throw Error("Missing "+n);return[n,s];}));
 const original={copy:D.bad,pins:D.evidence,providers:P,manifest:M,texts:texts(D.evidence),compiled:P.compiled_proof_providers,part02:P.compiled_proof_providers.at(-2)};
 const physical={originalTexts:original.texts,providers:P,pinGroups:[D.physical],executions:[D.execution],copies:[D.bad],textGroups:[texts(D.physical)],evidencePins:D.evidence,helper:T.bad_physical_helper};
 const targets=C.sources.map(t=>({...t,source:t.source_identity,source_utf8:t.full_source_utf8,audits:t.exact_ordered_audit_names,imported_audits:t.exact_ordered_imported_audit_names}));
 const zero={policy:Z,texts:texts(Z.pins),manifest:M,catalog:C,providers:P,policyIdentity:pin("policy"),targetIDs:D.scope.sourceIDs,continuedIDs:[D.scope.sourceIDs[0]],targets,targetSpecs:core.source_specs,globalPrefix:M.global_source_entry_prefix,continuationPrefix:M.global_continuation_entry_prefix};
 const reports={};
 for(const [n,fn,arg,out]of [["bad_original_checker","checkBadSingletonOriginalRecords",original,"bad_original_checks"],["bad_physical_checker","checkBadSingletonPhysicalRecords",physical,"bad_physical_checks"],["zero_checker","checkKeyedParentZeroRecords",zero,"zero_checks"]]){
  const r=call(T[n],fn)(arg,H);ck("actual-record-report/"+n,JSON.stringify(r,null,2)+"\n"===T[out]&&r.failures.length===0);reports[out]=pin(out);
 }
 const inNames=["manifest","catalog","providers","policy","basis_manifest","controller","basis_controller","original_providers","renderer","workflow","launcher","basis_launcher","action","budget","basis_renderer"],II=Object.fromEntries(inNames.map(n=>[n,T[n]]));
 Object.assign(II,{originalHelper:T.bad_original_helper,physicalHelper:T.bad_physical_helper,zeroHelper:T.zero_helper,controllerDelta:T.controller_delta,rendererDelta:T.renderer_delta,processGuardNames:["current_entry_path","read_original_zero_entry_authority","assert_continuation_paths_absent","revalidate_continuation_before_process"]});
 const integration=call(T.integration_checker,"checkCurrentIntegration")(II,H,U);
 ck("integration/111-exact-report",integration.status==="PASS"&&integration.comparisons===111&&JSON.stringify(integration,null,2)+"\n"===T.integration_checks);
 return{schema:"KEYED_PARENT_TWO_CURRENT24_REPRODUCTION_V1",status:"PASS",regeneration_comparisons:checks.length,checks,original_record_comparisons:155,integration_comparisons:111,reports:{...reports,integration:pin("integration_checks")},controller:pin("controller"),manifest:pin("manifest"),renderer:pin("renderer"),python_executed:false,native_processes:0,source_claims:0,ref_mutations:0,original_endpoints:0};
}
