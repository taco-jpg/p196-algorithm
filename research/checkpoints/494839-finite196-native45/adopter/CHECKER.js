const EXPECTED_DOCUMENTS={
  "source": {
    "git_blob": "5b9ac42b07c426fc6aa8b2a9523231a55d3b14da",
    "bytes": 1130999,
    "sha256": "6008b9a6f607b3df26b74792048c595fe7dcdec63327c10804133aeda9debf91"
  },
  "bindings": {
    "git_blob": "020986138ce6b3829386a78f65ffbe000eedcbef",
    "bytes": 149447,
    "sha256": "587972c2b0957b5ec9599d24a76b026ee38d62e58bb3e291bf6a42842b82b4e9"
  },
  "inverse": {
    "git_blob": "6386fd62b70118f9788faf55b5b12e709615e6fd",
    "bytes": 229013,
    "sha256": "cb970ebd70421adf57e940124a21ab8cb86eeab6a3a1ed698806b937b9ab136a"
  },
  "input_map": {
    "git_blob": "287cab38d435d791ae7489e82732b486621a18ba",
    "bytes": 58287,
    "sha256": "18b70b16c89b2ddbecbc1527080313d28ce2d1355d51e4a64b8c077614e442f8"
  },
  "prior_source": {
    "git_blob": "2895535fb543df55f77b753d361c1756e39c03b5",
    "bytes": 964240,
    "sha256": "a88eff84f1b23cff9e4f8195ca0caa6aaca21939a9b650bb9886d77d12687c17"
  },
  "metadata_component": {
    "git_blob": "fbe5cd40d29c8db5c95a3074641081a529481799",
    "bytes": 37757,
    "sha256": "96a41bee94cea068f25aea62e731aeb033e370a9c951bdb815fc90e09d58f2dc"
  },
  "validator_component": {
    "git_blob": "ceaa246ca55fbfdb0cac5277acb4257db840ef1e",
    "bytes": 16113,
    "sha256": "15385934391e098bbc00f99d4766f7576c6562cce00a3bba8c992d71a701f331"
  },
  "builder_component": {
    "git_blob": "534f3ab18a60ff1bbab93d3c0fb485bc053795eb",
    "bytes": 11205,
    "sha256": "7dcb4da21c9ee1e1032b08e84a559fbd5c1eb5db991d5b049dd821852bab3ea7"
  },
  "projector_component": {
    "git_blob": "e45e1c324e425609dfb694145ebd03b20b9f87c5",
    "bytes": 710,
    "sha256": "bf04b78741e7b17b4bd6db55736868fb8d8581afd633143fa213696f9ce85de5"
  }
};
function checkNative45AdopterPreparation(I,H){
 const checks=[],findings=[];
 const check=(ok,name)=>{const r={name,pass:!!ok};checks.push(r);if(!ok)findings.push(r);};
 const exact=(a,b,name)=>check(H.equal(a,b),name);
 const W=I.documents;
 exact(I.schema,"P196_NATIVE45_ADOPTER_PREPARATION_INPUT_V1","static input schema");
 for(const[k,p]of Object.entries(EXPECTED_DOCUMENTS)){
  const w=W[k];check(w&&typeof w.raw==="string","whole static wrapper "+k);
  if(!w||typeof w.raw!=="string")continue;
  exact(w.pin,p,"static pin "+k);exact(H.textPin(w.raw),p,"static complete bytes "+k);
 }
 if(findings.length)return{schema:"P196_NATIVE45_ADOPTER_PREPARATION_CHECKS_V1",status:"FINDINGS",comparisons:checks.length,checks,findings};
 const B=JSON.parse(W.bindings.raw),inverse=JSON.parse(W.inverse.raw),map=JSON.parse(W.input_map.raw),priorMap=JSON.parse(I.current_input.documents.historical_native43_input_map.raw);
 const source=W.source.raw,old=W.prior_source.raw,prefix=old.slice(0,inverse.edits[0].offset);
 exact([inverse.before,inverse.after],[W.prior_source.pin,W.source.pin],"inverse endpoints");
 exact(inverse.edits.length,1,"one complete builder replacement region");
 exact(inverse.edits[0].before,old.slice(inverse.edits[0].offset),"complete removed old builder");
 exact(prefix+inverse.edits[0].after,source,"whole source forward reconstruction");
 exact(source.slice(0,inverse.edits[0].offset)+inverse.edits[0].before,old,"whole source inverse reconstruction");
 exact(H.textPin(prefix),B.retained_verifier.prefix,"entire old verifier prefix");
 exact(H.textPin(inverse.edits[0].before),B.retained_verifier.removed_builder,"exact excluded old builder");
 exact(source,prefix+"const NATIVE45_ADOPTION_BINDINGS="+JSON.stringify(B)+";\n\n"+W.metadata_component.raw+"\n"+W.validator_component.raw+W.builder_component.raw,"entire current source composition");
 const generic=inverse.generic_candidate_inverse;
 exact(H.textPin(generic.before_text),generic.before,"whole prior candidate block");
 exact(H.textPin(generic.after_text),generic.after,"whole current candidate block");
 check(old.includes(generic.before_text),"candidate block exists literally in prior source");
 exact(generic.after_text,generic.before_text.replace(/214/g,"221").replace(/1163/g,"1171").replace(/123699920/g,"127649712"),"candidate source/type/object/axiom/partial gates only prior dimensions change");
 check(W.validator_component.raw.includes(generic.after_text),"complete current candidate block retained");
 const project=Function("return "+W.projector_component.raw)();
 let generatedBuilder=project(inverse.edits[0].before);
 exact(generatedBuilder.split(inverse.builder_additive_inverse.before).length-1,1,"one additive current history insertion");
 generatedBuilder=generatedBuilder.replace(inverse.builder_additive_inverse.before,inverse.builder_additive_inverse.after);
 exact(generatedBuilder,W.builder_component.raw,"complete derived builder exact projection and additive evidence");
 const currentBuilder=W.builder_component.raw;
 check(currentBuilder.includes("B=NATIVE45_ADOPTION_BINDINGS"),"current builder uses only current43 bindings");
 check(!currentBuilder.includes("NATIVE43"),"no stale uppercase current output namespace");
 for(const label of ["P196_FINITE196_NATIVE45_ROOT_ADOPTION_V1","VERIFIED_COMPLETE_NATIVE45_PARTITION","P196_FINITE196_NATIVE45_ADOPTION_BUILDER_RESULT_V1","SORTED_UNION_PRIOR1171_AND_EXACT_NATIVE45_SOURCE_CONSUMED_MARKERS","ACTUAL_COMPLETE_FINITE196_NATIVE45_PARTITION_ADOPTED"])check(currentBuilder.includes(label),"exact current output label "+label);
 for(const literal of ["providers.slice(0,221)","prior_count:1171","prior_actual221","native42_transport_history:copy(priorAdoption.native42_transport_history)","current_native45_transport_history:copy(B.current_transport_history)","retained_native43_complete_validation:true"])check(currentBuilder.includes(literal),"preserved output boundary "+literal);
 exact([map.source,map.bindings,map.inverse],[W.source.pin,W.bindings.pin,W.inverse.pin],"complete public input map binds primaries");
 exact(map.documents,B.document_pins,"current map all exact wrapper roles");
 exact(map.retained_native43,{schema:priorMap.input_schema,documents:priorMap.documents,...Object.fromEntries(Object.entries(priorMap).filter(([k])=>k.startsWith("retained_native")))},"complete retained43 recursive map literal");
 exact([B.original_provider_count,B.prior_exclusion_count,B.prior_object_bytes,B.derived_dimensions],[221,1171,127649712,{providers:225,exclusions:1177,new_admissions:4,new_bytes:1099376}],"actual221 and prospective dimensions");
 exact(Object.keys(I.current_input.documents).sort(),Object.keys(B.document_pins).sort(),"all current whole wrappers supplied");
 exact(I.current_input.schema,map.input_schema,"exact intended input schema");
 const inspect=Function(W.metadata_component.raw+";return inspectNative45AdopterMetadata;")();
 let metadata;
 try{metadata=inspect(I.current_input,B,H);for(const c of metadata.audit)check(c.pass,"current metadata / "+c.name);}
 catch(e){check(false,"metadata component: "+e.message);}
 const prior=JSON.parse(I.current_input.documents.prior_providers.raw),ad=JSON.parse(I.current_input.documents.prior_adoption.raw);
 exact(B.preserved_history_keys.length,163,"complete prior historical-field selection");
 for(const k of B.preserved_history_keys)check(Object.prototype.hasOwnProperty.call(ad,k),"literal historical field exists "+k);
 exact(prior.providers.length,221,"actual221 provider table remains whole");
 check(W.validator_component.raw.includes("const retained=validateFinite196Native43Adoption(retainedInput);"),"historical pure validator retained");
 check(W.validator_component.raw.includes("exact(prior.providers,retained.prospectiveProviders"),"all prior provider rows tied to historical validation");
 check(!W.validator_component.raw.includes("buildFinite196Native43Adoption("),"no old builder entry");
 exact(W.builder_component.raw.split("validateFinite196Native45Adoption(input)").length-1,1,"one current validator call inside builder");
 for(const[k,v]of Object.entries(map.author_execution))exact(v,0,"author actual counter "+k);
 exact(B.observer_execution,{actual_observer_invocations:1,complete_results:1,valid_results:1,original_job_log_requests:1},"actual45 counters consumed by builder are complete");
 for(const label of ["prior_native44_zero_entry_history:copy(B.native44_zero_entry_history)","no_native44_adoption_invented:true","current_native45_activation_consumer:copy(B.actual_activation_consumer)","current_native45_retained_native44_validation_record:copy(v.values.validation_identity)"])check(currentBuilder.includes(label),"separate current evidence "+label);
 exact(B.frozen_manifest_identity.execution_identity_separate,true,"frozen44 proof / actual45 execution remains explicit");
 exact(B.frozen_manifest_identity.schema,"P196_FINITE196_NATIVE44_MANIFEST_V1","proof manifest remains44");
 for(const key of ["actual_observer_invocations","complete_results","valid_results","original_job_log_requests"])check(currentBuilder.includes("B.observer_execution."+key),"builder exact actual counter "+key);
 try{new Function(source+";return buildFinite196Native45Adoption;");check(true,"complete JS source parses without entry");}catch(e){check(false,"complete JS parse: "+e.message);}
 return{schema:"P196_NATIVE45_ADOPTER_PREPARATION_CHECKS_V1",status:findings.length?"FINDINGS":"CLOSED_STATIC_DATA_ADOPTER_PREPARATION_PENDING_ROOT_ENTRY",source:W.source.pin,bindings:W.bindings.pin,inverse:W.inverse.pin,input_map:W.input_map.pin,comparisons:checks.length,checks,findings,metadata_comparisons:metadata?metadata.audit.length:0,retained_verifier_bytes:B.retained_verifier.prefix.bytes,whole_current_document_count:Object.keys(B.document_pins).length,execution:{current_builder:0,current_validator:0,retained_validator:0,observer:0,compiler:0,original_endpoint:0},scope:"Whole source inverse, exact retained verifier and candidate-block construction, current metadata selector evaluation. No current or historical adoption builder or validator is entered by this static checker."};
}
