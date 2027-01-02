const EXPECTED_DOCUMENTS={
  "source": {
    "git_blob": "2895535fb543df55f77b753d361c1756e39c03b5",
    "bytes": 964240,
    "sha256": "a88eff84f1b23cff9e4f8195ca0caa6aaca21939a9b650bb9886d77d12687c17"
  },
  "bindings": {
    "git_blob": "2de4e25d3633ed16351a8afc1f15e6cc09acc676",
    "bytes": 101664,
    "sha256": "6a3b9000a83adda2e9b05c2892b8557e4a90f8fb29f71d235dfcb809b4e1fbb2"
  },
  "inverse": {
    "git_blob": "f45333e4220577b0366685453123121810523382",
    "bytes": 209555,
    "sha256": "762a5f6bb582249267251fe2c8d891a9cc116612c86e9ff5f9d4bc7b1f76b338"
  },
  "input_map": {
    "git_blob": "ef891fc02e324f9faa3deb5247388d29c5b9342b",
    "bytes": 48285,
    "sha256": "210852125d15a9961c6c7be1d6ceaf5edc75d378491da5b415d9e101ed52ca6f"
  },
  "prior_source": {
    "git_blob": "0e0d2e9185d6866a90aa5d9d8be3435b34508a04",
    "bytes": 815765,
    "sha256": "be7d0169caf3b2d93eaab173fd3ee53d0b84a69d751e837ac1ab256e1a0ce316"
  },
  "metadata_component": {
    "git_blob": "986dacbfde41b4c742f621f865ae2ca26a425e4a",
    "bytes": 30518,
    "sha256": "2a010503d0a5492bdb7c9fc1809dae37b26aba059c1c0c19ccc1eeb16c5a7c2d"
  },
  "validator_component": {
    "git_blob": "37b6ab9b6d12b7e22057e830a64917f0e8f7d3e2",
    "bytes": 16112,
    "sha256": "e8d834c44076123eb691ac59165c9d09daeed5340e134e327909658c6ec02b10"
  },
  "builder_component": {
    "git_blob": "33df792dba1931e2c7089e6a2540236d589dea62",
    "bytes": 10839,
    "sha256": "3d187e14c910fe29953cf5e3f1c15a163e16b103d83cc8055794812094d1916e"
  }
};
function checkNative43AdopterPreparation(I,H){
 const checks=[],findings=[];
 const check=(ok,name)=>{const r={name,pass:!!ok};checks.push(r);if(!ok)findings.push(r);};
 const exact=(a,b,name)=>check(H.equal(a,b),name);
 const W=I.documents;
 exact(I.schema,"P196_NATIVE43_ADOPTER_PREPARATION_INPUT_V1","static input schema");
 for(const[k,p]of Object.entries(EXPECTED_DOCUMENTS)){
  const w=W[k];check(w&&typeof w.raw==="string","whole static wrapper "+k);
  if(!w||typeof w.raw!=="string")continue;
  exact(w.pin,p,"static pin "+k);exact(H.textPin(w.raw),p,"static complete bytes "+k);
 }
 if(findings.length)return{schema:"P196_NATIVE43_ADOPTER_PREPARATION_CHECKS_V1",status:"FINDINGS",comparisons:checks.length,checks,findings};
 const B=JSON.parse(W.bindings.raw),inverse=JSON.parse(W.inverse.raw),map=JSON.parse(W.input_map.raw),priorMap=JSON.parse(I.current_input.documents.historical_native42_input_map.raw);
 const source=W.source.raw,old=W.prior_source.raw,prefix=old.slice(0,inverse.edits[0].offset);
 exact([inverse.before,inverse.after],[W.prior_source.pin,W.source.pin],"inverse endpoints");
 exact(inverse.edits.length,1,"one complete builder replacement region");
 exact(inverse.edits[0].before,old.slice(inverse.edits[0].offset),"complete removed old builder");
 exact(prefix+inverse.edits[0].after,source,"whole source forward reconstruction");
 exact(source.slice(0,inverse.edits[0].offset)+inverse.edits[0].before,old,"whole source inverse reconstruction");
 exact(H.textPin(prefix),B.retained_verifier.prefix,"entire old verifier prefix");
 exact(H.textPin(inverse.edits[0].before),B.retained_verifier.removed_builder,"exact excluded old builder");
 exact(source,prefix+"const NATIVE43_ADOPTION_BINDINGS="+JSON.stringify(B,null,2)+";\n\n"+W.metadata_component.raw+"\n"+W.validator_component.raw+"\n"+W.builder_component.raw,"entire current source composition");
 const generic=inverse.generic_candidate_inverse;
 exact(H.textPin(generic.before_text),generic.before,"whole prior candidate block");
 exact(H.textPin(generic.after_text),generic.after,"whole current candidate block");
 check(old.includes(generic.before_text),"candidate block exists literally in prior source");
 exact(generic.after_text,generic.before_text.replace(/211/g,"214").replace(/1158/g,"1163").replace(/120604416/g,"123699920"),"candidate source/type/object/axiom/partial gates only prior dimensions change");
 check(W.validator_component.raw.includes(generic.after_text),"complete current candidate block retained");
 let generatedBuilder=inverse.edits[0].before;
 for(const e of inverse.builder_transformations){exact(generatedBuilder.split(e.before).length-1,e.count,"exact builder replacement multiplicity "+e.before);generatedBuilder=generatedBuilder.split(e.before).join(e.after);}
 exact(generatedBuilder,W.builder_component.raw,"complete derived builder exact transformations");
 const currentBuilder=W.builder_component.raw;
 check(currentBuilder.includes("B=NATIVE43_ADOPTION_BINDINGS"),"current builder uses only current43 bindings");
 check(!currentBuilder.includes("NATIVE42"),"no stale uppercase current output namespace");
 for(const label of ["P196_FINITE196_NATIVE43_ROOT_ADOPTION_V1","VERIFIED_COMPLETE_NATIVE43_PARTITION","P196_FINITE196_NATIVE43_ADOPTION_BUILDER_RESULT_V1","SORTED_UNION_PRIOR1163_AND_EXACT_NATIVE43_SOURCE_CONSUMED_MARKERS","ACTUAL_COMPLETE_FINITE196_NATIVE43_PARTITION_ADOPTED"])check(currentBuilder.includes(label),"exact current output label "+label);
 for(const literal of ["providers.slice(0,214)","prior_count:1163","prior_actual214","native42_transport_history:copy(priorAdoption.native42_transport_history)","current_native43_transport_history:copy(B.current_transport_history)","retained_native42_complete_validation:true"])check(currentBuilder.includes(literal),"preserved output boundary "+literal);
 exact([map.source,map.bindings,map.inverse],[W.source.pin,W.bindings.pin,W.inverse.pin],"complete public input map binds primaries");
 exact(map.documents,B.document_pins,"current map all exact wrapper roles");
 exact(map.retained_native42,{schema:priorMap.input_schema,documents:priorMap.documents,retained_native40:priorMap.retained_native40},"complete retained42 recursive map literal");
 exact([B.original_provider_count,B.prior_exclusion_count,B.prior_object_bytes,B.derived_dimensions],[214,1163,123699920,{providers:221,exclusions:1171,new_admissions:7,new_bytes:3949792}],"actual214 and prospective dimensions");
 exact(Object.keys(I.current_input.documents).sort(),Object.keys(B.document_pins).sort(),"all current whole wrappers supplied");
 exact(I.current_input.schema,map.input_schema,"exact intended input schema");
 const inspect=Function(W.metadata_component.raw+";return inspectNative43AdopterMetadata;")();
 let metadata;
 try{metadata=inspect(I.current_input,B,H);for(const c of metadata.audit)check(c.pass,"current metadata / "+c.name);}
 catch(e){check(false,"metadata component: "+e.message);}
 const prior=JSON.parse(I.current_input.documents.prior_providers.raw),ad=JSON.parse(I.current_input.documents.prior_adoption.raw);
 exact(B.preserved_history_keys.length,141,"complete prior historical-field selection");
 for(const k of B.preserved_history_keys)check(Object.prototype.hasOwnProperty.call(ad,k),"literal historical field exists "+k);
 exact(prior.providers.length,214,"actual214 provider table remains whole");
 check(W.validator_component.raw.includes("const retained=validateFinite196Native42Adoption(retainedInput);"),"historical pure validator retained");
 check(W.validator_component.raw.includes("exact(prior.providers,retained.prospectiveProviders"),"all prior provider rows tied to historical validation");
 check(!W.validator_component.raw.includes("buildFinite196Native42Adoption("),"no old builder entry");
 exact(W.builder_component.raw.split("validateFinite196Native43Adoption(input)").length-1,1,"one current validator call inside builder");
 for(const[k,v]of Object.entries(map.author_execution))exact(v,0,"author actual counter "+k);
 return{schema:"P196_NATIVE43_ADOPTER_PREPARATION_CHECKS_V1",status:findings.length?"FINDINGS":"CLOSED_STATIC_DATA_ADOPTER_PREPARATION_PENDING_ROOT_ENTRY",source:W.source.pin,bindings:W.bindings.pin,inverse:W.inverse.pin,input_map:W.input_map.pin,comparisons:checks.length,checks,findings,metadata_comparisons:metadata?metadata.audit.length:0,retained_verifier_bytes:B.retained_verifier.prefix.bytes,whole_current_document_count:Object.keys(B.document_pins).length,execution:{current_builder:0,current_validator:0,retained_validator:0,observer:0,compiler:0,original_endpoint:0},scope:"Whole source inverse, exact retained verifier and candidate-block construction, current metadata selector evaluation. No current or historical adoption builder or validator is entered by this static checker."};
}
