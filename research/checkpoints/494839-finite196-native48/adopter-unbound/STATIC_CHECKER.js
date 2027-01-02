function checkNative48UnboundAdopterTemplate(I,H){
  const checks=[],findings=[],D=I.documents,req=(ok,name)=>{const r={name,pass:!!ok};checks.push(r);if(!ok)findings.push(name);},eq=(a,b,name)=>req(H.equal(a,b),name),J={};
  const roles=["prior_source","prior_bindings","source","bindings","inverse","guide","manifest","providers","current","adoption","ratification","prior_entry","prior_receipt","prior_peer","prior_postcheck"];
  eq(I.schema,"P196_NATIVE48_UNBOUND_ADOPTER_STATIC_INPUT_V1","static input schema");
  eq(Object.keys(D).sort(),roles.slice().sort(),"exact static whole-document roles");
  for(const k of roles){const w=D[k];req(!!w&&typeof w.raw==="string","whole wrapper "+k);if(!w||typeof w.raw!=="string")continue;eq(H.textPin(w.raw),w.pin,"whole byte identity "+k);if(k!=="prior_source"&&k!=="source")J[k]=JSON.parse(w.raw);}
  const B=J.bindings,inv=J.inverse,G=J.guide,oldB=J.prior_bindings,prior=J.providers,ledger=J.current,adoption=J.adoption,m=J.manifest;
  eq(inv.before,D.prior_source.pin,"retained prior source pin");eq(inv.after,D.source.pin,"inert source pin");eq(inv.binding,D.bindings.pin,"binding exact pin");
  eq(D.source.raw,D.prior_source.raw+inv.appended_utf8,"whole append-only reconstruction");
  eq(D.source.raw.slice(0,D.prior_source.raw.length),D.prior_source.raw,"entire retained source prefix literal");
  eq(D.source.raw.slice(-inv.appended_utf8.length),inv.appended_utf8,"whole suffix inverse");
  eq(H.utf8(D.prior_source.raw).length,inv.retained_prefix_bytes,"retained byte length");
  const expectedMapping={"132088400":"134077296","128749088":"132088400","1183":"1189","1177":"1183","229":"233","225":"229","Native47":"Native48","NATIVE47":"NATIVE48","native47":"native48","Native46":"Native47","NATIVE46":"NATIVE47","native46":"native47","ratification46":"ratification47","retained46":"retained47","prior46":"prior47"};
  eq(inv.simultaneous_text_mapping,expectedMapping,"bounded simultaneous namespace/dimension map");
  const re=new RegExp(Object.keys(expectedMapping).sort((a,b)=>b.length-a.length).join("|"),"g"),shift=s=>s.replace(re,x=>expectedMapping[x]);
  eq(inv.function_deltas.map(x=>x.name),["validateFinite196Native48Adoption","buildFinite196Native48Adoption"],"two current generic functions");
  for(const row of inv.function_deltas){
    req(D.prior_source.raw.includes(row.before),"whole old function contained "+row.name);
    let expected=shift(row.before);
    if(row.name==="validateFinite196Native48Adoption"){
      const anchor=" const B=NATIVE48_ADOPTION_BINDINGS;\n";
      req(expected.split(anchor).length===2,"single current binding declaration");
      expected=expected.replace(anchor,anchor+' if(B.status!=="EXACT_ACTUAL_OBSERVATION_BOUND_DATA_ONLY_ROOT_ENTRY_PENDING"||B.metadata_bindings_complete!==true)throw Error("Native48 adopter is unbound; no current or retained validator entry is permitted.");\n');
    }
    eq(row.after,expected,"complete generic function delta "+row.name);req(inv.appended_utf8.includes(row.after),"whole current function in source "+row.name);
  }
  const validator=inv.function_deltas[0].after,builder=inv.function_deltas[1].after;
  const metadata='function inspectNative48AdopterMetadata(input,B,H){\n throw Error("Native48 metadata adapter is intentionally unbound. Final original custody and one actual observer result require an independently reviewed binding successor before any validation or output.");\n}\n';
  eq(H.textPin(metadata),inv.metadata_lock,"unconditional metadata lock identity");req(inv.appended_utf8.includes(metadata),"unconditional metadata lock installed");
  req(validator.indexOf('if(B.status!==')<validator.indexOf("inspectNative48AdopterMetadata("),"binding lock precedes current inspection");
  req(validator.indexOf('if(B.status!==')<validator.indexOf("validateFinite196Native47Adoption("),"binding lock precedes any retained validator");
  req(inv.appended_utf8.includes("const NATIVE48_ADOPTION_BINDINGS="+D.bindings.raw.trimEnd()+";"),"exact inert binding literal");
  eq(B.schema,"P196_NATIVE48_ADOPTION_BINDINGS_V1","current binding schema");eq(B.status,"UNBOUND_ADOPTER_TEMPLATE_NO_ACTUAL_ENTRY","inert status");eq(B.metadata_bindings_complete,false,"no final metadata binding claim");
  eq(B.historical_native47_source,D.prior_source.pin,"retained47 source");eq(B.historical_native47_bindings,D.prior_bindings.pin,"retained47 bindings");
  eq(B.retained_verifier,"validateFinite196Native47Adoption","retained47 verifier entry only named");
  eq(B.original_authority,{providers:D.providers.pin,current:D.current.pin,adoption:D.adoption.pin,ratification:D.ratification.pin},"exact actual233 authority");
  eq([B.original_provider_count,B.admission_base_provider_count,B.prior_exclusion_count,B.prior_object_bytes],[233,233,1189,134077296],"current fixed authority dimensions");
  eq(B.expected_counts,m.counts,"full frozen batch counts");eq([m.counts.new_sources,m.counts.public_types,m.counts.ordered_audits,m.counts.source_bytes,m.counts.driver_bytes],[9,18,16,51733,11131],"nine sources, independent18types/16audits");
  eq(B.frozen_manifest_identity,D.manifest.pin,"current frozen manifest");
  eq([prior.providers.length,prior.counts.providers,prior.counts.total_object_bytes],[233,233,134077296],"whole actual provider table");
  eq(prior.providers.reduce((n,r)=>n+r.object.bytes,0),134077296,"whole actual object byte total");
  eq([ledger.count,ledger.excluded_source_ids.length,new Set(ledger.excluded_source_ids).size],[1189,1189,1189],"whole actual current exclusions");
  eq([prior.adoption,prior.current1189],[D.adoption.pin,D.current.pin],"actual authority output links");
  eq([J.ratification.providers,J.ratification.current,J.ratification.adoption],[D.providers.pin,D.current.pin,D.adoption.pin],"Root ratified actual authority pins");
  for(const k of ["plan","observer","observer_interface","observer_peer","origin","actual_evidence","actual_physical_checkpoint","actual_companion_checkpoint","observer_preentry_checkpoint","observer_preentry_readback","observer_execution","current_native48_publication_history","actual_complete_validation_preflight","actual_syntax_preflight","current_transport_history","current_activation_consumer_reuse","observer_static_review","actual_summary","derived_dimensions","current_custody_record","current_original_metadata_representation","original_metadata_placements","companion_role_paths","companion_role_placements"])eq(B[k],null,"unset actual binding "+k);
  const knownRoles={prior_providers:"providers",prior_consumption:"current",prior_adoption:"adoption",prior_ratification:"ratification",prior_adopter_entry:"prior_entry",prior_adopter_receipt:"prior_receipt",prior_adopter_peer:"prior_peer",prior_adopter_postcheck:"prior_postcheck",current_manifest:"manifest"};
  for(const[k,r]of Object.entries(knownRoles))eq(B.document_pins[k],D[r].pin,"known current document role "+k);
  for(const k of ["observation","observer_entry","observer_receipt","plan","observer_input","observer_interface","observer_peer","observer_root_review","activation_saved","member_readback","physical_stage_readback","raw_tree_metadata","original_log_entry","current_publication_entry","current_publication_result","current_control_peer","current_release","current_stage_readback","current_validation_receipt","current_validation_result","current_validation_envelope","current_validation_log_entry","current_handoff","observer_companion_readback"])eq(B.document_pins[k],null,"unknown actual document pin "+k);
  for(const[k,r]of Object.entries({prior_adopter_entry:"prior_entry",prior_adopter_peer:"prior_peer",prior_adopter_postcheck:"prior_postcheck",prior_adopter_receipt:"prior_receipt",prior_ratification:"ratification"}))eq(B.records[k],J[r],"whole known historical compact record "+k);
  eq(B.preserved_history_keys.slice(0,oldB.preserved_history_keys.length),oldB.preserved_history_keys,"all prior216 history selectors literal");
  eq(new Set(B.preserved_history_keys).size,B.preserved_history_keys.length,"unique retained histories");
  for(const k of B.preserved_history_keys)req(Object.prototype.hasOwnProperty.call(adoption,k),"existing exact retained history "+k);
  const allowedLine=s=>s.split("\n").find(x=>x.includes('const allowed=new Set(["EXPLICIT_UNINVOKED"'));
  eq(allowedLine(validator),allowedLine(inv.function_deltas[0].before),"all explicit partition statuses literal");
  for(const literal of ["SOURCE_REJECTED","SOURCE_TIMEOUT","EXPLICIT_UNINVOKED","SOURCE_PASS_TYPE_REJECTED","SOURCE_PASS_TYPE_TIMEOUT","UNKNOWN_AFTER_SOURCE_CONSUMPTION","NO_SOURCE_ENTRY_PRE_ENTRY_FAILURE"])req(validator.includes(literal),"retained partial outcome "+literal);
  for(const literal of ["admissions.reduce((n,r)=>n+r.public_types,0)","admissions.reduce((n,r)=>n+r.ordered_source_audits.length,0)","held_source_recompilation_authorized:false","native42_transport_history:copy(priorAdoption.native42_transport_history)"])req((validator+builder).includes(literal),"retained independent evidence "+literal);
  req(validator.includes("exact(prospectiveProviders.slice(0,233),prior.providers"),"all prior233 complete rows must remain literal");
  req(builder.includes("SORTED_UNION_PRIOR1189_AND_EXACT_NATIVE48_SOURCE_CONSUMED_MARKERS"),"current ledger exact consumed-marker labels");
  req(builder.includes('schema:"P196_FINITE196_NATIVE48_ADOPTION_BUILDER_RESULT_V1"'),"current output schema");
  req(builder.includes("retained_native47_complete_validation:true"),"retained verifier completion required after future binding");
  req(!/\b(?:fetch|eval|Function|setTimeout)\s*\(|\btools\.|\bIO\./.test(inv.appended_utf8),"current suffix has no executor or endpoint primitives");
  eq(G.source,D.source.pin,"binding guide source");eq(G.bindings,D.bindings.pin,"binding guide bindings");eq(G.inverse,D.inverse.pin,"binding guide inverse");
  eq(G.retained_metadata_reference.pin,H.textPin(G.retained_metadata_reference.utf8),"whole old metadata reference");
  req(D.prior_source.raw.includes(G.retained_metadata_reference.utf8),"reference metadata remains literal within retained prefix");
  for(const k of ["current_outcome","current_members","current_observation","current_admissions","current_derived_provider_count","current_derived_consumption_count"])eq(G[k],null,"guide unknown actual "+k);
  eq(G.pending_metadata_adapter_is_unconditional_rejection,true,"explicit pending final adapter");
  eq(G.public_types_and_ordered_audits_are_independent,true,"support examples need no invented audits");
  for(const[k,v]of Object.entries(B.execution_by_author))eq(v,0,"author actual scope "+k);
  for(const[k,v]of Object.entries(G.execution))eq(v,0,"guide actual scope "+k);
  return{schema:"P196_NATIVE48_UNBOUND_ADOPTER_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"INERT_TEMPLATE_STATIC_CLOSED",subject:{source:D.source.pin,bindings:D.bindings.pin,inverse:D.inverse.pin,guide:D.guide.pin},comparisons:checks.length,findings,checks,whole_documents:roles.length,whole_bytes:roles.reduce((n,k)=>n+D[k].pin.bytes,0),subject_invocations:{observer:0,current_validator:0,retained_validator:0,current_builder:0,retained_builder:0,native:0,original_endpoint:0,refs:0}};
}
