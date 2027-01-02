
function checkFrontierNative47Adopter(I,H){
 const checks=[],findings=[];
 const ck=(name,pass)=>{const r={name,pass:!!pass};checks.push(r);if(!r.pass)findings.push(r);};
 const eq=(n,a,b)=>ck(n,H.equal(a,b)),J=I.artifacts,D=I.current;
 for(const[k,w]of Object.entries(J))eq("artifact."+k+".identity",H.textPin(w.raw),w.pin);
 for(const[k,w]of Object.entries(D))eq("current."+k+".identity",H.textPin(w.raw),w.pin);
 const obj=w=>JSON.parse(w.raw),B=obj(J.BINDINGS),M=obj(J.INPUTMAP),F=obj(J.INTERFACE),V=obj(J.INVERSE),HM=obj(J.HYDRATOR_INVERSE),AM=obj(J.MAP),AP=obj(J.APPEND),C=obj(J.AUTHOR_CHECKS);
 const P=obj(D.plan),O=obj(D.observation),prior=obj(D.prior_providers),ledger=obj(D.prior_consumption),history=obj(D.prior_adoption),oldB=obj(J.RETAINED_BINDINGS);
 const subject={source:J.SOURCE.pin,bindings:J.BINDINGS.pin,input_map:J.INPUTMAP.pin,inverse:J.INVERSE.pin};
 eq("interface.subject",F.required_distinct_peer.subject,subject);eq("interface.required_status",F.required_distinct_peer.status,"CLOSED_DATA_ONLY_ADOPTER_STATIC_REVIEW");eq("interface.required_findings",F.required_distinct_peer.findings,[]);
 for(const k of ["source","bindings","input_map","inverse"])eq("interface."+k,F[k],subject[k]);
 eq("interface.root_builder_entry",F.entry,"buildFinite196Native47Adoption(input)");
 eq("interface.separate_validator",F.validation_only_entry,"validateFinite196Native47Adoption(input)");
 eq("interface.metadata_entry",F.metadata_only_entry,"inspectNative47AdopterMetadata(input,bindings,H)");
 ck("interface.Root_owns_single_entry",F.source_loading.includes("Root alone")&&F.source_loading.includes("invokes it once")&&F.source_loading.includes("Do not separately enter"));
 eq("source.inverse.before",V.before,J.RETAINED_SOURCE.pin);eq("source.inverse.after",V.after,J.SOURCE.pin);
 eq("source.retained_prefix",J.SOURCE.raw.slice(0,V.retained_prefix_utf16_length),J.RETAINED_SOURCE.raw);
 eq("source.whole_forward_inverse",J.RETAINED_SOURCE.raw+V.appended_source_utf8,J.SOURCE.raw);
 eq("source.prefix_full_pin",H.textPin(J.SOURCE.raw.slice(0,V.retained_prefix_utf16_length)),J.RETAINED_SOURCE.pin);
 eq("source.old_bytes",V.retained_prefix_bytes,1338275);
 const tail=V.appended_source_utf8,mi=tail.indexOf("function inspectNative47AdopterMetadata("),vi=tail.indexOf("function validateFinite196Native47Adoption("),bi=tail.indexOf("function buildFinite196Native47Adoption(");
 ck("source.only_three_current_function_boundaries",mi>0&&vi>mi&&bi>vi);
 const metadata=tail.slice(mi,vi),candidate=tail.slice(vi,bi),builder=tail.slice(bi);
 eq("source.metadata.full_identity",H.textPin(metadata),V.function_identities.current_metadata);eq("source.candidate.full_identity",H.textPin(candidate),V.function_identities.current_candidate_validator);eq("source.output.full_identity",H.textPin(builder),V.function_identities.current_output_builder);
 eq("source.full_metadata",metadata,V.current_metadata_adapter.after_utf8);eq("source.full_candidate",candidate,V.current_candidate_inverse.after_utf8);eq("source.full_output",builder,V.current_output_inverse.after_utf8);
 eq("source.embedded_bindings",JSON.parse(tail.slice(tail.indexOf("=")+1,mi).trim().slice(0,-1)),B);
 eq("source.routing_counts",V.current_candidate_inverse.routing_counts_simultaneous,{"45":"46","46":"47","221":"225","225":"229","1177":"1183","128749088":"132088400"});
 eq("source.candidate_complete_literal_except_routing",V.current_candidate_inverse.all_other_bytes_literal,true);
 eq("source.output_complete_literal_except_named_adapters",V.current_output_inverse.all_other_bytes_literal,true);
 eq("source.companion_selector",V.current_output_inverse.companion_selector,{before:"D.companion_stage_readback.pin",after:"D.observer_companion_readback.pin"});
 const exactClauses=[
  'const v=validateFinite196Native47Adoption(input)',
  'const providers=[...prior.providers,...admissions];',
  'exact(providers.slice(0,229),prior.providers',
  'require(new Set(providers.map(r=>r.module)).size===providers.length',
  'exact({providers:providers.length,exclusions:ids.length,new_admissions:admissions.length,new_bytes:newBytes},B.derived_dimensions',
  '...copy(retainedHistories)',
  'for(const key of B.preserved_history_keys)exact(adoption[key],priorAdoption[key]',
  'prior_native46_original_execution_authority:copy(priorAdoption.original_execution_authority)',
  'current_native47_activation_consumer_reuse:copy(B.current_activation_consumer_reuse)',
  'prior_native46_activation_consumer_reuse:copy(priorAdoption.current_native46_activation_consumer_reuse)',
  'native42_transport_history:copy(priorAdoption.native42_transport_history)',
  'companion_physical_readback:D.observer_companion_readback.pin',
  'source_and_type_admissions:admissions,rejected_sources:rejected,consumed,uninvoked',
  'held_source_recompilation_authorized:false',
  'global_status:copy(priorAdoption.global_status)',
  'closed_original_routes:copy(priorAdoption.closed_original_routes)',
  'additional_prior_closed_routes:copy(priorAdoption.additional_prior_closed_routes)',
  'ordering:"SORTED_UNION_PRIOR1183_AND_EXACT_NATIVE47_SOURCE_CONSUMED_MARKERS"',
  'exact(current.excluded_source_ids,[...new Set([...ledger.excluded_source_ids,...consumed.map(r=>r.source.git_blob)])].sort()',
  'binary_full_readback:{prior229:copy(prior.binary_full_readback),native47:D.member_readback.pin}',
  'new_public_types:admissions.reduce((n,r)=>n+r.public_types,0)',
  'held_source_consumption_delta:0',
  'documents:{adoption:adoptionDoc,current:currentDoc,providers:poolDoc}',
  'execution:{observer:0,native:0,provider:0,source:0,driver:0,original_endpoints:0,refs:0,writes:0}'
 ];
 for(const[sidx,s]of exactClauses.entries())ck("output.required_clause."+sidx,builder.includes(s));
 eq("output.current_validator_call_count",builder.split("validateFinite196Native47Adoption(input)").length-1,1);
 eq("candidate.retained46_internal_call_count",candidate.split("validateFinite196Native46Adoption(retainedInput)").length-1,1);
 for(const[sidx,s]of [
  'exact(prior.providers,retained.prospectiveProviders',
  'exact(ledger.excluded_source_ids,retained.ids',
  'exact(candidates.map(c=>c.index),passStates.map(s=>s.index)',
  'exact(c.printed_axioms.map(r=>r.declaration),t.audits',
  '!r.axioms.includes("sorryAx")',
  'require(!admissions.some(a=>a.index===s.index)',
  'for(const s of [...uninvoked,...notEntered])require(!ids.includes(s.source.git_blob)',
  'exact(ids.length,1183+consumed.length',
  'exact(prospectiveProviders.slice(0,229),prior.providers'
 ].entries())ck("candidate.required_gate."+sidx,candidate.includes(s));
 const metadataTokens=metadata.replace(/"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'/g,'""');
 ck("metadata.no_validator_or_builder_calls",!/\b(?:validateFinite196Native\d+Adoption|buildFinite196Native\d+Adoption)\s*\(/.test(metadataTokens));
 eq("actual.observer.pin",D.observation.pin.git_blob,"7f48c55a64e9c6f6207b21ff66c81ad35613d2cb");
 eq("actual.entry.pin",D.observer_entry.pin.git_blob,"456bb1b41b9485bc1688a4aee9015a35e3e8ffe1");
 eq("actual.receipt.pin",D.observer_receipt.pin.git_blob,"f323ae5f9996ced9a8114e543da3015e11f50082");
 eq("actual.observer.findings",O.findings,[]);eq("actual.observer.comparisons",O.comparisons,1060);
 eq("interface.actual_observer.result",F.actual_observer.result,D.observation.pin);eq("interface.actual_observer.entry",F.actual_observer.entry,D.observer_entry.pin);eq("interface.actual_observer.receipt",F.actual_observer.receipt,D.observer_receipt.pin);
 eq("actual.pass_indices",O.admitted_candidates.map(c=>c.index),[0,3,6,8]);
 eq("actual.consumed_indices",O.source_dispositions.filter(s=>s.consumed).map(s=>s.index),[0,1,3,5,6,8]);
 eq("actual.rejected_indices",O.source_dispositions.filter(s=>s.status==="SOURCE_REJECTED").map(s=>s.index),[1,5]);
 eq("actual.uninvoked_indices",O.source_dispositions.filter(s=>s.status==="EXPLICIT_UNINVOKED").map(s=>s.index),[2,4,7,9]);
 const priorIDs=new Set(ledger.excluded_source_ids),priorModules=new Set(prior.providers.map(p=>p.module));
 for(const c of O.admitted_candidates){
  const t=P.targets[c.index],s=O.source_dispositions[c.index];eq("candidate."+c.index+".complete_subject",[c.module,c.source,c.driver,c.public_type_count],[t.module,t.source,t.public_type_audit.source,t.public_type_audit.public_type_count]);
  eq("candidate."+c.index+".actual_state",s.status,"SOURCE_AND_TYPE_PASS_CANDIDATE");
  ck("candidate."+c.index+".fresh_module",!priorModules.has(c.module));ck("candidate."+c.index+".fresh_source",!priorIDs.has(c.source.git_blob));
  eq("candidate."+c.index+".audit_order",c.printed_axioms.map(a=>a.declaration),t.audits);
  ck("candidate."+c.index+".standard_axioms",c.printed_axioms.every(a=>a.axioms.every(x=>P.allowed_axioms.includes(x)&&x!=="sorryAx")));
  ck("candidate."+c.index+".actual_source_object",c.object.bytes>0&&H.equal(c.object_member.pin,c.object));
  ck("candidate."+c.index+".actual_type_object",c.type_object_member.pin.bytes>0);
 }
 const newBytes=O.admitted_candidates.reduce((n,c)=>n+c.object.bytes,0),types=O.admitted_candidates.reduce((n,c)=>n+c.public_type_count,0),consumed=O.source_dispositions.filter(s=>s.consumed),ids=[...new Set([...ledger.excluded_source_ids,...consumed.map(s=>s.source.git_blob)])].sort();
 eq("authority.prior_row_count",prior.providers.length,229);eq("authority.prior_object_bytes",prior.providers.reduce((n,r)=>n+r.object.bytes,0),132088400);
 eq("authority.prior_ledger",ledger.count,1183);eq("union.prospective_counts",[229+O.admitted_candidates.length,ids.length,132088400+newBytes,types],[233,1189,134077296,13]);
 for(const s of O.source_dispositions.filter(s=>s.status==="EXPLICIT_UNINVOKED"))ck("union.uninvoked_remains_eligible."+s.index,!ids.includes(s.source.git_blob));
 for(const s of O.source_dispositions.filter(s=>s.status==="SOURCE_REJECTED"))ck("union.rejected_consumed_only."+s.index,ids.includes(s.source.git_blob)&&!O.admitted_candidates.some(c=>c.index===s.index));
 eq("interface.partition",F.actual_partition,{admission_candidates:[0,3,6,8],public_types:13,ordered_audits:13,source_rejected:[1,5],explicit_uninvoked:[2,4,7,9],consumed:[0,1,3,5,6,8],unresolved:[],held_objects:[],new_original_object_bytes:newBytes});
 eq("interface.prospective",F.prospective_only,{providers:233,current_excluded_count:1189,total_object_bytes:134077296,new_source_and_type_admissions:4,current_authority_unchanged_until_root_actual_result_and_ratification:true});
 eq("interface.current229",F.original_authority,B.original_authority);eq("interface.global_status",F.global_status,{original196:"OPEN",unrestricted_all_N_DFA:"OPEN"});
 const expectedHist=Object.keys(history).filter(k=>k.startsWith("prior_")||k.startsWith("historical_")||/^native\d+_route_owner$/.test(k)||/^current_native\d+_/.test(k)||k==="native42_transport_history"||k==="no_native41_adoption_invented"||k==="no_native44_adoption_invented");
 eq("history.complete_selection",B.preserved_history_keys,expectedHist);eq("history.count",expectedHist.length,216);
 for(const key of expectedHist)ck("history.field_present."+key,history[key]!==undefined);
 for(const key of oldB.preserved_history_keys)ck("history.retained_prior_selection."+key,B.preserved_history_keys.includes(key));
 const pub=obj(D.current_publication_result),pe=obj(D.current_publication_entry);
 eq("origin.actual_publication_parent",B.origin.stage,pub.parent);eq("origin.actual_head",B.origin.head,pub.commit);
 eq("origin.prepared_checkpoint",B.prepared_publication_checkpoint.commit,pe.prepared_stage);
 ck("origin.prepared_is_distinct",B.origin.stage!==B.prepared_publication_checkpoint.commit);
 eq("origin.physical_custody",B.actual_physical_checkpoint.commit,"fc9542f0dab3264becf265d72d1dca614bb23c5e");
 eq("origin.observer_companion",B.actual_companion_checkpoint.commit,"12364e6fec3d10866b26052bc348dd1b39781ba4");
 eq("origin.no_invented_preentry_checkpoint",[B.observer_preentry_checkpoint,B.observer_preentry_readback,F.observer_preentry_physical_checkpoint],[null,null,null]);
 eq("hydrator.before",HM.before,J.OLD_HYDRATOR.pin);eq("hydrator.after",HM.after,J.HYDRATOR.pin);
 eq("hydrator.whole_old_prefix",J.HYDRATOR.raw.slice(0,HM.retained_prefix_utf16_length),J.OLD_HYDRATOR.raw);
 eq("hydrator.whole_forward",J.OLD_HYDRATOR.raw+HM.appended_source_utf8,J.HYDRATOR.raw);
 eq("hydrator.interface",[F.hydration.source,F.hydration.inverse],[J.HYDRATOR.pin,J.HYDRATOR_INVERSE.pin]);
 eq("hydrator.current_roles",F.hydration.current_document_roles,Object.keys(M.documents).length);
 eq("hydrator.Root_only_entry",F.hydration.entry,"await hydrateNative47AdopterInput(mapWrapper,readPinned,H)");
 eq("hydrator.no_author_entry",[HM.actual_hydrator_invocations,HM.validator_or_adopter_invocations,F.hydration.actual_hydrator_invocations_by_author],[0,0,0]);
 for(const text of ['pin.git_blob+":"+pin.bytes+":"+pin.sha256','H.equal(H.textPin(w.raw),pin)','const retained_native46=await hydrateNative46AdopterInput(retainedWrapper,read,H);','return{schema:m.input_schema,documents,retained_native46};'])ck("hydrator.exact_readonly_contract."+text,HM.appended_source_utf8.includes(text));
 eq("interface.static_checks",F.static_preparation.checks,J.AUTHOR_CHECKS.pin);eq("interface.static_checker",F.static_preparation.checker,J.AUTHOR_CHECKER.pin);
 eq("interface.static_counts",[F.static_preparation.comparisons,F.static_preparation.metadata_only_comparisons],[1493,1175]);
 eq("author.reproduced_pin",H.textPin(I.author_replay_raw),J.AUTHOR_CHECKS.pin);eq("author.reproduced_full",I.author_replay_raw,J.AUTHOR_CHECKS.raw);eq("author.findings",C.findings,[]);
 const dangerous=["current_validator","retained_validator","current_adopter","retained_adopter","observer","native","source","type","provider_restore","original_endpoints","refs"];
 for(const k of dangerous)eq("interface.execution."+k,F.execution_by_author[k],0);
 const paths=[...AM.entries,...AP.entries],byPin=new Map(Object.values(J).map(w=>[w.pin.git_blob,w]));
 eq("delivery.main_count",AM.entries.length,12);eq("delivery.append_count",AP.entries.length,2);eq("delivery.unique_paths",new Set(paths.map(r=>r.path)).size,14);
 for(const[pidx,p]of paths.entries()){const w=byPin.get(p.pin.git_blob);ck("delivery."+pidx+".complete_wrapper",!!w);if(w)eq("delivery."+pidx+".complete_pin",H.textPin(w.raw),p.pin);}
 eq("delivery.subject",[AM.source,AM.bindings,AM.input_map,AM.inverse],[J.SOURCE.pin,J.BINDINGS.pin,J.INPUTMAP.pin,J.INVERSE.pin]);
 eq("delivery.findings",AM.findings,[]);eq("delivery.Root_owns_entry",AM.actual_entry_owner,"Root");eq("delivery.no_actual_adoption",AM.actual_adopter_entries,0);
 return{schema:"P196_FRONTIER_NATIVE47_ADOPTER_INDEPENDENT_CHECKS_V1",status:findings.length?"FINDINGS":"PASS",subject,comparisons:checks.length,checks,findings,scope:"Whole source/control/interface/hydrator, actual candidate scope, output-preservation and complete delivery review. Current and historical validators/builders are inspected but never invoked.",execution:{current_adopter_validator:0,current_builder:0,historical_validator:0,historical_builder:0,actual_hydrator:0,observer:0,native:0,source_compiler:0,imported_type_compiler:0,provider_restore:0,original_endpoints:0,branch_or_ref_mutations:0,output_records_built:0}};
}
