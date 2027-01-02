function checkNative46AdopterPreparation(I,H){
 const A=[],check=(v,n)=>{A.push({name:n,pass:!!v});if(!v)throw Error("Native46 preparation: "+n);},eq=(a,b,n)=>check(H.equal(a,b),n),P=I.preparation,D=I.current_documents;
 const read=k=>JSON.parse(P[k].raw);
 for(const k of Object.keys(P).sort()){check(P[k]&&typeof P[k].raw==="string","whole preparation wrapper "+k);eq(H.textPin(P[k].raw),P[k].pin,"whole preparation identity "+k);}
 const source=P.source.raw,template=P.template_source.raw,old=P.retained_source.raw,B=read("bindings"),inverse=read("inverse"),ti=read("template_inverse"),map=read("input_map"),metaExpected=read("metadata_checks");
 eq([map.source,map.bindings,map.inverse],[P.source.pin,P.bindings.pin,P.inverse.pin],"exact final input map subject");
 eq(Object.keys(D).sort(),Object.keys(map.documents).sort(),"exact current input roles");
 for(const k of Object.keys(D).sort())eq(D[k].pin,map.documents[k],"current input map pin "+k);
 eq(B.document_pins,map.documents,"complete binding catalog");
 eq([inverse.before,inverse.after,inverse.bindings],[P.template_source.pin,P.source.pin,P.bindings.pin],"whole current inverse identities");
 eq([ti.before,ti.after],[P.retained_source.pin,P.template_source.pin],"whole inert template identities");
 eq(template.slice(0,ti.retained_prefix_utf16),old,"entire prior45 source prefix remains literal in template");
 eq(source.slice(0,ti.retained_prefix_utf16),old,"entire prior45 source prefix remains literal in final");
 eq([H.textPin(old),H.utf8(old).length,old.length],[ti.before,ti.retained_prefix_bytes,ti.retained_prefix_utf16],"complete retained source size and hashes");
 eq(template,old+ti.append_utf8,"whole exact inert append reconstruction");
 let forward=template;
 for(const[r,e]of inverse.regions.entries()){eq(forward.slice(e.offset,e.offset+e.before.length),e.before,"whole forward inverse region "+r);forward=forward.slice(0,e.offset)+e.after+forward.slice(e.offset+e.before.length);}
 eq(forward,source,"whole forward current source reconstruction");
 let reverse=source;
 for(let r=inverse.regions.length-1;r>=0;r--){const e=inverse.regions[r];eq(reverse.slice(e.offset,e.offset+e.after.length),e.after,"whole reverse inverse region "+r);reverse=reverse.slice(0,e.offset)+e.before+reverse.slice(e.offset+e.after.length);}
 eq(reverse,template,"whole reverse current source reconstruction");
 eq(inverse.regions.map(r=>r.label),["truthful_current_data_only_binding_header","exact_current_actual_evidence_bindings","current_metadata_adapter_with_retained_verifier"],"only three reviewed current binding regions");
 const metadataStart=source.indexOf("function inspectNative46AdopterMetadata(",old.length),validatorStart=source.indexOf("function validateFinite196Native46Adoption(",metadataStart),builderStart=source.indexOf("function buildFinite196Native46Adoption(",validatorStart);
 const tv=template.indexOf("function validateFinite196Native46Adoption(",old.length),tb=template.indexOf("function buildFinite196Native46Adoption(",tv);
 check(metadataStart>old.length&&validatorStart>metadataStart&&builderStart>validatorStart,"all exact current function boundaries");
 const metadata=source.slice(metadataStart,validatorStart),validator=source.slice(validatorStart,builderStart),builder=source.slice(builderStart);
 eq(validator,template.slice(tv,tb),"entire current candidate validator literal");
 eq(builder,template.slice(tb),"entire current output builder literal");
 eq([H.textPin(validator),H.textPin(builder)],[ti.current_validator_template,ti.current_output_builder_template],"complete current validator and output identities");
 eq(H.textPin(metadata),inverse.current_metadata_function,"complete current metadata function identity");
 const composed=P.prior_fragment.raw+P.original_fragment.raw+P.observer_fragment.raw+P.control_fragment.raw+" return{audit,values,D,plan,prior,ledger,priorAdoption,ratification45,obs,native,refs,rb};\n}\n";
 eq(metadata,composed,"all four exact metadata fragments and only closing return");
 eq(inverse.metadata_components,{prior225:P.prior_fragment.pin,current_original:P.original_fragment.pin,actual_observer:P.observer_fragment.pin,current_control:P.control_fragment.pin},"complete metadata component pins");
 check(!metadata.includes("validateFinite196Native45Adoption(")&&!metadata.includes("validateFinite196Native46Adoption(")&&!metadata.includes("buildFinite196Native46Adoption("),"metadata extraction contains no retained or current adopter entry");
 const embedded=source.slice(source.indexOf("const NATIVE46_ADOPTION_BINDINGS=",old.length)+"const NATIVE46_ADOPTION_BINDINGS=".length,metadataStart).trim();
 eq(JSON.parse(embedded.slice(0,-1)),B,"complete embedded current bindings");
 const bind=Function(P.binding_builder.raw+";return bindFinite196Native46Adopter;")();
 eq(bind({documents:D,retained_source:P.retained_source.pin,retained_bindings:P.retained_bindings.pin},H),B,"pure actual binding builder exact reproduction");
 new Function(source);check(true,"whole JavaScript syntax parsed without entering source");
 const inspect=Function(metadata+";return inspectNative46AdopterMetadata;")();
 const m=inspect({schema:map.input_schema,documents:D},B,H);
 eq(m.audit,metaExpected.checks,"all current metadata checks reproduce exactly");
 eq([m.audit.length,metaExpected.comparisons,metaExpected.findings],[929,929,[]],"exact current metadata preparation coverage");
 for(const row of m.audit)check(row.pass,"metadata: "+row.name);
 const {obs,plan,prior,ledger}=m;
 eq(obs.admitted_candidates.map(c=>c.index),[0,1,2,6],"only actual four source and full-type PASS candidates");
 eq(obs.source_dispositions.filter(s=>s.consumed).map(s=>s.index),[0,1,2,3,6,7],"only six actual consumptions");
 eq(obs.source_dispositions.filter(s=>s.status==="SOURCE_REJECTED").map(s=>s.index),[3,7],"both measured rejections retained");
 eq(obs.source_dispositions.filter(s=>s.status==="EXPLICIT_UNINVOKED").map(s=>s.index),[4,5,8],"all three untouched sources retained");
 eq([prior.providers.length,ledger.count,plan.targets.length],[225,1177,9],"actual retained225 and fixed nine-source batch");
 const currentIDs=new Set(ledger.excluded_source_ids),oldModules=new Set(prior.providers.map(r=>r.module));
 for(const t of plan.targets)check(!currentIDs.has(t.source.git_blob)&&!oldModules.has(t.module),"all selected identities fresh at actual entry "+t.index);
 for(const c of obs.admitted_candidates){const t=plan.targets[c.index];eq([c.source,c.driver,c.module,c.public_type_count,c.ordered_audits],[t.source,t.public_type_audit.source,t.module,t.public_type_audit.public_type_count,t.audits],"complete actual candidate source and driver contract "+c.index);check(c.printed_axioms.every(r=>r.axioms.every(a=>plan.allowed_axioms.includes(a))&&!r.axioms.includes("sorryAx")),"only original allowed axioms "+c.index);}
 const added=obs.admitted_candidates.reduce((n,c)=>n+c.object.bytes,0),ids=[...new Set([...ledger.excluded_source_ids,...obs.source_dispositions.filter(s=>s.consumed).map(s=>s.source.git_blob)])].sort();
 eq([added,128749088+added,225+obs.admitted_candidates.length,ids.length],[3339312,132088400,229,1183],"complete prospective union arithmetic");
 eq(B.derived_dimensions,{providers:229,exclusions:1183,new_admissions:4,new_bytes:3339312},"derived exact candidate dimensions");
 eq([B.actual_summary.public_types,B.actual_summary.ordered_audits,B.actual_summary.unresolved,B.actual_summary.no_source_entry,B.actual_summary.held_source_objects],[21,21,0,0,0],"all actual type gates and complete partition");
 const expectedHistory=Object.keys(m.priorAdoption).filter(k=>/^(prior_|historical_)/.test(k)||/^native[0-9]+_(route_owner|transport_history)$/.test(k)||/^no_native[0-9]+_adoption_invented$/.test(k)||/^current_native[0-9]+_/.test(k));
 eq(B.preserved_history_keys,expectedHistory,"every retained closed lineage field selected literally");
 for(const fragment of ['const providers=[...prior.providers,...admissions];','exact(providers.slice(0,225),prior.providers','binary_full_readback:{prior225:copy(prior.binary_full_readback),native46:D.member_readback.pin}','current_native46_activation_consumer_reuse:copy(B.current_activation_consumer_reuse)','native42_transport_history:copy(priorAdoption.native42_transport_history)','for(const key of B.preserved_history_keys)exact(adoption[key],priorAdoption[key]'])check(builder.includes(fragment),"literal output contract "+fragment);
 eq(B.original_authority,{providers:D.prior_providers.pin,current:D.prior_consumption.pin,adoption:D.prior_adoption.pin,ratification:D.prior_ratification.pin},"whole actual225 authority");
 eq([map.entry,map.validation_only_entry,map.metadata_only_entry],["buildFinite196Native46Adoption(input)","validateFinite196Native46Adoption(input)","inspectNative46AdopterMetadata(input,bindings,H)"],"truthful separate entry interfaces");
 eq([map.retained_native45.input_map,map.retained_native45.source,map.retained_native45.bindings],[D.historical_native45_input_map.pin,P.retained_source.pin,P.retained_bindings.pin],"whole retained verifier hydration origin");
 const hist=read("physical_role_history");eq([hist.after,hist.actual_native_members,hist.actual_root_metadata_paths,hist.actual_total_original_prefix_paths],[P.original_fragment.pin,81,7,88],"measured pure-preparation role correction retained");
 return{schema:"P196_NATIVE46_ADOPTER_PREPARATION_CHECKS_V1",status:"CLOSED_PURE_PREPARATION_PENDING_ROOT_ACTUAL_ENTRY",source:P.source.pin,bindings:P.bindings.pin,inverse:P.inverse.pin,input_map:P.input_map.pin,comparisons:A.length,checks:A,findings:[],current_metadata_comparisons:m.audit.length,whole_preparation_documents:Object.keys(P).length,current_documents:Object.keys(D).length,current_document_bytes:Object.values(D).reduce((n,w)=>n+w.pin.bytes,0),prospective:{providers:229,exclusions:1183,total_object_bytes:132088400,admitted:4,types:21,consumed:6,rejected:2,uninvoked:3},execution:{binding_builder:1,current_metadata_inspector:1,whole_source_syntax_parse:1,current_adopter_validator:0,current_builder:0,historical_validator:0,historical_builder:0,observer:0,native:0,source:0,type:0,original_endpoints:0,refs:0}};
}
