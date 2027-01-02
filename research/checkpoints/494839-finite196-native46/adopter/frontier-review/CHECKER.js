function checkFrontierNative46Adopter(I,H){
 const checks=[],ok=(v,n)=>{checks.push({name:n,pass:!!v});if(!v)throw Error("Frontier Native46 adopter: "+n);},eq=(a,b,n)=>ok(H.equal(a,b),n);
 const P=I.preparation,D=I.current_documents,E=I.supplementary;
 const read=w=>JSON.parse(w.raw);
 for(const [group,rows]of Object.entries({preparation:P,current:D,supplementary:E})){
  for(const [key,w]of Object.entries(rows)){ok(w&&typeof w.raw==="string",group+" whole "+key);eq(H.textPin(w.raw),w.pin,group+" identity "+key);}
 }
 const S=P.source.raw,B=read(P.bindings),M=read(P.input_map),F=read(E.interface),V={};
 for(const [k,w]of Object.entries(D))if(k!=="current_publisher_source")V[k]=read(w);
 const obs=V.observation,plan=V.plan,prior=V.prior_providers,ledger=V.prior_consumption,old=V.prior_adoption;
 const oi=V.observer_input,native=Object.fromEntries(Object.entries(oi.documents).map(([k,w])=>[k,read(w)]));
 const inv=native.inventory,member=new Map(inv.files.map(r=>[r.path,r.pin]));
 const vstart=S.indexOf("function validateFinite196Native46Adoption("),bstart=S.indexOf("function buildFinite196Native46Adoption(",vstart);
 const validator=S.slice(vstart,bstart),builder=S.slice(bstart);
 eq(F.peer_contract.subject,{source:P.source.pin,bindings:P.bindings.pin,input_map:P.input_map.pin,inverse:P.inverse.pin},"complete recommended peer subject");
 eq([F.source,F.bindings,F.inverse,F.input_map],[P.source.pin,P.bindings.pin,P.inverse.pin,P.input_map.pin],"complete interface subject");
 eq([F.peer_contract.recommended_status,F.peer_contract.current_helper_enforces_no_new_peer_status_token],["CLOSED_DATA_ONLY_ADOPTER_STATIC_REVIEW",true],"truthful static review token");
 eq([F.actual_entry,F.actual_result,F.actual_receipt,F.actual_authority],[null,null,null,null],"interface makes no actual adoption claim");
 eq(F.author_execution,{current_adopter_validator:0,current_builder:0,historical_validator:0,historical_builder:0,observer:0,native:0,source:0,type:0,provider:0,original_endpoints:0,refs:0},"author prohibited actions zero");
 eq(F.pure_preparation,{checker:E.author_checker.pin,input_map:E.author_input_map.pin,checks:E.author_checks.pin,entry:"checkNative46AdopterPreparation(I,H)",comparisons:1064,findings:[],metadata_comparisons:929,whole_preparation_documents:16,current_documents:36},"complete static replay contract");
 const ar=read(E.author_checks);
 eq([ar.comparisons,ar.current_metadata_comparisons,ar.findings],[1064,929,[]],"exact author static counts");
 eq(ar.execution,{binding_builder:1,current_metadata_inspector:1,whole_source_syntax_parse:1,current_adopter_validator:0,current_builder:0,historical_validator:0,historical_builder:0,observer:0,native:0,source:0,type:0,original_endpoints:0,refs:0},"static replay calls only isolated pure components");
 eq(F.hydration.source,E.hydrator.pin,"exact read-only hydration program");
 for(const x of ["return{schema:m.input_schema,documents:await expand(m.documents),retained_native45:await expand(retainedSpec)};","H.equal(H.textPin(w.raw),pin)","r.schema===\"P196_NATIVE45_ADOPTER_INPUT_MAP_V1\""])ok(E.hydrator.raw.includes(x),"literal exact hydration condition "+x);
 ok(!/\b(?:validateFinite196Native\d+Adoption|buildFinite196Native\d+Adoption|observeFinite196Native\d+)\s*\(/.test(E.hydrator.raw),"hydrator invokes no original/current helper");
 eq(F.original_origin,B.origin,"interface exact original origin");
 eq(F.prior_authority,{...B.original_authority,provider_count:225,source_exclusions:1177,object_bytes:128749088},"whole original225 authority");
 eq([B.original_provider_count,B.admission_base_provider_count,B.prior_exclusion_count,B.prior_object_bytes],[225,225,1177,128749088],"literal output baseline");
 eq(B.original_authority,{providers:D.prior_providers.pin,current:D.prior_consumption.pin,adoption:D.prior_adoption.pin,ratification:D.prior_ratification.pin},"actual225 frozen identities");
 eq([prior.providers.length,ledger.count,ledger.excluded_source_ids.length],[225,1177,1177],"actual base dimensions");
 ok(new Set(prior.providers.map(r=>r.module)).size===225,"all225 provider modules unique");
 ok(new Set(ledger.excluded_source_ids).size===1177,"all1177 prior exclusions unique");
 eq(prior.providers.reduce((n,r)=>n+r.object.bytes,0),128749088,"all225 original object byte sum");
 const previous=V.prior_adopter_result.documents.providers;
 eq([previous.pin,previous.raw],[D.prior_providers.pin,D.prior_providers.raw],"whole actual prior provider output");
 eq(previous.data,prior,"actual prior provider parsed data");
 for(let i=0;i<225;i++)eq(prior.providers[i],previous.data.providers[i],"complete prior provider row "+i);
 const history=Object.keys(old).filter(k=>/^(prior_|historical_)/.test(k)||/^native[0-9]+_(route_owner|transport_history)$/.test(k)||/^no_native[0-9]+_adoption_invented$/.test(k)||/^current_native[0-9]+_/.test(k));
 eq(B.preserved_history_keys,history,"all190 retained history selectors");
 eq([history.length,new Set(history).size],[190,190],"no history omissions or duplicate selectors");
 for(const k of history)ok(Object.prototype.hasOwnProperty.call(old,k),"retained historical field exists "+k);
 const sourceContracts=[
  [validator,"const metadata=inspectNative46AdopterMetadata(input,B,{equal,textPin});","current metadata gate first"],
  [validator,"const retained=validateFinite196Native45Adoption(retainedInput);","exact retained validator required"],
  [validator,'exact(prior.providers,retained.prospectiveProviders,"all actual225 complete provider rows satisfy retained validation");',"all actual225 rows satisfy unchanged retained gate"],
  [validator,'exact(candidates.map(c=>c.index),passStates.map(s=>s.index),"only exact full-PASS states admitted");',"only complete PASS candidates"],
  [validator,'exact(s.consumed,members.has(folder+"/SOURCE_CONSUMED.json"),"actual consumption marker "+i);',"actual consumed marker required"],
  [validator,'require(!oldIDs.has(t.source.git_blob)&&!oldModules.has(t.module),"fresh selected identity "+i);',"source freshness required"],
  [validator,'require(c.printed_axioms.every(r=>Array.isArray(r.axioms)&&r.axioms.every(a=>plan.allowed_axioms.includes(a))&&!r.axioms.includes("sorryAx")),"standard original axioms only "+c.index);',"actual complete allowed axioms"],
  [validator,'exact([c.source_receipt,c.qualified_receipt,c.type_receipt],[member(folder+"/RECEIPT.json"),member(folder+"/QUALIFIED_RECEIPT.json"),member(tf+"/RECEIPT.json")],"exact actual receipts "+c.index);',"three exact candidate receipts"],
  [validator,'const retainedHistories=Object.fromEntries(B.preserved_history_keys.map(key=>[key,copy(priorAdoption[key])]));',"deep-copy all closed history fields"],
  [validator,'for(const s of [...uninvoked,...notEntered])require(!ids.includes(s.source.git_blob),"untouched identities remain eligible");',"untouched source eligibility"],
  [builder,'const v=validateFinite196Native46Adoption(input),B=NATIVE46_ADOPTION_BINDINGS;',"current builder cannot bypass validation"],
  [builder,'const providers=[...prior.providers,...admissions];',"only append actual candidate rows"],
  [builder,'exact(providers.slice(0,225),prior.providers,"complete first225 provider rows remain literal");',"all first225 output rows literal"],
  [builder,'for(const key of B.preserved_history_keys)exact(adoption[key],priorAdoption[key],"complete historical field retained "+key);',"all history fields remain literal after overrides"],
  [builder,'native42_transport_history:copy(priorAdoption.native42_transport_history),',"retained native42 transport exact"],
  [builder,'prior_native45_original_execution_authority:copy(priorAdoption.original_execution_authority),',"original221 runtime provenance separate"],
  [builder,'current_native46_publication_history:copy(B.current_native46_publication_history),',"current publication provenance exact"],
  [builder,'companion_physical_checkpoint:copy(B.actual_companion_checkpoint),companion_physical_readback:D.companion_stage_readback.pin,',"actual observer companion separate"],
  [builder,'physical_checkpoint:copy(B.actual_physical_checkpoint),physical_readback:D.physical_stage_readback.pin,',"original physical custody separate"],
  [builder,'binary_full_readback:{prior225:copy(prior.binary_full_readback),native46:D.member_readback.pin},',"all prior binary custody nested literally"],
  [builder,'exact(current.excluded_source_ids,[...new Set([...ledger.excluded_source_ids,...consumed.map(r=>r.source.git_blob)])].sort(),"only exact original source consumptions added");',"exact sorted consumption union"],
  [builder,'held_source_recompilation_authorized:false,original_provider_count:225,admission_base_provider_count:225,',"no held replay authorization"],
  [builder,'global_status:copy(priorAdoption.global_status),closed_original_routes:copy(priorAdoption.closed_original_routes),',"no mathematical or closed-route promotion"],
  [builder,'execution:{observer:0,native:0,provider:0,source:0,driver:0,original_endpoints:0,refs:0,writes:0},',"data-only output action counters"]
 ];
 for(const [body,fragment,label]of sourceContracts)ok(body.includes(fragment),label);
 eq((builder.match(/validateFinite196Native46Adoption\(input\)/g)||[]).length,1,"single current validator call in builder");
 eq((validator.match(/validateFinite196Native45Adoption\(retainedInput\)/g)||[]).length,1,"single retained gate call");
 ok(!/\b(?:fetch|eval|exec|observeFinite196Native\d+|activateFinite196Native\d+)\s*\(/.test(validator+builder),"no network, evaluator, observer or publisher call in current bodies");
 eq(F.preserved_functions.current_candidate_validator,H.textPin(validator),"complete validator source identity");
 eq(F.preserved_functions.current_output_builder,H.textPin(builder),"complete builder source identity");
 eq(F.preserved_functions.entire_prior45_source,P.retained_source.pin,"entire retained prior45 identity");
 eq(S.slice(0,P.retained_source.raw.length),P.retained_source.raw,"full prior45 source remains literal");
 eq(obs.source_dispositions.filter(s=>s.status==="SOURCE_AND_TYPE_PASS_CANDIDATE").map(s=>s.index),[0,1,2,6],"only current complete PASS states");
 eq(obs.admitted_candidates.map(c=>c.index),[0,1,2,6],"four exact candidate indexes");
 eq(obs.source_dispositions.filter(s=>s.consumed).map(s=>s.index),[0,1,2,3,6,7],"six exact consumption indexes");
 eq(obs.source_dispositions.filter(s=>s.status==="SOURCE_REJECTED").map(s=>s.index),[3,7],"two source rejections retained");
 eq(obs.source_dispositions.filter(s=>s.status==="EXPLICIT_UNINVOKED").map(s=>s.index),[4,5,8],"three uninvoked identities remain outside");
 const oldIDs=new Set(ledger.excluded_source_ids),oldModules=new Set(prior.providers.map(r=>r.module));
 for(const t of plan.targets){
  const st=obs.source_dispositions[t.index],base="source_"+t.index;
  eq([st.index,st.module,st.source],[t.index,t.module,t.source],"actual disposition subject "+t.index);
  ok(!oldIDs.has(t.source.git_blob)&&!oldModules.has(t.module),"new source and module at original entry "+t.index);
  eq(st.consumed,member.has(base+"/SOURCE_CONSUMED.json"),"original consumed marker "+t.index);
  if(st.status==="EXPLICIT_UNINVOKED")ok(member.has(base+"/UNINVOKED.json")&&!st.consumed,"original explicit uninvoked member "+t.index);
 }
 for(const c of obs.admitted_candidates){
  const t=plan.targets[c.index],base="source_"+c.index,tf=base+"_public_types";
  eq([c.module,c.source,c.driver,c.public_type_count,c.ordered_audits],[t.module,t.source,t.public_type_audit.source,t.public_type_audit.public_type_count,t.audits],"exact complete candidate contract "+c.index);
  eq([member.get(base+"/SOURCE.lean.txt"),member.get(tf+"/AUDIT.lean.txt")],[c.source,c.driver],"original source and full driver bytes "+c.index);
  eq(c.object_member,{path:base+"/"+c.module.split(".").at(-1)+".olean",pin:c.object},"exact original source object member "+c.index);
  eq(member.get(c.object_member.path),c.object,"exact whole source object pin "+c.index);
  eq([c.type_object_member.path,member.get(c.type_object_member.path)],[tf+"/Audit.olean",c.type_object_member.pin],"exact original type object "+c.index);
  ok(c.object.bytes>0&&c.type_object_member.pin.bytes>0,"positive complete compiled objects "+c.index);
  eq([c.source_receipt,c.qualified_receipt,c.type_receipt],[member.get(base+"/RECEIPT.json"),member.get(base+"/QUALIFIED_RECEIPT.json"),member.get(tf+"/RECEIPT.json")],"exact original receipt members "+c.index);
  eq(c.printed_axioms.map(r=>r.declaration),t.audits,"complete ordered source audits "+c.index);
  ok(c.printed_axioms.every(r=>r.axioms.every(a=>plan.allowed_axioms.includes(a))&&!r.axioms.includes("sorryAx")),"only allowed printed axioms "+c.index);
 }
 const bytes=obs.admitted_candidates.reduce((n,c)=>n+c.object.bytes,0),types=obs.admitted_candidates.reduce((n,c)=>n+c.public_type_count,0),consumed=obs.source_dispositions.filter(s=>s.consumed);
 const ids=[...new Set([...ledger.excluded_source_ids,...consumed.map(s=>s.source.git_blob)])].sort();
 eq([bytes,types,225+obs.admitted_candidates.length,ids.length],[3339312,21,229,1183],"prospective union arithmetic without building outputs");
 eq(128749088+bytes,132088400,"prospective total object bytes");
 for(const s of obs.source_dispositions.filter(s=>!s.consumed))ok(!ids.includes(s.source.git_blob),"uninvoked source not consumed "+s.index);
 eq(F.prospective_output_only,{providers:229,source_exclusions:1183,total_object_bytes:132088400,new_source_and_type_providers:4,new_object_bytes:3339312,complete_first225_rows_literal:true,complete_prior1177_ledger_retained:true,no_adoption_yet:true},"interface keeps union prospective");
 eq([F.observed_partition.observation,F.observed_partition.observer_entry,F.observed_partition.observer_receipt],[D.observation.pin,D.observer_entry.pin,D.observer_receipt.pin],"actual observer result entry receipt");
 eq([F.observed_partition.actual_observer_invocations,F.observed_partition.comparisons,F.observed_partition.findings],[1,1047,[]],"actual completed observer count");
 eq([F.observed_partition.pass_indexes,F.observed_partition.source_rejected_indexes,F.observed_partition.explicit_uninvoked_indexes],[[0,1,2,6],[3,7],[4,5,8]],"interface exact mixed partition");
 eq(F.physical_custody.native_members,B.actual_physical_checkpoint,"original custody checkpoint");
 eq(F.physical_custody.observer_preentry_packet,B.observer_preentry_checkpoint,"observer preentry checkpoint");
 eq(F.physical_custody.actual_observer_companion,B.actual_companion_checkpoint,"actual observer companion checkpoint");
 eq([B.origin.stage,V.current_publication_result.parent,V.current_publication_result.commit],["7d3a9ca3718d099c9377ef0d3e535b40a6e6f5e3","7d3a9ca3718d099c9377ef0d3e535b40a6e6f5e3",B.origin.head],"actual publisher parent and native head");
 eq(B.prepared_publication_checkpoint.commit,"aeeab95aa0c465ed17f71b7c340c79221fe906df","separate prepared CP825");
 ok(B.prepared_publication_checkpoint.commit!==B.origin.stage,"prepared checkpoint not conflated with actual parent");
 eq([B.actual_physical_checkpoint.commit,B.observer_preentry_checkpoint.commit,B.actual_companion_checkpoint.commit],["85af1acc5b3684ee10f04f000f83cd766b47202b","4671c4ddcd42d71fe0b8a99a30f4dbcc87ab5f4b","ee051d9dab7acf45309d85c44129da195a0c9dd4"],"three separate physical evidence checkpoints");
 const map=read(E.author_map),append=read(E.author_append),entries=[...map.entries,...append.entries];
 eq(entries.length,25,"all22 main and3 appendix author payloads");
 eq(Object.keys(I.delivery).sort(),entries.map(e=>e.path).sort(),"complete author delivery paths");
 for(const e of entries){const w=I.delivery[e.path];eq([w.pin,H.textPin(w.raw)],[e.pin,e.pin],"whole author delivery "+e.path);}
 return{schema:"P196_FRONTIER_NATIVE46_ADOPTER_INDEPENDENT_CHECKS_V1",status:"CLOSED_DATA_ONLY_ADOPTER_STATIC_REVIEW",subject:{source:P.source.pin,bindings:P.bindings.pin,input_map:P.input_map.pin,inverse:P.inverse.pin},comparisons:checks.length,checks,findings:[],retained_provider_rows:225,retained_history_fields:190,author_delivery_paths:25,prospective_union:{providers:229,exclusions:1183,total_object_bytes:132088400,candidates:4,public_types:21,consumed:6,rejected:2,uninvoked:3},execution:{current_validator:0,current_adopter:0,current_builder:0,historical_validator:0,historical_builder:0,observer:0,native:0,compiler:0,provider_restore:0,original_endpoints:0,ref_mutations:0,output_records_built:0}};
}