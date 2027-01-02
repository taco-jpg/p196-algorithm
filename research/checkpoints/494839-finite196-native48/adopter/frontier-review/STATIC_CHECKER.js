function checkNative48AdopterDistinct(I,H){
 const checks=[],findings=[];
 const check=(ok,name)=>{const row={name,pass:!!ok};checks.push(row);if(!row.pass)findings.push(row);};
 const eq=(a,b,name)=>check(H.equal(a,b),name);
 const W=I.documents,read=k=>JSON.parse(W[k].raw);
 for(const[k,w]of Object.entries(W)){check(w&&typeof w.raw==="string"&&w.readback===true,"whole immutable wrapper "+k);eq(H.textPin(w.raw),w.pin,"complete identity "+k);}
 const S=W.source.raw,U=W.unbound_source.raw,P=W.prior_source.raw,B=read("bindings"),SI=read("source_inverse"),BI=read("binding_inverse"),M=read("inputmap");
 eq([M.source,M.bindings,M.inverse],[W.source.pin,W.bindings.pin,W.source_inverse.pin],"exact current source/bindings/inverse interface");
 eq([SI.before,SI.after,SI.prior_native47_source],[W.unbound_source.pin,W.source.pin,W.prior_source.pin],"whole source inverse endpoints");
 eq([SI.regions.length,SI.prior_native47_prefix_literal,SI.prior_native47_prefix_bytes],[3,true,W.prior_source.pin.bytes],"only three regions and complete prior47 prefix");
 let forward=U;
 for(const[r,i]of SI.regions.map((x,i)=>[x,i])){
  eq(forward.slice(r.start_utf16,r.start_utf16+r.before.length),r.before,"ordered source inverse old slice "+i);
  forward=forward.slice(0,r.start_utf16)+r.after+forward.slice(r.start_utf16+r.before.length);
 }
 eq(forward,S,"whole forward reconstruction");
 let reverse=S;
 for(const[r,i]of SI.regions.map((x,i)=>[x,i]).reverse()){
  eq(reverse.slice(r.start_utf16,r.start_utf16+r.after.length),r.after,"ordered source inverse new slice "+i);
  reverse=reverse.slice(0,r.start_utf16)+r.before+reverse.slice(r.start_utf16+r.after.length);
 }
 eq(reverse,U,"whole reverse reconstruction");
 eq(S.slice(0,P.length),P,"complete retained47 source bytes literal");
 eq(U.slice(0,P.length),P,"inert48 retains same complete47 source");
 eq(SI.regions.map(r=>r.label),["current readiness comment","complete current actual bindings","exact current compact metadata inspector"],"three precise mutation regions");
 eq([H.textPin(BI.before_utf8),H.textPin(BI.after_utf8)],[BI.before,BI.after],"both full binding inverse identities");
 eq(BI.after,W.bindings.pin,"current binding inverse target");
 eq(BI.after_utf8,W.bindings.raw,"literal whole current bindings in inverse");
 const B0=JSON.parse(BI.before_utf8);
 eq([BI.retained_history_keys_literal,BI.current_only],[true,true],"current-only binding successor");
 for(const k of BI.unchanged_top_level_keys)eq(B[k],B0[k],"unchanged inert binding "+k);
 const changed=[...new Set([...Object.keys(B0),...Object.keys(B)])].filter(k=>!H.equal(B0[k],B[k])).sort();
 eq(changed,[...BI.changed_or_added_top_level_keys].sort(),"exact exhaustive changed binding keys");
 const extract=(s,start,end)=>{const a=s.indexOf(start);check(a>=0,"function exists "+start);const b=end?s.indexOf(end,a+start.length):s.length;check(b>=a,"function extent "+start);return s.slice(a,b);};
 const vStart="function validateFinite196Native48Adoption(",bStart="function buildFinite196Native48Adoption(";
 const V=extract(S,vStart,bStart),BU=extract(S,bStart,null);
 eq(V,extract(U,vStart,bStart),"entire candidate/retained validator literal from inert48");
 eq(BU,extract(U,bStart,null),"entire output builder literal from inert48");
 eq(S.slice(S.indexOf("function inspectNative48AdopterMetadata("),S.indexOf(vStart)).trimEnd(),W.metadata_source.raw.trimEnd(),"exact isolated metadata inspector embedded");
 check(V.indexOf('if(B.status!=="EXACT_ACTUAL_OBSERVATION_BOUND_DATA_ONLY_ROOT_ENTRY_PENDING"')<V.indexOf("const metadata=inspectNative48AdopterMetadata"),"complete-binding early guard precedes current metadata and retained validation");
 check(V.includes('const retained=validateFinite196Native47Adoption(retainedInput);'),"full retained47 validator remains required for Root entry");
 check(V.includes('exact(prior.providers,retained.prospectiveProviders'),"entire233 predecessor compared with retained exact prospective result");
 check(V.includes('exact(ledger.excluded_source_ids,retained.ids'),"whole1189 predecessor ledger retained");
 check(V.includes('exact(candidates.map(c=>c.index),passStates.map(s=>s.index)'),"admissions exactly full source-and-type pass states");
 check(V.includes('!r.axioms.includes("sorryAx")')&&V.includes("plan.allowed_axioms.includes(a)"),"literal standard-axiom gate excludes sorryAx");
 check(V.includes('s.status==="EXPLICIT_UNINVOKED"')&&V.includes('if(s.consumed)consumed.push(copy(s));'),"uninvoked and consumed remain distinct");
 check(V.includes('require(!admissions.some(a=>a.index===s.index)'),"held source cannot receive admission credit");
 check(V.includes('exact(ids.length,1189+consumed.length'),"ledger increments only exact fresh consumption markers");
 check(BU.includes('const providers=[...prior.providers,...admissions];')&&BU.includes('exact(providers.slice(0,233),prior.providers'),"output preserves complete first233 rows");
 check(BU.includes('...copy(retainedHistories),')&&BU.includes('for(const key of B.preserved_history_keys)exact(adoption[key],priorAdoption[key]'),"output copies and checks every historical field");
 check(BU.includes('current_native48_activation_consumer_reuse:copy(B.current_activation_consumer_reuse)')&&BU.includes('prior_native47_activation_consumer_reuse:copy(priorAdoption.current_native47_activation_consumer_reuse)'),"current and prior activation-consumer fields remain separate");
 check(BU.includes('companion_physical_checkpoint:copy(B.actual_companion_checkpoint),companion_physical_readback:D.observer_companion_readback.pin')&&BU.includes('physical_checkpoint:copy(B.actual_physical_checkpoint),physical_readback:D.physical_stage_readback.pin'),"original and observer-companion output checkpoints remain separate");
 check(BU.includes('global_status:copy(priorAdoption.global_status)')&&BU.includes('closed_original_routes:copy(priorAdoption.closed_original_routes)'),"no global mathematical or route-status promotion");
 eq(B.status,"EXACT_ACTUAL_OBSERVATION_BOUND_DATA_ONLY_ROOT_ENTRY_PENDING","truthful bound preparation status");
 eq(B.metadata_bindings_complete,true,"complete current bindings");
 eq(M.actual_entry_owner,"Root","sole actual entry owner");
 eq(Object.keys(M.documents).sort(),Object.keys(B.document_pins).sort(),"exact current document roles");
 eq(Object.keys(M.documents).length,37,"37 current documents only");
 for(const[k,p]of Object.entries(M.documents))eq([W["current."+k].pin,B.document_pins[k]],[p,p],"exact current role pin "+k);
 const doc=k=>read("current."+k);
 const O=doc("observation"),E=doc("observer_entry"),R=doc("observer_receipt"),OP=doc("observer_postcheck"),Q=doc("observer_peer"),Plan=doc("plan"),Pool=doc("prior_providers"),Ledger=doc("prior_consumption"),PA=doc("prior_adoption"),Rat=doc("prior_ratification"),obsInput=doc("observer_input");
 eq([O.plan,O.documents],[B.plan,Object.fromEntries(Object.entries(obsInput.documents).map(([k,w])=>[k,w.pin]))],"actual observer exact plan and six documents");
 eq([O.comparisons,O.checks.length,O.findings,O.complete_batch,O.admitted_source_count,O.admitted_full_types,O.admitted_ordered_audits],[888,888,[],true,3,7,7],"actual888 complete evidence and7 types7 audits");
 check(O.checks.every(r=>r.pass===true),"all actual observer predicates closed");
 eq([R.result,R.entry,R.source,R.plan,R.input,R.peer],[W["current.observation"].pin,W["current.observer_entry"].pin,B.observer,B.plan,W["current.observer_input"].pin,W["current.observer_peer"].pin],"actual sole observer receipt chain");
 eq([R.actual_observer_invocations,R.source_compiler_invocations,R.original_endpoint_requests,R.authority_changes],[1,0,0,0],"actual observer once without admission or replay");
 eq(E.origin,B.origin,"actual observer full original origin");
 eq([E.prior_observer_invocations,E.original_endpoint_requests,E.compiler_invocations],[0,0,0],"actual entry has no previous observer/compiler/endpoint call");
 eq([OP.comparisons,OP.checks.length,OP.findings],[27,27,[]],"Root observer output postchecks");
 check(OP.checks.every(r=>r.pass===true),"all Root observer postchecks closed");
 eq([Q.status,Q.comparisons,Q.findings],["CLOSED_BOUND_CURRENT_ORIGINAL_EVIDENCE",1739,[]],"whole retained distinct observer peer");
 eq(Q.subject,{source:B.observer,plan:B.plan,input:W["current.observer_input"].pin,interface:W["current.observer_interface"].pin},"exact observer review full subject");
 eq([B.observer_preentry_checkpoint,B.observer_preentry_readback],[null,null],"no invented observer preentry checkpoint");
 const Native=Object.fromEntries(Object.entries(obsInput.documents).map(([k,w])=>{eq(H.textPin(w.raw),w.pin,"whole original embedded document "+k);return[k,JSON.parse(w.raw)];}));
 const Inv=Native.inventory,ByPath=new Map(Inv.files.map(r=>[r.path,r.pin])),Raw=doc("member_readback"),Phy=doc("physical_stage_readback"),Comp=doc("observer_companion_readback"),Handoff=doc("current_handoff");
 eq([Inv.files.length,Inv.file_count,Inv.unique_blob_count,Inv.total_bytes],[68,68,61,2811991],"exact original inventory dimensions");
 eq([new Set(Inv.files.map(r=>r.path)).size,new Set(Inv.files.map(r=>r.pin.git_blob)).size,Inv.files.reduce((n,r)=>n+r.pin.bytes,0)],[68,61,2811991],"derive original whole-member dimensions");
 eq([Raw.checks.length,Raw.binary_members,Raw.findings],[68,6,[]],"whole original byte-readback scope");
 for(const row of Raw.checks){eq(row.pin,ByPath.get(row.path),"original whole-member readback "+row.path);eq([row.byte_verified,row.encoding],[true,row.path.endsWith(".olean")?"base64":"utf-8"],"complete text/binary identity "+row.path);}
 eq([Phy.commit,Phy.tree,Phy.parent,Phy.paths],[B.actual_physical_checkpoint.commit,B.actual_physical_checkpoint.tree,B.actual_physical_checkpoint.parent,B.actual_physical_checkpoint.paths],"original CP843 exact");
 eq([Comp.commit,Comp.tree,Comp.parent,Comp.paths],[B.actual_companion_checkpoint.commit,B.actual_companion_checkpoint.tree,B.actual_companion_checkpoint.parent,B.actual_companion_checkpoint.paths],"observer CP844 exact");
 eq([Phy.mismatches,Comp.mismatches],[0,0],"both complete checkpoint readbacks closed");
 check(Phy.commit!==Comp.commit,"separate original and actual-observer checkpoints");
 const PP=new Map(Phy.checks.map(r=>[r.path,r.sha])),CP=new Map(Comp.checks.map(r=>[r.path,r.sha]));
 for(const row of Inv.files)eq(PP.get(B.actual_member_prefix+row.path),row.pin.git_blob,"all original physical native members "+row.path);
 for(const[role,placement]of Object.entries(B.companion_role_placements)){
  eq([placement.commit,placement.readback],[Comp.commit,W["current.observer_companion_readback"].pin],"exact actual companion record "+role);
  eq(placement.path,B.companion_role_paths[role],"complete actual companion path "+role);
  check(CP.has(placement.path),"existing actual companion path "+role);
 }
 eq(B.origin,{run_id:53345309804,job_id:165207094301,head:"0074f5fa6485cb5e10949d4ebc99cf8e037af089",stage:"d386479c96e74ec4228e907df6e0c8830f734f14",attempt:1,run_number:1},"exact actual48 original origin");
 check(B.origin.stage!==B.prepared_publication_checkpoint.commit,"actual original parent distinct from prepared checkpoint");
 eq(B.prepared_publication_checkpoint.commit,"5915ebc686a8dc5d2a836f07ecb6c4a2a2415592","exact prepared checkpoint retained");
 eq([B.actual_member_prefix,B.observer_namespace,B.observer_actual_namespace],["research/checkpoints/494839-finite196-native48-original/","research/checkpoints/494839-finite196-native48/observer-bound/","research/checkpoints/494839-finite196-native48/observer-actual/"],"three exact current namespaces");
 const states=O.source_dispositions;
 eq(states.filter(x=>x.status==="SOURCE_AND_TYPE_PASS_CANDIDATE").map(x=>x.index),[0,3,4],"only exact pass indices");
 eq(states.filter(x=>x.status==="SOURCE_REJECTED").map(x=>x.index),[1,6],"only exact source rejections");
 eq(states.filter(x=>x.status==="EXPLICIT_UNINVOKED").map(x=>x.index),[2,5,7,8],"four exact uninvoked indices");
 eq(states.filter(x=>x.consumed).map(x=>x.index),[0,1,3,4,6],"five exact consumed indices");
 eq([Handoff.source_and_type_pass_indices,Handoff.rejected_source_indices,Handoff.explicit_uninvoked_indices,Handoff.full_type_audits_passed],[[0,3,4],[1,6],[2,5,7,8],7],"Root original handoff exact partition");
 eq(Plan.targets.length,9,"nine frozen targets");
 for(let i=0;i<9;i++){
  const t=Plan.targets[i],s=states[i];
  eq([t.index,s.index,s.module,s.source],[i,i,t.module,t.source],"actual target/disposition identity "+i);
  eq(s.consumed,ByPath.has("source_"+i+"/SOURCE_CONSUMED.json"),"actual consumed marker "+i);
  check(!Pool.providers.some(r=>r.module===t.module||H.equal(r.source,t.source)),"fresh target outside actual233 "+i);
  check(!Ledger.excluded_source_ids.includes(t.source.git_blob),"fresh target outside old1189 "+i);
  if(s.status==="EXPLICIT_UNINVOKED")check(ByPath.has("source_"+i+"/UNINVOKED.json"),"literal uninvoked record "+i);
 }
 eq(O.admitted_candidates.map(c=>c.index),[0,3,4],"exact candidate ordering");
 for(const c of O.admitted_candidates){
  const t=Plan.targets[c.index],sp="source_"+c.index,tp=sp+"_public_types";
  eq([c.module,c.source,c.driver,c.public_type_count,c.ordered_audits],[t.module,t.source,t.public_type_audit.source,t.public_type_audit.public_type_count,t.audits],"candidate complete frozen interface "+c.index);
  eq([ByPath.get(sp+"/SOURCE.lean.txt"),ByPath.get(tp+"/AUDIT.lean.txt")],[t.source,t.public_type_audit.source],"actual source and driver bytes "+c.index);
  eq(ByPath.get(c.object_member.path),c.object,"actual qualified source object "+c.index);
  eq(ByPath.get(c.type_object_member.path),c.type_object_member.pin,"actual complete-type object "+c.index);
  eq([c.source_receipt,c.qualified_receipt,c.type_receipt],[ByPath.get(sp+"/RECEIPT.json"),ByPath.get(sp+"/QUALIFIED_RECEIPT.json"),ByPath.get(tp+"/RECEIPT.json")],"candidate complete receipts "+c.index);
  eq(c.printed_axioms.map(x=>x.declaration),t.audits,"candidate exact ordered source audits "+c.index);
  check(c.printed_axioms.every(r=>r.axioms.every(a=>Plan.allowed_axioms.includes(a)&&a!=="sorryAx")),"candidate only allowed original axioms "+c.index);
 }
 const newBytes=O.admitted_candidates.reduce((n,c)=>n+c.object.bytes,0),consumed=states.filter(x=>x.consumed),ids=[...new Set([...Ledger.excluded_source_ids,...consumed.map(x=>x.source.git_blob)])].sort();
 eq([Pool.providers.length,Pool.counts.total_object_bytes,Ledger.count,Ledger.excluded_source_ids.length,new Set(Ledger.excluded_source_ids).size],[233,134077296,1189,1189,1189],"literal actual233 predecessor dimensions");
 eq(Pool.providers.reduce((n,r)=>n+r.object.bytes,0),134077296,"independent predecessor object-byte sum");
 eq([233+O.admitted_candidates.length,ids.length,134077296+newBytes,newBytes],[236,1194,135957416,1880120],"derive prospective union without building output records");
 eq(B.derived_dimensions,{providers:236,exclusions:1194,new_admissions:3,new_bytes:1880120},"exact bound prospective dimensions");
 eq(B.actual_summary,{admitted:3,consumed:5,rejected:2,source_rejected:2,held_source_objects:0,uninvoked:4,unresolved:0,no_source_entry:0,public_types:7,ordered_audits:7,new_object_bytes:1880120},"entire actual partition dimensions");
 eq(B.original_authority,{providers:W["current.prior_providers"].pin,current:W["current.prior_consumption"].pin,adoption:W["current.prior_adoption"].pin,ratification:W["current.prior_ratification"].pin},"current ratified233 authority exact");
 eq([Rat.providers,Rat.current,Rat.adoption],[W["current.prior_providers"].pin,W["current.prior_consumption"].pin,W["current.prior_adoption"].pin],"ratification exact predecessor documents");
 eq([Plan.baseline.actual233,Plan.baseline.current1189,Plan.baseline.native47_adoption,Plan.baseline.native47_ratification],[B.original_authority.providers,B.original_authority.current,B.original_authority.adoption,B.original_authority.ratification],"runtime authority and adoption base identical233");
 eq([B.preserved_history_keys.length,new Set(B.preserved_history_keys).size],[240,240],"240 complete unique historical fields");
 eq(B.preserved_history_keys,B0.preserved_history_keys,"all planned historical fields literal from inert48");
 for(const k of B.preserved_history_keys)check(Object.prototype.hasOwnProperty.call(PA,k),"complete actual predecessor history exists "+k);
 eq(PA.global_status,{Decimal196Conjecture:"OPEN",unrestricted_original_no_finite_DFA:"OPEN",actual_certificate:"NONE"},"literal predecessor global mathematical status remains unchanged");
 eq(Rat.global_status,{original196:"OPEN",unrestricted_all_N_DFA:"OPEN"},"ratification separately records both open global problems");
 eq([Plan.counts.new_sources,Plan.counts.public_types,Plan.counts.ordered_audits],[9,18,16],"support types distinguished from audits");
 const obsExecution={actual_observer_invocations:1,source_compiler_invocations:0,original_endpoint_requests:0,authority_changes:0};
 eq([R.actual_observer_invocations,R.source_compiler_invocations,R.original_endpoint_requests,R.authority_changes],Object.values(obsExecution),"only already-completed observer evidence used");
 return{schema:"P196_FRONTIER_NATIVE48_ADOPTER_DISTINCT_STATIC_V1",status:findings.length?"FINDINGS":"CLOSED",subject:{source:W.source.pin,bindings:W.bindings.pin,input_map:W.inputmap.pin,inverse:W.source_inverse.pin},comparisons:checks.length,topics:8,checks,findings,prospective_only:{providers:236,current:1194,object_bytes:135957416,candidates:[0,3,4]},execution:{current_adopter_validator:0,current_builder:0,historical_validator:0,historical_builder:0,actual_hydrator:0,observer:0,native:0,source_compiler:0,imported_type_compiler:0,provider_restore:0,original_endpoints:0,branch_or_ref_mutations:0,output_records_built:0}};
}
