function reviewCalendarFinal(I,D,H){
 const checks=[],findings=[],eq=(a,b)=>H.equal(a,b),j=k=>JSON.parse(D[k].raw),t=(name,ok)=>{checks.push({name,ok:!!ok});if(!ok)findings.push(name);};
 for(const[k,w]of Object.entries(D))t("whole final input "+k,eq(H.textPin(w.raw),w.pin));
 const A=j("API"),B=j("body"),P=j("primary"),J=j("parent_join"),PA=j("physical_API"),PP=j("physical_peer"),G=JSON.parse(I.closure.raw),C=JSON.parse(I.contracts.raw),K=JSON.parse(I.SDK.raw),T=JSON.parse(I.types.raw),pool=JSON.parse(I.providers.raw).providers;
 t("exact current primary subject",eq(P.subject,{module:I.module,source:I.source.pin,driver:I.driver.pin,API:D.API.pin}));
 t("Root complete body and full type review retained",B.comparisons===15&&B.findings.length===0&&B.checks.every(r=>r.pass===true)&&eq(B.subject.source,I.source.pin)&&eq(B.subject.driver,I.driver.pin));
 t("exact source and driver text",A.full_source_utf8===I.source.raw&&A.complete_public_type_driver.full_source_utf8===I.driver.raw);
 t("three complete declarations and two public types",A.own_declarations.length===3&&A.public_types.length===2&&eq(A.public_types,T.types));
 t("two complete ordered original audits",A.ordered_axiom_audits.length===2&&eq(A.ordered_axiom_audits,T.ordered_axiom_audits));
 for(const r of A.own_declarations)t("literal own declaration extent "+r.name,I.source.raw.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration&&I.source.raw.slice(r.source_start_utf16,r.source_start_utf16+r.full_header.length)===r.full_header);
 for(const r of A.public_types){
  const b=B.complete_public_types.find(x=>x.name===r.name),n=s=>s.replace(/\s/g,"");
  t("Root complete header "+r.name,b&&b.header===r.full_header);
  t("Root complete quantified type "+r.name,b&&b.full_type===r.full_quantified_type);
  t("exact own public header source and UTF16 extent "+r.name,eq(r.source,I.source.pin)&&I.source.raw.slice(r.source_start_utf16,r.source_end_utf16)===r.full_header);
  t("exact own public header UTF8 extent "+r.name,H.utf8(I.source.raw.slice(0,r.source_start_utf16)).length===r.source_start_byte&&H.utf8(I.source.raw.slice(0,r.source_end_utf16)).length===r.source_end_byte);
  t("complete imported type example "+r.name,n(r.driver_example.full_type_utf8)===n(r.full_quantified_type)&&r.driver_example.constant===r.qualified_name);
  t("complete source and imported audits "+r.name,r.source_axiom_command.qualified_name===r.qualified_name&&r.driver_axiom_command.qualified_name===r.qualified_name);
 }
 const f=A.public_types[1].full_quantified_type;
 for(const s of ["(hS : 0 < S)","(hp : 0 < p)","(h : ∀ j, j < p →","(hx : x p = x 0)","(hy : y p = y 0)","(hd : d p = d 0)","p ≠ 2 * (grownMiddle g 3 p - 3)"])t("exact supplied finite-return premise or conclusion "+s,f.includes(s));
 t("neighbor theorem retains all-time actual edge and alternation",A.public_types[0].full_quantified_type.includes("(h : ∀ t, LegalScalarBoundary")&&A.public_types[0].full_quantified_type.includes("(halt : ∀ t, g t + g (t+1) = 1)")&&A.public_types[0].full_quantified_type.endsWith("False"));
 for(const [a,i]of [["complete_declarations","declarations"],["full_type_packet","types"]])t("complete own component pin "+a,eq(A[a],I[i].pin));
 for(const [a,i]of [["used_defining_contracts","contracts"],["standard_library_contracts","SDK"],["dependency_closure","closure"],["current_qualification","qualification"],["literal_reuse","reuse"]])t("complete embedded component pin "+a,eq(A[a].pin,I[i].pin));
 t("six exact direct public contracts",C.contracts.length===6&&eq(A.direct_defining_contracts,C.contracts));
 for(const c of C.contracts){const w=G.nodes.find(n=>n.module===c.module);t("whole public supplier declaration and complete header "+c.qualified_name,w&&!c.private&&eq(w.source,c.source)&&w.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration&&w.full_source_utf8.slice(c.source_start_utf16,c.source_start_utf16+c.full_header.length)===c.full_header);}
 const names=C.contracts.map(c=>c.qualified_name);
 for(const n of ["P196.OriginalMotifScalarFiniteReturn.scalar_legal_finite_return_periodic","P196.OriginalMotifScalarFiniteReturn.grownMiddle_periodic_prefix","P196.OriginalMotifSaturatedAlternation.scalar_legal_saturated_alternates","P196.OriginalMotifSaturatedPhysicalColumns.scalar_legal_alternating_impossible"])t("required exact public composition supplier "+n,names.includes(n));
 t("qualified finite-return source is exact admitted bda833",G.nodes.some(n=>n.module==="P196.OriginalMotifScalarFiniteReturn"&&n.source.git_blob==="bda833bf189400e82a75c75a95940e6f5204b44a"&&n.status==="ACTUAL233_QUALIFIED"));
 t("same whole65-contract SDK as the closed Physical peer",eq(I.SDK.pin,PA.standard_library_contracts.pin)&&PP.status==="CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"&&eq(PP.subject.API,D.physical_API.pin)&&PP.findings.length===0&&K.contracts.length===65&&K.whole_sources.length===9&&K.generated_declaration_bindings.length===20);
 for(const w of K.whole_sources)t("whole exact SDK owner "+w.module,eq(H.textPin(w.full_source_utf8),w.source));
 for(const r of K.generated_declaration_bindings){const p=K.contracts[r.contract_index];t("exact generated SDK locator "+r.name,p&&p.qualified_name===r.parent&&eq(p.source,r.source));}
 const sdk=new Set([...K.contracts.map(c=>c.qualified_name),...K.generated_declaration_bindings.map(r=>r.name)]),used=[...new Set([...H.maskLean(I.source.raw).matchAll(/\b((?:Nat|Eq)\.[A-Za-z_][A-Za-z0-9_]*)/g)].map(m=>m[1]))];
 for(const n of used)t("explicit current SDK symbol "+n,sdk.has(n));
 t("seven qualified four pending and own",eq(G.counts,{qualified_imports:7,pending_imports:4,own:1,total:12}));
 t("exact actual233 authority",pool.length===233&&JSON.parse(I.current.raw).excluded_source_ids.length===1189&&eq(A.current_authority,I.authority));
 for(const n of G.nodes){
  t("whole current import source "+n.module,eq(H.textPin(n.full_source_utf8),n.source));
  if(n.status==="ACTUAL233_QUALIFIED")t("whole admitted provider row source and object "+n.module,eq(n.provider_row,pool[n.provider_index])&&eq(n.source,pool[n.provider_index].source)&&eq(n.object,pool[n.provider_index].object));
  else t("uncompiled import or own remains unadmitted "+n.module,!pool.some(r=>r.module===n.module));
 }
 t("additive parent join exact frozen subject",eq(J.subject,{module:I.module,source:I.source.pin,driver:I.driver.pin,API:D.API.pin})&&eq(J.frozen_closure,I.closure.pin)&&J.findings.length===0&&J.current_parent_bindings.length===4);
 t("all historical pending rows retained literally",eq(J.retained_pending_rows,G.nodes.filter(n=>n.status==="REVIEWED_SOURCE_PENDING_NATIVE").map(n=>n.pending_review)));
 for(const [i,row]of J.current_parent_bindings.entries()){
  const p=j("parent_"+i),w=D["parent_"+i],old=J.retained_pending_rows[i];
  t("current full parent peer identity "+row.module,eq(w.pin,row.full_API_peer)&&eq(p.subject.source,row.source)&&eq(p.subject.driver,row.driver)&&eq(p.subject.API,row.API));
  t("current full parent status remains pending native "+row.module,p.status==="CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"&&p.findings.length===0&&row.status===p.status);
  t("parent tuple source driver API closure unchanged "+row.module,["source","driver","API","closure"].every(k=>eq(row[k],old[k])));
 }
 const oldPhysical=J.retained_pending_rows.find(r=>r.module==="P196.OriginalMotifSaturatedPhysicalColumns"),newPhysical=J.current_parent_bindings.find(r=>r.module==="P196.OriginalMotifSaturatedPhysicalColumns");
 t("only Physical review status is newly closed",oldPhysical.full_API_peer===null&&eq(newPhysical.full_API_peer,D.physical_peer.pin)&&A.current_parent_review_join===null);
 t("same exact current Physical imported theorem",C.contracts.find(c=>c.name==="scalar_legal_alternating_impossible")?.full_declaration===PA.own_declarations.find(c=>c.name==="scalar_legal_alternating_impossible")?.full_declaration);
 t("frozen own pending-peer field preserved",A.distinct_peer.full_API===null&&eq(A.distinct_peer.body,D.body.pin));
 t("author742 result reproduced literally",D.author_replay.raw===D.author_checks.raw);
 t("author51 API join reproduced literally",D.api_replay.raw===D.api_checks.raw);
 for(const k of ["native_invocations","source_compiler_invocations","imported_driver_invocations","grid_evaluations","original_endpoint_requests","ref_mutations"])t("zero own execution "+k,A[k]===0);
 const map=j("author_map"),append=j("author_append"),prefix="research/checkpoints/494839-original-motif-saturated-calendar-obstruction/",rows=[...map.entries.filter(r=>r.path.startsWith(prefix)),...append.entries];
 t("28 Calendar plus three shared delivery paths",rows.length===31&&map.entries.filter(r=>r.path.startsWith(prefix)).length===28&&append.entries.length===3);
 for(const [i,r]of rows.entries()){const p={git_blob:r.git_blob,bytes:r.bytes,sha256:r.sha256};t("whole Calendar delivery "+r.path,eq(D["placement_"+i].pin,p)&&eq(H.textPin(D["placement_"+i].raw),p));}
 return {schema:"FRONTIER_SATURATED_CALENDAR_FINAL_API_REVIEW_V1",status:findings.length?"FINDINGS":"CLOSED_STATIC_API_REVIEW",subject:{module:I.module,source:I.source.pin,driver:I.driver.pin,API:D.API.pin},comparisons:checks.length,checks,findings,source_changes:0,driver_changes:0,API_primary_changes:0,native_invocations:0,source_compiler_invocations:0,imported_driver_invocations:0};
}
