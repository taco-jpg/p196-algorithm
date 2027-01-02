function reviewPhysicalFinal(I,D,H){
 const checks=[],findings=[],eq=(a,b)=>H.equal(a,b),j=k=>JSON.parse(D[k].raw),t=(name,ok)=>{checks.push({name,ok:!!ok});if(!ok)findings.push(name);};
 for(const[k,w]of Object.entries(D))t("whole final review input "+k,eq(H.textPin(w.raw),w.pin));
 const A=j("API"),B=j("body"),P=j("primary"),J=j("parent_join"),G=JSON.parse(I.closure.raw),T=JSON.parse(I.types.raw),C=JSON.parse(I.contracts.raw),K=JSON.parse(I.SDK.raw),Q=JSON.parse(I.qualification.raw),R=JSON.parse(I.reuse.raw),providers=JSON.parse(I.providers.raw).providers;
 t("exact source and driver against whole body review",eq(B.subject.source,I.source.pin)&&eq(B.subject.driver,I.driver.pin));
 t("retained closed body checks",B.findings.length===0&&B.checks.length===17&&B.checks.every(c=>c.pass===true));
 t("exact current primary subject",eq(P.subject,{module:I.module,source:I.source.pin,driver:I.driver.pin,API:D.API.pin}));
 t("API complete own source text",A.full_source_utf8===I.source.raw&&eq(A.source,I.source.pin));
 t("API complete own driver text",A.complete_public_type_driver.full_source_utf8===I.driver.raw&&eq(A.driver,I.driver.pin));
 t("frozen API peer field remains a historical marker",A.distinct_peer.full_API===null&&eq(A.distinct_peer.body,D.body.pin));
 const componentPairs=[["complete_declarations","declarations"],["full_type_packet","types"]];
 for(const [a,i]of componentPairs)t("complete component identity "+a,eq(A[a],I[i].pin));
 for(const [a,i]of [["used_defining_contracts","contracts"],["standard_library_contracts","SDK"],["dependency_closure","closure"],["current_qualification","qualification"],["literal_reuse","reuse"]])t("embedded component pin "+a,eq(A[a].pin,I[i].pin));
 t("all five complete declarations",A.own_declarations.length===5&&eq(A.own_declarations,JSON.parse(I.declarations.raw).declarations));
 t("two complete public types and audits",A.public_types.length===2&&A.ordered_axiom_audits.length===2&&eq(A.public_types,T.types));
 for(const [n,z]of A.public_types.entries()){
  const body=B.complete_public_types.find(b=>b.name===z.name),actual=A.own_declarations.find(d=>d.name===z.name),normalize=s=>s.replace(/\s/g,"");
  t("complete body-reviewed public header "+z.name,body&&body.full_header===z.full_header);
  t("complete body-reviewed public type "+z.name,body&&body.full_type===z.full_quantified_type);
  t("actual theorem proof delimiter "+z.name,actual.full_declaration.slice(0,actual.full_declaration.indexOf(" := by"))===z.full_header);
  t("actual full result-let count "+z.name,(z.full_header.match(/\blet\s/g)||[]).length===[8,0][n]);
  t("original source header UTF16 extent "+z.name,I.source.raw.slice(z.source_start_utf16,z.source_end_utf16)===z.full_header);
  t("original source header byte extent "+z.name,H.utf8(I.source.raw.slice(0,z.source_start_utf16)).length===z.source_start_byte&&H.utf8(I.source.raw.slice(0,z.source_end_utf16)).length===z.source_end_byte);
  t("complete driver example binding "+z.name,normalize(z.driver_example.full_type_utf8)===normalize(z.full_quantified_type)&&z.driver_example.constant===z.qualified_name);
  t("source and driver original ordered audit "+z.name,z.source_axiom_command.qualified_name===z.qualified_name&&z.driver_axiom_command.qualified_name===z.qualified_name&&A.ordered_axiom_audits[n]===z.qualified_name);
 }
 const first=A.public_types[0].full_quantified_type;
 for(const clause of ["(hS : 0 < S)","(hflat : ∀ r, g (2*r) = 0)","(hgrowth : ∀ r, g (2*r+1) = 1)","let M := grownMiddle g 7","let b := fun i t => E t (W t - 1 - i)","let hi := fun i t => carry (Q t) (W t - i)","ShiftedFamily k (S+1) 0 lo hi b","(∀ r, b 0 (2*r+2) = 1)"])t("exact public physical boundary "+clause,first.includes(clause));
 t("public contradiction uses same legal clock hypotheses",A.public_types[1].full_quantified_type.endsWith("False")&&A.public_types[1].full_quantified_type.includes("(hflat : ∀ r, g (2*r) = 0)")&&A.public_types[1].full_quantified_type.includes("(hgrowth : ∀ r, g (2*r+1) = 1)"));
 t("complete project contract cardinality",C.contracts.length===26&&A.direct_defining_contracts.length===26);
 for(const c of C.contracts){
  const owner=G.nodes.find(n=>n.module===c.module);
  t("complete callable owner and public visibility "+c.qualified_name,owner&&!c.private&&eq(owner.source,c.source)&&eq(c.source,c.owner_source)&&owner.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration&&owner.full_source_utf8.slice(c.source_start_utf16,c.source_start_utf16+c.full_header.length)===c.full_header);
 }
 t("65 complete official contracts and nine whole owners",K.contracts.length===65&&K.whole_sources.length===9&&K.generated_declaration_bindings.length===20);
 for(const r of K.contracts){const w=K.whole_sources.find(w=>w.module===r.module);t("official complete SDK header and declaration "+r.index,w&&eq(w.source,r.source)&&w.full_source_utf8.slice(r.source_start_utf16,r.source_start_utf16+r.full_header.length)===r.full_header&&w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);}
 for(const r of K.generated_declaration_bindings){const p=K.contracts[r.contract_index];t("generated SDK parent locator "+r.name,p&&p.qualified_name===r.parent&&p.module===r.module&&eq(p.source,r.source));}
 t("required equality and division helpers present",["Eq.trans","Eq.symm","Nat.mod_add_div","Nat.lt_irrefl"].every(n=>K.contracts.some(c=>c.qualified_name===n)));
 t("exact qualified pending own counts",eq(G.counts,{qualified_imports:2,pending_imports:2,own:1,total:5}));
 t("whole qualified233 authority",providers.length===233&&eq(A.current_authority,I.authority)&&JSON.parse(I.current.raw).excluded_source_ids.length===1189);
 for(const n of G.nodes){
  t("literal complete graph source "+n.module,eq(H.textPin(n.full_source_utf8),n.source));
  if(n.status==="ACTUAL233_QUALIFIED"){
   t("whole admitted provider row "+n.module,eq(providers[n.provider_index],n.provider_row));
   t("exact admitted source object "+n.module,eq(providers[n.provider_index].source,n.source)&&eq(providers[n.provider_index].object,n.object));
  }else t("pending module not admitted "+n.module,!providers.some(p=>p.module===n.module));
 }
 t("Lift exact qualified source",G.nodes.some(n=>n.module==="P196.OriginalMotifScalarBoundaryLift"&&n.status==="ACTUAL233_QUALIFIED"&&n.source.git_blob==="025062b9827438e6c63b9c8ef3c4aa1d3b00e176"));
 t("source imports only qualified Lift and pending Spatial",eq(G.nodes.at(-1).imports,["P196.OriginalMotifScalarBoundaryLift","P196.OriginalMotifSaturatedSpatial"]));
 t("current parent adjunct literal",eq(A.current_parent_review_join.pin,D.parent_join.pin)&&J.findings.length===0&&J.current_parent_bindings.length===2);
 for(const [key,module]of [["inverse_peer","P196.OriginalMotifSaturatedInverseCells"],["spatial_peer","P196.OriginalMotifSaturatedSpatial"]]){
  const peer=j(key),row=J.current_parent_bindings.find(r=>r.module===module),node=G.nodes.find(n=>n.module===module),whole=J.whole_peers.find(w=>eq(w.pin,D[key].pin));
  t("whole current pending parent peer "+module,whole&&whole.raw===D[key].raw&&eq(row.full_API_peer,D[key].pin));
  t("current pending parent subject "+module,eq(peer.subject.source,row.source)&&eq(peer.subject.driver,row.driver)&&eq(peer.subject.API,row.API));
  t("review status does not confer admission "+module,peer.status==="CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"&&peer.findings.length===0&&node.status==="REVIEWED_SOURCE_PENDING_NATIVE");
  t("graph current pending source unchanged "+module,eq(node.source,row.source));
 }
 t("two literal donor adapters credited without native credit",R.literal_generic_donors.length===2&&R.literal_generic_donors.every(r=>r.current_full_declaration==="private "+r.old_full_declaration&&r.owner_native_credit===false));
 t("donor is outside project import cone",!G.nodes.some(n=>n.source.git_blob==="91c28b62aadad53888b42ee7d0dbba01057bb560"));
 t("mathematical scope unchanged and no temporal period claim",A.mathematical_scope===I.scope&&A.mathematical_scope.includes("No temporal period"));
 t("author source SDK result reproduced byte exactly",D.author_replay.raw===D.author_checks.raw);
 t("complete API result reproduced byte exactly",D.api_replay.raw===D.api_checks.raw);
 for(const k of ["native_invocations","source_compiler_invocations","imported_driver_invocations","grid_evaluations","original_endpoint_requests","ref_mutations"])t("zero own execution "+k,A[k]===0);
 const map=j("author_map"),append=j("author_append"),prefix="research/checkpoints/494839-original-motif-saturated-physical-columns/";
 const rows=[...map.entries.filter(r=>r.path.startsWith(prefix)),...append.entries];
 t("31 Physical and three shared delivery placements",rows.length===34&&map.entries.filter(r=>r.path.startsWith(prefix)).length===31&&append.entries.length===3);
 for(const [i,r]of rows.entries()){const p={git_blob:r.git_blob,bytes:r.bytes,sha256:r.sha256};t("whole physical delivery "+r.path,eq(D["placement_"+i].pin,p)&&eq(H.textPin(D["placement_"+i].raw),p));}
 return {schema:"FRONTIER_SATURATED_PHYSICAL_FINAL_API_REVIEW_V1",status:findings.length?"FINDINGS":"CLOSED_STATIC_API_REVIEW",subject:{module:I.module,source:I.source.pin,driver:I.driver.pin,API:D.API.pin},comparisons:checks.length,checks,findings,source_changes:0,driver_changes:0,native_invocations:0,source_compiler_invocations:0,imported_driver_invocations:0};
}
