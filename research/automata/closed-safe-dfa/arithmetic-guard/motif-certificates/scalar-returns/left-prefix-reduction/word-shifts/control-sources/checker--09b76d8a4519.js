function reviewWordShift43(I,A,H){
 const C=[],ck=(n,v)=>C.push({name:n,ok:!!v}),eq=(n,a,b)=>ck(n,H.equal(a,b)),pin=(n,r,p)=>eq(n,H.textPin(r),p);
 const V=A.inverse,S=A.source,D=A.driver,api=A.API,old=H.contractDeclarations(V.before.source.raw),cur=H.contractDeclarations(S);
 pin("current source",S,I.subject.source);pin("current driver",D,I.subject.driver);pin("current API",A.API_raw,A.API_pin);
 pin("original stdout",A.diagnostic,V.diagnostic);eq("complete source inverse after",V.after.source.raw,S);eq("complete driver inverse after",V.after.driver.raw,D);
 ck("one source region and one driver region",V.regions.length===2&&V.regions[0].artifact==="source"&&V.regions[1].artifact==="driver");
 for(const r of V.regions){const b=V.before[r.artifact].raw,a=V.after[r.artifact].raw;pin("whole prior "+r.artifact,b,V.before[r.artifact].pin);pin("whole current "+r.artifact,a,V.after[r.artifact].pin);eq("forward "+r.artifact,b.slice(0,r.offset_utf16)+r.after+b.slice(r.offset_utf16+r.before.length),a);eq("reverse "+r.artifact,a.slice(0,r.offset_utf16)+r.before+a.slice(r.offset_utf16+r.after.length),b);ck("exact two inserted grouping characters "+r.artifact,r.after.length===r.before.length+2&&r.after.replace("(FiniteBad","FiniteBad").replace("0)))","0))")===r.before);}
 eq("ten declarations",cur.length,10);eq("ten original declarations",old.length,10);
 for(let j=0;j<cur.length;j++){eq("declaration order "+j,cur[j].name,old[j].name);eq("body unchanged "+j,cur[j].full_declaration.slice(cur[j].full_header.length),old[j].full_declaration.slice(old[j].full_header.length));if(j!==9)eq("unchanged header "+j,cur[j].full_header,old[j].full_header);}
 const name="returned_scalar_single_stock_growth_word_shift",pub=cur.filter(x=>!x.private),types=I.docs.TYPES.types;
 eq("three public types",pub.length,3);eq("three full imported types",types.length,3);
 for(let j=0;j<3;j++){eq("public header "+j,types[j].complete_source_type,pub[j].full_header);eq("full imported type "+j,types[j].complete_imported_type,H.typeFromHeader(pub[j].full_header));ck("driver contains whole type "+j,D.includes(types[j].complete_imported_type));eq("current type provenance "+j,types[j].source,I.subject.source);eq("full source type extent "+j,S.slice(types[j].source_start_utf16,types[j].source_end_utf16),pub[j].full_header);}
 const body=cur[9].full_declaration.slice(cur[9].full_header.length);
 ck("measured failed intro retained",A.diagnostic.includes(":329:10: error: tactic 'introN' failed, insufficient number of binders"));
 ck("correct grouping in source",cur[9].full_header.includes("(∀ j, j ≤ p →\n        (FiniteBad ((g j).word 0) ↔ FiniteBad ((f j).word 0))) ∧"));
 ck("correct grouping in driver",types[2].complete_imported_type.includes("(∀ j, j ≤ p →\n        (FiniteBad ((g j).word 0) ↔ FiniteBad ((f j).word 0))) ∧"));
 ck("bounded proof introduces phase and bound",body.includes("intro j hj\n  apply frame_word_shift_finiteBad_iff (f j) (g j) n"));
 ck("exact existing word equality at k0",body.includes("simpa only [Nat.zero_add] using hWords j hj 0"));
 ck("all exponent clause retained",cur[9].full_header.includes("(∀ j, j ≤ p → ∀ k, (g j).word (k+n) = (f j).word k)"));
 ck("whole Frame return retained",cur[9].full_header.includes("(hreturn : f p = f 0)")&&cur[9].full_header.includes("g p = g 0"));
 for(const field of ["overflow","port","finish","outMotif","outRight","bridge","added","leftAdded","rightAdded"])ck("original field retained "+field,cur[9].full_header.includes("(v j hj)."+field+" = (e j hj)."+field));
 for(const field of ["motif","right","center"])ck("phase field retained "+field,cur[9].full_header.includes("(g j)."+field+" = (f j)."+field));
 ck("both literal exception branches",cur[9].full_header.includes("(A ++ [15]) ++ [6]")&&cur[9].full_header.includes("(A ++ [3]) ++ [12]"));
 ck("original full prefix states",cur[9].full_header.includes("(⟨1,1,0,5,true⟩ : State)")&&cur[9].full_header.includes("(⟨1,0,1,4,true⟩ : State)"));
 eq("API exact subject",{module:api.subject.module,namespace:api.subject.namespace,source:api.subject.source,driver:api.subject.driver},I.subject);eq("API complete source UTF8",api.subject.full_source_utf8,S);eq("API complete driver UTF8",api.subject.full_driver_utf8,D);eq("API own declarations",api.own_declarations,I.docs.DECLARATIONS.declarations);eq("API full public types",api.public_types,types);eq("API driver types",api.complete_public_type_driver.types,types);eq("API whole driver",api.complete_public_type_driver.full_driver_utf8,D);
 const refs={CONTRACTS:api.used_defining_contracts.document,CLOSURE:api.dependency_closure,QUALIFICATION:api.current_qualification,WORK:api.WORK,ADDITION:api.whole_addition,DECLARATIONS:api.complete_declarations.document,TYPES:api.full_type_packet,SDK:api.standard_library_contracts.document,REUSE:api.literal_reuse,SOURCE_PACKET:api.source_packet};
 for(const[k,p]of Object.entries(refs))eq("API document "+k,p,I.document_pins[k]);
 eq("API full defining contracts",api.direct_defining_contracts,I.docs.CONTRACTS.contracts);
 eq("API complete SDK document",api.standard_library_contracts.document,I.document_pins.SDK);
 const audits=s=>[...s.matchAll(/^#print axioms ([^\r\n]+)$/gm)].map(m=>m[1]);
 eq("all source audits literal",audits(S),audits(V.before.source.raw));eq("all driver audits literal",audits(D),audits(V.before.driver.raw));eq("API audit order",api.ordered_axiom_audits,audits(S));
 ck("specification correction explicitly disclosed",api.formal_specification_correction.kind==="MEASURED_BOUNDED_IFF_PRECEDENCE_CORRECTION");
 ck("not mislabeled unchanged third type",api.formal_specification_correction.qualification.includes("not claimed equivalent or unchanged"));
 eq("old review exact source",A.prior_peer.subject.source,V.before.source.pin);eq("old review exact driver",A.prior_peer.subject.driver,V.before.driver.pin);eq("retained prior peer",api.history.native43.peer,A.prior_peer_pin);
 ck("no old sorryAx qualification",api.history.native43.source_outcome==="REJECTED_WITH_ONE_MEASURED_INTRO_BINDER_ERROR"&&api.history.native43.generated_sorryAx.includes("No admission"));
 ck("successor source still pending",api.source_compiler_invocations===0&&api.imported_driver_invocations===0&&api.native_invocations===0);
 return{schema:"P196_WORD_SHIFT43_DISTINCT_NARROW_CHECKS_V1",comparisons:C.length,checks:C,findings:C.filter(c=>!c.ok),source_only:true};
}