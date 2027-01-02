function checkReturnedCapWordShift43Rebind(I,H){
 const checks=[],ck=(name,v)=>checks.push({name,ok:!!v}),eq=(name,a,b)=>ck(name,H.equal(a,b)),parse=w=>JSON.parse(w.raw);
 const A=parse(I.old_API),K0=parse(I.old_contracts),C0=parse(I.old_closure),Q0=parse(I.old_qualification),K=parse(I.contracts),C=parse(I.closure),Q=parse(I.qualification),T=parse(I.types),D=parse(I.declarations),PA=parse(I.parent_API),PP=parse(I.parent_peer),PI=parse(I.parent_inverse),Auth=parse(I.authority),OP=parse(I.old_peer),P=I.parent,pm=P.module;
 for(const k of ["old_API","old_contracts","old_closure","old_qualification","contracts","closure","qualification","source","driver","types","declarations","parent_source","parent_driver","parent_API","parent_peer","parent_inverse","authority","old_peer","alias_peer"])eq("complete immutable input "+k,H.textPin(I[k].raw),I[k].pin);
 for(const k of ["source","driver"]){eq("own "+k+" pin literal",A.subject[k],I[k].pin);eq("retained whole peer "+k,OP.subject[k],I[k].pin);}
 eq("own whole source literal",A.subject.full_source_utf8,I.source.raw);eq("own whole driver literal",A.subject.full_driver_utf8,I.driver.raw);
 ck("retained whole peer closed",OP.status==="CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"&&OP.findings.length===0);
 eq("own complete type packet",T.types,A.public_types);eq("own declaration packet",D.declarations,A.own_declarations);eq("type driver literal",T.full_driver_utf8,I.driver.raw);
 eq("existing audit-name alias literal",A.native43_ordered_axiom_audit_names,A.ordered_axiom_audits.map(x=>x.replace(/^#print axioms /,"")));
 const own=H.contractDeclarations(I.source.raw);ck("two own declarations",own.length===2);
 own.forEach((d,i)=>{for(const k of ["name","full_header","full_declaration"])eq("own "+k+" "+i,d[k],D.declarations[i][k]);});
 const pub=own[1],tr=T.types[0];eq("complete public source header",tr.complete_source_type,pub.full_header);eq("complete quantified type",tr.complete_imported_type,H.typeFromHeader(pub.full_header));eq("complete driver example",I.driver.raw.slice(tr.driver_start_utf16,tr.driver_end_utf16),tr.complete_imported_example);
 ck("consumer bounded iff already correct",pub.full_header.includes("(FiniteBad ((h j).word 0) ↔ FiniteBad ((f j).word 0)))"));
 ck("consumer all-exponent word clause retained",pub.full_header.includes("(∀ j, j ≤ p → ∀ k, (h j).word (k+n) = (f j).word k)"));
 ck("consumer calls corrected endpoint",pub.full_declaration.includes("returned_scalar_single_stock_growth_word_shift\n      p hp f e hreturn hinitial"));
 ck("consumer transports hbad unchanged",pub.full_declaration.includes("hcore, hwords, hbad,"));
 for(const k of ["source","driver","API","peer"])eq("parent "+k+" pin",P[k],I["parent_"+k].pin);
 for(const k of ["source","driver"]){eq("parent API "+k,PA.subject[k],P[k]);eq("parent peer "+k,PP.subject[k],P[k]);}
 eq("parent peer API",PP.subject.API,P.API);ck("current parent closed",PP.status==="CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"&&PP.findings.length===0&&PP.counts.total_comparisons===1112);
 ck("public specification correction explicit",PI.kind==="MEASURED_PUBLIC_SPECIFICATION_PRECEDENCE_CORRECTION");
 for(const art of ["source","driver"]){eq("inverse current "+art,PI.after[art].pin,P[art]);eq("inverse current whole "+art,PI.after[art].raw,I["parent_"+art].raw);let f=PI.before[art].raw;for(const r of PI.regions.filter(x=>x.artifact===art)){eq("forward region "+art,f.slice(r.offset_utf16,r.offset_utf16+r.before.length),r.before);f=f.slice(0,r.offset_utf16)+r.after+f.slice(r.offset_utf16+r.before.length);}eq("whole forward "+art,f,PI.after[art].raw);let b=PI.after[art].raw;for(const r of PI.regions.filter(x=>x.artifact===art).reverse()){eq("backward region "+art,b.slice(r.offset_utf16,r.offset_utf16+r.after.length),r.after);b=b.slice(0,r.offset_utf16)+r.before+b.slice(r.offset_utf16+r.after.length);}eq("whole backward "+art,b,PI.before[art].raw);}
 const od=H.contractDeclarations(PI.before.source.raw),nd=H.contractDeclarations(PI.after.source.raw);
 ck("ten parent declarations retained",od.length===10&&nd.length===10);
 nd.forEach((d,i)=>{eq("parent declaration name "+i,d.name,od[i].name);eq("parent body literal "+i,d.full_declaration.slice(d.full_header.length),od[i].full_declaration.slice(od[i].full_header.length));if(i!==9)eq("parent other header literal "+i,d.full_header,od[i].full_header);});
 const pd=nd[9],nr=K.contracts.find(x=>x.module===pm),or=K0.contracts.find(x=>x.module===pm);
 ck("parent bounded iff corrected",pd.full_header.includes("(FiniteBad ((g j).word 0) ↔ FiniteBad ((f j).word 0)))"));
 for(const k of ["full_header","full_declaration","source_start_utf16","source_end_utf16"])eq("current contract "+k,nr[k],pd[k]);
 eq("current contract source",nr.source,P.source);eq("current contract parent",nr.current_qualification,P);
 eq("current contract header identity",nr.header_identity,H.textPin(pd.full_header));eq("current contract declaration identity",nr.declaration_identity,H.textPin(pd.full_declaration));
 for(const end of ["start","end"])eq("current contract "+end+" bytes",nr["source_"+end+"_byte"],H.utf8(I.parent_source.raw.slice(0,pd["source_"+end+"_utf16"])).length);
 ck("exact two added parentheses in header",nr.full_header.length===or.full_header.length+2);
 eq("contract row count literal",K.contracts.length,K0.contracts.length);
 K.contracts.forEach((r,i)=>{if(r.module!==pm)eq("unaffected complete contract "+i,r,K0.contracts[i]);});
 K.whole_sources.forEach((n,i)=>{const o=K0.whole_sources[i];if(n.module!==pm)eq("unaffected whole supplier "+i,n,o);else{eq("whole parent source",n.source,P.source);eq("whole parent UTF8",n.full_source_utf8,I.parent_source.raw);eq("whole parent scope",n.current_qualification,P);eq("whole parent imports",n.imports,o.imports);}});
 for(const k of ["edges","standard_edges","topological_order","counts","root","subject","current_authority"])eq("closure "+k+" literal",C[k],C0[k]);
 C.nodes.forEach((n,i)=>{const o=C0.nodes[i];eq("whole graph source hash "+i,H.textPin(n.full_source_utf8),n.source);if(n.module!==pm)eq("unaffected entire graph node "+i,n,o);else{eq("parent graph source",n.source,P.source);eq("parent graph qualification",n.qualification,P);eq("parent graph imports",n.imports,o.imports);ck("pending parent object absent",n.object===null||n.object===undefined);}});
 C.reviewed_pending_parents.forEach((n,i)=>eq("closure pending row "+i,n,n.module===pm?P:C0.reviewed_pending_parents[i]));
 for(const k of ["bindings","count","current_authority"])eq("qualification "+k+" literal",Q[k],Q0[k]);
 Q.pending.forEach((n,i)=>eq("qualification pending row "+i,n,n.module===pm?P:Q0.pending[i]));
 for(const b of Q.bindings){const q=b.qualification,i=q.provider_index,a=Auth.providers[i];ck("valid qualified locator "+b.module,Number.isInteger(i)&&i>=0&&!!a);eq("qualified module "+b.module,a?.module,b.module);eq("qualified whole row "+b.module,a,b.record);eq("qualified source "+b.module,a?.source,q.source);eq("qualified object "+b.module,a?.object,q.object);eq("qualified authority "+b.module,q.authority,I.authority.pin);eq("qualified path "+b.module,q.path,"providers["+i+"]");}
 ck("actual214 authority retained",Auth.providers.length===214);ck("48 qualified six pending own retained",Q.bindings.length===48&&Q.pending.length===6&&C.nodes.length===55);
 const banned=[PI.before.source.pin.git_blob,PI.before.driver.pin.git_blob,I.old_parent_API.git_blob];
 function walk(x,p,out){if(x&&typeof x==="object"){if(x.git_blob&&banned.includes(x.git_blob))out.push(p.join("."));for(const[k,v]of Object.entries(x))if(k!=="parent_successor_history")walk(v,[...p,k],out);}}
 for(const[k,x]of[["contracts",K],["closure",C],["qualification",Q]]){eq("complete parent history "+k,x.parent_successor_history,I.history);ck("own uninvoked history "+k,x.parent_successor_history.subject_native43==="EXPLICITLY_UNINVOKED");const old=[];walk(x,[],old);ck("no old active parent pin "+k,old.length===0);}
 return {schema:"P196_RETURNED_CAP_WORDSHIFT43_REBIND_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),mathematical_topics:6,scope:"Metadata-only exact parent successor. The consumer source, driver, complete public type, two declarations and audit are literal. No Lean or original endpoint invocation."};
}