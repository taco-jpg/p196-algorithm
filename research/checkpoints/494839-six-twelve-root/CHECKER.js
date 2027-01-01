function rootReviewSixTwelve(I,A,W,H){
const author=(function(H){
return function (I) {
 const R=[],ck=(label,a,b)=>R.push({label,pass:H.equal(a,b),actual:a,expected:b}),p=H.textPin,j=x=>p(JSON.stringify(x)),norm=x=>x.replace(/\s+/g,"");
 const imports=raw=>(H.maskLean(raw).match(/^import\s+\S+$/gm)||[]).map(x=>x.replace(/^import\s+/,""));
 const S=I.source,D=I.driver,M=I.declarations.module,decl=H.contractDeclarations(S),old=H.contractDeclarations(I.inverse.full_before_utf8);
 ck("source",p(S),I.declarations.source);ck("driver",p(D),I.types.driver);
 ck("source complete",p(I.declarations.whole_source_utf8),p(S));ck("driver complete",p(I.types.full_driver_utf8),p(D));
 ck("all declaration count",decl.length,36);ck("public declaration count",decl.filter(x=>!x.private).length,1);
 ck("unchanged public headers",decl.map(x=>x.full_header),old.map(x=>x.full_header));
 ck("no unresolved proof token",/\b(?:sorry|admit|axiom|native_decide)\b/.test(H.maskLean(S)),false);
 ck("driver no unresolved proof token",/\b(?:sorry|admit|axiom|native_decide)\b/.test(H.maskLean(D)),false);
 for(const x of I.declarations.declarations){
   const d=decl.find(y=>y.name===x.name);
   ck("own declaration source "+x.name,x.source,p(S));ck("own declaration full "+x.name,p(x.full_declaration),p(d.full_declaration));
   ck("own declaration extent "+x.name,p(S.slice(x.source_start_utf16,x.source_end_utf16)),x.declaration_identity);
   ck("own declaration body hash "+x.name,p(x.full_declaration),x.declaration_identity);ck("own header "+x.name,p(x.full_header),x.header_identity);
   ck("own byte start "+x.name,p(S.slice(0,x.source_start_utf16)).bytes,x.source_start_byte);ck("own byte end "+x.name,p(S.slice(0,x.source_end_utf16)).bytes,x.source_end_byte);
 }
 const audits=raw=>(H.maskLean(raw).match(/^#print axioms\s+\S+/gm)||[]).map(x=>x.replace(/^#print axioms\s+/,""));
 ck("source ordered audits",audits(S),I.types.ordered_axiom_audits);ck("driver ordered audits",audits(D),I.types.ordered_axiom_audits);
 ck("one type one audit",[I.types.types.length,I.types.ordered_axiom_audits.length],[1,1]);
 for(const x of I.types.types){const d=decl.find(y=>y.name===x.name);
   ck("public source type "+x.name,x.complete_source_type,d.full_header);ck("public exact type "+x.name,norm(x.complete_imported_type),norm(H.typeFromHeader(d.full_header)));
   ck("public type hash "+x.name,p(x.complete_imported_type),x.type_identity);ck("full driver example "+x.name,p(D.slice(x.driver_start_utf16,x.driver_end_utf16)),x.example_identity);
   ck("full example hash "+x.name,p(x.complete_imported_example),x.example_identity);ck("public audit "+x.name,x.axiom_audit,M+"."+x.name);
   ck("public source owner "+x.name,x.source,p(S));ck("fully quantified theorem RHS "+x.name,x.complete_imported_example.endsWith("@"+M+"."+x.name),true);
 }
 for(const [tag,T] of [["project",I.contracts],["SDK",I.SDK]]){
   const W=new Map(T.whole_sources.map(x=>[x.module,x]));ck(tag+" whole count",W.size,T.counts.whole_sources);ck(tag+" contract count",T.contracts.length,T.counts.contracts);
   for(const w of W.values()){ck(tag+" whole source "+w.module,p(w.full_source_utf8),w.source);if(tag==="SDK")ck("official Lean4.19 "+w.module,/^https:\/\/(?:github\.com\/leanprover\/lean4\/blob|raw\.githubusercontent\.com\/leanprover\/lean4)\/v4\.19\.0\/src\//.test(w.official_url),true);}
   for(const x of T.contracts){const w=W.get(x.module);
     ck(tag+" owner "+x.qualified_name,x.source,w.source);ck(tag+" extent "+x.qualified_name,p(w.full_source_utf8.slice(x.source_start_utf16,x.source_end_utf16)),x.declaration_identity);
     ck(tag+" full body "+x.qualified_name,p(x.full_declaration),x.declaration_identity);ck(tag+" header hash "+x.qualified_name,p(x.full_header),x.header_identity);
     ck(tag+" complete header prefix "+x.qualified_name,x.full_declaration.startsWith(x.full_header),true);
     ck(tag+" declaration token in header "+x.qualified_name,/\b(?:theorem|def|abbrev|structure|inductive)\s+\S+/.test(x.full_header),true);
     ck(tag+" full header delimiter "+x.qualified_name,/^(?::=|where|\|)/.test(x.full_declaration.slice(x.full_header.length).trimStart()),true);
     ck(tag+" byte start "+x.qualified_name,p(w.full_source_utf8.slice(0,x.source_start_utf16)).bytes,x.source_start_byte);
     ck(tag+" byte end "+x.qualified_name,p(w.full_source_utf8.slice(0,x.source_end_utf16)).bytes,x.source_end_byte);
   }
 }
 const C=I.closure,P=I.providers.providers,N=new Map(C.nodes.map(n=>[n.module,n])),E=[],SE=[];
 let qualified=0;for(const n of C.nodes){
   ck("closure full source "+n.module,p(n.full_source_utf8),n.source);ck("closure exact imports "+n.module,imports(n.full_source_utf8),n.imports);
   for(const a of n.imports)(N.has(a)?E:SE).push({from:n.module,to:a});
   if(n.module===M){ck("own pending source",n.source,p(S));ck("own pending object",n.object,null);ck("own status",n.status,"SOURCE_ONLY_UNCOMPILED");}
   else {qualified++;const idx=P.findIndex(r=>r.module===n.module),r=P[idx];
     ck("qualified source "+n.module,n.source,r?.source);ck("qualified object "+n.module,n.object,r?.object);ck("qualified complete scope "+n.module,j(n.qualification.complete_original_scope),j(r));
     ck("qualified exact row path "+n.module,n.qualification.path,["providers",idx]);ck("qualified authority "+n.module,n.qualification.authority,C.current_authority.providers);
   }
 }
 const sort=x=>x.map(v=>v.from+" -> "+v.to).sort();ck("project import graph",sort(C.edges),sort(E));ck("SDK import graph",sort(C.standard_edges),sort(SE));
 ck("closed project cone",SE.every(e=>["Std","Lean.Elab.Tactic.Omega"].includes(e.to)),true);
 ck("scope counts",[qualified,N.size,C.counts.pending_parents,C.counts.own_pending],[30,31,0,1]);ck("unique source modules",C.nodes.length,N.size);
 const ord=C.topological_order.map(x=>typeof x==="string"?x:x.module);ck("full topological membership",ord.slice().sort(),[...N.keys()].sort());
 for(const e of E)ck("dependency before consumer "+e.from+" -> "+e.to,ord.indexOf(e.to)<ord.indexOf(e.from),true);
 for(const x of I.qualification.suppliers){const n=N.get(x.module);ck("qualification source "+x.module,x.source,n.source);ck("qualification object "+x.module,x.object,n.object);ck("qualification whole scope "+x.module,j(x.qualification),j(n.qualification));}
 for(const x of I.contracts.contracts){const n=N.get(x.module);ck("project contract current owner "+x.qualified_name,x.source,n.source);ck("project contract row "+x.qualified_name,x.current_qualification.path,n.qualification.path);}
 ck("whole source addition",p(I.addition.complete_after.source_utf8),p(S));ck("whole driver addition",p(I.addition.complete_after.driver_utf8),p(D));
 ck("addition after",I.addition.after,{source:p(S),driver:p(D)});ck("addition before",I.addition.before,{source:null,driver:null});
 const V=I.inverse;ck("whole inverse before",p(V.full_before_utf8),V.before);ck("whole inverse after",p(V.full_after_utf8),V.after);ck("inverse current",V.after,p(S));
 let fwd=V.full_before_utf8;for(const r of V.regions){ck("forward region "+r.index,fwd.slice(r.start_utf16,r.start_utf16+r.before.length),r.before);fwd=fwd.slice(0,r.start_utf16)+r.after+fwd.slice(r.start_utf16+r.before.length);}
 ck("whole forward inverse",p(fwd),p(S));let rev=S;for(const r of [...V.regions].reverse()){ck("reverse region "+r.index,rev.slice(r.start_utf16,r.start_utf16+r.after.length),r.after);rev=rev.slice(0,r.start_utf16)+r.before+rev.slice(r.start_utf16+r.after.length);}ck("whole reverse inverse",p(rev),V.before);
 const changed=decl.filter((x,i)=>x.full_declaration!==old[i].full_declaration).map(x=>x.name);ck("exact changed declarations",changed,V.changed_declarations);ck("three predictive regions",V.regions.length,3);ck("old draft unentered",V.old_source_unentered,true);ck("driver immutable",V.unchanged_driver,p(D));
 const WB=new Map(I.reuse.whole_donors.map(x=>[x.module,x]));for(const w of WB.values())ck("whole donor "+w.module,p(w.full_source_utf8),w.source);
 for(const x of I.reuse.adapters){const w=WB.get(x.donor.module),d=decl.find(y=>y.name===x.name),dd=H.contractDeclarations(w.full_source_utf8).find(y=>y.name===x.name);
   ck("donor source "+x.name,x.donor.source,w.source);ck("donor full text "+x.name,p(x.donor.full_declaration),p(dd.full_declaration));ck("literal local copy "+x.name,p(d.full_declaration),p(dd.full_declaration));
   ck("donor explicit local scope "+x.name,imports(S).includes(x.donor.module),false);
   ck("target donor extent "+x.name,p(S.slice(x.target.source_start_utf16,x.target.source_end_utf16)),p(dd.full_declaration));
 }
 ck("thirteen literal adapters",I.reuse.adapters.length,13);ck("only terminal origin changed",I.reuse.adapters.filter(x=>x.provenance.changed_since_original).map(x=>x.name),["edge_terminal_zero"]);
 for(const x of I.metadata_inverse.pairs){ck("whole metadata before "+x.name,p(x.complete_before_utf8),x.before);ck("whole metadata after "+x.name,p(x.complete_after_utf8),x.after);}
 ck("five whole metadata pairs",I.metadata_inverse.pairs.length,5);
 ck("sourcepacket whole source",p(I.packet.full_source_utf8),p(S));ck("sourcepacket complete driver",p(I.packet.complete_public_type_driver),p(D));
 ck("actual196 claim absent",I.packet.scope.actual196_claim,false);ck("full scalar exclusion absent",I.packet.scope.full_exclusion_claim,false);
 ck("no native execution",I.packet.native_executions,0);ck("no finite grids",I.packet.finite_grids,0);
 return {schema:"P196_SIX_TWELVE_ALIAS_SEAM_STATIC_CHECKS_V1",status:R.every(x=>x.pass)?"PASS":"FAIL",comparisons:R.length,findings:R.filter(x=>!x.pass),records:R,scope:"Static source/type/metadata/whole-inverse verification only; no Lean execution or mathematical qualification."};
};
})(H);const r=author(I),base=r.comparisons,eq=(label,a,b)=>r.records.push({label:'ROOT '+label,pass:H.equal(a,b),actual:a,expected:b}),ck=(label,v)=>eq(label,!!v,true);

eq("source/API identity",A.subject.source,W.source.pin);eq("driver/API identity",A.subject.driver,W.driver.pin);
eq("whole API source",A.subject.full_source_utf8,I.source);eq("whole API driver",A.subject.full_driver_utf8,I.driver);
eq("embedded declarations",A.own_declarations,I.declarations.declarations);
eq("embedded full types",A.public_types,I.types.types);
eq("embedded defining contracts",A.direct_defining_contracts,I.contracts.contracts);
eq("full imported driver",A.complete_public_type_driver.full_text,I.driver);eq("full imported driver pin",A.complete_public_type_driver.source,W.driver.pin);
eq("ordered audits",A.ordered_axiom_audits,I.types.ordered_axiom_audits);
for(const[k,n]of [["complete_declarations","declarations"],["full_type_packet","types"],["used_defining_contracts","contracts"],["standard_library_contracts","SDK"],["dependency_closure","closure"]])eq("whole metadata binding "+k,A[k].document,W[n].pin);
for(const[k,n]of [["current_qualification","qualification"],["whole_addition","addition"],["literal_reuse","reuse"],["source_packet","packet"],["source_inverse","inverse"],["whole_metadata_inverse","metadata_inverse"]])eq("whole metadata pin "+k,A[k],W[n].pin);
eq("author helper",A.static_checks.helper,W.helper.pin);eq("author checker",A.static_checks.checker,W.checker.pin);eq("author inputs",A.static_checks.inputs,W.inputs.pin);eq("author source-only checks",A.static_checks.comparisons,1341);eq("author findings",A.static_checks.findings,[]);
eq("current163 source authority",A.current_authority.providers,W.providers.pin);eq("current163 literal prefix of actual164",W.actual164.data.providers.slice(0,163),I.providers.providers);
for(const n of I.closure.nodes.filter(x=>x.module!==I.declarations.module)){const p=W.actual164.data.providers.find(p=>p.module===n.module);eq("retained actual164 supplier "+n.module,n.qualification.complete_original_scope,p);}
ck("source still unconsumed",!W.current1084.data.excluded_source_ids.includes(W.source.pin.git_blob));
eq("full witness type across interface",A.proof_interfaces[0].complete_type,I.types.types[0].complete_imported_type);
eq("public theorem identity",I.types.types[0].qualified_name,"P196.OriginalMotifSixTwelveAliasSeam.returned_six_twelve_growth_alias");
eq("scope counts",A.counts,{declarations:36,private_declarations:35,public_declarations:1,structures:0,structure_fields:0,full_public_types:1,axiom_audits:1,project_contracts:25,whole_project_suppliers:8,SDK_contracts:34,whole_SDK_sources:11,qualified_parents:30,pending_parents:0,own:1,closure_modules:31,source_bytes:35954,driver_bytes:1417});
const t=I.types.types[0].complete_imported_type;
for(const text of ["(p : Nat) (hp : 0 < p)","(f : Nat → Frame)","(e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))","(hreturn : f p = f 0)","0 < k ∧ (e j hj).overflow = 1","(A ++ [15]) ++ motifPower [6] k","(A ++ [3]) ++ motifPower [12] k","(⟨1,1,0,5,true⟩ : State)","(⟨1,0,1,4,true⟩ : State)"])ck("literal quantified contract "+text,t.includes(text));
ck("no safety or actual-entry hypothesis",!/\bSafe\b|\bReady\b|\b196\b/.test(t));
eq("no full exclusion claim",I.packet.scope.full_exclusion_claim,false);eq("no actual196 claim",I.packet.scope.actual196_claim,false);
eq("three measured-donor preventive changes",I.inverse.changed_declarations,["cycle_target_eq","edge_terminal_zero","returned_six_twelve_growth_alias"]);
eq("driver unchanged",I.inverse.unchanged_driver,W.driver.pin);
eq("exact public/private coverage",[H.contractDeclarations(I.source).filter(d=>!d.private).length,H.contractDeclarations(I.source).length],[1,36]);
r.schema="P196_SIX_TWELVE_ALIAS_SEAM_ROOT_CHECKS_V1";r.comparisons=r.records.length;r.independent_root_checks=r.comparisons-base;r.findings=r.records.filter(x=>!x.pass);r.status=r.findings.length?"FINDINGS":"ALL_EXACT_STATIC_CHECKS_PASS";return r;
}