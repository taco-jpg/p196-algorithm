return function(I,H,U,bareDecl){
 const checks=[];const ok=(n,v,e)=>{if(!v)throw Error(n);checks.push({name:n,status:"PASS",evidence:e});};
 const S=I.source,A=I.audit,n="nongrowing_zero_one_reflected_triple_minimum",sig=U.signature(S,n),b=bareDecl(S,n);
 ok("source_identity",H.textPin(S).git_blob===I.source_pin.git_blob,I.source_pin);
 ok("audit_identity",H.textPin(A).git_blob===I.audit_pin.git_blob,I.audit_pin);
 ok("literal_scalar14",bareDecl(S,"low01_high111_lower")===bareDecl(I.donor_source,"low01_high111_lower"),H.textPin(I.donor_source));
 ok("scalar14_arity",U.signature(S,"low01_high111_lower").names.length===14,"Existing six-Nat/eight-premise contract");
 ok("native_donor_binding",I.donor_verification.sources.source.binding.git_blob_sha1===H.textPin(I.donor_source).git_blob && I.donor_verification.status==="PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT","Donor not replayed");
 ok("foundation_identity",H.textPin(I.foundation).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2","Exact retained Foundation");
 ok("one_import",S.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Foundations.LychrelDigitSums","No imported actual50/global assumptions");
 ok("public15",sig.names.join(" ")==="u v r L i hu hv hr hi hUNg hVNg hUV hVR hLow hReflected",sig.source_type);
 ok("exact_contract",sig.source_type===I.expected_type,I.expected_type);
 for(const row of ["u","v","r"]){const h=row==="u"?"hu":row==="v"?"hv":"hr";ok("bit_"+row,b.includes("carry_bounded "+row+" L "+h+".2.2.1 (L - 1 - i) (by omega)"),"Same index");ok("reflected_"+row,b.includes("(folded_carry_transition "+row+" L i hi "+h+".2.2.2.1).2"),I.foundation_contracts.folded_carry_transition);}
 for(const line of I.required_physical_lines)ok("physical_"+(checks.length+1),b.includes(line),line);
 ok("audit_full_type",A.includes("example "+sig.source_type+" :="),sig.source_type);
 ok("audit_full_application",A.includes("    "+sig.names.join(" ")+"\n"),sig.names);
 ok("queries",(S.match(/^#print axioms /gm)||[]).length===1&&(A.match(/^#print axioms /gm)||[]).length===1,"One source, one imported public query");
 ok("no_unjustified_declaration",!/^\s*(axiom|opaque)\s/m.test(S)&&! /\b(?:sorry|admit)\b/.test(S),"No axiom/sorry/admit");
 return {schema:"root370-global-three-minimum-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:I.findings.length,observations:checks,mathematical_binding:I.findings,comparisons:1,native:0,host:0,donor_replay:0,prior_inspection_history:I.inspection_history};
};