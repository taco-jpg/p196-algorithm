return function(I,H,U,bareDecl){
 const C=[];function ok(n,p,e){if(!p)throw Error(n);C.push({name:n,status:"PASS",evidence:e});}
 const S=I.source,A=I.audit,D=Object.fromEntries(I.dependencies.map(x=>[x.role,x.raw]));
 ok("source_pin",H.textPin(S).git_blob===I.source_pin.git_blob,I.source_pin);
 ok("audit_pin",H.textPin(A).git_blob===I.audit_pin.git_blob,I.audit_pin);
 for(const d of I.dependencies)ok("dependency_"+d.role,H.textPin(d.raw).git_blob===d.pin.git_blob,d.pin);
 const local=U.signature(S,"actual_three_nongrowing_eleven_ne_three"),g=U.signature(S,"global_not_nine_three_zero_ne_three"),p=U.signature(D.u16Parent,"global_not_nine_three_zero_fifteen");
 ok("local9",local.names.join(" ")==="t p L hp hL hUNg hVNg hRNg hG0",local.source_type);
 ok("original8_names",g.names.join(" ")===p.names.join(" "),g.names);
 ok("original8_binders",g.binderText===p.binderText,g.binderText);
 const start=D.scalarSupport.indexOf("def Support "),end=D.scalarSupport.indexOf("\ninstance",start),support=D.scalarSupport.slice(start,end);
 ok("existing_three_row_unique",(support.match(/z = 3\b/g)||[]).length===1,"Projection only");
 ok("exact_existing_row",support.includes("a = 7 ∧ b = 15 ∧ c = 11 ∧ z = 3 ∧ h = 1 ∧ k = 1 ∧ j = 1"),"Existing clause");
 for(const line of I.required_lines)ok("binding_"+(C.length+1),S.includes(line),line);
 for(const n of I.publics){const sig=U.signature(S,n);ok("audit_type_"+n,A.includes("example "+sig.source_type+" :="),sig.source_type);ok("audit_args_"+n,A.includes("    "+sig.names.join(" ")+"\n"),sig.names);}
 ok("queries",(S.match(/^#print axioms /gm)||[]).length===2&&(A.match(/^#print axioms /gm)||[]).length===2,"Two source/two imported queries");
 ok("no_unjustified_axiom",!/^\s*(axiom|opaque)\s/m.test(S)&&! /\b(?:sorry|admit)\b/.test(S),"No axiom/sorry/admit");
 return {schema:"root370-original-g1three-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:C.length,findings:I.findings.length,observations:C,mathematical_binding:I.findings,comparisons:1,old_classifier_replay:0,native:0,source_changes:0,audit_changes:0};
};