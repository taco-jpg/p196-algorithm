function checkForced18Driver(C,H){
const checks=[],ok=(name,v)=>checks.push({name,pass:!!v}),eq=(name,a,b)=>ok(name,H.equal(a,b)),bare=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
const A=C.api,S=C.source,D=C.driver;
eq("source identity",H.textPin(S),bare(A.subject.source));eq("whole source API text",S,A.subject.source_text);
eq("driver identity",H.textPin(D),bare(A.imported_type_driver.source));eq("whole driver API text",D,A.imported_type_driver.source_text);
eq("six declarations",A.own_declarations.length,6);eq("six public types",A.public_types.length,6);eq("four ordered audits",A.ordered_audits.length,4);
const examples=[...D.matchAll(/^example : ([\s\S]*?) :=\n  ([A-Za-z0-9_.]+)\s*$/gm)],ws=x=>x.replace(/\s+/g," ").trim();
eq("six complete imported examples",examples.length,6);
for(let i=0;i<A.public_types.length;i++){
const p=A.public_types[i],decl=A.own_declarations.find(d=>d.qualified_name===p.qualified_name);
ok("source declaration present "+i,!!decl);if(decl){eq("complete type header "+i,p.full_header,decl.full_header);eq("complete API type "+i,p.full_type,decl.full_type);eq("complete source extent "+i,S.slice(decl.source_start_utf16,decl.source_end_utf16),decl.full_declaration);eq("header pin "+i,H.textPin(decl.full_header),bare(decl.header_identity));}
if(examples[i]){eq("complete example type "+i,ws(examples[i][1]),ws(p.full_type));eq("exact imported declaration "+i,examples[i][2],p.qualified_name);}
}
eq("driver import",[...D.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]),[A.subject.module]);
eq("source local audit labels",S.split("\n").filter(x=>x.startsWith("#print axioms ")),A.ordered_audits.map(x=>"#print axioms "+x.replace(A.subject.module+".","")));
eq("driver full audit labels",D.split("\n").filter(x=>x.startsWith("#print axioms ")),A.ordered_audits.map(x=>"#print axioms "+x));
eq("driver API audit count",A.imported_type_driver.ordered_audits,A.ordered_audits.length);
ok("driver noncomputable section",D.includes("noncomputable section"));ok("driver child namespace",D.includes("namespace "+A.subject.module+".ImportedPublicTypes"));
ok("Word type explicitly qualified",!/(?<![A-Za-z0-9_.])Word\b/.test(D));
ok("no unchecked proof form",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(D));
return{schema:"P196_RUNTIME_FORCED18_IMPORTED_TYPE_DRIVER_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,source_execution:0,provider_execution:0,driver_execution:0};
}
