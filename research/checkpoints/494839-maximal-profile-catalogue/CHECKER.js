function checkCatalogue(p,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass});
 const equalPin=(a,b)=>["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 ck("whole source identity",equalPin(H.textPin(p.source),p.sourcePin));
 ck("whole driver identity",equalPin(H.textPin(p.driver),p.driverPin));
 ck("actual namespace distinct from file module",p.source.includes("namespace "+p.namespace+"\n")&&p.source.includes("end "+p.namespace));
 ck("one unchanged exact project import",p.source.split("\n").filter(l=>l.startsWith("import ")).join("\n")==="import P196.CarrySwitchCofinalMaximal");
 ck("five whole declarations",p.declarations.length===5);
 ck("three public types",p.publicTypes.length===3);
 ck("two private helpers",p.declarations.filter(d=>d.visibility==="private").length===2);
 ck("no placeholder or new axiom command",!/^\s*(?:axiom|constant)\s|\b(?:sorry|admit|native_decide)\b/m.test(p.source.replace(/\/-[\s\S]*?-\//g,"")));
 for(const d of p.declarations){
  ck("whole extent "+d.name,p.source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  ck("whole declaration hash "+d.name,equalPin(H.textPin(d.full_declaration),d.declaration_identity));
  ck("whole header hash "+d.name,equalPin(H.textPin(d.full_header),d.header_identity));
 }
 for(const t of p.publicTypes){
  ck("complete literal type example "+t.declaration,p.driver.includes(t.example));
  ck("source/full type correspondence "+t.declaration,p.declarations.some(d=>d.qualified_name===t.declaration&&d.full_type===t.full_type&&d.full_header===t.full_header));
 }
 const audits=p.source.split("\n").filter(l=>l.startsWith("#print axioms ")).map(l=>p.namespace+"."+l.slice(14));
 ck("all three ordered source audits",JSON.stringify(audits)===JSON.stringify(p.publicTypes.map(t=>t.declaration)));
 ck("all three ordered driver audits",JSON.stringify(p.driver.split("\n").filter(l=>l.startsWith("#print axioms ")).map(l=>l.slice(14)))===JSON.stringify(audits));
 ck("two whole original providers",p.dependencies.length===2);
 for(const d of p.dependencies)ck("qualified source bytes "+d.module,equalPin(H.textPin(d.source_text),d.source));
 ck("six complete defining contracts",p.contracts.length===6);
 for(const c of p.contracts){const d=p.dependencies.find(d=>d.module===c.module);ck("complete defining extent "+c.qualified_name,!!d&&d.source_text.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);}
 return{schema:"P196_MAXIMAL_CATALOGUE_STATIC_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,native_status:"UNINVOKED",source_execution:0,provider_execution:0};
}