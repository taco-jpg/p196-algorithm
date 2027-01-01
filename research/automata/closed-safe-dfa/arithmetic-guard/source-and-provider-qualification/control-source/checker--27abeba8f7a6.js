function checkCatalogueRepair(beforeApi,afterApi,inverse,batch,stdout,H) {
 const checks=[],check=(name,ok)=>checks.push({name,pass:!!ok});
 const before=beforeApi.subject.source_text,after=afterApi.subject.source_text,op=inverse.operations[0];
 check("exact old source",H.equal(H.textPin(before),beforeApi.subject.source));
 check("exact fresh source",H.equal(H.textPin(after),afterApi.subject.source));
 check("exact whole inverse before",inverse.before_source===before&&H.equal(inverse.before,beforeApi.subject.source));
 check("exact whole inverse after",inverse.after_source===after&&H.equal(inverse.after,afterApi.subject.source));
 check("one measured region",inverse.operations.length===1);
 check("exact before region",before.slice(op.offset,op.offset+op.before.length)===op.before);
 check("whole forward inverse",before.slice(0,op.offset)+op.after+before.slice(op.offset+op.before.length)===after);
 check("whole reverse inverse",after.slice(0,op.offset)+op.before+after.slice(op.offset+op.after.length)===before);
 check("five declarations",afterApi.own_declarations.length===5);
 for(const [i,d] of afterApi.own_declarations.entries()) {
  const old=beforeApi.own_declarations[i];
  check(d.name+" complete header retained",d.full_header===old.full_header);
  check(d.name+" literal slice",after.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  check(d.name+" header hash",H.equal(H.textPin(d.full_header),d.header_identity));
  check(d.name+" declaration hash",H.equal(H.textPin(d.full_declaration),d.declaration_identity));
  check(d.name+" current owner",H.equal(d.source,afterApi.subject.source));
  if(d.name!=="mem_masks")check(d.name+" entire body unchanged",d.full_declaration===old.full_declaration);
 }
 check("three exact complete public types",JSON.stringify(afterApi.public_types)===JSON.stringify(beforeApi.public_types)&&afterApi.public_types.length===3);
 check("literal complete imported driver",JSON.stringify(afterApi.driver)===JSON.stringify(beforeApi.driver));
 check("driver own identity",H.equal(H.textPin(afterApi.driver.source_text),afterApi.driver.source));
 check("three driver examples",(afterApi.driver.source_text.match(/^example\b/gm)||[]).length===3);
 for(const t of afterApi.public_types) {
  check(t.declaration+" complete example retained",afterApi.driver.source_text.includes(t.example));
  check(t.declaration+" matching current source header",afterApi.own_declarations.some(d=>d.qualified_name===t.declaration&&d.full_header===t.full_header));
 }
 check("same ordered audit API",JSON.stringify(afterApi.ordered_audits)===JSON.stringify(beforeApi.ordered_audits));
 const audit=s=>s.split("\n").filter(l=>l.startsWith("#print axioms ")).map(l=>l.slice(14));
 check("three literal source audits",JSON.stringify(audit(before))===JSON.stringify(audit(after))&&audit(after).length===3);
 check("no source admission",!(/\b(?:sorry|admit|native_decide)\b|^\s*axiom\s/m.test(after)));
 check("all expected type annotations",op.after.includes("(Fin.cases (m 0) tail : Fin (d + 1) → Bool)")&&op.after.includes("(Fin.cases false tail : Fin (d + 1) → Bool)")&&op.after.includes("(Fin.cases true tail : Fin (d + 1) → Bool)"));
 check("earlier flatMap annotation retained",after.includes("List (Fin (d + 1) → Bool)))"));
 check("six defining contracts unchanged",JSON.stringify(afterApi.direct_defining_contracts)===JSON.stringify(beforeApi.direct_defining_contracts)&&afterApi.direct_defining_contracts.length===6);
 check("two complete accepted providers unchanged",JSON.stringify(afterApi.complete_source_closure)===JSON.stringify(beforeApi.complete_source_closure)&&afterApi.complete_source_closure.length===2);
 for(const p of afterApi.complete_source_closure) {
  check(p.module+" whole source identity",H.equal(H.textPin(p.source_text),p.source));
  check(p.module+" original object retained",!!p.object);
 }
 const result=batch.results.find(r=>r.module===afterApi.subject.module);
 check("actual Guard21 rejected exact old source",result.status==="REJECTED"&&H.equal(result.source,beforeApi.subject.source));
 check("no original adoptable object",result.original.adoptable_object===false&&result.usable_fresh_object===false);
 check("one original invocation",result.original.original_invocations===1);
 check("exact original failure bytes",H.textPin(stdout).bytes===result.original.stdout.bytes&&H.textPin(stdout).sha256===result.original.stdout.sha256);
 check("complete original three elaboration errors",(stdout.match(/error:/g)||[]).length===3&&stdout.includes("43:11")&&stdout.includes("43:33")&&stdout.includes("42:19"));
 check("whole old rejection with sorryAx",stdout.includes("sorryAx"));
 check("fresh identity not any original cohort source",batch.results.every(r=>r.source.git_blob!==afterApi.subject.source.git_blob));
 check("same imported type names",JSON.stringify(afterApi.driver.ordered_audits)===JSON.stringify(beforeApi.driver.ordered_audits));
 check("original provider scopes unchanged",JSON.stringify(afterApi.qualification_authority)===JSON.stringify(beforeApi.qualification_authority));
 check("zero fresh execution",Object.values(afterApi.execution).every(v=>v===0));
 return {schema:"P196_CATALOGUE_GUARD21_REPAIR_STATIC_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,execution:{source:0,driver:0,provider:0,native:0,original_endpoint:0,ref:0}};
}