function verify(I,H,A){
 const checks=[];const c=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
 for(const[k,v]of Object.entries(I.objects)){c("identity:"+k,JSON.stringify(H.ident(v.body))===JSON.stringify(v.identity));}
 const core=I.objects.core.body,actual=I.objects.actual.body;
 const ds=I.API.public;
 for(const d of ds){
  const owner=d.owner.git_blob===I.objects.core.identity.git_blob?core:actual;
  const exact=A.apiDecl(owner,d.name,d.owner);
  c("literal declaration:"+d.name,exact.declaration===d.declaration);
  c("full public example:"+d.name,I.objects.publicAudit.body.includes(A.publicExample(d)));
  c("full audit query:"+d.name,I.objects.fullAudit.body.includes("#print axioms "+d.qualified));
  c("ordered binders:"+d.name,JSON.stringify(exact.args)===JSON.stringify(d.args));
 }
 for(const d of I.API.additional_imported){
  c("literal provider declaration:"+d.name,A.apiDecl(I.objects.provider.body,d.name,d.owner).declaration===d.declaration);
  c("full provider example:"+d.name,I.objects.importedAudit.body.includes(A.publicExample(d)));
 }
 c("same canonical owner",A.apiDecl(I.objects.canonical.body,"canonical_unique",I.objects.canonical.identity).declaration===I.API.canonical_unique.declaration);
 const oldAt=A.apiDecl(I.objects.parentActual.body,"TenBoundaryPhaseAt");
 const oldActual=A.apiDecl(I.objects.parentActual.body,"ActualTenBoundaryHistory");
 const newAt=A.apiDecl(actual,"TenAcceptedPrefixAt");
 const newActual=A.apiDecl(actual,"ActualTenAcceptedPrefixHistory");
 c("complete old At body retained",newAt.body.includes(oldAt.body));
 c("complete old Actual body retained",newActual.body.includes(oldActual.body));
 c("old At first conjunct",newAt.body.startsWith("TenBoundaryPhaseAt t W P w d p g ∧"));
 c("old Actual first conjunct",newActual.body.startsWith("ActualTenBoundaryHistory t P d p g ∧"));
 c("prefix inside existing a existential",newAt.body.endsWith("∧ 8 ≤ L ∧ wordPrefix (columnSum a L) 4 = [10,18,9,12]"));
 c("same w enrichment",newActual.body.endsWith("∧ (columnSum w W 3 = 10 → TenAcceptedPrefixAt t W P w d p g)"));
 c("original nine literal",A.apiDecl(actual,"retain_same_accepted_prefix").binders===A.apiDecl(I.objects.parentActual.body,"retain_same_ten_boundary").binders);
 c("one old caller",actual.split("have parent := retain_same_ten_boundary").length===2);
 c("one canonical uniqueness",core.split("PalindromeBridge.canonical_unique he ha").length===2);
 c("original two canonical times",core.includes("Canonical (orbit 196 t) r M")&&core.includes("Canonical (orbit 196 (t - 1)) a L"));
 c("same-a digit reflection",core.includes("same.2 (K - 1 - i)")&&core.includes("a (L - 1 - i)"));
 c("explicit time reduction",actual.includes("have previousTime : (t - 8) - 1 = t - 9 := by omega"));
 c("room from existing join",actual.includes("have lowerA : 7 ≤ L := joined.1")&&actual.includes("have widthAM : L + 1 = M := ports.2.2.2.1"));
 c("no new original hypothesis",I.API.unchanged_original_nine===A.apiDecl(actual,"retain_same_accepted_prefix").binders);
 c("selected identifiers",!A.scanLean(core).match(/\b(?:have\s+prefix\s*:|\(prefix\s*:)/));
 c("public count",ds.length===6&&ds.reduce((n,d)=>n+d.arity,0)===42);
 c("imported count",I.API.additional_imported.length===4&&I.API.additional_imported.reduce((n,d)=>n+d.arity,0)===31);
 c("full examples",Array.from(I.objects.fullAudit.body.matchAll(/^example\b/gm)).length===182);
 c("full queries",Array.from(I.objects.fullAudit.body.matchAll(/^#print axioms\b/gm)).length===182);
 c("full hoisted reconstruction",A.combine([I.objects.parentFull.body,I.objects.publicAudit.body,I.objects.importedAudit.body])===I.objects.fullAudit.body);
 const originalRow=/private def aWord[\s\S]*?\(\(?(\[[\s\S]*?\]) : List Nat\)/.exec(I.objects.fixture.body);
 const selectedRow=/\(fun i => \((\[[\s\S]*?\]) : List Nat\)/.exec(A.apiDecl(core,"displayed_kfive_control_not_actual").binders);
 c("both literal row parsers",!!originalRow&&!!selectedRow);
 const read=x=>x.match(/\d+/g).map(Number);
 const oldRow=originalRow?read(originalRow[1]):[],newRow=selectedRow?read(selectedRow[1]):[];
 c("fixed width56",oldRow.length===56&&newRow.length===56);
 for(let i=0;i<56;i++)c("same fixed coefficient:"+i,oldRow[i]===newRow[i]);
 let s=I.objects.supersededCore.body;
 for(const x of I.inverse.reserved_token_correction.spans){c("forward source span unique:"+x.before,s.split(x.before).length===2);s=s.replace(x.before,x.after);}
 c("selected source forward",s===core);
 for(const x of [...I.inverse.reserved_token_correction.spans].reverse())s=s.replace(x.after,x.before);
 c("source inverse",s===I.objects.supersededCore.body);
 for(const x of I.inverse.audit_corrections){
  const old=Object.values(I.objects).find(v=>v.identity.git_blob===x.original.git_blob);
  const nu=Object.values(I.objects).find(v=>v.identity.git_blob===x.selected.git_blob);
  let b=old.body;for(const span of x.spans)b=b.replace(span.before,span.after);
  c("audit forward:"+x.selected.git_blob,b===nu.body);
  for(const span of [...x.spans].reverse())b=b.replace(span.after,span.before);
  c("audit inverse:"+x.original.git_blob,b===old.body);
 }
 c("historical three-gate only",I.API.provider_authority.classification==="HISTORICAL_RESEARCH_THREE_GATES_RESTORE_ONLY"&&!I.API.provider_authority.new_four_gate_claim&&!I.API.provider_authority.canonical_adoption_claim);
 c("no new execution",I.API.status==="SOURCE_ONLY_UNCOMPILED"&&I.API.provider_authority.new_provider_actions===0);
 return {schema:"p196.same-actual-ten-accepted-prefix.checks.v1",status:checks.every(x=>x.pass)?"PASS_DATA_SOURCE_ONLY":"FAIL_DATA",passed:checks.filter(x=>x.pass).length,total:checks.length,checks};
}