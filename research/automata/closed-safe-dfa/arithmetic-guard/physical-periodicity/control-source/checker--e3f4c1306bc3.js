function checkOriginalPeriodicFamily(input,H){
 const checks=[],check=(name,ok)=>checks.push({name,pass:!!ok});
 const {source,initial,driver,declarations,public_types,contracts,closure,copies,revision,addition,authority,supplier_texts,inherited_contracts,rank_receipt,rank_adoption,current_adoption}=input;
 check("source identity",H.equal(H.textPin(source),authority.own_source));
 check("driver identity",H.equal(H.textPin(driver),authority.own_driver));
 check("eleven declarations",declarations.length===11);
 check("nine public types",public_types.length===9);
 check("two private helpers",declarations.filter(x=>x.visibility==="private").length===2);
 const expectedAudits=["greatest_actual_predecessor","greatest_actual_family","original_periodic_profile_family"].map(x=>"N152CarrySeparation.CarrySwitchOriginalPeriodicFamily."+x);
 const audits=source.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>"N152CarrySeparation.CarrySwitchOriginalPeriodicFamily."+x.slice(14));
 const driverAudits=driver.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14));
 check("three ordered source audits",JSON.stringify(audits)===JSON.stringify(expectedAudits));
 check("same ordered driver audits",JSON.stringify(driverAudits)===JSON.stringify(expectedAudits));
 check("no proof admission token",!(/\b(?:sorry|admit|native_decide)\b|^\s*axiom\s/m.test(source)));
 check("driver noncomputable",driver.includes("noncomputable section"));
 check("driver child namespace",driver.includes("namespace N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.ImportedPublicTypes"));
 check("nine complete examples",(driver.match(/^example\b/gm)||[]).length===9);
 for(const d of declarations){
   check(d.name+" source slice",source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
   check(d.name+" full header",d.full_declaration.startsWith(d.full_header));
   check(d.name+" header hash",H.equal(H.textPin(d.full_header),d.header_identity));
   check(d.name+" whole declaration hash",H.equal(H.textPin(d.full_declaration),d.declaration_identity));
   check(d.name+" actual file module",d.module==="P196.CarrySwitchOriginalPeriodicFamily");
 }
 for(const d of public_types){
   check(d.name+" complete imported example",driver.includes(d.imported_example));
   check(d.name+" example hash",H.equal(H.textPin(d.imported_example),d.imported_example_identity));
   check(d.name+" source-owner pin",H.equal(d.source,authority.own_source));
   check(d.name+" explicit target",d.imported_example.includes(":=\n  "+d.qualified_name));
 }
 let f=initial;
 for(const [i,op] of revision.operations.entries()){
   check("revision "+i+" before",f.slice(op.offset,op.offset+op.before.length)===op.before);
   f=f.slice(0,op.offset)+op.after+f.slice(op.offset+op.before.length);
 }
 check("revision whole forward",f===source);
 let b=source;
 for(const [i,op] of revision.operations.slice().reverse().entries()){
   check("revision "+i+" reverse",b.slice(op.offset,op.offset+op.after.length)===op.after);
   b=b.slice(0,op.offset)+op.before+b.slice(op.offset+op.after.length);
 }
 check("revision whole reverse",b===initial);
 check("two local indexing sites",revision.operations.length===2);
 for(const d of declarations)check(d.name+" initial same full header",initial.includes(d.full_header));
 for(const e of addition.entries){
   check(e.module+" addition empty before",e.before==="");
   check(e.module+" addition after hash",H.equal(H.textPin(e.after),e.after_identity));
   check(e.module+" addition full source",e.after===(e.module==="P196.CarrySwitchOriginalPeriodicFamily"?source:driver));
 }
 for(const c of copies){
   const d=declarations.find(x=>x.name===c.name);
   check(c.name+" literal accepted private copy",d.full_declaration===c.full_literal_copy);
   check(c.name+" no private-name import",c.compiler_private_reference===false);
   check(c.name+" no new geometry credit",c.new_mathematics_credit===false);
 }
 check("forty-three complete defining contracts",contracts.length===43);
 for(const c of contracts){
   const owner=closure.find(x=>x.module===c.module);
   check(c.qualified_name+" exact source owner",!!owner&&H.equal(owner.source,c.source));
   check(c.qualified_name+" header hash",H.equal(H.textPin(c.full_header),c.header_identity));
   check(c.qualified_name+" complete declaration hash",H.equal(H.textPin(c.full_declaration),c.declaration_identity));
   const raw=supplier_texts[c.module];
   if(raw!==undefined)check(c.qualified_name+" whole supplier slice",raw.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
   else {
    const old=inherited_contracts.find(x=>x.qualified_name===c.qualified_name);
    check(c.qualified_name+" closed inherited contract",!!old&&old.full_header===c.full_header&&old.full_declaration===c.full_declaration&&H.equal(old.source,c.source));
   }
 }
 check("thirty-five project modules",closure.length===35);
 check("thirty-three actual provider identities",closure.filter(x=>x.object).length===33);
 check("only Catalogue and own pending",JSON.stringify(closure.filter(x=>!x.object).map(x=>x.module).sort())===JSON.stringify(["P196.CarrySwitchMaximalCatalogue","P196.CarrySwitchOriginalPeriodicFamily"].sort()));
 const names=new Set(),seen=new Set();let edges=0;
 for(const row of closure){
  check(row.module+" unique module",!names.has(row.module));names.add(row.module);
  for(const dep of row.imports){if(["Std","Lean"].includes(dep))continue;edges++;check(row.module+" prior dependency "+dep,seen.has(dep));}
  check(row.module+" immutable whole source reference",H.equal(row.whole_source_reference,row.source));
  seen.add(row.module);
 }
 check("forty-six project import edges",edges===46);
 for(const m of ["P196.CarrySwitchOriginalPredecessor","P196.OriginalArithmeticGuard.FinitePredecessorCoverage"]){
  const r=current_adoption.accepted.find(x=>x.module===m),node=closure.find(x=>x.module===m);
  check(m+" current actual source",!!r&&H.equal(r.source,node.source));
  check(m+" current actual object",!!r&&H.equal(r.object,node.object));
  check(m+" current full-type admission",!!r&&r.status==="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS");
 }
 const rn=closure.find(x=>x.module==="P196.CarrySwitchGlobalRankTransport"),rt=rank_adoption.targets[0];
 check("rank transport receipt full PASS",rank_receipt.status==="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS");
 check("rank transport exact source",H.equal(rank_receipt.source,rn.source)&&H.equal(rt.source,rn.source));
 check("rank transport exact object",H.equal(rank_receipt.object,rn.object)&&H.equal(rt.object,rn.object));
 for(const k of ["compile","official_checker","imported_axiom_audit"])check("rank transport "+k+" exit zero",rank_receipt.stages[k].exit_code===0);
 check("rank transport one actual source entry",rank_receipt.invocations===1);
 check("rank transport named scopes only",rank_receipt.verification_scope==="PUBLIC_THEOREM_AUDITS"&&rank_receipt.imported_api_type_checks.names.length===0);
 check("rank transport history retained",authority.global_rank_transport.historical_zero_entry_preserved===true&&authority.global_rank_transport.original_zero_entry_run===53017692821);
 const markers=[
 "actual_profile_joint_predecessor q L B threshold ha hLow",
 "target.1 source.1 target.2 source.2",
 "hTarget.1 hGlobal hSource (hRank source target hEdge)",
 "exact_maximal_profile_catalogue controls",
 "labelPatterns 19 (78*(6*B+5)+1)",
 "labelPatterns 19 1",
 "all.filter (fun c => decide (GreatestActual q L threshold c))",
 "have hIndex : ∀ xs : List Candidate,",
 "greatest_actual_family q L B threshold ha hLow",
 "hPhysical source (points j) hEdge",
 "points F hInjective hCover",
 "have hki : k = i := hRestricted k i (hk.trans hj.symm)",
 "eventual_original_global_rank_profile q L B threshold ha hLow"
 ];
 for(const s of markers)check("exact composition "+s,source.includes(s));
 check("physical identification explicit",source.includes("(hPhysical : ∀ a b, ActualEdge q L threshold a b → F a = b)"));
 check("rank nonincrease explicit",source.includes("(hRank : ∀ a b, ActualEdge q L threshold a b → rank b ≤ rank a)"));
 check("actual low-switch premise literal",source.includes("(transitionSupport (halfWidth q L t) (low q L t)).length ≤ B"));
 check("exact jointly cofinal edge",source.includes("JointActualProfiles q L threshold a.1.1 a.1.2 b.1.1 b.1.2 a.2 b.2"));
 check("no execution claimed",Object.values(authority.execution).every(v=>v===0));
 return {schema:"P196_ORIGINAL_PERIODIC_FAMILY_STATIC_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,execution:{source:0,driver:0,provider:0,native:0,endpoint:0,ref:0}};
}