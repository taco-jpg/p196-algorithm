function checkOriginalPredecessor(I,H) {
 const checks=[], eq=(name,a,b)=>checks.push({name,pass:JSON.stringify(a)===JSON.stringify(b)}), yes=(name,p)=>checks.push({name,pass:!!p});
 const pin=(name,raw,p)=>{const got=H.textPin(raw);for(const k of ["git_blob","bytes","sha256"])eq(name+"."+k,got[k],p[k]);};
 pin("source",I.source,I.api.subject.source); pin("driver",I.driver,I.api.subject.driver);
 eq("module",I.api.subject.module,"P196.CarrySwitchOriginalPredecessor");
 eq("namespace",I.api.subject.namespace,"N152CarrySeparation.CarrySwitchOriginalPredecessor");
 eq("source-status",I.api.status,"SOURCE_ONLY_NOT_COMPILED");
 eq("subject-object",I.api.subject.source_object,null);
 eq("own-count",I.api.own_declarations.length,7);
 const pubs=I.api.own_declarations.filter(x=>x.visibility==="public");
 eq("public-count",pubs.length,5);
 eq("private-count",I.api.own_declarations.filter(x=>x.visibility==="private").length,2);
 const ns=I.api.subject.namespace;
 for(const d of I.api.own_declarations) {
  eq(d.name+".literal-span",I.source.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
  yes(d.name+".complete-header",d.full_declaration.startsWith(d.full_header));
  pin(d.name+".header",d.full_header,d.header_identity);
  pin(d.name+".declaration",d.full_declaration,d.declaration_identity);
  eq(d.name+".qualified",d.qualified_name,ns+"."+d.name);
  eq(d.name+".type",d.full_type,d.binders?"∀ "+d.binders+",\n  "+d.return_type:d.return_type);
 }
 eq("public-order",I.api.public_type_order,pubs.map(x=>x.qualified_name));
 eq("driver-example-count",(I.driver.match(/^example /gm)||[]).length,5);
 for(const d of pubs) {
  const body="example "+d.binders+" :\n    "+d.return_type+" :=\n  "+d.qualified_name+(d.explicit_arguments.length?" "+d.explicit_arguments.join(" "):"");
  yes(d.name+".complete-imported-type",I.driver.includes(body));
 }
 const sa=[...I.source.matchAll(/^#print axioms (.*)$/gm)].map(m=>ns+"."+m[1]);
 const da=[...I.driver.matchAll(/^#print axioms (.*)$/gm)].map(m=>m[1]);
 eq("source-audit-order",sa,I.api.ordered_audits);eq("driver-audit-order",da,sa);eq("audit-count",sa.length,4);
 yes("child-namespace",I.driver.includes("namespace "+ns+".ImportedTypeAudit\n"));
 yes("noncomputable-driver",I.driver.includes("noncomputable section\n"));
 eq("source-imports",[...I.source.matchAll(/^import (.*)$/gm)].map(m=>m[1]),["P196.CarrySwitchMaximalRuns"]);
 yes("no-unchecked-source-term",!(/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(I.source)));
 const cs=I.api.full_defining_contracts.contracts;
 eq("direct-contract-count",cs.length,32);
 const providers=new Map(I.closure.providers.map(r=>[r.module,r]));
 const seen=new Set(["Std"]);
 eq("provider-count",I.closure.providers.length,22);
 eq("closure-total",I.closure.counts.project_modules,23);
 eq("external-scope-count",I.closure.providers.filter(r=>r.kind==="ROOT361_ORIGINAL_NAMED_AUDITS").length,21);
 for(const r of I.closure.providers) {
  eq(r.module+".literal-authority-row",r,I.descriptor.rows.find(x=>x.module===r.module));
  for(const imp of r.imports)yes(r.module+".prior-import."+imp,seen.has(imp));
  seen.add(r.module);
  yes(r.module+".source-full-pin",/^[0-9a-f]{40}$/.test(r.source.git_blob)&&/^[0-9a-f]{64}$/.test(r.source.sha256)&&r.source.bytes>0);
  yes(r.module+".object-full-pin",/^[0-9a-f]{40}$/.test(r.object.git_blob)&&/^[0-9a-f]{64}$/.test(r.object.sha256)&&r.object.bytes>0);
  yes(r.module+".qualification-locator",!!r.qualification_locator);
  if(r.kind==="ROOT361_ORIGINAL_NAMED_AUDITS")eq(r.module+".new-type-credit",r.new_source_or_type_credit,{new_source_compilations:0,new_provider_compilations:0,new_imported_type_audits:0,new_full_public_type_audits:0});
 }
 for(const c of cs) {
  const raw=I.providerTexts[c.module],r=providers.get(c.module);
  yes(c.qualified_name+".provider",!!r);
  eq(c.qualified_name+".source-authority",c.source.git_blob,r.source.git_blob);
  eq(c.qualified_name+".literal-definition",raw.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
  pin(c.qualified_name+".header",c.full_header,c.header_identity);
  pin(c.qualified_name+".definition",c.full_declaration,c.declaration_identity);
 }
 const copies=I.api.full_defining_contracts.private_copy_supplier.contracts;
 eq("literal-copy-count",copies.length,2);
 for(const c of copies) {
  eq(c.name+".qualified-private-copy",I.api.own_declarations.find(d=>d.name===c.name).full_declaration,c.full_declaration);
  eq(c.name+".copy-source-pin",c.source.git_blob,"7a970561d4f44635c1f3d91defb3c8a881d080f3");
 }
 eq("inverse-file-count",I.inverse.files.length,2);
 const fileRaws=[I.source,I.driver];
 I.inverse.files.forEach((f,i)=>{eq("inverse-"+i+".before",f.before,"");eq("inverse-"+i+".after",f.after,fileRaws[i]);pin("inverse-"+i,f.after,f.after_identity);});
 const joint=I.api.own_declarations.find(d=>d.name==="JointActualProfiles").full_declaration;
 yes("joint-original-source-control",joint.includes("ActualControl q L threshold sourcePattern sourceCenter K n"));
 yes("joint-original-target-control",joint.includes("ActualControl q L threshold targetPattern targetCenter K (n+1)"));
 yes("joint-same-source-lengths",joint.includes("actualLengths q L sourcePattern.length n i"));
 yes("joint-same-target-lengths",joint.includes("actualLengths q L targetPattern.length (n+1) i"));
 yes("predecessor-time-shift-reserve",I.source.includes("let H := max (K+1) (threshold+13)"));
 yes("original-bound-not-premised",I.source.includes("eventual_original_reduced_runs q L B threshold ha hLow n hR.1"));
 yes("joint-extraction-reuses-label",I.source.includes("live_label_pattern 19 D R labels hDown hLive"));
 yes("joint-extraction-reuses-coordinate",I.source.includes("live_vector_profile sourcePattern.length U"));
 const witness=I.api.own_declarations.find(d=>d.name==="joint_actual_profiles_witness").full_header;
 yes("witness-exact-row-step",witness.includes("rows q L (n+1)=FoldedDecimal.nextColumns (rows q L n) (fullWidth q L n)"));
 yes("witness-exact-width-step",witness.includes("fullWidth q L (n+1)=FoldedDecimal.nextWidth (rows q L n) (fullWidth q L n)"));
 yes("witness-original-source-admissible",witness.includes("FoldedDecimal.Admissible (fullWidth q L n) (rows q L n)"));
 yes("witness-original-target-admissible",witness.includes("FoldedDecimal.Admissible (fullWidth q L (n+1)) (rows q L (n+1))"));
 yes("scope-no-rank-result",!pubs.some(d=>/infiniteRank|rank_nonincrease|periodic|successorMap/.test(d.full_header)));
 eq("execution-status",I.api.actual_execution,{source:false,driver:false,providers:false});
 return {schema:"STATIC_TEXT_AND_IDENTITY_CHECKS_V1",checks:checks.length,failures:checks.filter(x=>!x.pass),passed:checks.filter(x=>x.pass).length,all:checks,scope:"Text/metadata equality only; no Lean, provider, certificate, original endpoint, or native execution."};
}