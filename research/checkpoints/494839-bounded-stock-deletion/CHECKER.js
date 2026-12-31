function checkBoundedStock(input,H) {
 const checks=[],summary=x=>typeof x==="string"&&x.length>160?{text_identity:H.textPin(x)}:x;
 const eq=(name,actual,expected=true)=>checks.push({name,pass:H.equal(actual,expected),actual:summary(actual),expected:summary(expected)});
 const s=input.source,d=input.driver,dec=input.declarations,pub=input.public_types,aud=input.audits,dep=input.dependencies,iv=input.inverse;
 eq("source identity",H.textPin(s),input.source_pin);eq("driver identity",H.textPin(d),input.driver_pin);
 eq("13 declarations",dec.length,13);eq("two private helpers",dec.filter(r=>r.visibility==="private").map(r=>r.name),["window_split","window_constant"]);
 eq("11 public declarations",pub.length,11);eq("six source audits",aud.length,6);
 eq("one exact parent import",s.split("\n").filter(x=>x.startsWith("import ")),["import P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement"]);
 eq("driver imports only subject",d.split("\n").filter(x=>x.startsWith("import ")),["import P196.OriginalArithmeticGuard.BoundedStockDeletion"]);
 const opts=["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"];
 eq("source options",s.split("\n").filter(x=>x.startsWith("set_option ")),opts);eq("driver options",d.split("\n").filter(x=>x.startsWith("set_option ")),opts);
 eq("noncomputable driver scope",d.includes("noncomputable section\n"));
 eq("no proof bypass",/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(s+"\n"+d),false);
 for(const r of dec){
  eq(r.name+" exact extent",s.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
  eq(r.name+" whole identity",H.textPin(r.full_declaration),r.declaration_identity);
  eq(r.name+" header identity",H.textPin(r.full_header),r.header_identity);
  eq(r.name+" header is complete",r.full_declaration.slice(0,r.full_declaration.indexOf(":=")).trimEnd(),r.full_header);
 }
 for(const r of pub){
  const x=dec.find(q=>q.name===r.name);eq(r.name+" public",x.visibility,"public");eq(r.name+" public header",r.full_header,x.full_header);eq(r.name+" public type",r.full_type,x.full_type);
  const example="example : "+r.full_type+" :=\n  @"+r.qualified_name;
  eq(r.name+" full driver example count",d.split(example).length-1,1);
 }
 eq("all driver examples",(d.match(/^example\b/gm)||[]).length,11);
 eq("source literal audit order",[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),aud.map(r=>r.literal_label));
 eq("driver full audit order",[...d.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),aud.map(r=>r.qualified_name));
 eq("all audit labels public",aud.every(r=>pub.some(p=>p.qualified_name===r.qualified_name)));
 eq("inverse exact before",H.textPin(iv.before_text),iv.before);eq("inverse exact after",H.textPin(iv.after_text),iv.after);
 eq("inverse before saved partial",iv.before_text,input.partial);eq("inverse after current",iv.after_text,s);
 eq("parent remains literal",iv.parent_unchanged,{git_blob:input.parent_source_pin.git_blob});eq("parent full source pin",H.textPin(input.parent_source),input.parent_source_pin);
 let f=iv.before_text;
 for(const [j,r] of iv.operations.entries()){
  eq("forward span "+j,f.slice(r.before_start_utf16,r.before_start_utf16+r.before.length),r.before);
  f=f.slice(0,r.before_start_utf16)+r.after+f.slice(r.before_start_utf16+r.before.length);
 }
 eq("whole forward",f,s);let rev=s;
 for(let j=iv.operations.length-1;j>=0;j--){const r=iv.operations[j];eq("reverse span "+j,rev.slice(r.after_start_utf16,r.after_start_utf16+r.after.length),r.after);rev=rev.slice(0,r.after_start_utf16)+r.before+rev.slice(r.after_start_utf16+r.after.length);}
 eq("whole reverse",rev,input.partial);
 eq("33 complete direct contracts",input.contracts.contracts.length,33);
 for(const r of input.contracts.contracts){
  eq(r.qualified_name+" contract header",H.textPin(r.full_header),r.header_identity);
  eq(r.qualified_name+" contract body",H.textPin(r.full_declaration),r.declaration_identity);
  const ref=r.inherited_contract_reference;let original;
  if(ref.path&&ref.pin.git_blob===input.parent_contract_pin.git_blob)original=input.parent_contracts.contracts[ref.path[1]];
  else if(ref.path&&ref.pin.git_blob===input.parent_api_pin.git_blob)original=input.parent_api.declarations[ref.path[1]];
  else {const raw=input.extra_provider_sources[r.source.git_blob];eq(r.qualified_name+" exact provider slice",raw.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);}
  if(original){eq(r.qualified_name+" inherited header",r.full_header,original.full_header);eq(r.qualified_name+" inherited body",r.full_declaration,original.full_declaration);}
  const p=dep.inherited_current_rows[r.current_dependency_row.path[1]];
  eq(r.qualified_name+" exact provider module",p.module,r.module);eq(r.qualified_name+" current status",p.current_status,r.current_status);
 }
 eq("SDK count",input.sdk.contracts.length,8);
 for(const r of input.sdk.contracts){
  const raw=input.sdk_source_texts[r.official_url];
  eq(r.qualified_name+" official source identity",H.textPin(raw),r.official_file_content_identity);
  eq(r.qualified_name+" official complete extent",raw.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
  eq(r.qualified_name+" header hash",H.textPin(r.full_header),r.header_identity);eq(r.qualified_name+" body hash",H.textPin(r.full_declaration),r.declaration_identity);
  eq(r.qualified_name+" tag",r.tag,"v4.19.0");eq(r.qualified_name+" no false repository locator",r.identity_is_repository_publication,false);
 }
 const pin=x=>Object.fromEntries(["git_blob","bytes","sha256"].map(k=>[k,x[k]]));
 for(const r of dep.inherited_current_rows){
  if(r.current_status==="ACTUAL_QUALIFIED_PROVIDER"){
   const ar=r.authority_reference,base=ar.pin.git_blob===input.adoption_pin.git_blob?input.adoption:input.cache;
   const original=ar.path.reduce((o,k)=>o[k],base);
   eq(r.module+" actual source",pin(r.source),pin(original.source));eq(r.module+" actual object",pin(r.object),pin(original.object));eq(r.module+" old scope retained",r.original_scope_preserved);
  } else {eq(r.module+" pending object",r.object,null);eq(r.module+" no native claim",r.native_or_type_acceptance,false);}
 }
 eq("19 actual suppliers",dep.inherited_current_rows.filter(r=>r.current_status==="ACTUAL_QUALIFIED_PROVIDER").length,19);
 eq("three pending suppliers",dep.inherited_current_rows.filter(r=>r.current_status==="SOURCE_ONLY_PENDING_NATIVE_GUARD19").map(r=>r.module),["P196.OriginalArithmeticGuard.OriginalScalarInterior","P196.OriginalArithmeticGuard.AllLabelStockPump","P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement"]);
 eq("23 module closure",dep.topological_order.length,23);eq("unchanged parent order",dep.topological_order.slice(0,-1),input.parent_closure.order);
 eq("own source outside cohort",dep.subject.status,"OWN_SOURCE_ONLY_UNCOMPILED_OUTSIDE_GUARD19");
 eq("own exact source",dep.subject.source,input.source_pin);eq("one new direct dependency",dep.subject.imports,["P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement"]);
 eq("parent peer same source",input.parent_peer.source,input.parent_source_pin);eq("parent peer native pending",input.parent_peer.native_status,"UNINVOKED");
 const named=name=>dec.find(x=>x.name===name).full_declaration;
 eq("period selection reused once",(named("actual_bounded_stock_deletion").match(/actual_constant_cut_period/g)||[]).length,1);
 eq("multiple loop reused",named("actual_bounded_stock_deletion").includes("exact hloops (removalCopies R b p)"));
 eq("full interval-state endpoint reused",named("actual_bounded_stock_deletion").includes("actual_constant_interval_state L q ha (a + b) (removedPairs R b p)"));
 eq("zero-copy semantics reused",named("actual_bounded_stock_deletion").includes("(a + b) (removedPairs R b p) digit 0 hremoved"));
 eq("window split from public zero endpoint",named("window_split").includes("(cutInput_zero 0 (2 * (x + y))"));
 eq("constant window from public reconstruction",named("window_constant").includes("(replacementInput_one digit (2 * n)"));
 eq("no private provider name",/_private\.|foldPrefix_window_split|inputWindow_split/.test(s),false);
 eq("exact quotient definition",named("removalCopies"),"def removalCopies (R b p : Nat) : Nat := (R - (b + 2)) / p");
 eq("bounded residual lower statement",named("actual_bounded_stock_deletion").includes("2 ≤ residualStock R b p"));
 eq("bounded residual upper statement",named("actual_bounded_stock_deletion").includes("residualStock R b p ≤ N + 1"));
 eq("literal full exterior",named("shortened_input_caps").includes("(inputWindow q (a + R) (L / 2 - (a + R)))"));
 eq("full width twice pair deletion",named("shortened_width_drop").includes("width (shortenedInput digit L q a R b p) + 2 * removedPairs R b p = L"));
 eq("no whole-stock extinction claim",named("actual_bounded_stock_deletion").includes("0 < removedPairs R b p"));
 return {schema:"P196_BOUNDED_STOCK_DELETION_STATIC_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass).length,checks,source_invocations:0,provider_invocations:0,native_correctness_claim:false};
}