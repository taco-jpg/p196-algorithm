function reviewActualCofinalTransfer(x,H) {
  const rows=[];
  const ck=(name,ok)=>rows.push({name,pass:!!ok});
  const same=(a,b)=>H.equal(a,b);
  const ident=(t,p)=>{const z=H.textPin(t);return z.git_blob===p.git_blob&&z.bytes===p.bytes&&z.sha256===p.sha256;};
  const a=x.api,s=x.source,v=x.driver,b=x.inverse.before_full_source_utf8;
  ck("whole source exact pin",ident(s,a.subject.source));
  ck("whole driver exact pin",ident(v,a.public_type_driver.source));
  ck("API embeds same source",a.subject.source_text===s);
  ck("API embeds same driver",a.public_type_driver.source_text===v);
  ck("initial source exact pin",ident(b,x.inverse.before));
  ck("inverse current source exact pin",ident(x.inverse.after_full_source_utf8,x.inverse.after));
  ck("inverse current source is reviewed source",x.inverse.after_full_source_utf8===s);
  ck("exact two direct imports",same([...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]),a.subject.imports));
  ck("no placeholder or native evaluator",!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe)\b/m.test(s));
  ck("source retains explicit implicit policy",s.includes("set_option autoImplicit false"));
  ck("source retains synchronous elaboration",s.includes("set_option Elab.async false"));
  const actualNames=[...s.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
  ck("all twenty-five source declarations catalogued",same(actualNames,a.declarations.map(d=>d.name))&&actualNames.length===25);
  ck("five private helpers",a.declarations.filter(d=>d.private).length===5);
  ck("twenty public declarations",a.declarations.filter(d=>!d.private).length===20);
  for(const d of a.declarations){
    ck("source extent "+d.name,s.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
    ck("literal full header "+d.name,d.full_declaration.startsWith(d.header+" :="));
    ck("header hash "+d.name,ident(d.header,d.header_identity));
    ck("declaration hash "+d.name,ident(d.full_declaration,d.declaration_identity));
    if(!d.private){
      ck("unchanged original public header "+d.name,b.includes(d.header));
      ck("unchanged original public declaration "+d.name,b.includes(d.full_declaration));
    }
  }
  const ty=a.public_type_driver.complete_types, pub=a.declarations.filter(d=>!d.private);
  ck("all public type contracts ordered",same(ty.map(t=>t.name),pub.map(d=>d.qualified_name)));
  ck("twenty driver examples",(v.match(/^example\b/gm)||[]).length===20);
  ck("driver child namespace",v.includes("namespace "+a.subject.module+".PublicTypeAudit"));
  ck("driver noncomputable section",v.includes("noncomputable section"));
  ck("no ambiguous bare Word annotations",!/(?:[:(]|\u2192)\s*Word\b/.test(v));
  for(let i=0;i<ty.length;i++){
    const t=ty[i],d=pub[i];
    ck("driver source header "+d.name,t.source_header===d.header);
    if(t.kind==="def"){
      ck("definition full type rendering "+d.name,v.includes("example : "+t.expected_type+" := "+d.qualified_name));
    }else{
      let expected=d.header.replace(/^theorem\s+\S+/,"example");
      if(t.definitionally_identical_explicit_let_separator)expected=expected.replace("let m := actualLengths q L 8 t ⟨3,by decide⟩\n","let m := actualLengths q L 8 t ⟨3,by decide⟩;\n");
      ck("theorem full type rendering "+d.name,t.expected_header===expected);
      ck("complete theorem driver "+d.name,v.includes(expected+" := by\n  exact "+d.qualified_name));
    }
  }
  const audits=a.public_type_driver.ordered_audits;
  ck("eleven exact source audits",same([...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>a.subject.module+"."+m[1]),audits)&&audits.length===11);
  ck("eleven exact driver audits",same([...v.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),audits));
  ck("type-level let remains complete",ty.find(t=>t.name.endsWith(".actual_seventh_of_match")).source_header.includes("K ≤ m ∧ actualWord q L t = seventhWord m"));
  ck("explicit let driver separator",v.includes("let m := actualLengths q L 8 t ⟨3,by decide⟩;"));
  let f=b;
  for(const [i,e] of x.inverse.operations.entries()){
    ck("stage-local forward region "+i,f.slice(e.before_start_utf16,e.before_start_utf16+e.before.length)===e.before);
    f=f.slice(0,e.before_start_utf16)+e.after+f.slice(e.before_start_utf16+e.before.length);
  }
  ck("whole sequential forward reconstruction",f===s);
  for(const [i,e] of [...x.inverse.operations].reverse().entries()){
    ck("stage-local reverse region "+i,f.slice(e.after_start_utf16,e.after_start_utf16+e.after.length)===e.after);
    f=f.slice(0,e.after_start_utf16)+e.before+f.slice(e.after_start_utf16+e.after.length);
  }
  ck("whole sequential reverse reconstruction",f===b);
  ck("all three substitutions confined to private declarations",x.inverse.operations.every(e=>a.declarations.some(d=>d.private&&d.full_declaration.includes(e.after))));
  ck("original-snapshot offset clarification",same(x.inverseStages.map(z=>z.original_before),[2421,2888,3238]));
  ck("stage-local offset clarification",same(x.inverseStages.map(z=>z.actual_stage_before),[2421,2863,3208]));
  const texts=new Map(),pins=new Map();
  for(const n of x.cap.nodes){texts.set(n.module,n.source_text);pins.set(n.module,n.source);}
  for(const n of x.owner.owners){
    if(texts.has(n.module))ck("shared whole source "+n.module,texts.get(n.module)===n.full_text);
    texts.set(n.module,n.full_text);pins.set(n.module,n.identity);
  }
  texts.set(a.subject.module,s);pins.set(a.subject.module,a.subject.source);
  ck("complete union thirty-nine modules",x.union.nodes.length===39);
  ck("complete graph no missing import",x.union.missing.length===0);
  ck("forty-eight project edges",x.union.edges.filter(e=>e.kind==="project").length===48);
  ck("five SDK edges",x.union.edges.filter(e=>e.kind==="sdk").length===5);
  const universe=new Set(x.union.nodes.map(n=>n.module));
  for(const n of x.union.nodes){
    const text=texts.get(n.module);
    ck("whole source identity "+n.module,typeof text==="string"&&ident(text,n.source));
    ck("whole literal imports "+n.module,same([...text.matchAll(/^import (.+)$/gm)].map(m=>m[1]),n.imports));
    for(const im of n.imports)ck("import graph edge "+n.module+" -> "+im,x.union.edges.some(e=>e.from===n.module&&e.to===im&&e.kind===(universe.has(im)?"project":"sdk")));
  }
  ck("twenty-eight defining excerpts",a.direct_contracts.length===28);
  for(const d of a.direct_contracts){
    const candidates=[...pins].filter(([m,p])=>p.git_blob===d.source.git_blob);
    const owner=d.module || (candidates.length===1?candidates[0][0]:undefined);
    ck("defining owner identity "+d.name,typeof texts.get(owner)==="string"&&ident(texts.get(owner),d.source));
    ck("literal defining excerpt "+d.name,typeof texts.get(owner)==="string"&&texts.get(owner).includes(d.literal));
    ck("no truncated defining excerpt "+d.name,d.literal.trim().length>0);
  }
  const cacheRows=x.cache.restored_rows||[];
  const pending="P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate";
  for(const n of x.cap.nodes.filter(n=>n.module!==pending)){
    const hit=cacheRows.find(r=>r.module===n.module);
    ck("cap-side actual source binding "+n.module,!!hit&&ident(n.source_text,hit.source));
    ck("cap-side actual object identity present "+n.module,!!hit&&!!hit.object?.git_blob&&hit.object.bytes>0);
  }
  ck("sixteen cap-side actual prerequisites",x.cap.nodes.filter(n=>n.module!==pending).length===16);
  const direct=x.dependency.direct_imports.find(d=>d.module==="P196.CarrySwitchMaximalRuns"),receipt=x.maximalReceipt,adopt=x.root361.results.find(r=>r.module===direct.module);
  ck("Root361 exact direct receipt source",same(direct.source,receipt.source));
  ck("Root361 exact direct receipt object",same(direct.object,receipt.object));
  ck("Root361 exact actual adoption source",same(direct.source,adopt.source));
  ck("Root361 exact actual adoption object",same(direct.object,adopt.object));
  ck("Root361 exact receipt identity",same(direct.receipt,x.maximalReceiptPin));
  ck("Root361 exact adoption identity",same(direct.root_adoption,x.root361Pin));
  ck("Root361 actual direct status",receipt.status==="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"&&adopt.status===receipt.status);
  ck("Root361 inherited audit scope not broadened",direct.verification_scope==="PUBLIC_THEOREM_AUDITS"&&receipt.verification_scope===direct.verification_scope);
  ck("Root361 absent imported type audit preserved",direct.public_type_audits.length===0&&receipt.imported_api_type_checks.names.length===0);
  ck("Foundation qualification preserved",x.dependency.exact_import_authority.foundation_qualification.canonical_registry_acceptance_claim===false&&x.dependency.exact_import_authority.foundation_qualification.independent_original_imported_audit_claim===false);
  ck("pending cap source status preserved",x.dependency.direct_imports.find(d=>d.module===pending).status==="DISTINCT_SOURCE_PEER_CLOSED_NATIVE_PENDING");
  ck("outside fixed Guard17",x.dependency.guard17_selection===false);
  ck("no provider or source acquisition execution",Object.values(x.dependency.actions).every(z=>z===0));
  ck("same actual source and widths",s.includes("foldPrefix (fullWidth q L t) (rows q L t)"));
  ck("Admissible actual-step theorem used",s.includes("stepWord_foldPrefix (iterPairs_admissible q L t ha)"));
  ck("same source trajectory at time plus three",s.includes("actualWord q L (t+3) = tenthWord n"));
  ck("positive source stock is n plus one",s.includes("(hentry : actualWord q L t = seventhWord (n+1))"));
  ck("distinct zero input endpoint",s.includes("actualWord q L (t+3) = tenthZero"));
  ck("separate residual-zero and input-zero lengths",s.includes("tenthResidualZeroRuns.length = 8 ∧ tenthInputZeroRuns.length = 7"));
  ck("target reduced-run proof requires positive reserve",s.includes("theorem tenth_positive_encoding (n : Nat) (hn : 0 < n)"));
  ck("exact target center retained",s.includes("centerWord (rows q L (t+3)) (fullWidth q L (t+3)) = [0]"));
  ck("source coordinate exactly three",s.includes("let m := actualLengths q L 8 t ⟨3,by decide⟩"));
  ck("target coordinate exactly four",s.includes("if i.val = 4 then n else 1"));
  ck("source actual-profile premise retained",s.includes("(hsource : Profile (ActualControl q L threshold seventhPattern [])"));
  ck("reserve query K plus two",s.includes("hsource (K+2)"));
  ck("stock subtraction exactly one",s.includes("let n := m-1"));
  ck("time witness unchanged plus three",s.includes("refine ⟨t+3,by omega,?_,?_⟩"));
  ck("actual target threshold preserved from source",s.includes("refine ⟨by have h := hcontrol.1; omega,?_,hcenter⟩"));
  ck("no target maximality in public contracts",!pub.some(d=>/\bMaximalProfile\b/.test(d.header)));
  ck("no DFA acceptance substituted in public contracts",!pub.some(d=>/\.accepts\b/.test(d.header)));
  for(const e of x.map.entries){
    const r=x.readbacks.find(z=>z.path===e.path);
    ck("author full artifact readback "+e.path,!!r&&r.git_blob===e.sha&&r.bytes===e.bytes&&r.sha256===e.sha256);
  }
  ck("eleven author artifacts read back",x.readbacks.length===11&&x.map.entries.length===11);
  ck("SDK cons-ne-nil actual proposition orientation",x.sdk.literal==="theorem cons_ne_nil (a : α) (l : List α) : a :: l ≠ [] := nofun");
  return {schema:"P196_NINE_ACTUAL_COFINAL_TRANSFER_INDEPENDENT_STATIC_REVIEW_V1",comparisons:rows.length,findings:rows.filter(r=>!r.pass),checks:rows,scope:"Exact text/identity/type/dependency comparison only; no Lean, source, certificate, trajectory, native, endpoint or provider execution."};
}
