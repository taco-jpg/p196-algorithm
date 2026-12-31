function checkHomogeneousReplacement(input,H) {
  const rows=[]; const check=(name,ok)=>rows.push({name,pass:!!ok});
  const {source,driver,declarations,contracts,closure,before,inverse,cutSource}=input;
  check("source identity",H.equal(H.textPin(source),input.source_pin));
  check("driver identity",H.equal(H.textPin(driver),input.driver_pin));
  check("single exact import",JSON.stringify([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(["P196.OriginalArithmeticGuard.AllLabelStockPump"]));
  check("no placeholders or native decision",!/(?:^|\s)(?:sorry|admit|native_decide)\b|^axiom\s/m.test(source));
  check("20 complete declarations",declarations.length===20);
  check("15 public types",declarations.filter(d=>d.visibility==="public").length===15);
  check("5 private helpers",declarations.filter(d=>d.visibility==="private").length===5);
  let prior=-1;
  for(const d of declarations){
    check("source extent:"+d.name,source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
    check("header identity:"+d.name,H.equal(H.textPin(d.full_header),d.header_identity));
    check("declaration identity:"+d.name,H.equal(H.textPin(d.full_declaration),d.declaration_identity));
    check("nonempty full return type:"+d.name,d.return_type.length>0);
    if(d.visibility==="public"){
      const text="example : "+d.full_type+" :=\n  @"+d.qualified_name;
      const at=driver.indexOf(text);
      check("complete ordered imported type:"+d.name,at>prior&&driver.indexOf(text,at+1)<0);
      prior=at;
    }
  }
  const audits=[...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  const driverAudits=[...driver.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  check("13 source audits",audits.length===13);
  check("exact ordered emitted audit names",JSON.stringify(driverAudits)===JSON.stringify(audits.map(n=>"P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement."+n)));
  check("all audited declarations public",audits.every(n=>declarations.some(d=>d.name===n&&d.visibility==="public")));
  check("noncomputable type scope",driver.includes("noncomputable section"));
  check("explicit deletion let separators",driver.includes("inputCenter L q⟩;")&&driver.includes("(inputCenter L q)⟩;"));
  const by=Object.fromEntries(closure.nodes.map(n=>[n.module,n]));
  check("21 exact inherited modules",closure.nodes.length===21);
  check("17 actual providers",closure.nodes.filter(n=>n.status==="ACTUAL_QUALIFIED_PROVIDER").length===17);
  check("four uncompiled dependencies retained",closure.nodes.filter(n=>n.status!=="ACTUAL_QUALIFIED_PROVIDER").length===4);
  for(const n of closure.nodes) check("whole supplier source:"+n.module,H.equal(H.textPin(n.source_text),{git_blob:n.source.git_blob,bytes:n.source.bytes,sha256:n.source.sha256}));
  check("47 direct complete contracts",contracts.length===47);
  for(const c of contracts){
    const n=by[c.module];
    check("contract supplier:"+c.qualified_name,!!n&&n.source.git_blob===c.source.git_blob);
    check("contract exact extent:"+c.qualified_name,!!n&&n.source_text.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
    check("contract exact header:"+c.qualified_name,H.equal(H.textPin(c.full_header),c.header_identity));
    check("contract exact body:"+c.qualified_name,H.equal(H.textPin(c.full_declaration),c.declaration_identity));
  }
  let forward=before;
  for(const op of inverse.operations){check("inverse forward span:"+op.before_start_utf16,forward.slice(op.before_start_utf16,op.before_start_utf16+op.before.length)===op.before);forward=forward.slice(0,op.before_start_utf16)+op.after+forward.slice(op.before_start_utf16+op.before.length);}
  check("whole forward equals current",forward===source);
  let reverse=source;
  for(const op of inverse.operations.slice().reverse()){check("inverse reverse span:"+op.after_start_utf16,reverse.slice(op.after_start_utf16,op.after_start_utf16+op.after.length)===op.after);reverse=reverse.slice(0,op.after_start_utf16)+op.before+reverse.slice(op.after_start_utf16+op.after.length);}
  check("whole reverse equals preserved source",reverse===before);
  for(const d of declarations.filter(d=>before.includes(d.full_header))) check("prior complete body retained:"+d.name,before.includes(d.full_declaration));
  for(const name of ["inputWindow_split","inputWindow_constant","foldPrefix_window_split"]){const d=declarations.find(d=>d.name===name);check("literal existing finite-list helper:"+name,cutSource.includes(d.full_declaration));}
  check("existing finite repeat reused",source.includes("P196.OriginalArithmeticGuard.ActualStockPump.actual_constant_cut_period\n      M digit L q a hstock"));
  check("reserve unchanged at N+2",declarations.find(d=>d.name==="actual_constant_replacement").full_header.includes("(hreserve : a + (N + 2) ≤ L / 2)"));
  check("same actual transducer cut equality",declarations.find(d=>d.name==="actual_constant_replacement").full_header.includes("actualState L q (i + 1 + period) = actualState L q (i + 1)"));
  check("same literal DFA prefix equality",declarations.find(d=>d.name==="actual_constant_replacement").full_header.includes("M.run M.start (inputWindow q 0 (i + 1 + period))"));
  check("zero copies in existential deletion",declarations.find(d=>d.name==="actual_constant_deletion").full_header.includes("period 0"));
  return {schema:"P196_HOMOGENEOUS_REPLACEMENT_STATIC_CHECKS_V1",comparisons:rows.length,findings:rows.filter(r=>!r.pass),checks:rows,source_execution:0,provider_execution:0};
}