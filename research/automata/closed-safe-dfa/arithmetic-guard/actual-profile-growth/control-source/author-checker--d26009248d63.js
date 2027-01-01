function checkOriginalProfileGrowth(input, textPin, readOwnerText) {
  const rows=[];
  const check=(id,condition,detail=null)=>rows.push({id,pass:!!condition,...(condition?{}:{detail})});
  const idEq=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const s=input.source.full_text,d=input.driver.full_text,ns=input.namespace;
  check("source_identity",idEq(textPin(s),input.source.identity));
  check("driver_identity",idEq(textPin(d),input.driver.identity));
  check("public_count",input.declarations.filter(x=>x.visibility==="public").length===13);
  check("private_count",input.declarations.filter(x=>x.visibility==="private").length===2);
  check("source_audit_order",eq([...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),input.types.literal_source_audits));
  check("driver_audit_order",eq([...d.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),input.types.ordered_audits));
  check("driver_example_count",(d.match(/^example : /gm)||[]).length===13);
  check("driver_noncomputable",d.includes("\nnoncomputable section\n")&&d.endsWith("\nend\n"));
  check("source_no_admitted_proof",!/^\s*(?:axiom|sorry|admit)\b/m.test(s)&&!s.includes("sorryAx"));
  check("exact_imports",eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),input.closure.modules.at(-1).imports));
  check("driver_import",d.startsWith("import "+input.module+"\n"));
  for(const x of input.declarations){
    const tag="own:"+x.name;
    check(tag+":extent",s.slice(x.source_start_utf16,x.source_end_utf16)===x.full_declaration);
    check(tag+":header_prefix",x.full_declaration.startsWith(x.full_header));
    check(tag+":header_identity",idEq(textPin(x.full_header),x.header_identity));
    check(tag+":declaration_identity",idEq(textPin(x.full_declaration),x.declaration_identity));
    check(tag+":source",idEq(x.source,input.source.identity));
    if(x.visibility==="public"){
      check(tag+":full_type",x.full_type===(x.binders?"∀ "+x.binders+",\n    ":"")+x.return_type);
      check(tag+":example",x.imported_example==="example : "+x.full_type+" :=\n  "+ns+"."+x.name);
      check(tag+":driver_extent",d.slice(x.driver_start_utf16,x.driver_end_utf16)===x.imported_example);
      check(tag+":example_identity",idEq(textPin(x.imported_example),x.imported_example_identity));
      const t=input.types.types.find(y=>y.name===x.qualified_name);
      check(tag+":type_binding",t&&t.full_header===x.full_header&&t.full_type===x.full_type&&t.imported_example===x.imported_example);
    }
  }
  check("all_type_names",eq(input.types.types.map(x=>x.name),input.declarations.filter(x=>x.visibility==="public").map(x=>x.qualified_name)));
  check("audit_count",input.types.ordered_audits.length===11);
  const ownerCache=new Map();
  for(const x of input.contracts.project_contracts){
    if(!ownerCache.has(x.module)){
      const raw=readOwnerText(x.module,x.source);
      ownerCache.set(x.module,raw);
      check("contract_owner:"+x.module,idEq(textPin(raw),x.source));
    }
    const raw=ownerCache.get(x.module),tag="contract:"+x.qualified_name;
    check(tag+":extent",raw.slice(x.source_start_utf16,x.source_end_utf16)===x.full_declaration);
    check(tag+":header",x.full_declaration.startsWith(x.full_header));
    check(tag+":header_identity",idEq(textPin(x.full_header),x.header_identity));
    check(tag+":body_identity",idEq(textPin(x.full_declaration),x.declaration_identity));
  }
  check("contract_count",input.contracts.project_contract_count===41&&input.contracts.project_contracts.length===41);
  const ms=input.closure.modules,order=input.closure.topological_order;
  check("whole_module_count",ms.length===45&&order.length===45);
  check("unique_modules",new Set(ms.map(x=>x.module)).size===45);
  check("topological_names",eq(order,ms.map(x=>x.module)));
  for(let i=0;i<ms.length;i++){
    const m=ms[i];
    check("closure:"+m.module+":source_identity_shape",!!m.source.git_blob&&Number.isInteger(m.source.bytes)&&/^[0-9a-f]{64}$/.test(m.source.sha256));
    check("closure:"+m.module+":all_imports",m.imports.every(x=>!x.startsWith("P196.")||order.indexOf(x)>=0));
    check("closure:"+m.module+":topology",m.imports.every(x=>!x.startsWith("P196.")||order.indexOf(x)<i));
  }
  for(const a of input.inventory.available){
    const m=ms.find(x=>x.module===a.module);
    check("available:"+a.module+":pair",m&&idEq(m.source,a.source)&&idEq(m.object,a.object));
    check("available:"+a.module+":scope",m&&eq(m.qualification,a.qualification));
    check("available:"+a.module+":carrier",m&&eq(m.carrier,a.carrier));
  }
  check("available_count",input.inventory.available.length===37);
  const missing=input.inventory.original_receipt_known_carrier_missing;
  const missingRow=ms.find(x=>x.module===missing.module);
  check("missing_carrier_pair",idEq(missingRow.source,missing.source)&&idEq(missingRow.object,missing.object));
  check("missing_carrier_not_admitted",missingRow.not_installed_or_admitted_by_this_review===true&&missingRow.complete_literal_public_type_credit===0);
  for(const p of input.inventory.source_peer_closed_native_pending){
    const m=ms.find(x=>x.module===p.module);
    check("pending:"+p.module+":source",m&&idEq(m.source,p.source));
    check("pending:"+p.module+":object",m&&m.object===null);
  }
  const physical=ms.find(x=>x.module==="P196.CarrySwitchOriginalPhysicalPeriodicity");
  check("physical_parent_native_pending",physical.status==="SOURCE_PEER_CLOSED_NATIVE_PENDING"&&physical.object===null);
  check("own_source_native_pending",ms.at(-1).status==="OWN_SOURCE_ONLY_NOT_COMPILED"&&ms.at(-1).object===null);
  const promoted=["P196.CarrySwitchMaximalCatalogue","P196.CarrySwitchOriginalPeriodicFamily","P196.CarrySwitchConditionedActual","P196.CarrySwitchOriginalCommonWindow"];
  for(const n of promoted){
    const a=input.adoption.accepted.find(x=>x.module===n),m=ms.find(x=>x.module===n);
    check("actual22:"+n+":pair",a&&m&&idEq(a.source,m.source)&&idEq(a.object,m.object));
    check("actual22:"+n+":full_type_scope",a&&a.public_types>0&&a.ordered_source_audits.length===a.ordered_type_audits.length);
  }
  check("inverse_empty_before",input.inverse.before.length===0);
  check("inverse_two_files",input.inverse.after.length===2);
  check("inverse_source",input.inverse.after[0].full_text===s&&idEq(input.inverse.after[0].pin,input.source.identity));
  check("inverse_driver",input.inverse.after[1].full_text===d&&idEq(input.inverse.after[1].pin,input.driver.identity));
  check("no_source_execution",input.closure.execution.source===0&&input.closure.execution.driver===0&&input.closure.execution.provider===0&&input.closure.execution.original_endpoint===0);
  const findings=rows.filter(x=>!x.pass);
  return {schema:"P196.OriginalProfileGrowth.static_checks.v1",comparisons:rows.length,findings:findings.length,rows,open_findings:findings,
    scope:"Text, type, identity, dependency and custody joins only. No Lean or mathematical trajectory evaluation."};
}
