function checkSuppliedStockStep(input,H) {
  const rows=[];const check=(label,pass)=>rows.push({label,pass:!!pass});const eq=(a,b)=>H.equal(a,b);
  const {source,driver,declarations,types,contracts,closure,actual,donor,addition,suppliers}=input;
  const sp=H.textPin(source),dp=H.textPin(driver),publics=declarations.filter(d=>d.visibility==="public");
  check("source and driver pins",eq(sp,types.source)&&eq(dp,types.driver));
  check("four declarations, two public types, two private adapters",declarations.length===4&&publics.length===2&&declarations.filter(d=>d.visibility==="private").length===2&&types.public_types.length===2);
  for(const d of declarations){
    check(d.name+" whole source extent",source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration&&eq(H.textPin(d.full_declaration),d.declaration_identity));
    check(d.name+" whole header extent",source.slice(d.source_header_start_utf16,d.source_header_end_utf16)===d.full_header&&eq(H.textPin(d.full_header),d.header_identity));
    check(d.name+" source identity",eq(d.source,sp)&&d.qualified_name===input.namespace+"."+d.name);
  }
  for(const t of types.public_types){
    const d=publics.find(d=>d.name===t.name);
    check(t.name+" complete declaration type",!!d&&t.full_header===d.full_header&&t.full_type===d.full_type&&eq(t.source,sp));
    check(t.name+" complete imported example",driver.slice(t.driver_start_utf16,t.driver_end_utf16)===t.imported_example&&eq(H.textPin(t.imported_example),t.imported_example_identity)&&eq(t.driver,dp));
    const body=t.imported_example.slice(t.imported_example.indexOf("(")+1,t.imported_example.lastIndexOf(") :="));
    check(t.name+" full forall example text",body.replace(/\s+/g," ")===t.full_type.replace(/\s+/g," ")&&t.imported_example.endsWith("@"+t.qualified_name));
  }
  const audits=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  check("literal ordered source audits",eq(audits(source).map(n=>input.namespace+"."+n),types.ordered_audits));
  check("literal ordered imported audits",eq(audits(driver),types.ordered_audits));
  check("source has only actual-stock direct import",eq([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),closure.direct_imports)&&eq(closure.direct_imports,["P196.CarrySwitchOriginalActualStockCycle"]));
  check("driver imports only current module",eq([...driver.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[input.module]));
  for(const d of declarations.filter(d=>d.visibility==="private")){
    const p=donor.own_declarations.find(x=>x.name===d.name);
    check(d.name+" private adapter byte-literal",!!p&&p.full_declaration===d.full_declaration);
  }
  const before=donor.own_declarations.find(x=>x.name==="actual_rank_preserving_stock_step");
  const after=declarations.find(x=>x.name==="supplied_rank_preserving_stock_step");
  check("public header changes only name and removes hc",before.full_header.replace("actual_rank_preserving_stock_step","supplied_rank_preserving_stock_step").replace(" (hc : ActualProfile q L threshold c)","")===after.full_header);
  check("supplied step has no ActualProfile premise or use",!after.full_declaration.includes("ActualProfile")&&!after.full_declaration.includes("hJoint"));
  check("reconstruction is unconditional",publics[0].full_header===input.reconstruction_header);
  check("public stock step uses unchanged qualified affine endpoint",after.full_declaration.includes("actual_stock_step_affine q L ha n")&&after.full_declaration.includes("profileSuccessor_markedPattern c"));
  let f=addition.public_step.before;
  for(const t of addition.public_step.sequential_replacements){const ok=f.slice(t.start_utf16,t.start_utf16+t.before.length)===t.before;check("donor forward "+t.label,ok);f=f.slice(0,t.start_utf16)+t.after+f.slice(t.start_utf16+t.before.length);}
  check("whole donor forward reconstruction",f===addition.public_step.after&&f===after.full_declaration);
  for(const t of [...addition.public_step.sequential_replacements].reverse()){const ok=f.slice(t.start_utf16,t.start_utf16+t.after.length)===t.after;check("donor reverse "+t.label,ok);f=f.slice(0,t.start_utf16)+t.before+f.slice(t.start_utf16+t.after.length);}
  check("whole donor inverse reconstruction",f===before.full_declaration);
  check("empty-to-whole source and driver addition",addition.source.before===""&&addition.driver.before===""&&addition.source.after===source&&addition.driver.after===driver&&eq(addition.source.after_identity,sp)&&eq(addition.driver.after_identity,dp));
  check("34 full defining contracts",contracts.contracts.length===34&&contracts.counts.project===28&&contracts.counts.official_sdk===6);
  for(const c of contracts.contracts){
    const raw=suppliers[c.source.git_blob];
    check(c.qualified_name+" whole defining source extent",typeof raw==="string"&&raw.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration&&eq(H.textPin(c.full_declaration),c.declaration_identity));
    check(c.qualified_name+" complete header identity",c.full_declaration.startsWith(c.full_header)&&eq(H.textPin(c.full_header),c.header_identity));
    if(c.current_owner_status==="OFFICIAL_LEAN_4_19_SDK_PUBLIC_SOURCE_CONTRACT"){
      check(c.qualified_name+" official4.19 source authority",c.official_source_url.startsWith("https://github.com/leanprover/lean4/blob/v4.19.0/src/")&&c.runtime.version.includes("4.19.0")&&c.source_only_inspection===true);
    }else{
      const q=c.current_owner_qualification,p=q.path.reduce((a,k)=>a?.[k],actual);
      check(c.qualified_name+" exact current77 source object",!!p&&p.module===c.module&&eq(p.source,c.source)&&eq(p.source,q.source)&&eq(p.object,q.object)&&q.scope_unchanged===true);
    }
  }
  for(const [sha,raw] of Object.entries(suppliers))check("full supplier "+sha,H.textPin(raw).git_blob===sha);
  check("current77 pool and70 qualified cone",actual.providers.length===77&&closure.rows.length===71&&closure.counts.qualified_prior===70&&closure.counts.new_source_only===1);
  check("dependency-first exact unique module order",eq(closure.module_order,closure.rows.map(r=>r.module))&&new Set(closure.module_order).size===71);
  check("no missing imported provider",closure.missing.length===0);
  const seen=new Set(closure.official_sdk_modules);
  for(const r of closure.rows){
    let qualified;
    if(r.module===input.module)qualified=r.status==="SOURCE_ONLY_NATIVE_PENDING"&&eq(r.source,sp)&&r.object===null;
    else {const p=r.qualification.path.reduce((a,k)=>a?.[k],actual);qualified=!!p&&p.module===r.module&&eq(p.source,r.source)&&eq(p.object,r.object)&&eq(p.imports,r.imports)&&r.qualification.scope_unchanged===true;}
    check("dependency and authority "+r.module,qualified&&r.imports.every(m=>seen.has(m)));
    seen.add(r.module);
  }
  check("only own module remains uncompiled",closure.rows.filter(r=>r.status==="SOURCE_ONLY_NATIVE_PENDING").length===1);
  return {schema:"P196_SUPPLIED_STOCK_STEP_AUTHOR_CHECKS_V1",status:rows.every(r=>r.pass)?"PASS":"FAIL",comparisons:rows.length,findings:rows.filter(r=>!r.pass),checks:rows,execution:{static_text_checks:1,lean:0,compiler:0,provider:0,imported_type:0,actual_observer:0,original_endpoints:0,refs:0}};
}