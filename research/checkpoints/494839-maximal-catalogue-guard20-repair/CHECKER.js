function checkMaximalCatalogueMeasuredRepair(oldApi,newApi,inverse,parse,H){
  const checks=[];const ok=(name,v)=>checks.push({name,pass:!!v});
  const stable=x=>Array.isArray(x)?x.map(stable):(x&&typeof x==="object")?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
  const eq=(name,a,b)=>ok(name,JSON.stringify(stable(a))===JSON.stringify(stable(b)));
  const raw=newApi.subject.source_text,old=oldApi.subject.source_text;
  eq("Exact current source bytes",H.textPin(raw),newApi.subject.source);
  eq("Exact measured failed source",H.textPin(old),inverse.original_source);
  eq("Exact repaired source",newApi.subject.source,inverse.current_source);
  ok("Only one new changed region",raw.split(inverse.edit.new).length===2);
  ok("Only one original changed region",old.split(inverse.edit.old).length===2);
  ok("Whole-source inverse",raw.replace(inverse.edit.new,inverse.edit.old)===old);
  ok("Measured original run/job",inverse.original_run===53028590252&&inverse.original_job===164199125001);
  ok("Measured exact compiler stdout",inverse.original_stdout.git_blob==="b1b0e69a38518386dfd35d823d20138ce8001067"&&inverse.original_stdout.bytes===798);
  const ds=parse(raw,newApi.subject.namespace,H).map(d=>({...d,module:newApi.subject.module}));
  eq("Fresh complete declarations",newApi.own_declarations,ds);
  ok("Five whole declarations",ds.length===5);
  ok("Two private helpers",ds.filter(d=>d.visibility==="private").length===2);
  ok("Three public declarations",ds.filter(d=>d.visibility==="public").length===3);
  for(let i=0;i<ds.length;i++){
    const d=ds[i],p=oldApi.own_declarations[i];
    eq(d.name+" literal header",d.full_header,p.full_header);
    eq(d.name+" literal type",d.full_type,p.full_type);
    eq(d.name+" literal argument sequence",d.explicit_arguments,p.explicit_arguments);
    if(d.name!=="mem_masks")eq(d.name+" literal complete declaration",d.full_declaration,p.full_declaration);
  }
  eq("Three complete public type drivers",newApi.public_types,oldApi.public_types);
  eq("Literal imported driver",newApi.driver,oldApi.driver);
  eq("Literal ordered source audits",newApi.ordered_audits,oldApi.ordered_audits);
  eq("Literal direct defining contracts",newApi.direct_defining_contracts,oldApi.direct_defining_contracts);
  eq("Literal complete external closure",newApi.complete_source_closure,oldApi.complete_source_closure);
  eq("Exact original counts",newApi.counts,oldApi.counts);
  eq("No new-source execution",newApi.execution,{source_invocations:0,provider_invocations:0,imported_type_invocations:0});
  ok("Fresh source status",newApi.status==="COMPLETE_SOURCE_UNCOMPILED");
  const audits=[...raw.matchAll(/^#print axioms (.+)$/gm)].map(m=>newApi.subject.namespace+"."+m[1]);
  eq("Full source audit sequence",audits,newApi.ordered_audits);
  ok("No proof escape tokens",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(raw.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
  for(const c of newApi.complete_source_closure)eq("Full provider source "+c.module,H.textPin(c.source_text),c.source);
  return {schema:"P196_MAXIMAL_CATALOGUE_MEASURED_REPAIR_CHECKS_V1",status:checks.every(c=>c.pass)?"SOURCE_STATIC_CHECKS_PASS_NATIVE_PENDING":"SOURCE_STATIC_CHECKS_FAIL",counts:{checks:checks.length,failures:checks.filter(c=>!c.pass).length},checks,execution:{lean:0,provider:0,type:0}};
}