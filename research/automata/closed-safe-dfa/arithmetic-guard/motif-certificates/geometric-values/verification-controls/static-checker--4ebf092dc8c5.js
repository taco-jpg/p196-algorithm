function checkGeometricPacket(D,H) {
  const findings=[]; let comparisons=0;
  const ck=(p,label)=>{comparisons++;if(!p)findings.push(label);};
  const eq=(a,b)=>H.equal(a,b);
  const pin=(raw,p,label)=>ck(eq(H.textPin(raw),p),label);
  const source=D.source.raw,driver=D.driver.raw;
  pin(source,D.source.pin,"source identity");
  pin(driver,D.driver.pin,"driver identity");
  ck(!/\b(sorry|admit|native_decide|run_tac)\b/.test(source),"no proof bypass");
  ck(source.startsWith("import P196.OriginalMotifCertificate\n"),"exact direct import");
  ck(driver.startsWith("import P196.OriginalMotifGeometricValue\n"),"exact driver import");
  const decls=D.declarations.declarations;
  ck(decls.length===29,"29 declarations");
  ck(decls.filter(x=>x.private).length===22,"22 private declarations");
  ck(decls.filter(x=>!x.private).length===7,"seven public declarations");
  for(const d of decls){
    ck(eq(d.source,D.source.pin),d.name+" owner");
    ck(source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration,d.name+" complete declaration");
    pin(d.full_header,d.header_identity,d.name+" header identity");
    pin(d.full_declaration,d.declaration_identity,d.name+" declaration identity");
    ck(d.full_declaration.startsWith(d.full_header),d.name+" complete header");
    ck(d.source_start_byte===H.textPin(source.slice(0,d.source_start_utf16)).bytes,d.name+" byte start");
    ck(d.source_end_byte===H.textPin(source.slice(0,d.source_end_utf16)).bytes,d.name+" byte end");
  }
  const audits=raw=>[...raw.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  ck(eq(audits(source),audits(driver)),"literal ordered audit names");
  ck(eq(audits(source),D.types.ordered_axiom_audits),"type packet audit order");
  ck(audits(source).length===5,"five audits");
  ck(D.types.types.length===7,"seven full imported types");
  ck(D.types.complete_driver_utf8===driver,"whole driver");
  let position=-1;
  for(const t of D.types.types){
    const d=decls.find(x=>x.qualified_name===t.qualified_name);
    ck(!!d&&!d.private,t.name+" public declaration");
    ck(t.complete_source_type===d.full_header,t.name+" literal source type");
    ck(t.source_start_utf16===d.source_start_utf16&&t.source_end_utf16===d.source_end_utf16,t.name+" declaration extents");
    ck(eq(t.source,D.source.pin),t.name+" source owner");
    pin(t.complete_imported_type,t.type_identity,t.name+" imported type identity");
    pin(t.complete_imported_example,t.example_identity,t.name+" imported example identity");
    const p=driver.indexOf(t.complete_imported_example);
    ck(p>position,t.name+" complete imported example order");position=p;
    ck(t.complete_imported_example.endsWith(t.qualified_name),t.name+" exact RHS");
  }
  for(const w of D.contracts.whole_suppliers)pin(w.full_source_utf8,w.source,w.module+" complete supplier identity");
  for(const c of D.contracts.contracts){
    const w=D.contracts.whole_suppliers.find(x=>x.source.git_blob===c.source.git_blob);
    ck(!!w,c.qualified_name+" source present");
    ck(w.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration,c.qualified_name+" full supplier declaration");
    ck(c.full_declaration.startsWith(c.full_header),c.qualified_name+" full supplier header");
    pin(c.full_declaration,c.declaration_identity,c.qualified_name+" declaration digest");
    pin(c.full_header,c.header_identity,c.qualified_name+" header digest");
    const row=D.providers.providers[c.qualification.path[1]];
    ck(row.module===c.module&&eq(row.source,c.source),c.qualified_name+" exact qualified source");
  }
  for(const w of D.SDK.whole_sources)pin(w.full_source_utf8,w.source,w.module+" official source identity");
  for(const c of D.SDK.contracts){
    const w=D.SDK.whole_sources.find(x=>x.source.git_blob===c.source.git_blob);
    ck(!!w,c.qualified_name+" official source present");
    ck(w.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration,c.qualified_name+" complete official declaration");
    ck(c.full_declaration.startsWith(c.full_header),c.qualified_name+" complete attributed header");
    pin(c.full_header,c.header_identity,c.qualified_name+" official header digest");
    pin(c.full_declaration,c.declaration_identity,c.qualified_name+" official declaration digest");
    ck(c.official_url.includes("/v4.19.0/"),c.qualified_name+" official fixed release");
  }
  const nodes=D.closure.nodes;
  ck(nodes.length===14,"complete 14-module closure");
  for(const n of nodes){
    const text=D.closure_sources[n.module];
    ck(typeof text==="string",n.module+" complete closure source");
    pin(text,n.source,n.module+" closure source identity");
    const imports=[...text.matchAll(/^import (.+)$/gm)].flatMap(x=>x[1].split(/\s+/));
    ck(eq(imports,n.imports),n.module+" literal imports");
    for(const imp of imports)ck(imp==="Std"||nodes.some(x=>x.index<n.index&&x.module===imp),n.module+" topological import "+imp);
    if(n.module===D.closure.root){ck(n.status==="OWN_SOURCE_UNCOMPILED"&&n.object===null,n.module+" no native credit");}
    else {
      const row=D.providers.providers[n.qualification.path[1]];
      ck(row.module===n.module,n.module+" exact provider module");
      ck(eq(row.source,n.source),n.module+" exact provider source");
      ck(eq(row.object,n.object),n.module+" exact qualified object");
    }
  }
  for(const a of D.addition.files){
    pin(a.before.full_utf8,a.before.pin,a.kind+" whole before");
    pin(a.after.full_utf8,a.after.pin,a.kind+" whole after");
    ck(a.forward.offset===0&&a.forward.old_text===a.before.full_utf8&&a.forward.new_text===a.after.full_utf8,a.kind+" whole forward");
    ck(a.inverse.offset===0&&a.inverse.old_text===a.after.full_utf8&&a.inverse.new_text===a.before.full_utf8,a.kind+" whole inverse");
  }
  ck(D.reuse.private_visibility_copies.length===0,"no claimed private imported constant");
  ck(D.work.formula.denominator==="one factor T-1","one denominator");
  ck(-33957-2*(-21879)===99*99,"recorded exact coefficient difference");
  ck(D.work.formula.edge_counterexample.scope.includes("No full return"),"counterexample scope");
  ck(D.contracts.contracts.every(x=>x.private===false&&x.visibility==="public"),"all imported supplier declarations are public");
  ck(!source.includes("P196.OriginalArithmeticGuard.value_nextColumns"),"no private imported call");
  ck(!source.includes("P196.OriginalArithmeticGuard.value_stepWord"),"unneeded numeric step call removed");
  ck(source.includes("P196.OriginalArithmeticGuard.V_foldPrefix")&&source.includes("NormalizationBridge.admissible_next"),"exact public fold/value bridge");
  for(let i=0;i<decls.length;i++){
    const before=D.old_declarations.declarations[i],after=decls[i];
    ck(before.full_header===after.full_header,after.name+" unchanged header");
    if(!["power_value","original_value_carry_correction"].includes(after.name))ck(before.full_declaration===after.full_declaration,after.name+" unchanged body");
  }
  const si=D.source_inverse;
  let forward=si.before.full_source_utf8;
  for(const r of si.regions){
    ck(forward.slice(r.offset_before,r.offset_before+r.before_utf8.length)===r.before_utf8,r.label+" forward preimage");
    forward=forward.slice(0,r.offset_before)+r.after_utf8+forward.slice(r.offset_before+r.before_utf8.length);
  }
  ck(forward===source,"whole source forward exact");
  let reverse=source;
  for(const r of [...si.regions].reverse()){
    ck(reverse.slice(r.offset_before,r.offset_before+r.after_utf8.length)===r.after_utf8,r.label+" inverse preimage");
    reverse=reverse.slice(0,r.offset_before)+r.before_utf8+reverse.slice(r.offset_before+r.after_utf8.length);
  }
  ck(reverse===si.before.full_source_utf8,"whole source inverse exact");
  ck(eq(si.driver,D.driver.pin),"literal unchanged driver");
  ck(si.regions.length===3,"exact three measured regions");
  ck(D.diagnostic.raw.includes(":105:14: error:")&&D.diagnostic.raw.includes(":257:8: error:")&&D.diagnostic.raw.includes(":268:8: error:"),"exact three saved diagnostic sites");
  ck((D.diagnostic.raw.match(/: error:/g)||[]).length===3,"no omitted diagnostic error");
  pin(D.diagnostic.raw,D.diagnostic.pin,"saved whole diagnostic");
  ck(si.diagnostic.git_blob===D.diagnostic.pin.git_blob,"measured source inverse diagnostic join");
  ck(source.includes("      simp only [Int.one_mul]\n\nprivate theorem geometricSum_closed"),"unit simplification after existing normalization");
  ck(source.includes("fun i => output q i + reflected (output q) L i := by\n      funext i\n      exact if_pos hz"),"no-overflow pointwise function equality");
  ck(source.includes("fun i => extended q L i + reflected (extended q L) (L + 1) i := by\n      funext i\n      exact if_neg hz"),"overflow pointwise function equality");
  ck(D.SDK.contracts.length===46&&D.SDK.whole_sources.length===7,"46 exact SDK contracts from seven unchanged wholes");
  for(const old of D.old_contracts.contracts){
    const now=D.contracts.contracts.find(x=>x.qualified_name===old.qualified_name);
    ck(now.full_header===old.full_header&&now.full_declaration===old.full_declaration,old.qualified_name+" unchanged project contract");
    ck(eq(now.source,old.source),old.qualified_name+" unchanged supplier source");
  }
  for(const old of D.old_SDK.contracts){
    const now=D.SDK.contracts.find(x=>x.qualified_name===old.qualified_name);
    ck(now.full_header===old.full_header&&now.full_declaration===old.full_declaration,old.qualified_name+" unchanged previous SDK contract");
  }
  for(const name of ["funext","if_pos","if_neg"])ck(D.SDK.contracts.some(x=>x.qualified_name===name&&x.module==="Init.Core"),name+" exact new core contract");
  for(let i=0;i<D.types.types.length;i++){
    const old=D.old_types.types[i],now=D.types.types[i];
    ck(old.complete_imported_example===now.complete_imported_example,now.name+" unchanged complete example");
    ck(old.complete_imported_type===now.complete_imported_type,now.name+" unchanged complete type");
  }
  ck(D.providers.providers.length===138,"latest finalized actual138 authority");
  ck(D.closure.current_providers.git_blob===D.provider_pin.git_blob,"current closure table pin");
  return {schema:"P196_GEOMETRIC_NATIVE15_MEASURED_REPAIR_CHECKS_V1",comparisons,findings,passed:findings.length===0,execution:{Lean:0,native:0,provider_compiler:0,source_evaluation:0,original_endpoint:0,ref_mutations:0}};
}
