return function validate(files) {
  const H=Function(files["integrity_helpers.js"]+";return {sha256,utf8,inspectLeanSource,stripLeanCommentsAndStrings,gitBlobOfText};")();
  const D=Function(files["extract_declaration.js"]+";return declaration;")();
  const checks=[];
  const ck=(name,ok)=>checks.push({name,pass:!!ok});
  const parse=p=>JSON.parse(files[p]);
  const source=files["RootEightPhaseFortyThreeThreeTripleSources.lean"];
  const inspection=H.inspectLeanSource(source);
  const core=parse("accepted607/core607.json");
  const dep=parse("dependency_bindings.json"), api=parse("api_contracts.json");
  const byCore=new Map(core.pairs.map(x=>[x.module,x]));
  const byModule=new Map(dep.sources.map(x=>[x.module,x]));
  ck("accepted count",core.accepted_count===607&&core.pairs.length===607);
  ck("exact accepted core",H.sha256(files["accepted607/core607.json"])===dep.accepted_core_sha256);
  ck("seven proof bodies",Object.keys(inspection.declarations).length===7);
  ck("two audits",inspection.audits.length===2);
  ck("one direct import",JSON.stringify(inspection.imports)===JSON.stringify(dep.direct_imports));
  ck("no placeholder or native decision",!/\b(sorry|admit|axiom|native_decide)\b/.test(H.stripLeanCommentsAndStrings(source)));
  ck("fixed options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"].every(x=>source.includes(x)));
  for(const x of dep.sources){
    const s=files[x.path];
    ck("source text "+x.module,typeof s==="string");
    ck("source hash "+x.module,H.sha256(s)===x.sha256);
    ck("source bytes "+x.module,H.utf8(s).length===x.utf8_bytes);
    ck("source Git blob "+x.module,H.gitBlobOfText(s,H.utf8)===x.git_blob);
    ck("source imports "+x.module,JSON.stringify(H.inspectLeanSource(s).imports)===JSON.stringify(x.imports));
    if(x.status==="ACCEPTED_IN_EXACT607"){
      const a=byCore.get(x.module);
      ck("accepted tuple "+x.module,!!a&&JSON.stringify(a)===JSON.stringify(x.accepted_tuple)&&a.source_sha256===x.sha256);
    }else ck("pending distinct from accepted "+x.module,!byCore.has(x.module));
  }
  ck("30 full supplier sources",dep.sources.length===30);
  ck("23 accepted suppliers",dep.sources.filter(x=>x.status==="ACCEPTED_IN_EXACT607").length===23);
  ck("seven full pending peers",dep.pending_parent_reviews.length===7);
  for(const p of dep.pending_parent_reviews)ck("pending full peer "+p.source,H.sha256(files[p.path])===p.review_sha256);
  for(const a of api){
    const d=byModule.get(a.module), s=d&&files[d.path];
    ck("API source "+a.module+"."+a.name+"."+a.kind,!!d&&d.sha256===a.source_sha256&&d.git_blob===a.source_git_blob);
    ck("complete API "+a.module+"."+a.name+"."+a.kind,typeof s==="string"&&s.includes(a.full_text));
  }
  ck("68 complete project APIs",api.length===68);
  for(const [name,value]of Object.entries(parse("complete_headers.json"))){
    ck("own header "+name,inspection.declarations[name]?.header===value.header);
  }
  for(const d of parse("complete_definitions.json"))ck("own definition "+d.name,D(source,d.name,"body")===d.full_text);
  const p=parse("prior_result_preservation.json");
  ck("literal old header",p.inverse_current_header===p.prior_header);
  ck("15 to 16 predicates",p.prior_predicates===15&&p.current_predicates===16);
  ck("literal constructor prefix",source.replace(/\s/g,"").includes("exact⟨"+p.constructor_prefix.join(",")+",hnew⟩"));
  ck("raw prior predicates retained",D(source,"Phase50TripleSources","body").includes("Phase50TrailingPairs D X J ∧ Phase52TargetPairs J Y S ∧"));
  ck("whole terminal16 retained",source.includes("phase50SevenResidual X 15=J++[16]"));
  ck("whole terminal10 retained",source.includes("phase52FifteenResidual Y=S++[10]"));
  ck("actual prefix inlet retained",source.includes("aligned E 0 ((q+p/10)/10)"));
  ck("actual high inlet retained",source.includes("(digits (C++[b,a]).reverse (x/10)).reverse)=J"));
  ck("same J final cell identified",source.includes("(hJtwo.symm.trans hJshape)"));
  ck("old P nonempty derived",source.includes("have hPne : P≠[] := preceding_prefix_nonempty"));
  ck("empty E C H not assumed away",!/\(h(?:E|C|H)ne\s*:/.test(source));
  ck("inherited penultimate API reused",source.includes("apply ffba_three_target_pairs_penultimate C H"));
  for(const x of parse("standard_contracts.json")){
    ck("standard full source "+x.module,H.sha256(files[x.path])===x.sha256);
    if(x.full_header)ck("standard full header "+x.name,files[x.path].includes(x.full_header));
  }
  const registry=parse("endpoint_registry.json");
  ck("registry source hash",registry.source_sha256===H.sha256(source));
  ck("registry source bytes",registry.source_bytes===H.utf8(source).length);
  ck("registry source Git blob",registry.source_git_blob===H.gitBlobOfText(source,H.utf8));
  ck("registry audits",JSON.stringify(registry.endpoints)===JSON.stringify(inspection.audits));
  ck("native status pending",registry.own_native_status==="PENDING"&&registry.transitive_pending_sources===7);
  const seen=new Set(), accepted=new Set(), pending=new Set(), unresolved=[];
  function visit(m){
    if(!m.startsWith("P196.")||seen.has(m))return;
    seen.add(m);
    const a=byCore.get(m), d=byModule.get(m);
    if(a){accepted.add(m);a.imports.forEach(visit);}
    else if(d){pending.add(m);d.imports.forEach(visit);}
    else unresolved.push(m);
  }
  inspection.imports.forEach(visit);
  ck("complete import closure",unresolved.length===0);
  ck("254 accepted reachable",accepted.size===254);
  ck("seven pending reachable",pending.size===7);
  for(const x of parse("input_bindings.json").files){
    const s=files[x.path];
    ck("input hash "+x.path,typeof s==="string"&&H.sha256(s)===x.sha256&&H.utf8(s).length===x.bytes&&H.gitBlobOfText(s,H.utf8)===x.git_blob);
  }
  return {schema:"p196-pure-text-api-validation/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks:checks.length,results:checks,closure:{accepted:accepted.size,pending:pending.size,unresolved},execution:{compiler:0,checker:0,source_execution:0,scalar_enumeration:0,object_reads:0,archive_reads:0,native_queries:0,ref_updates:0}};
};
