function verifyHeadFiveUnit(data,G) {
  const checks=[];
  function ck(name,pass,detail){checks.push({name,pass:!!pass,detail:detail??null});if(!pass)throw Error("Static source verification failed: "+name);}
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const api=data.api,deps=data.dependencies,texts=data.texts,prior=data.prior_dependencies;
  function pin(p){const t=texts[p.git_blob];ck("full text exists "+p.git_blob,typeof t==="string");ck("complete pin "+p.git_blob,eq(G.textPin(t),{git_blob:p.git_blob,sha256:p.sha256,bytes:p.bytes}));return t;}
  function span(r,source,label){
    const t=pin(source);
    ck("full span "+label,t.slice(r.start_utf16,r.end_utf16)===r.definition);
    ck("header span "+label,t.slice(r.start_utf16,r.type_end_utf16)===r.header);
    ck("trimmed header end "+label,r.type_end_utf16===r.start_utf16+r.header.length);
    ck("definition pin "+label,eq(G.textPin(r.definition),r.definition_pin));
    ck("header pin "+label,eq(G.textPin(r.header),r.header_pin));
  }
  ck("two source files",api.sources.length===2);
  ck("three public endpoints",api.public_endpoints.length===3);
  for(const s of api.sources){
    const t=pin(s.source);
    const ns=[...t.matchAll(/^namespace (.+)$/gm)].map(x=>x[1]);
    const ends=[...t.matchAll(/^end (.+)$/gm)].map(x=>x[1]);
    ck("single namespace "+s.module,eq(ns,[s.namespace])&&eq(ends,[s.namespace]));
    ck("exact imports "+s.module,eq([...t.matchAll(/^import (.+)$/gm)].map(x=>x[1]),s.imports));
    ck("fixed options "+s.module,eq(t.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 4000000","set_option maxRecDepth 1000"]));
    ck("raw proof gate "+s.module,!/\b(?:sorry|admit|sorryAx|native_decide|unsafe)\b|\baxiom\s|\bextern\s|#eval|#reduce/.test(t));
    ck("exact public print order "+s.module,eq([...t.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),s.declarations.filter(x=>!x.private&&x.kind==="theorem").map(x=>x.name)));
    ck("source-only label "+s.module,t.includes("SOURCE ONLY, UNCOMPILED."));
    for(const r of [...s.declarations,...s.supplemental])span(r,s.source,s.module+"."+r.name);
  }
  for(const s of api.supplier_declarations)span(s,s.source,s.module+"."+s.name);
  for(const s of api.inherited_macro_declarations)span(s,s.source,s.module+"."+s.name);
  for(const a of api.exact_private_alias_bindings){
    span(a.definition,a.definition.source,a.alias+" macro");
    span(a.complete_provider_declaration,a.provider_source,a.alias+" provider");
    ck("private alias module "+a.alias,a.definition.definition.includes("`"+a.provider_module));
    ck("private alias name "+a.alias,a.definition.definition.includes("`"+a.qualified_private_name));
    ck("private alias target "+a.alias,a.complete_provider_declaration.private);
  }
  for(const e of api.public_endpoints)span(e,e.source,e.qualified_name);
  ck("all own declarations",api.sources.reduce((n,s)=>n+s.declarations.length,0)===32);
  ck("one decision instance and two new macros",api.sources.flatMap(s=>s.supplemental).filter(x=>x.kind==="instance").length===1&&api.sources.flatMap(s=>s.supplemental).filter(x=>x.kind==="macro").length===2);
  ck("original 102 records",Object.keys(deps.original622_records).length===102);
  for(const [m,r] of Object.entries(deps.original622_records))ck("complete original dictionary "+m,eq(r,prior.original622_records[m]));
  ck("8 separate accepted histories",deps.separately_accepted_modules.length===8);
  ck("33 pending providers",deps.pending_suppliers.length===33);
  ck("145 logical modules",deps.logical_order.length===145&&Object.keys(deps.logical_modules).length===145);
  const seen=new Set(deps.toolchain_imports);
  for(const m of deps.logical_order){
    const r=deps.logical_modules[m];ck("logical module exists "+m,!!r);
    for(const dep of r.imports)ck("topological import "+m+" -> "+dep,seen.has(dep));
    seen.add(m);
    if(r.source){
      const t=pin(r.source);ck("literal provider imports "+m,eq([...t.matchAll(/^import (.+)$/gm)].map(x=>x[1]),r.imports));
    }
  }
  for(const s of Object.values(deps.target_scopes)){
    ck("scope exact count "+s.module,s.order.length===s.module_count);
    const set=new Set(s.order);
    ck("scope includes target "+s.module,set.has(s.module));
    for(const m of s.order)for(const dep of deps.logical_modules[m].imports)ck("scope closed "+s.module+" : "+m+" -> "+dep,set.has(dep)||deps.toolchain_imports.includes(dep));
  }
  ck("no runtime union",deps.runtime_input_map===null&&deps.runtime_input_admission===null&&deps.accepted_object_union_created===false&&deps.compile_plan===null);
  ck("exact same cohort edge",eq(deps.same_cohort_edges,[[api.sources[0].module,api.sources[1].module]]));
  const ft=texts[api.sources[0].source.git_blob],at=texts[api.sources[1].source.git_blob];
  const layer=api.sources[0].declarations.find(x=>x.name==="layer").definition,cert=data.certificate;
  const arms=[...layer.matchAll(/\| (\d+) =>\s*([\s\S]*?)(?=\n  \|)/g)];
  ck("eight literal layers",arms.length===8);
  for(const m of arms){
    const i=Number(m[1]),rows=[...m[2].matchAll(/\((\d+),(\d+),(\d+),(\d+)\)/g)].map(x=>x.slice(1).map(Number));
    ck("literal layer "+i,eq(rows,cert.layers[i]),{count:rows.length});
  }
  ck("426 frozen step cases",cert.checks.length===426);
  for(let i=0;i<cert.checks.length;i++)ck("frozen certificate step "+i,cert.checks[i].pass===true);
  ck("130 frozen terminal cases",cert.terminal.length===130);
  for(let i=0;i<cert.terminal.length;i++)ck("frozen certificate terminal "+i,cert.terminal[i].pass===true);
  ck("complete certificate result",cert.passed===true&&cert.source_result===data.evidence.result4.git_blob);
  for(const [name,p] of Object.entries(data.evidence))pin(p);
  ck("certificate source result binding",eq(data.certificate_input.result_pin.git_blob,data.evidence.result4.git_blob));
  ck("certificate program binding",eq(data.certificate_input.program_pin.git_blob,data.evidence.certificateProgram.git_blob));
  for(const [label,result,input] of [["six",data.result6,data.input6],["four",data.result4,data.input4]]){
    ck("frozen exact input "+label,eq(result.input,input));
    ck("18 complete parameter cases "+label,result.results.length===18&&result.summary.length===18);
    for(const r of result.summary)ck("complete result no survivors "+label+" d"+r.d+" x"+r.x,r.survivors===0);
  }
  ck("correlated high15 pair retained",ft.includes("have high10 : H 15 10=1")&&ft.includes("returning_phase_fifteen_second_cap_correlated_profile"));
  ck("crop15 raw9 and10 retained",ft.includes("tr.cropped15 9")&&ft.includes("tr.cropped15 10"));
  ck("terminal scan12 not current read",ft.includes("(H (8+i) 12)")&&!ft.includes("tr.high u 12"));
  ck("actual A17 second5 contradiction",ft.includes("have second17 : A 17 9=5")&&ft.includes("have high179 : H 17 9=1"));
  ck("same witness passed to previous r2 exclusion",at.includes("k R hk h (n+1)"));
  ck("same witness passed to foundation",at.includes("k R hk h (by omega) d (cell (fullRow k R 7) 10)"));
  ck("exact actual anchor",at.includes("(hanchor : 3+n+3=(R 0).length)"));
  ck("exact supplied interval",at.includes("(hrun : ∀ i, i<n → cell (fullRow k R 8) (8+3+i)=18)"));
  ck("parity residue derived",at.includes("by_cases even : n%2=0")&&at.includes("rcases profile.2 with ⟨d,hd0,hd1,parity,lift⟩"));
  ck("previous cell imported theorem",at.includes("returning_margin_two_eighteen_interval_impossible"));
  ck("current normalized source slots",eq(deps.current_provider_repairs.map(x=>x.current_source.git_blob),data.current_provider_pins));
  return {schema:"e8-margin-three-head-five-static-checks-v1",status:"PASS_STATIC_SOURCE_API_DEPENDENCY_AND_FROZEN_EVIDENCE_ONLY_UNCOMPILED",count:checks.length,passed:checks.every(c=>c.pass),checks,compiler_invocations:0,new_native_acceptance:0};
}
