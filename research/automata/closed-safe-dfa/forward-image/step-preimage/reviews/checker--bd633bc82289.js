function checkPreimage(H, I) {
  const checks=[]; const check=(name,ok)=>checks.push({name,pass:!!ok});
  const same=(name,a,b)=>check(name,H.equal(a,b));
  const names=["preimageStep","preimageFinal","preimageNFA","preimageMeaning","preimage_path_sound","preimage_pairPath_complete","preimageNFA_accepts","exists_step_preimage","exists_same_image_recognizer"];
  const mod="P196.OriginalForwardImage.Preimage";
  const parent="P196.OriginalForwardImage.Recognizer";
  const byModule=new Map(I.closure.modules.map(u=>[u.module,u]));
  const refByModule=new Map(I.referenceSources.map(u=>[u.module,u]));
  const imported=s=>[...s.matchAll(/^import\s+([^\s]+)\s*$/gm)].map(m=>m[1]);
  const audits=s=>[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
  const ws=s=>s.replace(/\s+/g," ").trim();
  const sortEdges=e=>e.map(x=>JSON.stringify(x)).sort();
  same("source exact UTF8 identity",H.textPin(I.source),I.pins.source);
  same("API subject source",I.api.subject.source,I.pins.source);
  same("API subject complete text",I.api.subject.source_text,I.source);
  same("API subject module",I.api.subject.module,mod);
  same("only accepted Recognizer direct import",imported(I.source),[parent]);
  same("API imports",I.api.subject.imports,[parent]);
  same("nine own declarations",I.api.own_declarations.map(d=>d.name),names);
  same("five theorem audits",audits(I.source),names.slice(4));
  same("API five qualified audits",I.api.ordered_audits,names.slice(4).map(n=>mod+"."+n));
  check("no source evaluation or placeholder declarations",!/(^|\n)\s*(#eval|axiom |opaque )|\b(sorry|admit|native_decide)\b/.test(I.source));
  check("original source options retained",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"].every(s=>I.source.includes(s)));
  for (const d of I.api.own_declarations) {
    const independent=I.independentDeclarations.find(x=>x.name===d.name);
    check("own independent declaration "+d.name,!!independent);
    same("own header "+d.name,d.full_header,independent?.full_header);
    same("own complete defining bytes "+d.name,d.full_declaration,I.source.slice(d.source_start_utf16,d.source_end_utf16));
    same("own source binding "+d.name,d.source,I.pins.source);
    same("own full header identity "+d.name,H.textPin(d.full_header),d.header_identity);
    same("own full declaration identity "+d.name,H.textPin(d.full_declaration),d.declaration_identity);
    same("own qualified name "+d.name,d.qualified_name,mod+"."+d.name);
  }
  same("driver exact UTF8 identity",H.textPin(I.driver),I.pins.driver);
  same("driver API source",I.api.public_type_audit.source,I.pins.driver);
  same("driver API complete text",I.api.public_type_audit.source_text,I.driver);
  same("driver sole subject import",imported(I.driver),[mod]);
  check("driver noncomputable scope",I.driver.includes("noncomputable section"));
  check("driver child namespace",I.driver.includes("namespace "+mod));
  check("driver no conflicting arithmetic namespace open",!I.driver.includes("open P196.OriginalArithmeticGuard"));
  same("driver source audit order",audits(I.driver),I.api.ordered_audits);
  same("driver API audit order",I.api.public_type_audit.ordered_audits,I.api.ordered_audits);
  same("driver API public count",I.api.public_type_audit.public_type_count,9);
  const examples=[...I.driver.matchAll(/^example\b[\s\S]*?(?=\nexample\b|\nend\b)/gm)].map(m=>m[0].trim());
  same("driver actual example count",examples.length,9);
  for(let k=0;k<9;k++){
    const e=examples[k]||""; const cut=e.indexOf(":="); const d=I.api.own_declarations[k];
    const expected=d.full_header.replace(/^(def|theorem)\s+\S+/,"example");
    same("driver complete type "+d.name,ws(e.slice(0,cut)),ws(expected));
    const body=e.slice(cut+2).trim();
    check("driver exact target "+d.name,new RegExp("^"+d.name+"(?:\\s|$)").test(body));
  }
  same("closure container pin",I.api.complete_source_closure.container,I.pins.closure);
  same("closure JSON location",I.api.complete_source_closure.json_path,["modules"]);
  same("closure count",I.closure.modules.length,13);
  same("reference closure module set",I.closure.modules.map(u=>u.module).sort(),I.referenceSources.map(u=>u.module).sort());
  check("closure unique modules",new Set(I.closure.modules.map(u=>u.module)).size===13);
  const project=[],sdk=[];
  for(const u of I.closure.modules){
    const r=refByModule.get(u.module);
    same("whole source bytes "+u.module,H.textPin(u.source_text),u.source);
    same("independently retained source "+u.module,u.source,r?.source);
    same("independently retained full text "+u.module,u.source_text,r?.source_text);
    same("literal imports "+u.module,u.imports,imported(u.source_text));
    for(const dep of imported(u.source_text)) (byModule.has(dep)?project:sdk).push([u.module,dep]);
  }
  same("exact 15 project edges",project.length,15);
  same("complete project edge set",sortEdges(I.api.graph.project_edges),sortEdges(project));
  same("independent project edge set",sortEdges(project),sortEdges(I.referenceProjectEdges));
  same("exact SDK edge",sdk,[["P196.Foundations.LychrelDigitSums","Std"]]);
  same("API SDK edge",I.api.graph.sdk_edges,sdk);
  same("topological node set",I.api.graph.topological_order.slice().sort(),I.closure.modules.map(u=>u.module).sort());
  check("topological dependency order",project.every(([a,b])=>I.api.graph.topological_order.indexOf(b)<I.api.graph.topological_order.indexOf(a)));
  same("no graph missing",I.api.graph.missing,[]);
  same("no graph cycles",I.api.graph.cycles,[]);
  same("direct contract count",I.api.direct_defining_contracts.length,45);
  check("direct contract uniqueness",new Set(I.api.direct_defining_contracts.map(d=>d.qualified_name)).size===45);
  for(const d of I.api.direct_defining_contracts){
    const u=byModule.get(d.module);
    check("direct supplier included "+d.qualified_name,!!u);
    same("direct source pin "+d.qualified_name,d.source,u?.source);
    same("direct exact defining bytes "+d.qualified_name,d.full_declaration,u?.source_text.slice(d.source_start_utf16,d.source_end_utf16));
    check("direct header literal prefix "+d.qualified_name,d.full_declaration.startsWith(d.full_header));
    same("direct complete header identity "+d.qualified_name,H.textPin(d.full_header),d.header_identity);
    same("direct complete declaration identity "+d.qualified_name,H.textPin(d.full_declaration),d.declaration_identity);
  }
  same("twelve actual provider rows",I.api.current_provider_catalogue.length,12);
  check("unique provider modules",new Set(I.api.current_provider_catalogue.map(p=>p.module)).size===12);
  for(const p of I.api.current_provider_catalogue){
    const r=I.referenceProviders.find(x=>x.module===p.module);
    same("independent actual source "+p.module,p.source,r?.source);
    same("independent actual object "+p.module,p.object,r?.object);
    same("current actual status "+p.module,p.status,r?.status);
    same("complete qualified actual provider row "+p.module,p,r);
    same("provider versus whole source "+p.module,p.source,byModule.get(p.module)?.source);
  }
  same("no pending external providers",I.api.current_pending_prerequisites,[]);
  same("addition inverse source pin",I.inverse.after_source,I.pins.source);
  same("addition inverse full new text",I.inverse.after_source_text,I.source);
  same("addition inverse empty old text",I.inverse.before_source_text,"");
  same("addition inverse provider count",I.inverse.unchanged_provider_sources.length,12);
  for(const p of I.inverse.unchanged_provider_sources){
    const r=I.referenceProviders.find(x=>x.module===p.module);
    same("inverse preserved source "+p.module,p.source,r?.source);
    same("inverse preserved object "+p.module,p.object,r?.object);
  }
  same("API inverse pin",I.api.whole_inverse,I.pins.inverse);
  same("API work pin",I.api.work,I.pins.work);
  same("API author checks pin",I.api.checks,I.pins.author_checks);
  same("author reported comparisons",I.api.checks_count,170);
  same("actual author comparison rows",I.authorChecks.length,170);
  check("author rows all pass",I.authorChecks.every(c=>c.pass===true));
  same("source remains uncompiled",I.api.status,"SOURCE_ONLY_UNCOMPILED");
  same("source execution remains zero",I.api.source_execution,0);
  same("provider replay remains zero",I.api.provider_replay,0);
  same("ref actions remain zero",I.api.ref_actions,0);
  check("no old DFA acceptance inference",I.api.scope.old_DFA_acceptance_inferred===false);
  check("no closed or safe inference",I.api.scope.closed_or_safe_claim===false);
  check("finite determinization reused",I.api.scope.determinization_reproof===false);
  check("forward-image semantics reused",I.api.scope.forward_image_reproof===false);
  check("global original target remains open",I.api.scope.global_P196==="OPEN");
  const fileToPin={"Preimage.lean.txt":"source","PublicTypes.lean.txt":"driver","API.json":"api","SOURCE_CLOSURE.json":"closure","WHOLE_INVERSE.json":"inverse","WORK.json":"work","CHECKS.json":"author_checks","INDEX.json":"index"};
  same("author map eight leaves",I.map.length,8);
  check("author map unique paths",new Set(I.map.map(e=>e.path)).size===8);
  for(const e of I.map){
    const base=e.path.split("/").pop(),pk=fileToPin[base];
    same("map path "+base,e.path,I.index.root+"/"+base);
    same("map object "+base,e.sha,I.pins[pk]?.git_blob);
    same("map regular mode "+base,e.mode,"100644");
    same("map blob type "+base,e.type,"blob");
  }
  for(const k of ["source","driver","api","closure","inverse","work"])same("index "+k,I.index[k],I.pins[k]);
  same("index author checks",I.index.checks,I.pins.author_checks);
  same("index public types",I.index.public_types,9);same("index audits",I.index.audits,5);
  return {schema:"P196_PREIMAGE_DISTINCT_STATIC_CHECKS_V1",comparison_count:checks.length,failed_count:checks.filter(c=>!c.pass).length,checks,source_execution:0,provider_replay:0,finite_certificate_evaluation:0,ref_actions:0};
}