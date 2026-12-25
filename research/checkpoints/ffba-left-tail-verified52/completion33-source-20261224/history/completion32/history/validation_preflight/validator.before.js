
function validateCompletion32SourcePacket(packet) {
  const checks=[];
  const check=(name,passed,detail)=>{checks.push({name,passed:!!passed,...(detail===undefined?{}:{detail})});};
  const read=path=>{if(typeof packet[path]!=="string")throw Error("Missing text: "+path);return packet[path];};
  const obj=path=>JSON.parse(read(path));
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const m=obj("manifest.json"),r=obj("registry.json").Completion32;
  const core=obj("context/accepted461_core.json"),context=obj("context/completion31_original_bindings.json");
  const gate=obj("lineage/original31/gate_receipt.json");
  const prior=obj("history/completion31/manifest.json");
  const priorRows=new Map(prior.targets.map(x=>[x.module,x]));
  const priorStatements=new Map(obj("history/completion31/endpoint_statements.json").map(x=>[x.name,x]));
  const accepted=new Map(core.pairs.map(x=>[x.module,x]));
  const selected=new Map(m.targets.map((x,i)=>[x.module,{...x,index:i}]));
  const gateRows=new Map(gate.targets.map(x=>[x.module,x]));
  const statements=obj("endpoint_statements.json"),byEp=new Map(statements.map(x=>[x.name,x]));
  const coverage=obj("module_review_coverage.json"),byCoverage=new Map(coverage.map(x=>[x.module,x]));
  check("Exact accepted461 core",sha256(read("context/accepted461_core.json"))==="b9b6f42f571d3e979fa1b1615b8c49ffaf5502055b5ae1cda837623e68ad6ab5");
  check("Exact original31 context",sha256(read("context/completion31_original_bindings.json"))==="3e7dd41c330c7049c4fb6e2d33b72605edd0112effe3745184a1f5e1f7cd028f");
  check("Exact original31 gate",sha256(read("lineage/original31/gate_receipt.json"))==="8685b49d1f146cd4f8387cc67acde2982e83f0eef4b2ba0604151be79a75ec8c");
  check("Exact Root original31 review",sha256(read("lineage/original31/root_original_review.json"))==="e430bbc9af307a54e0329323f4c4fe39af4128485b3b00a52ae7e3bce2453823");
  check("461 unique accepted tuples",core.pairs.length===461&&accepted.size===461);
  const passed=gate.targets.filter(x=>x.status==="PASSED");
  check("Original31 partition",passed.length===17&&gate.failed_modules.length===6&&gate.blocked_modules.length===22&&passed.reduce((n,x)=>n+x.endpoints.length,0)===28);
  check("Ordered accepted increment",eq(core.pairs.slice(444).map(x=>[x.module,x.source_sha256,x.object_sha256]),passed.map(x=>[x.module,x.source_sha256,x.object_sha256])));
  check("Whole original31 gate remains failed",context.whole_original_gate_passed===false);
  check("33 selected modules",m.targets.length===33&&selected.size===33&&eq(r.modules,m.targets.map(x=>x.module)));
  check("63 endpoint audits",r.endpoints.length===63&&new Set(r.endpoints).size===63&&statements.length===63&&eq(r.endpoints,m.targets.flatMap(x=>x.endpoints)));
  check("All accepted modules excluded",m.targets.every(x=>!accepted.has(x.module)));
  let sourceBytes=0,unchanged=0,repaired=0,preventive=0,added=0,oldHeaders=0;
  const directNames=new Set(),importedSelected=new Set();
  for(const t of m.targets) {
    const s=read(t.source_path),p=inspectLeanSource(s),old=priorRows.get(t.module),g=gateRows.get(t.module);
    sourceBytes+=utf8(s).length;
    check(t.module+" exact source pin",sha256(s)===t.source_sha256&&utf8(s).length===t.source_utf8_bytes);
    check(t.module+" exact imports and audit order",eq(p.imports,t.imports)&&eq(p.audits,t.endpoints));
    check(t.module+" exact target path",t.target_source_path===t.module.replaceAll(".","/")+".lean"&&t.source_path==="source_text/"+t.target_source_path+".txt");
    check(t.module+" no local proof placeholders",!/\b(sorry|admit)\s*(?:\n|$)/m.test(s)&&!/\bunsafe\s+(theorem|def)\b/.test(s));
    for(const im of p.imports) {
      const v=selected.get(im);
      if(v){importedSelected.add(im);check(t.module+" selected import order "+im,v.index<t.index);}
      else if(accepted.has(im))directNames.add(im);
      else check(t.module+" approved toolchain import "+im,m.external_toolchain_imports.includes(im));
    }
    const c=byCoverage.get(t.module);
    check(t.module+" source review coverage",!!c&&c.source_sha256===t.source_sha256&&c.reviews.length>0);
    if(c)for(const rv of c.reviews)check(t.module+" review pin "+rv.path,sha256(read(rv.path))===rv.sha256);
    for(const ep of p.audits) {
      const d=p.declarations[ep],e=byEp.get(ep);
      const h=d?.header.replace(/\s*:=\s*$/,"");
      check(ep+" complete current header",!!d&&!!e&&e.module===t.module&&e.source_sha256===t.source_sha256&&e.header===h&&e.header_sha256===sha256(h)&&r.endpoint_modules[ep]===t.module);
      if(old){const before=priorStatements.get(ep);check(ep+" original31 audited header preserved",!!before&&before.header===h);oldHeaders++;}
    }
    const scope=t.provenance.scope;
    if(scope==="unchanged_completion31_blocked_source") {
      unchanged++;check(t.module+" exact original blocked bytes",g?.status==="BLOCKED_MISSING_ACCEPTED_IMPORTS"&&old.source_sha256===t.source_sha256&&g.source_sha256===t.source_sha256);
    } else if(scope==="repaired_actual_completion31_failure") {
      repaired++;
      const base="lineage/original31/"+t.module.split(".").pop()+"/";
      const before=read(base+"source.before.lean.txt"),receipt=obj(base+"receipt.json"),record=obj(base+"gate_record.json"),log=read(base+"compile.log"),bp=inspectLeanSource(before);
      check(t.module+" exact original failed source",g?.status==="FAILED_NOT_ACCEPTED"&&sha256(before)===g.source_sha256&&sha256(before)===old.source_sha256&&receipt.source_sha256===g.source_sha256);
      check(t.module+" exact original receipt and compile log",sha256(read(base+"receipt.json"))===g.builder_receipt_sha256&&receipt.steps.find(x=>x.name==="compile").log_sha256===sha256(log)&&receipt.passed===false);
      check(t.module+" original gate record preserved",eq(g,record));
      check(t.module+" all prior declarations and options unchanged",Object.entries(bp.declarations).every(([n,d])=>p.declarations[n]?.header===d.header)&&eq(bp.imports,p.imports)&&eq((before.match(/^set_option.*$/gm)||[]),(s.match(/^set_option.*$/gm)||[])));
    } else if(scope==="preventive_completion31_blocked_successor") {
      preventive++;
      const before=read("history/preventive/"+t.module.split(".").pop()+"/history/source.before.lean"),bp=inspectLeanSource(before);
      check(t.module+" preventive original blocked status",g?.status==="BLOCKED_MISSING_ACCEPTED_IMPORTS"&&sha256(before)===g.source_sha256&&t.provenance.own_compile_failure_claimed===false);
      check(t.module+" preventive complete headers and imports unchanged",Object.entries(bp.declarations).every(([n,d])=>p.declarations[n]?.header===d.header)&&eq(bp.imports,p.imports));
    } else {
      added++;check(t.module+" reviewed new module was not requested in31",scope.startsWith("new_reviewed")&&!gateRows.has(t.module));
    }
  }
  const roots=m.targets.filter(x=>!importedSelected.has(x.module)).map(x=>x.module);
  const direct=m.accepted_direct_dependencies;
  check("Exact 25 accepted direct tuples",direct.length===25&&directNames.size===25&&direct.every(x=>directNames.has(x.module)&&eq(x,accepted.get(x.module))));
  check("Exact four terminal registry roots",roots.length===4&&eq(roots,m.selection_revision.registry_roots));
  check("Selected source UTF8 bytes",sourceBytes===257422);
  check("Selection partition",repaired===6&&unchanged===21&&preventive===1&&added===5);
  check("Original pending targets selected once",m.targets.filter(x=>gateRows.has(x.module)).length===28&&gate.targets.filter(x=>x.status!=="PASSED").every(x=>selected.has(x.module)));
  check("52 original pending audited headers preserved",oldHeaders===52);
  check("Current strengthened B10 source",selected.get("P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoSevenPhaseSeven")?.source_sha256==="36ae5c1675f7f66dcee64facfcf76b1b45233f70f3dbc6ddec0bf56b13fe46bb");
  check("Current repaired SevenEight dependency",selected.get("P196.UniformCapLeftTailDynamics.RootEightPhaseSevenEightComplete")?.source_sha256==="95f0e8e9961cd17eb01d7a23a88494275442382402975dd63f8eb6246440a1c5");
  check("Current preventive Forty consumer",selected.get("P196.UniformCapLeftTailDynamics.RootEightPhaseFortyTerminal")?.source_sha256==="778551cd06b86855505a36ef1edb21b241f41c0f918e6be19fe9940d8b4bf5b2");
  const failures=checks.filter(x=>!x.passed);
  return {schema:"p196-completion32-source-text-validation/v1",status:failures.length?"FAIL_CLOUD_TEXT_DATA_ONLY":"PASS_CLOUD_TEXT_DATA_ONLY",execution_context:"CLOUD_V8_TEXT_ONLY_NATIVE_ENVIRONMENT_OFFLINE",check_count:checks.length,failures,checks,modules:m.targets.length,endpoints:r.endpoints.length,source_utf8_bytes:sourceBytes,accepted_pairs:core.pairs.length,registry_roots:roots,direct_accepted_dependencies:direct.length,repaired_original_failures:repaired,unchanged_original_blocks:unchanged,preventive_original_blocks:preventive,new_reviewed_modules:added,compiler_calls:0,checker_calls:0,numeric_queries:0,intake_calls:0,accepted_object_reads:0,all_selected_native_gates:"PENDING",p196_decided:false};
}
