function buildGapEightGate(sources, baseline, baselineIndex, plan, gitHash) {
  if(sources.length!==2||sources.some(s=>!s.blob||!s.module||s.endpoints.length!==1))
    throw Error("Two concrete reviewed sources required before finalization");
  const files={...baseline}, edits=[];
  function replace(kind,label,from,to,expected) {
    if(from===to)throw Error(label+": unchanged stage");
    const old=files[kind], positions=[];
    let p=0;
    while((p=old.indexOf(from,p))!==-1){positions.push(p);p+=from.length;}
    if(expected!==undefined&&positions.length!==expected)
      throw Error(kind+"/"+label+": occurrence count "+positions.length+" expected "+expected);
    if(positions.length===0)throw Error(kind+"/"+label+": missing source text");
    const pieces=[];let cursor=0;
    for(const pos of positions){pieces.push(old.slice(cursor,pos),to);cursor=pos+from.length;}
    pieces.push(old.slice(cursor));const fresh=pieces.join("");
    edits.push({kind,label,from,to,positions,before:gitHash(old),after:gitHash(fresh)});
    files[kind]=fresh;
  }
  const modules=sources.map(s=>s.module),blobs=Object.fromEntries(sources.map(s=>[s.module,s.blob]));
  const imports=Object.fromEntries(sources.map(s=>[s.module,s.imports]));
  const endpoints=Object.fromEntries(sources.map(s=>[s.module,s.endpoints]));
  const audits=sources.flatMap(s=>s.endpoints),fieldCounts=sources.map(s=>s.output_fields);
  const fieldDescription=fieldCounts.join("/")+"-field";
  const oldStem="two-seven-seven-seven-long-strip-incoming-control";
  const newStem="two-seven-seven-seven-gap-eight-control";
  const oldProject="Actual196ZeroGapTwoSevenSevenSevenLongStripIncomingControl";
  const scope="The base"+fieldCounts[0]+"-field endpoint certifies the complete gap-eight F8/exit10 physical history, nine canonical reverse-add steps, all eight pair joins, the2777 and fifth-entry profiles, the final low row, and11-divisibility. The"+fieldCounts[1]+"-field incoming extension provides a concrete earlier edge to a different canonical realization of the SAME qColumns, preserves the full downstream history, and retains113 base fields while replacing exactly six seed-related fields and adding eleven parent fields. Neither endpoint asserts original196 occurrence or a preimage of the base endpoint's exact seed numeral.";
  const evidence="Two fresh gap-eight control modules each receive one first official SAME-object replay and one complete endpoint audit ("+fieldCounts.join(" and ")+" output fields). Foundation is the sole old imported module; the incoming extension imports the freshly compiled base control. Eleven accepted original modules remain restored custody; all77 products retain original bytes and filesystem identities. The genuine5350-byte original ZeroMarkerControl ledger preserves both parent keys and every earlier Exit/Sixth/Nine/PROFILE/NG/Control historical key, with Foundation absent. Complete original ZeroMarkerControl2/2/3 and the nested official acceptance chain remain authenticated; no accepted-input build/replay or synthetic ledger entry is permitted.";
  const newMeta=[
    "INCOMING_MODULES = "+JSON.stringify(modules,null,4),
    "INCOMING_BLOBS = "+JSON.stringify(blobs,null,4),
    "INCOMING_IMPORTS = "+JSON.stringify(imports,null,4),
    "INCOMING_ENDPOINTS = "+JSON.stringify(endpoints,null,4),
    "INCOMING_AUDITS = "+JSON.stringify(audits,null,4),
    ""
  ].join("\n");
  const c=files.core,metaStart=c.indexOf("INCOMING_MODULES = ["),metaEnd=c.indexOf("INCOMING_ACCEPTED_MODULES =",metaStart);
  replace("core","five fresh source/import/endpoint declarations",c.slice(metaStart,metaEnd),newMeta,1);
  replace("core","sole old imported module",
    "INCOMING_IMPORTED_MODULES = [FOUNDATION, LOOKAHEAD_MODULES[1]]",
    "INCOMING_IMPORTED_MODULES = [FOUNDATION]",1);
  for(const kind of ["core","preflight","checker","collector","workflow"]){
    replace(kind,"packet/runtime names",oldStem,newStem);
    const n=(files[kind].match(new RegExp(oldProject,"g"))||[]).length;
    if(n)replace(kind,"project name",oldProject,plan.project,n);
  }
  replace("core","fresh intake success name",
    "EXACT_ACCEPTED_TWO_SEVEN_SEVEN_SEVEN_LONG_STRIP_INCOMING_CONTROL_INPUTS_READY",
    plan.success,1);
  const vStart=files.core.indexOf("def require_incoming_target_pins():"),
    vEnd=files.core.indexOf("def incoming_input_path(",vStart);
  const oldValidator=files.core.slice(vStart,vEnd);
  const secondRequire=oldValidator.indexOf("    require(INCOMING_ACCEPTED_MODULES");
  let validator="def require_incoming_target_pins():\n"+
    "    require(INCOMING_MODULES == "+JSON.stringify(modules)+"\n"+
    "            and INCOMING_BLOBS == "+JSON.stringify(blobs)+"\n"+
    "            and INCOMING_IMPORTS == "+JSON.stringify(imports)+"\n"+
    "            and INCOMING_ENDPOINTS == "+JSON.stringify(endpoints)+"\n"+
    "            and INCOMING_AUDITS == "+JSON.stringify(audits)+",\n"+
    "            \"Exactly two fixed gap-eight roots and two complete"+fieldDescription+" endpoints are required\")\n"+
    oldValidator.slice(secondRequire);
  validator=validator.replace("INCOMING_IMPORTED_MODULES == [FOUNDATION, LOOKAHEAD_MODULES[1]]",
      "INCOMING_IMPORTED_MODULES == [FOUNDATION]")
    .replace("len(INCOMING_IMPORTED_MODULES) == 2","len(INCOMING_IMPORTED_MODULES) == 1")
    .replace("Exact two-module imported subset differs from restored custody",
      "Exact Foundation-only imported subset differs from restored custody")
    .replace("Unexpected incoming53 dependency: ","Unexpected gap-eight dependency: ")
    .replace("Fresh one/imported two dependency closure differs",
      "Fresh two/imported one dependency closure differs");
  replace("core","fresh target validator",oldValidator,validator,1);
  const mainEdits=[
    ["Wrong2777 long-strip incoming53 packet","Wrong2777 gap-eight controls packet"],
    ["2777 long-strip incoming53 manifest","2777 gap-eight controls manifest"],
    ['("expected_fresh_modules", 1), ("expected_fresh_replays", 1)',
     '("expected_fresh_modules", 2), ("expected_fresh_replays", 2)'],
    ['("expected_audited_endpoints", 1)','("expected_audited_endpoints", 2)'],
    ['("expected_imported_project_modules", 2)','("expected_imported_project_modules", 1)'],
    ["isinstance(targets, list) and len(targets) == 1","isinstance(targets, list) and len(targets) == 2"],
    ["Exactly one fixed fresh incoming53 target is required","Exactly two fixed fresh gap-eight targets are required"],
    ["serotine90_incoming53_pinned_parser","serotine90_gap_eight_pinned_parser"],
    ["The fresh source imports only Foundation and the accepted LongStripControl.",
     "The fresh pair imports Foundation and the earlier fresh base control."],
    ["Fresh2777 long-strip incoming53 registry","Fresh2777 gap-eight controls registry"],
    ["Registry must contain exactly one fresh root and one complete53-field endpoint audit",
     "Registry must contain exactly two fresh roots and two complete"+fieldDescription+" endpoint audits"],
    ["len(target_products) == 7 and len(set(target_products)) == 7",
     "len(target_products) == 14 and len(set(target_products)) == 14"],
    ['"imported_dependency_modules": 2','"imported_dependency_modules": 1']
  ];
  for(const [from,to]of mainEdits){
    const first=files.core.indexOf(from),mainAt=files.core.indexOf("def main():");
    if(first<mainAt)throw Error("main edit escaped fresh main: "+from);
    replace("core","main: "+from,from,to,1);
  }
  for(const kind of ["preflight","checker","collector","workflow"]){
    replace(kind,"local intake module label","incoming53_intake","gap_eight_intake",1);
  }
  const preEdits=[
    ["Pin one incoming53 target with two imports and eleven restored original modules.",
     "Pin two gap-eight targets with Foundation-only old imports and eleven restored original modules."],
    ['len(t.INCOMING_IMPORTED_MODULES) == len(t.INCOMING_IMPORTED_KEYS) == 2',
     'len(t.INCOMING_IMPORTED_MODULES) == len(t.INCOMING_IMPORTED_KEYS) == 1'],
    ['manifest["expected_fresh_modules"] == manifest["expected_fresh_replays"] == 1',
     'manifest["expected_fresh_modules"] == manifest["expected_fresh_replays"] == 2'],
    ['manifest["expected_audited_endpoints"] == len(t.INCOMING_AUDITS) == 1',
     'manifest["expected_audited_endpoints"] == len(t.INCOMING_AUDITS) == 2'],
    ['manifest["expected_imported_project_modules"] == 2','manifest["expected_imported_project_modules"] == 1'],
    ['len(manifest["targets"]) == 1','len(manifest["targets"]) == 2'],
    ["Exact incoming53 1/1/1 gate; two actual imports and eleven restored originals; fresh paths absent in direct base.",
     "Exact gap-eight2/2/2 gate; Foundation-only old imports and eleven restored originals; fresh paths absent in direct base."]
  ];for(const [from,to]of preEdits)replace("preflight","scope: "+from,from,to,1);
  const checkEdits=[
    ["Bind one first replay and one complete53-field audit; preserve77 products across eleven restored originals.",
     "Bind two first replays and two complete"+fieldDescription+" audits; preserve77 products across eleven restored originals."],
    ['manifest["expected_imported_project_modules"] == 2','manifest["expected_imported_project_modules"] == 1'],
    ['report["phases"]["build"]["selected_module_count"] == 1','report["phases"]["build"]["selected_module_count"] == 2'],
    ['report["phases"]["axioms"]["endpoint_entries_checked"] == len(t.INCOMING_AUDITS) == 1',
     'report["phases"]["axioms"]["endpoint_entries_checked"] == len(t.INCOMING_AUDITS) == 2'],
    ['replay["module_count"] == replay["requested_replay_count"] == 1',
     'replay["module_count"] == replay["requested_replay_count"] == 2'],
    ['len(intake["target_products_absent"]) == len(target_products) == 7',
     'len(intake["target_products_absent"]) == len(target_products) == 14'],
    ['set(new_keys) == set(t.INCOMING_MODULES) and len(new_keys) == 1',
     'set(new_keys) == set(t.INCOMING_MODULES) and len(new_keys) == 2'],
    ['set(new_products) == target_products and len(new_products) == 7',
     'set(new_products) == target_products and len(new_products) == 14']
  ];for(const [from,to]of checkEdits)replace("checker","scope: "+from,from,to,1);
  const oldEvidence=files.checker.match(/    "evidence_limit": "([^"\n]*)",/)[1];
  const oldScope=files.checker.match(/    "scope_limit": "([^"\n]*)",/)[1];
  replace("checker","acceptance evidence explanation",oldEvidence,evidence,1);
  replace("checker","acceptance mathematical scope",oldScope,scope,1);
  replace("collector","collector purpose",
    "Preserve actual incoming53 output and complete original ZeroMarkerControl authority.",
    "Preserve actual gap-eight control outputs and complete original ZeroMarkerControl authority.",1);
  const oldCollector=files.collector.match(/    "scope": "([^"\n]*)",/)[1];
  const collectorScope="Actual copies only. "+evidence+" Ten restored modules outside the imported closure remain authenticated custody; nine further historical modules remain provenance only. "+scope;
  replace("collector","binding mathematical and custody scope",oldCollector,collectorScope,1);
  const flowEdits=[
    ["Verify Serotine90 two-seven-seven-seven incoming53 long-strip control","Verify Serotine90 two-seven-seven-seven gap-eight controls"],
    ["Require one complete53-field audit and original ZeroMarkerControl authority",
     "Require two complete"+fieldDescription+" audits and original ZeroMarkerControl authority"],
    ["len(m['targets'])==1 and len(m['endpoints'])==1","len(m['targets'])==2 and len(m['endpoints'])==2"],
    ["m['expected_fresh_modules']==m['expected_fresh_replays']==1","m['expected_fresh_modules']==m['expected_fresh_replays']==2"],
    ["m['expected_audited_endpoints']==len(t.INCOMING_AUDITS)==1","m['expected_audited_endpoints']==len(t.INCOMING_AUDITS)==2"],
    ["m['expected_imported_project_modules']==2","m['expected_imported_project_modules']==1"],
    ["len(t.INCOMING_IMPORTED_MODULES)==len(t.INCOMING_IMPORTED_KEYS)==2","len(t.INCOMING_IMPORTED_MODULES)==len(t.INCOMING_IMPORTED_KEYS)==1"],
    ["Two actual imports; eleven restored originals; incoming53 1/1/1; complete original ZeroMarkerControl 2/2/3 authority required.",
     "Foundation-only old imports; eleven restored originals; gap-eight2/2/2; complete original ZeroMarkerControl2/2/3 authority required."],
    ["Run unchanged canonical verifier on the single fresh incoming53 module",
     "Run unchanged canonical verifier on the two fresh gap-eight modules"],
    ["Bind one first replay one complete53-field audit and77 unchanged restored products",
     "Bind two first replays two complete"+fieldDescription+" audits and77 unchanged restored products"],
    ["Upload actual incoming53 long-strip control evidence","Upload actual gap-eight controls evidence"]
  ];for(const [from,to]of flowEdits)replace("workflow","scope: "+from,from,to,1);
  const manifest=JSON.parse(baseline.manifest);
  manifest.base_commit=null;
  manifest.targets=sources.map(s=>({
    module:s.module,source_path:"lean/"+s.module.replaceAll(".","/")+".lean",
    source_git_blob:s.blob,source_checkpoint_path:plan.packet+"/"+s.module.split(".").pop()+".lean.txt",
    imports:s.imports,endpoints:s.endpoints
  }));
  manifest.registry_path="lean/registry.d/"+plan.project+".json";
  manifest.registry_key=plan.project;manifest.workflow_path=plan.workflow;
  manifest.endpoints=audits;manifest.expected_fresh_modules=2;manifest.expected_fresh_replays=2;
  manifest.expected_audited_endpoints=2;manifest.expected_imported_project_modules=1;
  const foundation="P196.Foundations.LychrelDigitSums";
  manifest.imported_dependencies={[foundation]:manifest.accepted_dependencies[foundation]};
  manifest.restorer_source_git_blob=gitHash(files.core);
  replace("manifest","full target metadata delta with unchanged donor custody",files.manifest,JSON.stringify(manifest,null,2)+"\n",1);
  const registry={};
  registry[plan.project]={id:plan.project,title:"Complete gap-eight F8/exit10 controls with a concrete incoming history",
    scope:scope+" Foundation is the sole old imported module. Eleven original modules and77 products remain restored custody with the genuine5350-byte original ZeroMarkerControl partial ledger and all seven ownership registries.",
    roots:modules,modules,endpoints:audits,
    endpoint_modules:Object.fromEntries(sources.flatMap(s=>s.endpoints.map(e=>[e,s.module])))};
  replace("registry","complete exact fresh registry",files.registry,JSON.stringify(registry,null,2)+"\n",1);
  return {files,edits,scope,evidence,modules,blobs,imports,endpoints,audits,manifest,registry};
}
