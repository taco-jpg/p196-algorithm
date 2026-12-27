(function buildWorkflow(old, config, hash) {
  let workflow=old;const groups=[];
  function rep(label,before,after,count=1) {
    if(!before||workflow.split(before).length-1!==count)throw Error("Workflow selector "+label);
    groups.push({label,before,after,count,before_identity:hash(before),after_identity:hash(after)});
    workflow=workflow.split(before).join(after);
  }
  const routeOld="f86-eight18-seven-fourteenth-repaired-native",routeNew="f86-eight18-twelfth-fourteenth-repair-native";
  rep("fresh_route_and_packet",routeOld,routeNew,workflow.split(routeOld).length-1);
  const prefixOld="r64-eight18-seven-fourteenth",prefixNew="r64-eight18-twelfth-fourteenth-repair";
  rep("fresh_physical_roots_and_evidence_names",prefixOld,prefixNew,workflow.split(prefixOld).length-1);
  rep("current_schema","p196-r64-eight18-twelfth-fourteenth-repair-repaired-native-v1","p196-r64-eight18-twelfth-fourteenth-repair-native-v1");
  rep("accepted48_bootstrap_description","Preserve and verify exact forty-seven-input bootstrap","Preserve and verify exact forty-eight-input bootstrap");
  rep("four_target_disabled_description","Disabled or mismatched Eight18 five-module tail gate","Disabled or mismatched Eight18 four-module repaired tail gate");
  rep("four_target_stage_description","Verify Seven through FourteenthJoint: five new modules and five complete endpoints",
    "Verify repaired TwelfthZero through FourteenthJoint: four new modules and four complete endpoints");
  const cstart=workflow.indexOf("          # Reuse the exact Root-admitted ZeroTail source/object; no old proof process.");
  const cend=workflow.indexOf("\n          PY\n      - name: Restore the exact previously exported runtime",cstart);
  if(cstart<0||cend<0)throw Error("Current ZeroTail preseed group absent");
  const oldCache=workflow.slice(cstart,cend);
  let cache=oldCache.replaceAll("ZEROTAIL_MODULE","SEVEN_MODULE").replaceAll("ZEROTAIL_EXPECTED","SEVEN_EXPECTED").replaceAll("ZEROTAIL_FILES","SEVEN_FILES");
  cache=cache.replace('P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenQFiveNineZeroTail',config.row.module);
  const expectedLine=cache.match(/^          SEVEN_EXPECTED = .+$/m)[0];
  cache=cache.replace(expectedLine,"          SEVEN_EXPECTED = json.loads(r'''"+JSON.stringify({source:config.row.source,object:config.row.object})+"''')");
  const filesStart=cache.indexOf("          SEVEN_FILES = {"),filesEnd=cache.indexOf("          previous_specs =",filesStart);
  cache=cache.slice(0,filesStart)+'          SEVEN_FILES = {\n              "source": "accepted_seven/Source.lean.txt",\n              "object": "accepted_seven/OuterElevenTenEightEighteenZeroTwelfthSeven.olean"\n          }\n'+cache.slice(filesEnd);
  cache=cache.replace("previous_specs = (SOURCE_EXPECTED, OBJECT_EXPECTED, *TENTH_EXPECTED.values(), *QFIVE_EXPECTED.values())",
    "previous_specs = (SOURCE_EXPECTED, OBJECT_EXPECTED, *TENTH_EXPECTED.values(), *QFIVE_EXPECTED.values(), *ZEROTAIL_EXPECTED.values())");
  cache=cache.replace("matches[0][0] == 46","matches[0][0] == 47")
    .replaceAll("ZeroTail","Seven").replaceAll("row46","row47")
    .replace("Exact unchanged Eight49, Tenth and QFiveSix cache must precede Seven preseed",
      "Exact unchanged Eight49, Tenth, QFiveSix and ZeroTail cache must precede Seven preseed")
    .replace('packet / "accepted_zero_tail/ROOT_NATIVE_ACCEPTANCE.json", 16596, 16596',
      'packet / "accepted_seven/ROOT_NATIVE_ACCEPTANCE.json", 27015, 27015')
    .replace("cd14973922b0f89bf481a73502e0e8cc7daab8ebfc10dca4582d43777eac6f61",
      "76698ca876b09e815f42ac4c479d9579be658dbf1e89139eb18a81d2e8a8c51f")
    .replace("p196-exact-root-accepted-zero-tail-cache-preseed-v1","p196-exact-root-accepted-seven-cache-preseed-v1")
    .replace("737e1e0ed6a7d3c3aa5d3bbeed31aba769ee442d","8d7ee726bbca1c4dd3ae6cddbdaac75e507106f7");
  rep("seven_original_source_object_cache_preseed",
    "\n          PY\n      - name: Restore the exact previously exported runtime",
    "\n"+cache+"\n          PY\n      - name: Restore the exact previously exported runtime");
  const allowed=workflow.match(/^          allowed_objects=.+$/m)[0];
  const native=prefixNew+"-native";
  rep("four_new_objects_only",allowed,"          allowed_objects={"+
    config.targets.map(t=>JSON.stringify(native+"/objects/"+t.module.replaceAll(".","/")+".olean")).join(",")+"}");
  const start=workflow.indexOf("          text_targets={"),end=workflow.indexOf("          try:\n              texts={}",start);
  if(start<0||end<0)throw Error("Projection map absent");
  const oldMap=workflow.slice(start,end),projection={};
  projection[prefixNew+"-bootstrap.log"]=null;
  for(const t of config.targets){
    const short=t.module.split(".").at(-1);
    projection[native+"/objects/"+t.module.replaceAll(".","/")+".olean"]=null;
    projection[native+"/lean/"+t.module.replaceAll(".","/")+".lean"]={bytes:t.source_bytes,sha256:t.source_sha256};
    projection[native+"/lean/Audits/"+short+".lean"]={bytes:t.audit_bytes,sha256:t.audit_sha256};
    for(const stage of ["compile","official_replay","imported_audit"])projection[native+"/evidence/"+short+"."+stage+".log"]=null;
  }
  projection[native+"/evidence/run.json"]=null;projection[native+"-export-manifest.json"]=null;
  const map="          text_targets={\n"+Object.entries(projection).map(([k,v])=>
    "              "+JSON.stringify(k)+":"+(v===null?"None":JSON.stringify(v))+",").join("\n")+"\n          }\n";
  rep("exact_repaired_four_source_audit_projection",oldMap,map);
  let inverse=workflow;
  for(const g of [...groups].reverse()){if(inverse.split(g.after).length-1!==g.count)throw Error("Workflow inverse "+g.label);inverse=inverse.split(g.after).join(g.before);}
  if(inverse!==old)throw Error("Workflow whole inverse mismatch");
  return {workflow,groups,cache,projection,original_cache_group:oldCache,outer_minutes:360};
})
