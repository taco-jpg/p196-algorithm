
function checkOriginalGuard(ctx,H){
 const {c,m,s,a,w,history,consumption,sourceRows,drivers,donorBodies,pins}=ctx;
 const checks=[];function ck(name,ok){checks.push({name,pass:!!ok});if(!ok)throw Error(name);}
 for(const [label,data] of [["manifest",m],["selection",s],["authority",a]])ck(label+": full serialized pin",H.equal(H.textPin(JSON.stringify(data,null,2)+"\n"),pins[label]));
 ck("controller manifest pin",c.includes("MANIFEST_PIN="+JSON.stringify(pins.manifest)));
 ck("controller authority pin",c.includes("AUTHORITY_PIN="+JSON.stringify(pins.authority)));
 ck("workflow controller pin",w.includes("CONTROLLER_PIN="+JSON.stringify(pins.controller)));
 ck("manifest selection",H.equal(m.selection,pins.selection));
 ck("authority manifest",H.equal(a.manifest,pins.manifest));
 ck("authority selection",H.equal(a.selection,m.selection));
 ck("disabled authority",a.execution_authorized===false&&a.status==="DISABLED_PENDING_ROOT_FREEZE");
 ck("disabled controller",c.includes('PLAN_STATUS="DISABLED_PENDING_ROOT_FREEZE"'));
 ck("same selection full rows",H.equal(s.build_order,m.build_order));
 ck("exact17/13/4",m.build_order.length===17&&m.build_order.slice(0,13).every(x=>x.role==="dependency_cache_rebuild")&&m.build_order.slice(13).every(x=>x.role==="new_guard_source"));
 ck("raw source counts",m.build_order.reduce((n,x)=>n+x.source.bytes,0)===433579);
 ck("source audit count",m.build_order.reduce((n,x)=>n+x.audits.length,0)===280);
 const by=new Map(history.records.map(x=>[x.module,x])),seen=new Set();
 for(let i=0;i<17;i++){
  const t=m.build_order[i],r=sourceRows[i];
  ck(t.module+": whole source pin",H.equal(t.source,r.pin));
  ck(t.module+": literal options",H.equal(t.options,r.raw.split("\n").filter(x=>x.startsWith("set_option "))));
  ck(t.module+": literal audit commands",H.equal(t.literal_ordered_audits,r.raw.split("\n").filter(x=>x.startsWith("#print axioms "))));
  ck(t.module+": exact module path",t.relative_source===t.module.replaceAll(".","/")+".lean");
  ck(t.module+": topological",t.imports.every(x=>["Std","Lean"].includes(x)||seen.has(x)));seen.add(t.module);
  if(i<13){ck(t.module+": whole historical row",H.equal(t.historical_reference,by.get(t.module)));ck(t.module+": no old object assumption",t.expected_output_object_identity===null&&t.historical_object_reuse===false);}
  else{ck(t.module+": exact ordinal",t.new_subject_index===i-13);ck(t.module+": current803 absent",!consumption.consumed_source_ids.includes(t.source.git_blob));}
 }
 for(const [name,body] of Object.entries(donorBodies))ck("literal helper "+name,c.includes(body.trimEnd()+"\n"));
 for(const d of drivers){
  ck(d.module+": driver pin",H.equal(H.textPin(d.raw),d.source));
  ck(d.module+": whole identity examples",(d.raw.match(/^example :/gm)||[]).length===d.public_type_count);
  ck(d.module+": exact audit output order",H.equal(d.audits,d.raw.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14))));
 }
 ck("bound current803",c.includes('ledger["count"]==803')&&a.current_consumption_context.git_blob==="84600e8b53a01159c7d3b4a7288729c092ffa789");
 ck("sixGiB",H.equal(m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}));
 ck("fresh cache path",c.includes('imports.mkdir(exist_ok=False)'));
 ck("no archive restore call",!/\b(?:legacy_objects|gzip_object|restore_subset|download_library)\s*\(/.test(c));
 ck("dependency receipt counters",c.includes('"dependency_cache_compiler_invocations":1 if dependency else 0'));
 ck("new module receipt counters",c.includes('"new_guard_source_compiler_invocations":0 if dependency else 1'));
 ck("source process marker ordering",c.indexOf('save(folder/"SOURCE_CONSUMED.json"')<c.indexOf('process=subprocess.Popen(command'));
 ck("fresh successful import promotion",c.includes('if final["status"]=="PASS":\n                final["usable_fresh_object"]=True'));
 ck("dependent skip",c.includes('if blockers:')&&c.includes('"status":"EXPLICIT_UNINVOKED","blocked_imports":blockers'));
 ck("no object mismatch rejection",c.includes('"fresh_object_matches_historical_identity"]=(receipt["candidate_object"]==old)')&&!c.includes('require(receipt["candidate_object"]==old'));
 ck("no source exception retry",!/\brerun\b|\bretry\s*\(/.test(c));
 ck("workflow no checkout",!w.includes("actions/checkout"));
 ck("workflow separate path",w.includes("research/checkpoints/494839-original-guard1/ACTIVATE.json"));
 ck("read only permissions",w.includes("contents: read")&&w.includes("actions: read")&&!w.includes("contents: write"));
 ck("strict whole activation",c.includes('require(activation==expected'));
 ck("first attempt and first run",c.includes('a["run_attempt"]==1')&&c.includes('a["workflow_run_number"]==1'));
 ck("no private transfer",!c.includes("sdmntpr")&&!JSON.stringify(m).includes("download_url")&&!JSON.stringify(a).includes("completion_token"));
 return {schema:"P196_ORIGINAL_GUARD_AUTHOR_STATIC_CHECKS_V1",status:"PASS",comparisons:checks.length,failures:0,checks,execution:"No Lean, source, cache builder, audit driver, controller, or workflow execution."};
}
