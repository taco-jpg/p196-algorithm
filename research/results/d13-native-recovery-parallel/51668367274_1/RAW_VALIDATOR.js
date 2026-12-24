function validateLaneRaw(lane, raw, pins, expected, hash) {
  const fail = (m) => { throw new Error(m); };
  const check = (p,m) => { if(!p) fail(m); };
  const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const read = n => { check(typeof raw[n] === "string", "missing raw "+n); return raw[n]; };
  const json = n => JSON.parse(read(n));
  const m = json("strict-object-verification.json"), rm = json("receipt_manifest.json");
  check(m.lane===lane && m.source_commit===expected.source_commit && m.branch===expected.branch,"source/lane binding");
  check(m.manifest_sha256===expected.pins_sha256,"manifest binding");
  check(hash(read("source_pins.json")).sha256===expected.pins_sha256,"raw pins hash");
  check(same(json("source_pins.json"),pins),"raw pins value");
  check(same(m.modules,pins.modules),"148 exact accepted records");
  check(Object.keys(m.modules).length===148,"accepted module count");
  check(m.dependency_compilation===false && m.dependency_replays_repeated===false && m.old_receipts_rebound===false,"no old proof work");
  check(m.graph_query_invocations===0,"no graph work");
  check(m.compiler_sha256===pins.expected_compiler_sha256 && m.checker_sha256===pins.expected_checker_sha256 && m.checker_commit===pins.checker_source_commit,"runtime identities");
  check(m.single_complete_import_root===true && m.LEAN_NUM_THREADS==="1","runtime environment");
  check(same(m.target_order,pins.target_order) && same(m.target_source_bindings,pins.targets),"target source map");
  check(same(m.interrupted_native_attempts,pins.interrupted_native_attempts),"unknown native records");
  const pre=json("preflight.json");
  check(pre.status==="passed" && pre.verified_dependency_count===148 && pre.input_files===Object.keys(pins.files).length,"preflight counts");
  check(pre.source_commit===expected.source_commit && pre.lane===lane,"preflight context");
  check(rm.source_commit===expected.source_commit && String(rm.run_id)===String(expected.run_id) && String(rm.run_attempt)==="1" && rm.lane===lane,"report identity");
  check(rm.status===m.status && same(rm.completed_targets,m.completed_targets),"report actual status");
  for(const [n,h] of Object.entries(rm.sha256)) check(hash(read(n)).sha256===h,"receipt raw hash "+n);
  check(same(m.completed_targets,pins.target_order.slice(0,m.completed_targets.length)),"completed prefix");
  const axioms = (txt,names) => {
    const found={};
    for(const match of txt.matchAll(/'([^']+)' depends on axioms: \[([^\]]*)\]/g)) if(names.includes(match[1])) {
      check(!(match[1] in found),"duplicate audit "+match[1]);
      found[match[1]]=match[2].split(",").map(x=>x.trim()).filter(Boolean);
    }
    for(const match of txt.matchAll(/'([^']+)' does not depend on any axioms/g)) if(names.includes(match[1])) {
      check(!(match[1] in found),"duplicate axiom-free audit "+match[1]); found[match[1]]=[];
    }
    check(same(Object.keys(found).sort(),[...names].sort()),"audit endpoint inventory");
    for(const a of Object.values(found)) check(a.every(x=>["propext","Classical.choice","Quot.sound"].includes(x)),"forbidden axiom");
    return found;
  };
  const completed=[],rows=[];
  for(let i=0;i<pins.target_order.length;i++){
    const name=pins.target_order[i],b=pins.targets[name],t=m.targets[name];
    if(!t){ check(i>=m.completed_targets.length,"missing completed target"); continue; }
    check(same(json("target-"+i+".json"),t),"standalone target exact "+name);
    check(t.module===name && t.source_sha256===b.source_sha256 && same(t.endpoints,b.endpoints),"target bindings "+name);
    check(t.source.endsWith("/payload/"+b.source) && t.object.endsWith("/payload/"+b.object),"actual target paths");
    check(same(t.completed_predecessors,pins.target_order.slice(0,i)),"predecessor order");
    check(same(t.predecessor_objects,Object.fromEntries(pins.target_order.slice(0,i).map(p=>[p,m.targets[p].object_sha256]))),"predecessor object binding");
    for(const [field,stem] of [["build","strict-build-"],["replay","official-same-object-replay-"],["endpoint_audit","audit-imported-endpoints-"]]) if(t[field]){
      const a=t[field],label=stem+i;
      check(a.name===label && same(json(label+".json"),a),"standalone action "+label);
      check(m.actions.filter(x=>x.name===label).length===1 && same(m.actions.find(x=>x.name===label),a),"master action "+label);
      check(hash(read(label+".log")).sha256===a.log_sha256,"actual log "+label);
      check(a.cpu_limit_seconds===1200 && a.wall_limit_seconds===1210 && a.address_space_limit_bytes===8589934592,"action limits");
      check(Array.isArray(a.cpu_affinity)&&a.cpu_affinity.length===1 && a.LEAN_NUM_THREADS==="1" && a.LEAN_PATH===m.LEAN_PATH,"action environment");
      check(a.cwd===t.source.slice(0,t.source.indexOf("/payload/"))+"/payload/sources","action cwd");
    }
    if(t.status!=="passed"){rows.push({module:name,status:t.status,stage:t.stage,object_sha256:t.object_sha256??null,error:t.error??null}); continue;}
    check(t.stage==="complete" && t.source_unchanged===true && t.object_unchanged===true && t.object_unchanged_after_replay===true && t.strict_object_and_replayed_object_identical===true,"same-object target flags");
    for(const field of ["build","replay","endpoint_audit"]) check(t[field]?.exit_code===0 && t[field].status==="passed" && t[field].wall_timeout===false,"actual passed action "+field);
    check(same(t.build.command,[m.compiler,"-j1","-DwarningAsError=true","-o",t.object,t.source]),"strict exact command");
    check(same(t.replay.command,[m.checker,name]),"official same-object command");
    const audit="import "+name+"\n"+b.endpoints.map(e=>"#print axioms "+e+"\n").join("");
    check(read("AuditTarget"+i+".lean")===audit && hash(audit).sha256===t.audit_source_sha256,"exact imported audit source");
    check(same(t.endpoint_audit.command,[m.compiler,"-j1","-DwarningAsError=true",t.source.slice(0,t.source.indexOf("/payload/"))+"/AuditTarget"+i+".lean"]),"audit command");
    check(same(axioms(read("strict-build-"+i+".log"),b.endpoints),t.build_axioms),"build axiom parsing");
    check(same(axioms(read("audit-imported-endpoints-"+i+".log"),b.endpoints),t.axioms) && same(t.axioms,t.build_axioms),"imported axiom parsing");
    completed.push(name);rows.push({module:name,status:t.status,source_sha256:t.source_sha256,object_sha256:t.object_sha256,build_seconds:t.build.seconds,replay_seconds:t.replay.seconds,audit_seconds:t.endpoint_audit.seconds,axioms:t.axioms});
  }
  check(same(completed,m.completed_targets),"raw completed targets");
  if(m.status==="passed") check(same(completed,pins.target_order)&&m.all_input_bytes_unchanged===true&&m.strict_objects_and_replayed_objects_identical===true,"passed master flags");
  const guard=json("EXECUTION_GUARD.json");
  check(guard.invocations===1&&guard.lane===lane&&guard.source_commit===expected.source_commit&&guard.receipt_sha256===hash(read("strict-object-verification.json")).sha256,"durable execution guard");
  return {status:"RAW_RECEIPT_VALIDATION_PASS_OBJECT_BYTES_STILL_SEPARATE",lane,master_status:m.status,completed_targets:completed,targets:rows,master_sha256:hash(read("strict-object-verification.json")).sha256,graph_queries:0};
}