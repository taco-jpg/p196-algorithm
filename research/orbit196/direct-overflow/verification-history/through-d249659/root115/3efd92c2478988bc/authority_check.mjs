function verifyCustody(B, expected, pin) {
  const checks=[];
  const ok=(name,condition,detail=null)=>{checks.push({name,passed:!!condition,detail});if(!condition)throw Error(name);};
  const json=k=>JSON.parse(B[k]), eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const id=p=>[p.bytes,p.sha256,p.blob||p.git_blob].join(":");
  const same=(a,b)=>!!a&&!!b&&id(a)===id(b);
  for(const[k,p]of Object.entries(expected))ok("exact_input:"+k,same(pin(B[k]),p));
  const old=json("old124"),A=json("index"),tr=json("three_two_result"),c40=json("config040"),ct=json("config_three_two");
  const three=c40.parents.find(x=>x.module===tr.target.module);
  ok("old124_count",Object.keys(old.providers).length===124);
  ok("literal_three_two_parent_record",!!three&&same(three.source,tr.target.source)&&same(three.object,tr.object));
  const items=[{key:"three_two",row:three,config:ct,carrier:three.locators.object.opaque},{key:"balances",row:A[0],config:c40,carrier:A[0].opaque},{key:"obstruction",row:A[1],config:c40,carrier:A[1].opaque}];
  const additions=Object.fromEntries(items.map(x=>[x.row.module,x.row])),all={...old.providers,...additions};
  ok("three_distinct_new_modules",Object.keys(additions).length===3&&items.every(x=>!old.providers[x.row.module]));
  ok("union127",Object.keys(all).length===127);
  const standard=d=>d==="Lean"||d==="Std"||d.startsWith("Lean.")||d.startsWith("Std.");
  function graph(root){
    const seen=new Set(),active=new Set(),order=[],edges=[];
    function visit(m){if(seen.has(m))return;ok("graph_present:"+root+":"+m,!!all[m]);ok("graph_acyclic:"+root+":"+m,!active.has(m));active.add(m);
      for(const d of all[m].imports){if(standard(d))continue;edges.push([m,d]);visit(d);}
      active.delete(m);seen.add(m);order.push(m);}
    visit(root);return{root,nodes:order,edges};
  }
  const graphs={},limits={address_space_bytes:8589934592,cpu_seconds:1200,wall_seconds:1210,threads:1},allowed=["Classical.choice","Quot.sound","propext"],runtimes=[];
  for(const x of items){
    const k=x.key,r=json(k+"_result"),p=json(k+"_plan");
    ok(k+":result_passed",r.status==="PASSED");
    ok(k+":literal_target_source",same(x.row.source,r.target.source)&&same(pin(B[k+"_source"]),r.target.source));
    ok(k+":literal_object",same(x.row.object,r.object));
    ok(k+":literal_plan",same(pin(B[k+"_plan"]),r.plan));
    ok(k+":literal_config",same(pin(B[k==="three_two"?"config_three_two":"config040"]),r.configuration));
    ok(k+":literal_driver",same(pin(B.driver),r.driver));
    const target=x.config.targets.find(y=>y.module===x.row.module);
    ok(k+":config_target",!!target&&eq(target,r.target));
    const imports=[...B[k+"_source"].matchAll(/^import\s+([^\r\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
    ok(k+":actual_imports",eq(imports,x.row.imports)&&eq(imports,r.target.imports)&&eq(imports,p.imports));
    ok(k+":plan_source_endpoints",same(p.source,x.row.source)&&eq(p.endpoints,r.target.endpoints));
    ok(k+":three_original_gates",eq(r.stages.map(s=>s.name),["strict-build","official-replay","imported-audit"]));
    ok(k+":no_parent_execution",r.provider_compilations===0&&r.provider_replays===0&&p.provider_compilations===0&&p.provider_replays===0);
    ok(k+":original_three_invocations",r.proof_invocations===3&&r.new_object_encodings===0);
    ok(k+":same_object_and_inputs",r.same_object_unchanged===true&&r.input_files_unchanged===true&&eq(r.terminal_identity_errors,[]));
    ok(k+":audit_count",r.audited_public_theorems===r.target.endpoints.length);
    ok(k+":plan_limits",eq(p.limits,limits));
    ok(k+":plan_allowed_axioms",eq([...p.allowed_axioms].sort(),allowed));
    for(const s of r.stages){
      ok(k+":"+s.name+":original_success",s.status==="passed"&&s.exit_code===0&&s.wall_timeout===false);
      ok(k+":"+s.name+":limits",eq(s.limits,limits));
      ok(k+":"+s.name+":whole_log",same(pin(B[k+"_"+s.name+"_log"]),s.log_pin));
      ok(k+":"+s.name+":thread_or_checker",s.name==="official-replay"?s.command.at(-1)===r.target.module:s.command.includes("-j1")&&s.command.includes("-DwarningAsError=true"));
    }
    ok(k+":all_endpoint_axioms",eq(Object.keys(r.build_axioms).sort(),[...r.target.endpoints].sort())&&eq(Object.keys(r.imported_axioms).sort(),[...r.target.endpoints].sort()));
    for(const n of r.target.endpoints)ok(k+":axioms:"+n,r.build_axioms[n].every(a=>allowed.includes(a))&&eq([...r.build_axioms[n]].sort(),[...r.imported_axioms[n]].sort()));
    ok(k+":compiler",p.runtime.compiler.sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&p.runtime.compiler.bytes===8880);
    ok(k+":checker",p.runtime.checker.sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"&&p.runtime.checker.bytes===154840392);
    ok(k+":runtime_manifest",same(p.runtime.original_manifest,pin(B.runtime_manifest)));
    const pairs={};
    for(const[path,f]of Object.entries(p.input_files)){
      const m=path.match(/\/parents\/(sources|lib)\/(P196\/.*)\.(lean|olean)$/);ok(k+":plan_path:"+path,!!m);
      const module=m[2].replaceAll("/","."),field=m[1]==="sources"?"source":"object";(pairs[module]??={module})[field]=f;
    }
    const g=graph(x.row.module),parents=g.nodes.filter(m=>m!==x.row.module);
    ok(k+":minimal_parent_set",eq([...parents].sort(),Object.keys(pairs).sort())&&parents.length===p.native_parent_count);
    for(const[m,row]of Object.entries(pairs)){ok(k+":source_join:"+m,same(row.source,all[m].source));ok(k+":object_join:"+m,same(row.object,all[m].object));}
    graphs[k]={...g,parent_count:parents.length,original_plan_parent_count:p.native_parent_count};
    ok(k+":physical_carrier_identity",same(pin(B[k+"_carrier"]),x.carrier));
    ok(k+":literal_base64_gzip_syntax",/^H4sI[A-Za-z0-9+/]*={0,2}\n$/.test(B[k+"_carrier"]));
    if(k!=="three_two")ok(k+":original_transport_qualifications",x.row.codec==="gzip-base64-literal"&&x.row.accepted_native===true&&x.row.proof_repeated===false&&x.row.transport_newly_encoded_once===true);
    runtimes.push({key:k,compiler:p.runtime.compiler,checker:p.runtime.checker,manifest:p.runtime.original_manifest,limits:p.limits});
  }
  ok("minimal343_is110",graphs.obstruction.nodes.length===110&&graphs.obstruction.parent_count===109);
  ok("minimal343_old_overlap107",graphs.obstruction.nodes.filter(m=>old.providers[m]).length===107);
  const unionTopo=[],done=new Set(),visiting=new Set();
  function allVisit(m){if(done.has(m))return;ok("union_present:"+m,!!all[m]);ok("union_acyclic:"+m,!visiting.has(m));visiting.add(m);for(const d of all[m].imports){if(!standard(d))allVisit(d);}visiting.delete(m);done.add(m);unionTopo.push(m);}
  for(const m of Object.keys(all).sort())allVisit(m);
  ok("union_topology127",unionTopo.length===127);
  const header=B.obstruction_source.match(/theorem actual_five_family_three_four_three_impossible[\s\S]*?: False := by/);
  const expectedHeader="theorem actual_five_family_three_four_three_impossible\n    (t L : Nat) (d : Nat → Nat) (hL : 6 ≤ L)\n    (hd : Canonical (orbit 196 t) d L)\n    (hp : wordPrefix (columnSum d L) 3 = [3,4,3]) : False := by";
  ok("exact_used_api_header",header&&header[0]===expectedHeader);
  const rep=json("balances_source_only_repair_intake"),failure=json("balances_original_failure");
  ok("balance_historical_failure_preserved",failure.status==="FAILED_STRICT"&&same(pin(B.balances_original_failure),rep.original_result)&&same(pin(B.balances_original_failure_log),rep.original_log));
  ok("balance_historical_source_before_repair",same(pin(B.balances_previous_source),rep.original_source));
  ok("balance_current_repair_source",same(pin(B.balances_source),rep.current_source));
  ok("balance_historical_delta_preserved",same(pin(B.balances_original_source_delta),rep.delta));
  ok("original_driver_three_gate_contract",B.driver.includes('stage(run,"strict-build"')&&B.driver.includes('stage(run,"official-replay"')&&B.driver.includes('stage(run,"imported-audit"')&&!B.driver.includes('stage(run,"full-type-audit"'));
  return{schema:"p196.cp162343.custody-check.v1",status:"PASS_STATIC_ORIGINAL_AUTHORITY_AND_PHYSICAL_CUSTODY",checks,summary:{checks:checks.length,failures:checks.filter(x=>!x.passed).length,old_providers:124,additional_accepted_pairs:3,union_providers:127,minimal343_nodes:110,minimal343_existing_overlap:107,original_gates:9,new_native_actions:0,new_proof_replays:0,carrier_decode_executed:false},used_api:header[0],graphs,union_topological_order:unionTopo,original_old124_modules:Object.keys(old.providers).sort(),missing_modules:items.map(x=>x.row.module),runtimes};
}
