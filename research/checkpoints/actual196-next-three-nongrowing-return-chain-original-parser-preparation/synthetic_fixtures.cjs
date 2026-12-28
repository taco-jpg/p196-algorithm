/* Synthetic transcript builder: no production log or object body is used. */
function syntheticClone(value) { return JSON.parse(JSON.stringify(value)); }
function syntheticPythonJSON(value, depth = 0) {
  const quote = text => JSON.stringify(text).replace(/[\u007f-\uffff]/g,
    c => "\\u" + c.charCodeAt(0).toString(16).padStart(4,"0"));
  if (value === null) return "null";
  if (typeof value === "string") return quote(value);
  if (typeof value === "number" || typeof value === "boolean") return JSON.stringify(value);
  const pad = "  ".repeat(depth), inner = pad + "  ";
  if (Array.isArray(value)) return value.length ? "[\n" +
    value.map(v => inner + syntheticPythonJSON(v,depth+1)).join(",\n") + "\n" + pad + "]" : "[]";
  const names = Object.keys(value).sort();
  return names.length ? "{\n" + names.map(k => inner + quote(k) + ": " +
    syntheticPythonJSON(value[k],depth+1)).join(",\n") + "\n" + pad + "}" : "{}";
}
function refreshSyntheticTerminal(input,U) {
  const bytes = U.utf8encode(input.log), sha256 = U.sha256(bytes);
  input.terminalPin = {bytes:bytes.length,sha256};
  input.terminalOrigin = {
    commit:"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
    tree:"cccccccccccccccccccccccccccccccccccccccc",
    path:"research/checkpoints/SYNTHETIC_ONLY/ORIGINAL.log",
    bytes:bytes.length,sha256,git_blob:U.gitBlob(bytes)
  };
  input.terminalCommit = {
    sha:input.terminalOrigin.commit,tree:{sha:input.terminalOrigin.tree},
    message:"SYNTHETIC FIXTURE ONLY; not a repository commit"
  };
  return input;
}
function buildSyntheticNextThree(fixed,U,options = {}) {
  const scope = syntheticClone(fixed.scope_template);
  scope.status = "FROZEN";
  scope.source_commit = fixed.source_core;
  scope.activation_base = "dddddddddddddddddddddddddddddddddddddddd";
  const reviewOrigin = name => ({
    commit:name === "root" ? "1111111111111111111111111111111111111111" :
      "2222222222222222222222222222222222222222",
    path:"research/checkpoints/SYNTHETIC_ONLY/" + name + ".json",
    bytes:1,sha256:"3".repeat(64),git_blob:"4".repeat(40)
  });
  scope.root_control_review = reviewOrigin("root");
  scope.independent_control_review = reviewOrigin("peer");
  const identity = {run_id:900000001,job_id:900000002,run_attempt:1,
    head:"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"};
  const conclude = options.noStages || options.failStage !== undefined ||
    options.stopAfterStages !== undefined || options.omitAcceptanceFor !== undefined ||
    options.postNativeFailure ? (options.conclusion || "failure") : "success";
  const nativeConclusion = options.noStages ? "skipped" :
    options.postNativeFailure ? "success" : conclude;
  const steps = [
    {name:fixed.expected_step_names.preflight,status:"completed",
      conclusion:options.noStages ? "failure" : "success",number:3},
    {name:fixed.expected_step_names.prepare,status:"completed",
      conclusion:options.noStages ? "skipped" : "success",number:4},
    {name:fixed.expected_step_names.native,status:"completed",
      conclusion:nativeConclusion,number:5},
    {name:fixed.expected_step_names.collect,status:"completed",
      conclusion:options.postNativeFailure ? "failure" : "success",number:6}
  ];
  const input = {
    schema:"p196-next-three-return-chain-union124-original-input-v1",
    log:"",scope,identity,
    originalMetadata:{
      run:{id:identity.run_id,head_sha:identity.head,run_attempt:identity.run_attempt,
        head_branch:scope.activation_branch,path:fixed.expected_workflow_path,
        name:fixed.expected_workflow_name,status:"completed",conclusion:conclude,
        repository:{full_name:"taco-jpg/p196-algorithm"}},
      job:{id:identity.job_id,run_id:identity.run_id,name:fixed.expected_job_name,
        status:"completed",conclusion:conclude,steps}
    }
  };
  const cwd = "/synthetic-only/context",sysroot="/synthetic-only/runtime-extraction/runtime/toolchain";
  const checker = "/synthetic-only/runtime-extraction/runtime/checker/.lake/build/bin/lean4checker";
  const environment={LEAN_PATH:cwd,LEAN_SYSROOT:sysroot,PATH:sysroot+"/bin:/bin:/usr/bin",
    LC_ALL:"C",LEAN_NUM_THREADS:"1",KERNEL_REPLAY_JOBS:"1",
    KERNEL_REPLAY_BATCH_SIZE:"1",TMPDIR:"/synthetic-only/tmp"};
  const flags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"];
  const targets = fixed.scope_template.targets;
  const sourceHashes=Object.fromEntries(targets.map(t=>[t.module,t.source_sha256]));
  let objects=Object.fromEntries(targets.map(t=>[t.module,null]));
  const contextHash=U.sha256(U.utf8encode("SYNTHETIC dependency context; no artifact body"));
  const lines=["SYNTHETIC FIXTURE ONLY: no real original transcript was read."];
  const accepted=[],receiptLists={},stageRecords=[];
  let stop=options.noStages===true;
  const emitted = line => lines.push(options.timestamps === false ? line :
    "2099-01-01T00:00:00.0000000Z " + line);
  for(let ti=0;ti<targets.length&&!stop;ti++){
    const target=targets[ti],module=target.module,stem=module.replace(/\./g,"/");
    const observed=Object.fromEntries(target.endpoints.map((e,i)=>
      [e,i%2===0?["Classical.choice","Quot.sound","propext"]:[]]));
    const own=[];
    for(const kind of ["compile","replay","audit"]){
      const index=stageRecords.length,fail=options.failStage===index;
      const name=String(ti+1).padStart(2,"0")+"-"+kind;
      const raw=fail ? (options.failedSorry ?
        "'"+target.endpoints[0]+"' depends on axioms: [sorryAx]\nerror: synthetic failure\n" :
        "error: synthetic "+kind+" failure\n") :
        kind==="replay" ? "replaying "+module+"\n" :
        target.endpoints.map(e=>observed[e].length ?
          "'"+e+"' depends on axioms: ["+observed[e].join(", ")+"]" :
          "'"+e+"' does not depend on any axioms").join("\n")+"\n";
      const before=syntheticClone(objects),after=syntheticClone(objects);
      if(!fail&&kind==="compile")after[module]={
        bytes:1000+ti,sha256:U.sha256(U.utf8encode("SYNTHETIC object identity "+module))};
      const direct={};
      for(const dep of target.imports)direct[dep]=dep==="Std" ?
        "7d3771da25b893da62564bf8198487ff28f01af5cbd410be88d493a4921b2bb1" :
        fixed.expectedOldObjects[dep] || accepted.find(a=>a.module===dep)?.object || null;
      const receipt={
        status:fail?"FAILED":"PASS",module,kind,
        command:kind==="compile"?[sysroot+"/bin/lean",...flags,"-o",stem+".olean",stem+".lean"]:
          kind==="replay"?[checker,"-v",module]:[sysroot+"/bin/lean",...flags,"ImportedAudit"+(ti+1)+".lean"],
        cwd,environment,returncode:fail?1:0,timed_out:false,interrupted:false,
        failure:null,warning_seen:false,elapsed_seconds:0.25,
        aggregate_wall_seconds:(index+1)*0.75,
        source_hashes_before:sourceHashes,source_hashes_after:sourceHashes,
        object_hashes_before:before,object_hashes_after:after,
        dependency_context_sha256:contextHash,direct_dependency_bindings:direct,
        log_sha256:U.sha256(U.utf8encode(raw)),cpu_affinity:[0],
        address_space_limit_bytes:8589934592
      };
      raw.trimEnd().split("\n").forEach(emitted);
      emitted("R95_HEAD117_STAGE "+JSON.stringify({name,...receipt}));
      own.push({name,sha256:U.sha256(U.utf8encode(syntheticPythonJSON(receipt)+"\n")),
        status:receipt.status});
      stageRecords.push({name,...receipt});
      objects=after;
      if(fail){stop=true;break;}
      if(options.stopAfterStages===stageRecords.length&&kind!=="audit"){stop=true;break;}
    }
    receiptLists[module]=own;
    if(stop)break;
    if(options.omitAcceptanceFor===ti){stop=true;break;}
    const record={
      status:"STANDALONE_ACCEPTED_MODULE",module,source_commit:identity.head,
      original_source_packet_commit:fixed.source_core,
      source_sha256:target.source_sha256,source_bytes:target.source_bytes,
      object:objects[module],trace:null,canonical_replay_key:null,
      endpoints:target.endpoints,explicit_imported_types:target.endpoints.length,
      observed_axioms:observed,stage_receipts:own,
      dependency_context_sha256:contextHash,
      checker:{path:checker,sha256:fixed.expectedCheckerSha256},
      old_module_builds:0,old_module_replays:0,old_mathematical_credit:0,
      canonical_verifier_invoked:false,ledger_written:false
    };
    accepted.push(record);
    emitted("R95_HEAD117_MODULE_ACCEPTED "+JSON.stringify(record));
    if(options.stopAfterStages===stageRecords.length)stop=true;
  }
  if(!options.postNativeFailure&&!options.noBundle)
    emitted("R95_HEAD117_BUNDLE "+JSON.stringify({bytes:12345,
      sha256:U.sha256(U.utf8encode("SYNTHETIC inner tar metadata only")),mode:"standalone"}));
  input.log=lines.join("\n")+"\n";
  refreshSyntheticTerminal(input,U);
  return {input,accepted,stageRecords,receiptLists,synthetic_only:true};
}
module.exports={buildSyntheticNextThree,refreshSyntheticTerminal,syntheticPythonJSON};
