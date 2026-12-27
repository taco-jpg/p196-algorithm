async function runNineAlias398OneBatch(n) {
  if (!Number.isSafeInteger(n) || n < 1) throw Error("Explicit current batch required");
  const id="nine_alias398_tuple_0001_batch_"+String(n).padStart(4,"0");
  const prior="nine_alias398_tuple_0001_batch_"+String(n-1).padStart(4,"0");
  if (load(id+"_invoked") || load("provider_rate_limit_hold") || load("nineAliasCandidateClosed"))
    throw Error("Attempt already used, provider hold, or candidate closed");
  if (n===1) {
    if (load("nineAliasCurrentAttemptId") || load("nineAliasCurrentState") ||
        load("nineAliasConstructionReadbackResult")?.status!=="PASS")
      throw Error("Fresh frozen once-constructed candidate required");
  } else if (load("nineAliasCurrentAttemptId")!==prior || !load(prior+"_saved") ||
      load("nineAliasCurrentState")?.batches!==n-1 || load("nineAliasCurrentState")?.status!=="RUNNING")
    throw Error("Current exact saved predecessor required");
  const slots=Function("return ("+load("nineAliasTupleCodecSource")+");")()(1198062178275840);
  const search=Function("return ("+load("nineAliasSearchSource")+");")();
  store("nineAliasCurrentAttemptId",id);
  store(id+"_basePin",load("nineAliasCurrentCheckpointPin")||null);
  store(id+"_invoked",true);store("nineAliasSearchInvoked",true);
  let out;
  try {
    out=search(load("freshseed_literal_data"),load("uniform_residue_parity_refinement"),
      load("uniform_two_step_refinement_result"),load("third_preimage_minimization_result"),
      load("uniform_bad_closure_candidate").uniform_bad_mode_projection,[60,63,3,0],
      n===1?null:load("nineAliasCurrentState"),{maxActions:75000,maxNewNodes:15000},
      load("nineAliasConstruction").accepted,load("positiveTrieConstruction"),
      load("nineAliasConstruction"),slots);
  } catch(error) {
    store(id+"_execution_failure",{message:String(error),attempt:id,
      source:load("nineAliasSearchPin"),status:"INTERRUPTED_NEW_ATTEMPT_NOT_REPLAYABLE"});
    throw error;
  }
  store("nineAliasCurrentState",out.state);store(id+"_summary",out.summary);
  store(id+"_summaryRaw",JSON.stringify(out.summary,null,2)+"\n");
  const dr=JSON.stringify(out.delta)+"\n";store(id+"_deltaRaw",dr);
  const raw=n===1?JSON.stringify(out.state)+"\n":dr;
  store(id+"_transportInputRaw",raw);
  const T=Function("return ("+load("nineAliasTransportSource")+");")()(slots);
  const H=Function(load("length3AsciiHashSource"))();
  const tr=T.packNineAlias398Checkpoint(raw),tp=H.pinAsciiText(tr);
  store(id+"_transportRaw",tr);store(id+"_transportPin",tp);
  store(id+"_transportKind",n===1?"initial_state":"append_delta");
  store(id+"_blob_attempted",true);
  const tool=await tools.mcp__codex_apps__github_create_blob({
    repository_full_name:"taco-jpg/p196-algorithm",content:tr,encoding:"utf-8"});
  store(id+"_blob_tool",tool);
  if(/rate limit/i.test(JSON.stringify(tool)))store("provider_rate_limit_hold",true);
  const U=Function('"use strict";'+load("githubUnwrapCode")+";return U;")();
  const b=U(tool);store(id+"_blob_result",b);
  if(b.sha!==tp.git_blob)throw Error("Current transport actual identity mismatch; do not blindly retry");
  return {attempt:id,status:out.summary.status,batch:out.summary.batch,...out.summary.cumulative,
    witness:out.summary.witness?{chainLength:out.summary.witness.chain.length,aliasLinks:out.summary.witness.aliasLinks.length}:null,
    transport:tp};
}