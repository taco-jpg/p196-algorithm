async function runRollingPairOneBatch(n) {
  if (!Number.isSafeInteger(n) || n < 2) throw Error("Explicit continuation batch required");
  const id="rolling_pair16_focused385_0001_batch_"+String(n).padStart(4,"0");
  const prior="rolling_pair16_focused385_0001_batch_"+String(n-1).padStart(4,"0");
  if (load("rollingPairCurrentAttemptId")!==prior || !load(prior+"_saved") || load("rollingPairCurrentState")?.batches!==n-1 || load("rollingPairCurrentState")?.status!=="RUNNING") throw Error("Current exact saved predecessor required");
  if (load(id+"_invoked") || load("provider_rate_limit_hold")) throw Error("Attempt already used or provider hold");
  const search=Function("return ("+load("rollingPairHornSource")+")")();
  store("rollingPairCurrentAttemptId",id);store(id+"_basePin",load("rollingPairCurrentCheckpointPin"));store(id+"_invoked",true);
  const out=search(load("freshseed_literal_data"),load("uniform_residue_parity_refinement"),load("uniform_two_step_refinement_result"),load("third_preimage_minimization_result"),load("uniform_bad_closure_candidate").uniform_bad_mode_projection,[60,63,3,0],load("rollingPairCurrentState"),{maxActions:75000,maxNewNodes:15000},load("rollingPairConstruction").accepted,load("positiveTrieConstruction"),load("rollingPairConstruction"));
  store("rollingPairCurrentState",out.state);store(id+"_summary",out.summary);store(id+"_summaryRaw",JSON.stringify(out.summary,null,2)+"\n");
  const dr=JSON.stringify(out.delta)+"\n";store(id+"_deltaRaw",dr);
  const T=Function(load("third_profile_checkpoint_transport_source"))(),H=Function(load("length3AsciiHashSource"))();
  const tr=T.packThirdProfileCheckpoint(dr),tp=H.pinAsciiText(tr);store(id+"_transportRaw",tr);store(id+"_transportPin",tp);store(id+"_transportKind","append_delta");
  store(id+"_blob_attempted",true);
  const tool=await tools.mcp__codex_apps__github_create_blob({repository_full_name:"taco-jpg/p196-algorithm",content:tr,encoding:"utf-8"});store(id+"_blob_tool",tool);
  const U=Function('"use strict";'+load("githubUnwrapCode")+";return U;")(),b=U(tool);store(id+"_blob_result",b);
  if(b.sha!==tp.git_blob)throw Error("Current transport actual identity mismatch");
  return {attempt:id,status:out.summary.status,batch:out.summary.batch,...out.summary.cumulative,witness:out.summary.witness?{chainLength:out.summary.witness.chain.length,aliasLinks:out.summary.witness.aliasLinks.length}:null,transport:tp};
}