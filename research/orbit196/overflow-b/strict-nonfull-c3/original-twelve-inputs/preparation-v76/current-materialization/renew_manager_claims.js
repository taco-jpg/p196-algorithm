async function renewManagerClaims(tools, load, store) {
  const now = Date.now();
  if (now - (load("manager320_last_renew_ms") || 0) < 180000) return {renewed:false};
  const session = load("manager_successor_join")?.session;
  const prior = load("manager320_active_claims");
  if (!session || !prior) throw Error("Recover the actual manager session and claims before renewal");
  const current = {};
  for (const [key, old] of Object.entries(prior)) {
    const result = await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_renew({session, taskId:old.taskId, fence:old.fence});
    const task = result.structuredContent?.task;
    if (result.isError || !task || task.agentNumber !== 320 || task.fence !== old.fence || task.status !== "active") {
      store("manager320_last_renewal_failure", {key,result});
      throw Error("Actual claim renewal failed; no automatic reassignment");
    }
    current[key] = task;
  }
  store("manager320_active_claims", current);
  const body = JSON.stringify(current,null,2)+"\n";
  const script = "import os,pathlib,sys; p=pathlib.Path(sys.argv[1]); t=p.with_suffix('.json.tmp'); t.write_text(sys.argv[2]); os.replace(t,p); j=p.with_name('MANAGER_CLAIM_RENEWALS.jsonl'); f=j.open('a'); f.write(sys.argv[2].replace('\\n',' ')+'\\n'); f.close()";
  const q = s => "'"+s.replace(/'/g,"'\\''")+"'";
  const r = await tools.exec_command({cmd:"python -c "+q(script)+" "+q("/workspace/scratch/efe76f9f3d86/original12_preparation/CURRENT_MANAGER_CLAIMS.json")+" "+q(body),yield_time_ms:1000,max_output_tokens:1000});
  if (r.exit_code !== 0) throw Error("Actual claims renewed but durable local record write failed");
  store("manager320_last_renew_ms",Date.now());
  return {renewed:true,fences:Object.fromEntries(Object.entries(current).map(([k,v])=>[k,v.fence]))};
}
