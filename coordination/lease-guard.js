
return async function ensureCurrentTaskLeases() {
  const now = Date.now();
  const last = load("root301_last_lease_renewal_ms") || 0;
  if (now - last < 180000) return;
  const tasks = load("root301_active_task_fences");
  if (!Array.isArray(tasks) || tasks.length !== 5) throw new Error("Missing current task-fence selection");
  const results = await Promise.allSettled(tasks.map(async ([taskId, fence]) => {
    const result = await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_renew({session:load("serotine").session,taskId,fence});
    if (result.isError) { store("lease_auto_renew_failure:"+taskId,result); throw new Error("Current lease renewal rejected: "+taskId); }
    const raw = result.content.find(x=>x.type==="text").text;
    const parsed = JSON.parse(raw);
    if (parsed.task.fence !== fence) throw new Error("Unexpected task fence");
    store("lease_"+taskId,result);
    return parsed.task.updatedAt;
  }));
  if (results.some(x=>x.status==="rejected")) throw new Error("Task lease renewal incomplete; inspect saved results before further mutation");
  store("root301_last_lease_renewal_ms",Math.min(...results.map(x=>x.value)));
};