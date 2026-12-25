async function ensureManager181Claims(tools,load,store) {
 const names=["management","uniform","r88"],rows=names.map(name=>({name,receipt:load("manager181_"+name+"_latest_claim")}));
 for(const r of rows){const t=r.receipt?.structuredContent?.task;if(!t||t.agentNumber!==181||t.status!=="active")throw Error("Current manager181 claim missing: "+r.name);}
 if(rows.every(r=>r.receipt.structuredContent.task.expiresAt-Date.now()>600000))return {renewed:false};
 for(const row of rows){const t=row.receipt.structuredContent.task;const r=await tools.mcp__codex_apps__serotine___private_agent_workspace__serotine_private_agent_workspace_serotine_renew({session:load("manager_join").session,taskId:t.taskId,fence:t.fence});store("manager181_"+row.name+"_latest_renewal",r);if(r.isError||r.structuredContent?.task?.agentNumber!==181||r.structuredContent?.task?.fence!==t.fence||r.structuredContent?.task?.status!=="active")throw Error("Actual claim renewal rejected: "+row.name);store("manager181_"+row.name+"_latest_claim",r);if(row.name==="uniform")store("manager85_uniform_native_claim_current",r);if(row.name==="r88")store("manager85_r88_current_native_claim",r);}
 store("manager181_last_claim_refresh_ms",Date.now());return {renewed:true};
}
