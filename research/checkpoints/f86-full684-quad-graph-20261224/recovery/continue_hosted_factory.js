return (async()=>{
const h=Function(load("artifact_sha256_helper"))(),root=load("full684_quad_root"),s=load("full684_quad_execution");
if(s.status!=="READY_FOR_NEXT_CHUNK"||!s.chunks.at(-1).readback_verified)throw Error("Chunk chain not ready");
const i=s.chunks.length,state=load("full684_quad_state"),cache=load("full684_quad_cache"),frontiers=load("full684_quad_frontiers");
const prev=JSON.parse(load("full684_quad_chunk_"+(i-1)+"_text"));
if(JSON.stringify(state)!==JSON.stringify(prev.state_after))throw Error("State continuity mismatch");
if(h.sha256(load("full684_quad_program"))!==s.program_sha256||h.sha256(load("full684_quad_input_text"))!==s.input_sha256)throw Error("Frozen source mismatch");
s.status="DISCOVERING_CHUNK";store("full684_quad_execution",s);
const t=Date.now(),result=Function(load("full684_quad_program"))().advance(load("full684_quad_input"),state,cache),body=JSON.stringify(result)+"\n";
const c={index:i,path:"chunks/discovery_"+String(i).padStart(3,"0")+".json",sha256:h.sha256(body),bytes:h.utf8Bytes(body).length,elapsed_ms:Date.now()-t,start:result.start,end:{row:result.state_after.actual_row,cursor:result.state_after.cursor},new_source_states:result.new_source_states_delta,local_assignments:result.local_assignments_delta,completed_rows:result.completed_rows_delta,done:result.state_after.done,durable:false,prior_chunk_sha256:s.chunks.at(-1).sha256};
if((i===9||i===10)&&s.runtime_recovery)c.recovery_attempt="Resume last authenticated boundary; prior in-flight computation outcome unknown";
store("full684_quad_chunk_"+i+"_text",body);
for(const [row,f]of result.completed_frontiers){if(frontiers[row]!==null)throw Error("Duplicate frontier");frontiers[row]=f;}
store("full684_quad_state",JSON.parse(JSON.stringify(result.state_after)));store("full684_quad_cache",cache);store("full684_quad_frontiers",frontiers);s.chunks.push(c);s.status="CHUNK_COMPLETE_AWAITING_DURABLE_SAVE";store("full684_quad_execution",s);
const disk=JSON.parse(JSON.stringify(s));disk.status="CHUNK_SAVED_RESUME_AUTHENTICATED_CHAIN";disk.chunks.at(-1).durable=true;disk.chunks.at(-1).saved_with_this_commit=true;
const tr=await tools.mcp__codex_apps__github_create_tree({repository_full_name:"taco-jpg/p196-algorithm",base_tree_sha:s.durable_tree,tree_elements:[{path:root+"/"+c.path,mode:"100644",type:"blob",content:body},{path:root+"/PROGRESS.json",mode:"100644",type:"blob",content:JSON.stringify(disk,null,2)+"\n"}]});store("full684_quad_chunk_"+i+"_tree",tr);if(tr.isError)throw Error("Tree failed");
const cr=await tools.mcp__codex_apps__github_create_commit({repository_full_name:"taco-jpg/p196-algorithm",parent_sha:s.durable_tip,tree_sha:tr.structuredContent.sha,message:"Preserve exact quadruple discovery chunk"+i+" through row"+c.end.row+" [skip ci]"});store("full684_quad_chunk_"+i+"_commit",cr);if(cr.isError)throw Error("Commit failed");
c.durable=true;c.commit=cr.structuredContent.sha;s.durable_tip=c.commit;s.durable_tree=tr.structuredContent.sha;s.status=c.done?"READY_FOR_FINAL_ANALYSIS":"READY_FOR_NEXT_CHUNK";store("full684_quad_execution",s);
const rb=await tools.mcp__codex_apps__github_fetch_file({repository_full_name:"taco-jpg/p196-algorithm",ref:c.commit,path:root+"/"+c.path});if(h.sha256(rb.structuredContent?.content||"")!==c.sha256)throw Error("Durable chunk readback mismatch");
c.readback_verified=true;store("full684_quad_execution",s);text({chunk:i,commit:c.commit,row:c.end.row,cursor:c.end.cursor,new_states:c.new_source_states,total_states:result.state_after.new_source_states,done:c.done});
})();