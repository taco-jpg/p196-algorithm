async function publishNextFree65RecoveryBatch(load,store,tools,H) {
 if(load("frontier_free65_byte_recovery_failure"))throw Error("recovery stopped");
 const completed=load("frontier_free65_byte_recovery_completed"),batches=load("frontier_free65_byte_recovery_batches"),receipts=load("frontier_free65_byte_recovery_batch_receipts");
 const batch=batches[receipts.length];if(!batch)throw Error("no pending batch");
 const source=load("frontier_free65_byte_recovery_source_doc");
 if(H.pin(source.text).git_blob!=="3462e41d585d90eaadecc9f1a180b5bb1f075db2")throw Error("adapter changed");
 const inputs={renderer:load("frontier_free65_finite_generator_source").text,sourceIndex:load("frontier_free65_finite_source_index").text,publication:load("frontier_free65_finite_partial_publication").text,trees:Object.fromEntries(Array.from({length:9},(_,i)=>[56+i,load("frontier_free65_recovery_tree_"+(56+i)).text]))};
 store("frontier_free65_byte_recovery_active_batch",{ordinal:batch.ordinal,paths:batch.paths,status:"CALL_STARTED"});
 store("frontier_free65_byte_recovery_pending_tree",null);store("frontier_free65_byte_recovery_pending_readbacks",[]);
 try{
  const result=Function(source.text+";return recoverFree65SourceBatch;")()(inputs,load("frontier_free65_recovery_target_doc").text,batch.paths,completed,H);
  store("frontier_free65_byte_recovery_pending_result",result);
  const tree=await tools.mcp__codex_apps__github_create_tree({repository_full_name:"taco-jpg/p196-algorithm",tree_elements:result.outputs.map(o=>({path:o.path,mode:"100644",type:"blob",content:o.text}))});
  const treeSha=tree.structuredContent?.sha;if(!/^[0-9a-f]{40}$/.test(treeSha||""))throw Error("batch tree creation");
  store("frontier_free65_byte_recovery_pending_tree",treeSha);
  const reads=await Promise.allSettled(result.outputs.map(async o=>{const r=await tools.mcp__codex_apps__github_fetch_blob({repository_full_name:"taco-jpg/p196-algorithm",blob_sha:o.pin.git_blob});const t=r.structuredContent?.content;if(t!==o.text)throw Error("full readback "+o.path);const p=H.pin(t);if(JSON.stringify(p)!==JSON.stringify(o.pin))throw Error("readback pin "+o.path);return{path:o.path,pin:o.pin,status:"REMOTE_FULL_READBACK"};}));
  store("frontier_free65_byte_recovery_pending_readbacks",reads.map((r,i)=>r.status==="fulfilled"?r.value:{path:result.outputs[i].path,status:"READBACK_FAILED",error:String(r.reason)}));
  for(const r of reads)if(r.status!=="fulfilled")throw r.reason;
  const updated=[...completed,...reads.map(r=>r.value)];
  const receipt={ordinal:batch.ordinal,adapter:source.pin,tree:treeSha,paths:batch.paths,source_count:result.outputs.length,source_bytes:result.output_bytes,elapsed_ms:result.elapsed_ms,source_status:"NOT_INVOKED",status:"EXACT_RECOVERY_AND_FULL_READBACK"};
  receipts.push(receipt);store("frontier_free65_byte_recovery_batch_receipts",receipts);store("frontier_free65_byte_recovery_completed",updated);
  const ledger={schema:"p196-free65-byte-recovery-completion-ledger-v1",status:updated.length===309?"ALL309_SOURCE_BODIES_RECOVERED":"PARTIAL_SOURCE_BYTE_RECOVERY",start:load("frontier_free65_byte_recovery_operation_started").pin,root_review:load("frontier_free65_byte_recovery_root_peer").pin,completed:updated,batches:receipts,completed_count:updated.length,completed_bytes:updated.reduce((n,r)=>n+r.pin.bytes,0),old758_unchanged:true,metadata59_excluded:true,source_status:"NOT_INVOKED"};
  const lt=JSON.stringify(ledger,null,2)+"\n",ld={text:lt,pin:H.pin(lt),value:ledger};
  const cr=await tools.mcp__codex_apps__github_create_blob({repository_full_name:"taco-jpg/p196-algorithm",encoding:"utf-8",content:lt});if(cr.structuredContent?.sha!==ld.pin.git_blob)throw Error("ledger create");
  const rr=await tools.mcp__codex_apps__github_fetch_blob({repository_full_name:"taco-jpg/p196-algorithm",blob_sha:ld.pin.git_blob});if(rr.structuredContent?.content!==lt)throw Error("ledger readback");
  const lds=load("frontier_free65_byte_recovery_ledger_docs");lds.push(ld);store("frontier_free65_byte_recovery_ledger_docs",lds);store("frontier_free65_byte_recovery_active_batch",null);store("frontier_free65_byte_recovery_pending_result",null);
  return {batch:batch.ordinal,completed:updated.length,bytes:ledger.completed_bytes,batch_elapsed_ms:result.elapsed_ms,ledger:ld.pin};
 }catch(e){
  const failure={schema:"p196-free65-byte-recovery-failure-v1",status:"STOPPED_WITHOUT_RETRY",batch:batch.ordinal,error:String(e),completed_before:completed.length,adapter:source.pin,root_review:load("frontier_free65_byte_recovery_root_peer").pin,active:load("frontier_free65_byte_recovery_active_batch"),pending_tree:load("frontier_free65_byte_recovery_pending_tree"),readbacks:load("frontier_free65_byte_recovery_pending_readbacks"),source_status:"NOT_INVOKED"};
  store("frontier_free65_byte_recovery_failure",failure);return failure;
 }
}
