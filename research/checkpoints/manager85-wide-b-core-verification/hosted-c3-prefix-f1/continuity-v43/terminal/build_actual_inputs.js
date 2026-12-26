function buildActualTerminalInputs(d,read,H){
 if(d.schema!=="manager257-actual-terminal-reproduction-descriptor-v1")throw Error("Wrong actual-input descriptor");
 const safe=p=>typeof p==="string"&&!p.startsWith("/")&&!p.includes("\\")&&!p.includes("\0")&&!p.split("/").some(x=>!x||x==="."||x==="..");
 const checked=r=>{if(!safe(r.path))throw Error("Unsafe evidence path");const b=read(r.path);if(typeof b!=="string"||H.utf8(b).length!==r.bytes||H.sha256(H.utf8(b))!==r.sha256||H.gitBlob(b)!==r.git_blob)throw Error("Exact original byte mismatch: "+r.path);return b;};
 if(d.frames.length!==117||new Set(d.frames.map(x=>x.label)).size!==117)throw Error("Exact original117 frames required");
 const frames=d.frames.map(r=>({label:r.label,utf8:checked(r),bytes:r.bytes,sha256:r.sha256}));
 const provider_run=JSON.parse(checked(d.provider_run)),jobs=JSON.parse(checked(d.provider_jobs)),provider_job=jobs.jobs.find(x=>x.id===d.actual_binding.job_id);
 if(!provider_job||provider_run.id!==d.actual_binding.run_id||provider_run.head_sha!==d.actual_binding.source_commit)throw Error("Provider identity differs");
 if(d.actual_observation_event.seq!==8810||d.actual_terminal_release_event.seq!==8836||d.observation_semantics.meaning!=="ORIGINAL_EXECUTION_OBSERVED_AFTER_COMPLETION"||d.observation_semantics.pre_execution_start_claimed!==false)throw Error("Actual historical observation semantics changed");
 return {schema:"manager181-prefix83-future-original-terminal-input-v1",actual_binding:d.actual_binding,frames,provider_run,provider_job,actual_start_event:d.actual_observation_event,actual_terminal_release_event:d.actual_terminal_release_event};
}
