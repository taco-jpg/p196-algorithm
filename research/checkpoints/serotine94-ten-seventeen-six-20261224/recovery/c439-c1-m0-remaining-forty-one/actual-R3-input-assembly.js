function assembleOriginalR3RecoveryInputs(M,rawByBlob,U){
 const cache=new Map();
 function get(p){
  if(cache.has(p.blob)){const x=cache.get(p.blob);if(x.bytes!==p.bytes||x.sha256!==p.sha256)throw Error("inconsistent pin "+p.path);return x.raw;}
  let raw=rawByBlob[p.blob];
  if(typeof raw!=="string"&&p.blob===M.parent_projection.blob){const t=JSON.parse(get(M.parent_projection_parts));raw=t.parts.map((x,i)=>{if(x.index!==i)throw Error("parent part order");return get(x.pin);}).join("");}
  if(typeof raw!=="string"||U.git(raw)!==p.blob||U.bytes(raw)!==p.bytes||U.sha256(raw)!==p.sha256)throw Error("full original input "+p.path);
  cache.set(p.blob,{raw,bytes:p.bytes,sha256:p.sha256});return raw;
 }
 const json=p=>JSON.parse(get(p)),B=json(M.before_outcome);
 const H={...B,programs:M.programs,source_commit:M.source_commit,original_run_id:Number(M.run_id),original_attempt:Number(M.attempt),
  actual_readable_outputs:Object.fromEntries(Object.entries(M.actual_outputs).map(([n,p])=>[n,{pin:p,raw:get(p)}])),
  original_archive:{id:M.original_archive_id,complete_descriptor:json(M.archive_descriptor),descriptor:M.archive_descriptor,complete_descriptor_raw:get(M.archive_descriptor)},
  complete_publication:json(M.publication),complete_publication_raw:get(M.publication),publication:M.publication,
  evidence_diff:json(M.raw_metadata.diff),complete_evidence_commit_record:json(M.raw_metadata.commit),evidence_commit:M.evidence.commit,evidence_tree:M.evidence.tree,evidence_prefix:M.evidence_prefix,
  original_run:json(M.raw_metadata.run),original_jobs:json(M.raw_metadata.jobs),original_job_log:{pin:M.raw_metadata.job_log,raw:get(M.raw_metadata.job_log)},artifact_fallback_metadata:json(M.raw_metadata.artifacts),
  stage_validation:{complete_result:json(M.stage_result),pin:M.stage_result},custody_validation:{complete_result:json(M.custody_result),pin:M.custody_result}};
 const external=Object.fromEntries(Object.values(M.selected_controls).map(p=>[p.blob,get(p)]));
 external[M.parent_projection.blob]=get(M.parent_projection);
 external[M.source_restoration_map.blob]=get(M.source_restoration_map);
 const assemble=eval("("+get(M.programs.assembly)+")");
 return assemble(H,external,U);
}
