function hydrateOriginal59RecoveryInputs(H,external,U){
 function raw(p,label){const s=external[p.blob];if(typeof s!=="string"||U.git(s)!==p.blob||U.bytes(s)!==p.bytes||(Object.hasOwn(p,"sha256")&&U.sha256(s)!==p.sha256))throw Error(label);return s;}
 function json(p,label){return JSON.parse(raw(p,label));}
 const h=JSON.parse(JSON.stringify(H));
 h.complete_publication_raw=raw(h.publication,"original publication");
 h.complete_publication=JSON.parse(h.complete_publication_raw);
 h.evidence_diff=json(h.evidence_diff_pin,"actual full evidence diff");
 h.complete_evidence_commit_record=json(h.evidence_commit_record,"actual evidence commit");
 h.original_run=json(h.original_run_pin,"original terminal run");
 h.original_jobs=json(h.original_jobs_pin,"original terminal jobs");
 h.artifact_fallback_metadata=json(h.artifact_fallback_metadata_pin,"original artifact metadata");
 h.original_job_log.raw=raw(h.original_job_log.pin,"original complete job log");
 for(const [name,x] of Object.entries(h.actual_readable_outputs))x.raw=raw(x.pin,"original output "+name);
 h.original_archive.complete_descriptor_raw=raw(h.original_archive.descriptor,"original archive descriptor");
 h.original_archive.complete_descriptor=JSON.parse(h.original_archive.complete_descriptor_raw);
 h.stage_validation.complete_result=json(h.stage_validation.pin,"completed stage result");
 h.custody_validation.complete_result=json(h.custody_validation.pin,"completed custody result");
 return eval("("+raw(h.programs.assembly,"new exact assembly source")+")")(h,external,U);
}