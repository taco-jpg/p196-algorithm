function assembleOriginalCombined46FromPins(M,external,U){
 function box(p,label){const raw=external[p.blob];if(typeof raw!=="string"||U.git(raw)!==p.blob||U.bytes(raw)!==p.bytes||U.sha256(raw)!==p.sha256)throw Error("Exact input "+label);return{pin:p,raw};}
 function json(p,label){return JSON.parse(box(p,label).raw);}
 const H=json(M.before_outcome_handoff,"recovery preparation");
 H.source_commit=M.source_commit;H.original_run_id=M.original_run_id;H.original_attempt=M.original_attempt;
 H.evidence_commit=M.evidence_commit;H.evidence_tree=M.evidence_tree;H.evidence_prefix=M.evidence_prefix;
 H.actual_readable_outputs=Object.fromEntries(Object.entries(M.actual_readable_output_pins).map(([name,p])=>[name,box(p,name)]));
 const publication=box(M.publication,"publication");H.publication=publication.pin;H.complete_publication=JSON.parse(publication.raw);H.complete_publication_raw=publication.raw;
 const descriptor=box(M.archive.descriptor,"archive descriptor");H.original_archive={...M.archive,complete_descriptor:JSON.parse(descriptor.raw),complete_descriptor_raw:descriptor.raw};
 H.evidence_diff=json(M.metadata.tree_diff,"actual tree diff");
 H.complete_evidence_commit_record=json(M.metadata.evidence_commit,"evidence commit");
 H.original_run=json(M.metadata.run,"original terminal run");H.original_jobs=json(M.metadata.jobs,"original terminal jobs");
 H.artifact_fallback_metadata=json(M.metadata.artifacts,"original artifact metadata");
 H.original_job_log=box(M.metadata.job_log,"complete original job log");
 H.stage_validation={pin:M.stage_result,complete_result:M.stage_result?json(M.stage_result,"stage result"):null};
 H.custody_validation={pin:M.custody_result,complete_result:M.custody_result?json(M.custody_result,"custody result"):null};
 return H;
}