function inspectCurrentPostcustodyMetadata(x){
 const checks=[];
 function stable(v){if(Array.isArray(v))return v.map(stable);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,stable(v[k])]));return v;}
 function eq(id,actual,expected){const pass=JSON.stringify(stable(actual))===JSON.stringify(stable(expected));checks.push({id,pass,actual,expected});}
 const {reservation:r,handoff:h,preintake:pi,run,jobs,Root:root,peer,peerDecoder:pd,contract:dc,intake:ic,projection:rp,manifest:m,whole,observerOutput:o,candidate:cm,custody:cu,invocation:iv}=x;
 eq("reservation/status",r.status,"RESERVED_NOT_INVOKED");eq("reservation/owner",r.owner,"lean_environment");
 eq("reservation/limit",r.observer_limit,1);eq("reservation/initial_count",r.observer_invocations,0);
 eq("reservation/header_limit",r.maximum_headers,2);eq("reservation/header_bytes",r.maximum_header_bytes_each,8192);
 eq("reservation/decoder_unreserved",r.decoder_not_yet_reserved,true);eq("reservation/original_closed",r.original_closed,true);
 eq("reservation/original_count",r.original_requests,1);eq("reservation/decoder_count",r.decoder_invocations,0);eq("reservation/archive_count",r.archive_requests,0);
 eq("reservation/no_payload",r.payload_chunks_allowed,false);eq("reservation/no_later_roles",r.later_roles_allowed,false);eq("reservation/no_terminal",r.terminal_allowed,false);
 eq("candidate/sha",cm.sha,r.actual.source_commit);eq("candidate/tree",cm.tree.sha,r.actual.source_tree);eq("candidate/sole_parent",cm.parents.map(p=>p.sha),[r.actual.operations_parent]);
 eq("candidate/operations",r.actual.operations_parent,h.publication.commit);
 for(const [field,expected] of Object.entries({id:r.actual.run_id,head_sha:r.actual.source_commit,head_branch:r.actual.branch,run_attempt:r.actual.run_attempt,event:r.actual.event,path:r.actual.workflow_path,status:r.actual.provider_status,conclusion:r.actual.provider_conclusion}))eq("provider/run/"+field,run[field],expected);
 eq("provider/job_count",jobs.jobs.length,1);const job=jobs.jobs.find(j=>j.id===r.actual.job_id);
 eq("provider/job_present",!!job,true);if(job)for(const [field,expected] of Object.entries({id:r.actual.job_id,run_id:r.actual.run_id,name:r.actual.job_name,status:"completed",conclusion:r.actual.provider_job_conclusion}))eq("provider/job/"+field,job[field],expected);
 eq("preintake/status",pi.status,"PASS_COMPLETED_ACTUAL_METADATA_AND_SOURCE_BINDING_NO_ORIGINAL_READ");
 eq("preintake/tuple",pi.actual,r.actual);eq("preintake/source",pi.source,h.source);eq("preintake/control_parent",pi.controls.commit,h.publication.commit);
 eq("custody/status",cu.status,"COMPLETE_ORIGINAL_SAVED_BEFORE_OBSERVER_OR_DECODE");eq("custody/tuple",cu.actual,r.actual);eq("custody/source",cu.source,h.source);eq("custody/whole",cu.original,r.original);
 eq("custody/original_closed",cu.original_allowance_closed,true);eq("custody/original_count",cu.original_requests,1);eq("custody/decoder_count_at_capture",cu.decoder_invocations,0);eq("custody/semantics_uninspected",cu.semantics_not_inspected,true);
 eq("invocation/tuple",iv.actual,r.actual);eq("invocation/calls",iv.calls,1);eq("invocation/unknown_closes",iv.unknown_outcome_closes_allowance,true);
 eq("whole/status",whole.status,"EXACT_WHOLE_SAVED_UTF8_VERIFIED_BEFORE_ANY_HEADER_PARSE");
 for(const f of ["bytes","sha256","git_blob"])eq("whole/"+f,whole[f],r.original[f]);
 eq("whole/provider_reacquisition",whole.original_provider_requests,0);eq("whole/preverification_header_parses",whole.header_parses_before_verification,0);
 eq("Root/status",root.status,"PASS_CURRENT_OPERATIONS_AND_DECODER_SOURCE_ONLY");eq("Root/subject",root.subject.commit,h.publication.commit);eq("Root/current_comparisons_adopted",root.Root_current_comparisons,1332);
 eq("Root/peer",root.independent_review.publication.commit,x.peerPublication.commit);
 eq("peer/reviewed_commit",peer.reviewed_commit,h.publication.commit);eq("peer/decoder_reviewed_commit",pd.reviewed_commit,h.publication.commit);eq("peer/current_checks_adopted",peer.current_successful_comparisons,2121);
 eq("peer/current_source",peer.source_sha256,h.source.sha256);eq("peer/current_source_bytes",peer.source_bytes,h.source.bytes);eq("peer/current_source_git",peer.source_git_blob,h.source.git_blob);
 eq("source/Root_API",peer.Root_source_API_commit,h.Root_source_API.commit);eq("source/peer_API",peer.source_api_review_commit,h.independent_source_API.commit);
 eq("source/closure",peer.target_closure,14);eq("source/imports",peer.accepted_dependencies,13);eq("source/endpoints",peer.endpoints,h.ordered_endpoints);eq("source/endpoint_count",peer.endpoint_count,2);
 for(const [key,expected] of Object.entries({protocol:h.protocol,role_count:37,maximum_original_utf8_bytes:67108864,maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072,branch:r.actual.branch,workflow_path:r.actual.workflow_path})) {eq("intake/"+key,ic[key],expected);eq("decoder_contract/"+key,dc[key],expected);}
 eq("decoder_contract/function",dc.function_name,r.current_decoder.function_name);eq("decoder_contract/source",dc.scope.source,h.source);eq("decoder_contract/endpoints",dc.scope.endpoints,h.ordered_endpoints);
 eq("decoder_contract/current_frozen_pending",dc.current_operations_commit,null);
 eq("intake/current_frozen_candidate_pending",ic.actual_source_commit,null);eq("intake/source",ic.source,h.source);
 eq("decoder/current_function",pd.decoder_function_name,r.current_decoder.function_name);
 for(const f of ["bytes","sha256","git_blob"]){eq("decoder/"+f,x.decoderPin[f],r.current_decoder[f]);eq("decoder_contract/decoder/"+f,dc.decoder[f],x.decoderPin[f]);eq("producer/"+f,dc.producer[f],x.producerPin[f]);}
 eq("decoder/peer_hash",pd.decoder_sha256,x.decoderPin.sha256);eq("producer/peer_hash",pd.producer_sha256,x.producerPin.sha256);
 eq("intake/peer_hash",pd.original_intake_contract_sha256,x.intakePin.sha256);eq("manifest/peer_hash",pd.source_manifest_sha256,x.manifestPin.sha256);eq("plan/peer_hash",pd.plan_sha256,x.planPin.sha256);
 eq("projection/peer_hash",pd.role_projection_sha256,x.projectionPin.sha256);
 eq("manifest/source",m.source,h.source);eq("manifest/source_commit",m.source_commit,h.source_commit);
 eq("projection/protocol",rp.protocol,h.protocol);eq("projection/roles",rp.role_count,37);eq("projection/array_length",rp.roles.length,37);eq("projection/unique_roles",new Set(rp.roles.map(z=>z.role)).size,37);
 eq("projection/workspace_package",rp.variables.PACKAGE,r.actual.workspace+"/"+h.publication.prefix);
 eq("projection/contract_names",rp.roles.map(z=>z.role),dc.roles.map(z=>z.role));
 for(let i=0;i<rp.roles.length;i++){
  const z=rp.roles[i],c=dc.roles[i],match=/^([A-Z]+)\+'([^']*)'$/.exec(z.javascript_expression);
  eq("projection/"+i+"/index",z.index,i);
  const projected=match&&typeof rp.variables[match[1]]==="string"?rp.variables[match[1]]+match[2]:null;
  eq("projection/"+i+"/path",projected,z.canonical_expected_path);
  eq("projection/"+i+"/contract_expression",z.javascript_expression,c.javascript_path_expression);
 }
 eq("current_candidate_control_readback",x.actualControlReadback.status,"PASS");eq("current_candidate_control_count",x.actualControlReadback.paths,8);
 eq("observer/status",o.status,"PASS_TWO_METADATA_HEADERS_ONLY");eq("observer/checks_successful",o.checks.every(z=>z.pass),true);eq("observer/check_count",o.checks.length,24);
 eq("observer/initializations",x.observerInitializations,1);eq("observer/invocations",x.observerInvocations,1);eq("observer/output_saved_before_interpretation",x.outputSaved,true);
 eq("observer/header_count",o.header_JSON_parses,2);eq("observer/header_byte_bounds",o.observations.every(z=>z.json_utf8_bytes<=8192),true);
 for(const field of ["payload_chunks_parsed","remaining_headers_parsed","terminal_records_parsed","original_requests_by_reviewer","decoder_calls"])eq("observer/"+field,o[field],0);
 eq("observer/first_role",o.observations[1].header.role,"coordinator_failure");eq("observer/first_role_path",o.observations[1].header.path,rp.roles[0].canonical_expected_path);
 eq("observer/BEGIN_protocol",o.observations[0].header.schema,h.protocol);
 eq("history/closed_scope_count",h.closed_prior_scopes.length,5);
 eq("history/all_closed",h.closed_prior_scopes.every(z=>z.permanently_closed===true&&z.original===1&&z.observer===1&&z.decoder===1&&z.archive===0),true);
 return{schema:"p196.third_indexed_tree.current_postcustody_comparisons.v1",status:checks.every(c=>c.pass)?"PASS":"FAILED",successful:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,original_calls:0,observer_replays:0,decoder_calls:0,proof_calls:0,subject_program_calls:0};
}
