function finalizeJointPrimary(input,H) {
  let checks=0;
  const need=(ok,label)=>{checks++;if(!ok)throw Error(label);};
  const equal=(a,b,label)=>need(JSON.stringify(a)===JSON.stringify(b),label);
  const pin=(r,label)=>{
    need(r&&/^[0-9a-f]{40}$/.test(r.git_blob)&&/^[0-9a-f]{64}$/.test(r.sha256)&&Number.isSafeInteger(r.bytes)&&r.bytes>=0,label);
    if(typeof r.raw==="string")equal(H(r.raw),{sha256:r.sha256,bytes:r.bytes},label+" raw bytes");
  };
  need(input.base.status==="PENDING_ORIGINAL_AXIOM_QUERY_CUSTODY","pending primary only");
  pin(input.query,"actual original query");pin(input.export_receipt,"actual exporter receipt");
  need(typeof input.query.raw==="string"&&input.query.bytes>0&&input.query.bytes<=16384,"bounded original query");
  const e=JSON.parse(input.export_receipt.raw);
  equal(e.status,"PASS_SINGLE_ORIGINAL_AXIOM_QUERY_BYTE_EXPORT_ONLY","actual original query export PASS");
  equal([e.original_run,e.original_job,e.original_source,e.original_artifact,e.original_artifact_bytes,e.original_artifact_sha256],
    [51787225792,160100051574,"f3f66717aae37141cee925df8de89749df0bca59",17849616904,12547862,"4dc8c00202b2e14e395678de298f8a8068cdef4d2e0033151eee75cd349c9736"],"exact original identity");
  equal([e.original_archive_downloads,e.central_directory_reads,e.selected_member_reads,e.previously_emitted_body_reads,e.compiler_calls,e.checker_calls,e.query_executions,e.proof_calls,e.git_write_calls],[1,1,1,0,0,0,0,0,0],"sole missing-byte read only");
  const member="workspace/scratch/41adaf5a294f/profile_strengthened_witness/first_compile/official_gate/transport_kernel_verification/ProfileStrengthenedWitness/attempt_0001/AxiomAudit.lean";
  equal([e.selected_member,e.exported_query.label,e.exported_query.sha256,e.exported_query.bytes],[member,member,input.query.sha256,input.query.bytes],"actual selected query binding");
  need(input.query_content_review?.status==="PASS_ORIGINAL_QUERY_MATCHES_EXECUTED_AUDIT_SCOPE"&&input.query_content_review.query_sha256===input.query.sha256,"actual recovered source scope review required");
  equal([e.hosted_run,e.hosted_source],[input.export_observation.run_id,input.export_observation.source_commit],"original exporter observation");
  need(input.export_observation.provider_conclusion==="success"&&input.export_observation.original_job_log_fetches===1&&input.export_observation.stdout_decoder_runs===1,"once-only exporter custody");
  need(input.core_validation.status==="PASS_ORIGINAL_OFFICIAL_BYTES_QUERY_SOURCE_PENDING"&&input.core_validation.checks===13781,"retained core metadata validation");
  equal(input.base.protected_inputs,input.invocation.protected_before,"all 1701 original key spellings and values");
  equal(input.invocation.protected_before,input.invocation.protected_after,"original before/after equality");
  equal([Object.keys(input.base.protected_inputs).length,Object.keys(input.base.accepted_module_pins).length],[1701,82],"full maps");
  const primary=JSON.parse(JSON.stringify(input.base)),files={...input.fixed_files};
  primary.status="PASS";primary.incomplete_modules=0;
  const qpath="evidence/ProfileStrengthenedWitness/official/AxiomAudit.lean.txt";
  files[qpath]={git_blob:input.query.git_blob,sha256:input.query.sha256,bytes:input.query.bytes,original_member:member};
  files["evidence/original_audit_source_export_receipt.json"]={git_blob:input.export_receipt.git_blob,sha256:input.export_receipt.sha256,bytes:input.export_receipt.bytes};
  primary.modules[0].files=Object.entries(files).filter(([p])=>p.startsWith("evidence/")||p.startsWith("sources/")).map(([path,r])=>({path,...r}));
  const opath="objects/P196/FoldedDFAMonitor/AnchoredReachableOrder/ProfileStrengthenedWitness.olean";
  primary.modules[0].object_transport={path:opath,...files[opath],encoding:"raw-lean-object"};
  primary.original_evidence_custody.selected_original_query_export={...input.export_observation,receipt:{git_blob:input.export_receipt.git_blob,sha256:input.export_receipt.sha256,bytes:input.export_receipt.bytes},query:files[qpath],original_archive_downloads:1,original_directory_reads:1,selected_original_body_reads:1,previously_emitted_body_rereads:0,proof_calls:0};
  primary.original_archive.body_custody="ONE_EXACT_ARCHIVE_DOWNLOAD_FOR_SOLE_MISSING_ORIGINAL_QUERY";
  primary.original_archive.original_query_export_commit=input.export_observation.preservation_commit;
  primary.original_archive.original_query_export_artifact=input.export_observation.retained_export_artifact;
  primary.original_evidence_validation.original_query_source_status="PASS_VERBATIM_ORIGINAL_QUERY_RECOVERED_AND_REVIEWED";
  primary.original_evidence_validation.original_query_source_sha256=input.query.sha256;
  primary.original_evidence_validation.query_source_review=input.query_content_review;
  primary.original_evidence_validation.original_raw_json_reserialized=false;
  primary.original_evidence_validation.original_float_receipts_retained_as_raw_blobs=true;
  for(const [path,row] of Object.entries(files))pin(row,"retained original payload "+path);
  return {primary,files,assembly:{schema:"p196-joint-compact-primary-metadata-assembly-v1",status:"PASS_COMPACT_JOINT_PRIMARY_METADATA",checks,original_receipts_reserialized:false,compiler_calls:0,checker_calls:0,archive_calls:0,proof_calls:0,independent_primary_acceptance:"ROOT_REVIEW_REQUIRED"}};
}