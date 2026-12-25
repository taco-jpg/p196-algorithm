function validateJointQueryCustody(input,H) {
 let checks=0;const need=(v,m)=>{checks++;if(!v)throw Error(m);};const eq=(a,b,m)=>need(JSON.stringify(a)===JSON.stringify(b),m);
 const d=input.decoded,p=input.pins;
 eq(Object.keys(d.files).length,7,"seven emitted original/export metadata bodies");
 for(const [name,f] of Object.entries(d.files)){eq(H(f.utf8),{sha256:f.sha256,bytes:f.bytes},"exact raw body "+name);eq([p[name].sha256,p[name].bytes],[f.sha256,f.bytes],"preserved body "+name);need(/^[0-9a-f]{40}$/.test(p[name].git_blob),"Git identity "+name);}
 const parsed=name=>JSON.parse(d.files[name].utf8);
 const head=parsed("provider/export_source_commit.json"),runs=parsed("provider/export_source_runs.json"),original=parsed("provider/original_run.json"),artifact=parsed("provider/original_artifact.json");
 eq(head.sha,"6c47d943105942765b3e60dc29dd246ac97de03a","actual exporter source");eq(head.parents.map(x=>x.sha),["08ab252081e83f05143b9ec8aa99e156244edd25"],"reviewed sole export parent");
 need(runs.total_count<100,"bounded exact-head listing");
 const matched=runs.workflow_runs.filter(x=>x.head_sha===head.sha&&x.path===".github/workflows/research-41ada-profile-strengthened-original-audit-source-export.yml");
 eq(matched.length,1,"unique export");eq([matched[0].id,matched[0].run_attempt],[51791640450,1],"first export run");
 eq([original.id,original.head_sha,original.run_attempt,original.status,original.conclusion],[51787225792,"f3f66717aae37141cee925df8de89749df0bca59",1,"completed","success"],"original proof provider");
 eq([artifact.id,artifact.size_in_bytes,artifact.digest,artifact.expired],[17849616904,12547862,"sha256:4dc8c00202b2e14e395678de298f8a8068cdef4d2e0033151eee75cd349c9736",false],"original exact archive");
 eq([artifact.workflow_run.id,artifact.workflow_run.head_sha],[original.id,original.head_sha],"original artifact provenance");
 const e=parsed("execution_receipt.json"),dir=parsed("selected_directory_metadata.json");
 eq(e.status,"PASS_SINGLE_ORIGINAL_AXIOM_QUERY_BYTE_EXPORT_ONLY","actual bounded export result");
 eq([e.original_run,e.original_job,e.original_source,e.original_artifact],[original.id,160100051574,original.head_sha,artifact.id],"original export identities");
 eq([e.hosted_run,e.hosted_source],[51791640450,head.sha],"observed export execution");
 eq([e.original_archive_downloads,e.central_directory_reads,e.selected_member_reads,e.previously_emitted_body_reads,e.compiler_calls,e.checker_calls,e.query_executions,e.proof_calls,e.git_write_calls],[1,1,1,0,0,0,0,0,0],"one original query body read only");
 eq([e.reader_reruns,e.restoration_calls,e.control_calls,e.automatic_retry,e.original_receipts_reserialized],[0,0,0,false,false],"no old operations repeated");
 const member="workspace/scratch/41adaf5a294f/profile_strengthened_witness/first_compile/official_gate/transport_kernel_verification/ProfileStrengthenedWitness/attempt_0001/AxiomAudit.lean";
 eq(e.selected_member,member,"actual recorded original audit member");
 eq([dir.original_directory_files,dir.central_directory_reads,dir.selected_member.path,dir.selected_member.bytes,dir.other_member_bodies_read,dir.previously_emitted_body_reads,dir.full_original_materialization],[866,1,member,213,0,0,false],"exact one-member directory selection");
 eq([e.exported_query.label,e.exported_query.bytes,e.exported_query.sha256],[member,213,"974c4042fff186401deea771256d59fee81ca0c82fae142c3403440e7bf47463"],"original raw query identity");
 eq([input.terminalRun.id,input.terminalRun.head_sha,input.terminalRun.run_attempt,input.terminalRun.status,input.terminalRun.conclusion],[51791640450,head.sha,1,"completed","success"],"original terminal observation");
 eq(input.jobs.jobs.length,1,"one actual export job");
 const j=input.jobs.jobs[0];eq([j.id,j.run_id,j.status,j.conclusion],[160114138119,51791640450,"completed","success"],"actual original job");
 for(const s of j.steps)eq([s.status,s.conclusion],["completed","success"],"actual export step "+s.name);
 eq(input.retention.artifacts.length,1,"one retained export carrier");
 const a=input.retention.artifacts[0];eq([a.id,a.size_in_bytes,a.digest,a.workflow_run.id,a.workflow_run.head_sha],[17850987829,12626717,"sha256:1a8943b4ec722f9cdb197a5c3a857cf9370645abd007b6da362b08c62b25b09c",51791640450,head.sha],"retained original archive and query carrier");
 need(input.contentReview.status==="PASS_ORIGINAL_QUERY_MATCHES_EXECUTED_AUDIT_SCOPE"&&input.contentReview.query_sha256===e.exported_query.sha256,"actual query content review");
 eq(input.decodeAttempt.attempts,1,"original stdout decoded once");
 eq(input.decodeAttempt.decoder_sha256,"8e076b5d121cf5d9cf84cdc5374300f7a178395dc6c4897e0667b70dcb58cdfa","reviewed decoder only");
 return {schema:"p196-joint-original-query-custody-metadata-readback-v1",status:"PASS_COMPLETE_ORIGINAL_AUDIT_SOURCE_CUSTODY",checks,original_run:51787225792,original_artifact:17849616904,export_run:51791640450,export_job:160114138119,original_query_git_blob:p[member].git_blob,original_query_sha256:e.exported_query.sha256,original_query_bytes:213,exported_raw_bodies:7,original_log_fetches:1,original_log_decodes:1,original_archive_downloads_in_export:1,original_directory_reads_in_export:1,selected_original_body_reads:1,other_original_body_reads:0,metadata_validation_archive_calls:0,proof_calls:0};
}