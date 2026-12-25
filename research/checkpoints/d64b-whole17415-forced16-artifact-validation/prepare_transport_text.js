function prepareWhole15RemoteIntakeTransport(x, identity) {
  const fail=s=>{throw Error(s);};
  if(identity(x.transport_template).git_blob!=="851de19396e26c9838c39bce542f5d1a7701b59b")fail("transport template");
  if(identity(x.workflow_template).git_blob!=="9fd89431ebde91b3c7e3a6ac3a8106b3ff92a44b")fail("workflow template");
  if(!/^[0-9a-f]{64}$/.test(x.transport_manifest_sha256))fail("manifest hash");
  if(!Number.isInteger(x.fresh)||!Number.isInteger(x.reused)||x.fresh+x.reused!==118||x.fresh<3)fail("actual partition");
  function edited(original) {
    let raw=original;const edits=[];
    return {apply(old,next){
      if(old===next)fail("identity edit");const count=raw.split(old).length-1;if(!count)fail("missing edit: "+old);
      raw=raw.split(old).join(next);edits.push({old,new:next,count});
    },finish(){let restored=raw;for(const e of [...edits].reverse()){if(restored.split(e.new).length-1!==e.count)fail("inverse count");restored=restored.split(e.new).join(e.old);}if(restored!==original)fail("inverse bytes");return {raw,edits,identity:identity(raw),template:identity(original)};}};
  }
  const t=edited(x.transport_template);
  t.apply("01a82b7689113ece6629ca4ad9ba8d6d516e4d857abddca5ae4fde4bfae77f8b",x.transport_manifest_sha256);
  t.apply("d64b_fourteen_pairs_first_intake","d64b_whole17415_first_intake");
  t.apply("'owner':'carry_invariant'","'owner':'dedup_and_closure'");
  t.apply("'historical_local_materialization_count':1,'historical_local_extraction_count':1",
          "'historical_local_materialization_count':0,'historical_local_extraction_count':0");
  t.apply("'remote_extraction_attempts':0,'remote_extractions':0,'owner_launcher_dispatched':False,'owner_validator_runs':0,",
          "'remote_extraction_attempts':0,'remote_extractions':0,'owner_launcher_dispatched':False,'owner_validator_runs':0,\n 'owner_validator_outcome':'NOT_DISPATCHED',");
  t.apply("assert len(cm['modules'])==84 and len(cm['new_modules'])==3 and cm['endpoint_audits']==11",
          "assert len(cm['modules'])==312 and len(cm['new_modules'])==118 and cm['endpoint_audits']==4");
  t.apply("record['raw_source_identities_checked']=84","record['raw_source_identities_checked']=312");
  const oldZip="  members=archive.infolist();assert len(members)==113 and len({x.filename for x in members})==113\n  assert sum(x.file_size for x in members)==M['uncompressed_archive_bytes']";
  const newZip=[
"  members=archive.infolist()",
"  assert len(members)==M['archive_members'] and len({x.filename for x in members})==M['archive_members']",
"  assert all(not x.is_dir() for x in members)",
"  receipt_path=HERE/'canonical_source_bound_receipt.json'",
"  assert sha(receipt_path)==M['canonical_receipt_sha256']",
"  receipt=json.loads(receipt_path.read_text())",
"  expected={x['path']:x for x in receipt['files']}",
"  assert len(expected)==len(receipt['files'])",
"  extras={'verification.json','verification_exit_code.txt','verification.log','preflight.json',",
"          'source_bound_receipt.json','catalog-write.log','catalog-check.log','references-check.log',",
"          'catalog.patch','generated-catalog.tar.gz'}",
"  assert not (set(expected)&extras)",
"  assert set(x.filename for x in members)==set(expected)|extras",
"  assert sum(x.file_size for x in members)<=M['maximum_uncompressed_archive_bytes']",
"  for info in members:",
"   assert info.file_size<=M['maximum_single_member_bytes']",
"   if info.filename in expected:assert info.file_size==expected[info.filename]['bytes'],info.filename",
"  record['uncompressed_archive_bytes']=sum(x.file_size for x in members)",
"  record['archive_inventory']=[{'path':x.filename,'bytes':x.file_size,'compressed_bytes':x.compress_size,'crc32':x.CRC} for x in members]"
].join("\n");
  t.apply(oldZip,newZip);
  t.apply(" record['owner_launcher_dispatched']=True",
          " record['owner_launcher_dispatched']=True\n record['owner_validator_outcome']='UNKNOWN_DISPATCHED_UNTIL_EXECUTION_RECEIPT'");
  t.apply(" if (H/'validation_execution.json').exists():\n  execution=json.loads((H/'validation_execution.json').read_text());record['owner_validator_runs']=execution['validator_runs']",
          " assert (H/'validation_execution.json').is_file(),'Dispatched owner launcher has no execution receipt; outcome is unknown.'\n if (H/'validation_execution.json').exists():\n  execution=json.loads((H/'validation_execution.json').read_text());record['owner_validator_runs']=execution['validator_runs']\n  record['owner_validator_outcome']='ACTUAL_EXECUTION_RECEIPT_PRESENT'");
  t.apply("==(3,0,11,84)","==("+x.fresh+","+x.reused+",4,312)");
  t.apply("assert len(gate['required_final_endpoints'])==2","assert len(gate['required_final_endpoints'])==4");
  t.apply(" record['status']='PASS_FIRST_OWNER_ARTIFACT_VALIDATION_REMOTE_RECOVERY'",
          " record['status']='PASS_FIRST_OWNER_ARTIFACT_VALIDATION_REMOTE_RECOVERY'\n record['owner_validator_outcome']='PASS_ONCE_ACTUAL_EXECUTION_RECEIPT'");
  t.apply("  record['status']='FAILED_REMOTE_RECOVERY_REQUIRES_INSPECTION'",
          "  record['status']=('UNKNOWN_OWNER_VALIDATOR_OUTCOME_REQUIRES_INSPECTION' if record['owner_launcher_dispatched'] and not (H/'validation_execution.json').is_file() else 'FAILED_REMOTE_RECOVERY_REQUIRES_INSPECTION')");
  t.apply("  emit('INTAKE_EXECUTION',H/'validation_execution.json')",
          "  emit('INTAKE_EXECUTION',H/'validation_execution.json')\n  emit('INTAKE_INTENT',H/'local_validation_intent.json')\n  emit('INTAKE_LOG',H/'local_validation.log')\n  emit('INTAKE_LAUNCHER_LOG',H/'launcher.log')");
  const transport=t.finish(),w=edited(x.workflow_template);
  w.apply("d64b FourteenPairs first artifact intake recovery","d64b Whole17415 first artifact intake");
  w.apply("d64b-closing17415-fourteen-pairs","d64b-whole17415-forced16");
  w.apply("d64b-fourteen-pairs-first-artifact-intake","d64b-whole17415-first-artifact-intake");
  w.apply("d64b-fourteen-pairs-artifact-intake-","d64b-whole17415-artifact-intake-");
  w.apply("d64b_fourteen_pairs_first_intake","d64b_whole17415_first_intake");
  const workflow=w.finish();
  return {status:"PREPARED_TEXT_ONLY_REQUIRES_CONTEXT_AND_INDEPENDENT_REVIEW",transport,workflow,
    qualification:"First original-artifact transfer and extraction occur only in the reviewed isolated remote execution. Exact archive digest/bytes and exact receipted inventory plus ten canonical workflow files are enforced. Their previously unseen aggregate uncompressed size is bounded and recorded from the actual ZIP; no prior local inspection is claimed. A dispatched owner launcher without an execution receipt is UNKNOWN, never implicitly retryable.",
    original_queries:0,compiler_invocations:0,validator_invocations:0,archive_transports:0};
}
