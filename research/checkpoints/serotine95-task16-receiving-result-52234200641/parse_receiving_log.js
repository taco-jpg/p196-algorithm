function parseTask16ReceivingTranscript(raw,expected,H) {
  const checks=[],ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);},hex=s=>typeof s==="string"&&/^[0-9a-f]{40}$/.test(s),pin=p=>p&&Number.isInteger(p.bytes)&&p.bytes>0&&/^[0-9a-f]{64}$/.test(p.sha256)&&hex(p.git_blob);
  ck("complete.original.log.pin",["bytes","sha256","git_blob"].every(k=>H(raw)[k]===expected.log_pin[k]));
  ck("success.receiver.identity",expected.run_id===52234200641&&expected.job_id===161528656302&&expected.attempt===1&&expected.head==="ba74a3a5c42d00e29d452defc9847819e191e7d2"&&expected.conclusion==="success");
  const lines=raw.split("\n"),get=label=>{const hits=lines.filter(line=>line.includes(label+" "));ck("single."+label,hits.length===1);return JSON.parse(hits[0].slice(hits[0].indexOf(label+" ")+label.length+1).trim());};
  ck("no.failure.marker",!raw.includes("R95_RECEIVE_TASK16_BINARY_FAILED "));
  const data=get("R95_RECEIVE_TASK16_BINARY_GROUP_DATA"),group=get("R95_RECEIVE_TASK16_BINARY_GROUP_RESULT"),result=get("R95_RECEIVE_TASK16_BINARY_RESULT");
  ck("original.case.identity",data.case===expected.case_id&&group.case_id===expected.case_id);
  ck("actual.data.commit.tree",hex(data.commit)&&hex(data.tree));
  ck("group.data.binding",group.data_core_commit===data.commit);
  ck("exact.selected.module",JSON.stringify(group.module_order)===JSON.stringify(expected.module_order));
  ck("exact.group.descriptor.path",group.descriptor_origin.path===expected.output_prefix+"/"+expected.case_id+"/VERIFIED_ORIGINALS.json");
  ck("descriptor.origin.full.pin",hex(group.descriptor_origin.commit)&&pin(group.descriptor_origin));
  ck("result.closed.verified",result.status==="CLOSED_VERIFIED_PUBLISHED");
  ck("result.one.original.zero.native.refs",result.original_requests===1&&result.native_processes===0&&result.ref_mutations===0);
  ck("complete.one.group",Array.isArray(result.groups)&&result.groups.length===1&&JSON.stringify(result.groups[0])===JSON.stringify(group));
  ck("actual.final.commit.tree",hex(result.final_commit)&&hex(result.tree));
  ck("batch.commit.final",result.batch_origin.commit===result.final_commit);
  ck("batch.origin.full.pin",pin(result.batch_origin));
  ck("exact.batch.path",result.batch_origin.path===expected.output_prefix+"/VERIFIED_BATCH.json");
  ck("three.distinct.publications",new Set([data.commit,group.descriptor_origin.commit,result.final_commit]).size===3);
  return {schema:"p196-receiving-original-log-result-v1",status:"RECEIVING_LOG_BINDINGS_PASS",data,group,result,checks_passed:checks.length,checks_failed:0,checks,original_archive_requests:1,receiver_original_log_requests:1,receiver_log_parser_executions:1,native_processes:0,accepted_proof_replays:0,original196_status:"UNDECIDED"};
}
