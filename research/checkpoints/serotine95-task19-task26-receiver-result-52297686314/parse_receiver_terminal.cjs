"use strict";
function parseReceiverTerminal(log,expected,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 add("whole saved receiver original",eq(H(log),expected.log_pin));
 add("receiver run identity",expected.run.id===52297686314&&expected.run.head_sha===expected.activation&&expected.run.run_attempt===1&&expected.run.event==="push"&&expected.run.status==="completed"&&expected.run.conclusion==="success");
 add("receiver job identity",expected.job.id===161736491113&&expected.job.status==="completed"&&expected.job.conclusion==="success");
 const read=tag=>{const all=[...log.matchAll(new RegExp("^.*?"+tag+" (\\{.*\\})\\r?$","gm"))];add("unique "+tag,all.length===1);if(all.length!==1)return null;return{offset:all[0].index,value:JSON.parse(all[0][1])};};
 const data=read("R95_RECEIVE_TASK19_TASK26_GROUP_DATA"),group=read("R95_RECEIVE_TASK19_TASK26_GROUP_RESULT"),final=read("R95_RECEIVE_TASK19_TASK26_RESULT");
 add("no receiver failure marker",!log.includes("R95_RECEIVE_TASK19_TASK26_FAILED "));
 if(data&&group&&final){const d=data.value,g=group.value,f=final.value,sha=x=>typeof x==="string"&&/^[0-9a-f]{40}$/.test(x),pin=o=>o&&Number.isInteger(o.bytes)&&o.bytes>0&&/^[0-9a-f]{64}$/.test(o.sha256)&&sha(o.git_blob);
  add("ordered immutable publications",data.offset<group.offset&&group.offset<final.offset);
  add("current group identity",d.case===expected.case_id&&g.case_id===expected.case_id);
  add("same data publication",sha(d.commit)&&sha(d.tree)&&g.data_core_commit===d.commit);
  add("closed verified published",f.status==="CLOSED_VERIFIED_PUBLISHED");
  add("single group",f.groups.length===1&&eq(f.groups[0],g));
  add("two accepted module order",eq(g.module_order,expected.module_order));
  add("descriptor origin",sha(g.descriptor_origin.commit)&&g.descriptor_origin.path===expected.output_prefix+"/"+expected.case_id+"/VERIFIED_ORIGINALS.json"&&pin(g.descriptor_origin));
  add("final immutable origin",sha(f.final_commit)&&sha(f.tree)&&f.batch_origin.commit===f.final_commit&&f.batch_origin.path===expected.output_prefix+"/VERIFIED_BATCH.json"&&pin(f.batch_origin));
  add("three distinct publication commits",new Set([d.commit,g.descriptor_origin.commit,f.final_commit]).size===3);
  add("single separately authorized receiver transfer",f.original_requests===1&&f.prior_archive_tool_requests===1&&f.combined_archive_transfers===2);
  add("no native process or ref mutation",f.native_processes===0&&f.ref_mutations===0);
 }
 const failed=checks.filter(x=>!x.pass).length;
 return{schema:"p196-current-task19-task26-receiver-terminal-result-v1",status:failed?"RECEIVER_TERMINAL_REJECTED":"RECEIVER_TERMINAL_VALID_PUBLISHED_OUTPUT_PENDING_ADMISSION",checks,checks_passed:checks.length-failed,checks_failed:failed,original_saved_commit:expected.original_saved_commit,original_log_pin:expected.log_pin,receiver_run:expected.run.id,receiver_job:expected.job.id,activation:expected.activation,data:data?.value||null,group:group?.value||null,final:final?.value||null,receiver_original_log_requests:1,receiver_log_parser_invocations:1,original_native_log_latch:"CLOSED1",original_native_parser_latch:"CLOSED1",new_native_processes:0};
}
module.exports={parseReceiverTerminal};
