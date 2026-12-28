function extract(input){
 if(input.run.id!==52275522888||input.run.head_sha!=="f23d9e610e68629aabcd372c35e2e2063a90f414"||input.run.run_attempt!==1||input.run.status!=="completed"||input.run.conclusion!=="success")throw new Error("Receiver run identity");
 if(input.job.id!==161662678710||input.job.run_id!==52275522888||input.job.status!=="completed"||input.job.conclusion!=="success")throw new Error("Receiver job identity");
 const values={};
 for(const name of ["GROUP_DATA","GROUP_RESULT","RESULT"]){
  const marker="R95_RECEIVE_TASK33_"+name+" ";
  const lines=input.text.split("\n").filter(s=>s.includes(marker));
  if(lines.length!==1)throw new Error("Expected one receiver marker "+name);
  values[name]=JSON.parse(lines[0].slice(lines[0].indexOf(marker)+marker.length));
 }
 if(input.text.split("\n").some(s=>s.includes("R95_RECEIVE_TASK33_FAILED ")))throw new Error("Receiver failed marker");
 return {schema:"p196-current-task33-receiver-marker-extraction-v1",status:"EXTRACTED_NOT_YET_CUSTODY_VALIDATED",receiver_run_id:input.run.id,receiver_job_id:input.job.id,receiver_head:input.run.head_sha,case_id:"run-52270398887",data:values.GROUP_DATA,group:values.GROUP_RESULT,result:values.RESULT,original_native_replays:0};
}
module.exports={extract};
