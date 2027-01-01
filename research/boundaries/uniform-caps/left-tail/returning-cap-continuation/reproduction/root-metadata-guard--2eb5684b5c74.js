function guardNext3Metadata(input) {
const fail=(ok,message)=>{if(!ok)throw Error(message);};
const positive=n=>Number.isSafeInteger(n)&&n>0;
fail(positive(input.run.id)&&positive(input.run.workflow_id),"Positive actual run/workflow IDs required");
fail(/^[0-9a-f]{40}$/.test(input.run.head_sha),"Actual40-hex head required");
fail(input.jobs.total_count===1&&input.jobs.jobs.length===1&&positive(input.jobs.jobs[0].id),"One positive actual job ID required");
fail(positive(input.probe.id)&&positive(input.context.id)&&input.probe.id!==input.context.id,"Distinct positive stage artifact IDs required");
return true;
}