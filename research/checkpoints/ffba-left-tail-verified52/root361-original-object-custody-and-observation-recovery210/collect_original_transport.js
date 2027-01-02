async function collectTransportResult(key) {
 const repo="taco-jpg/p196-algorithm",prefix="transport7_"+key,intent=load(prefix+"_endpoint_intent");
 if(!intent)throw Error("No saved original collection intent");
 const job=intent.data.job;
 if(load(prefix+"_endpoint_attempt")||(load("never_repeat_job_log_ids")||[]).includes(job))throw Error("Endpoint already attempted");
 store(prefix+"_endpoint_attempt",{job,intent:intent.identity});store("never_repeat_job_log_ids",[...(load("never_repeat_job_log_ids")||[]),job]);
 const response=await tools.mcp__codex_apps__github_fetch_workflow_job_logs({repo_full_name:repo,job_id:job});store(prefix+"_endpoint_response",response);
 if(response.isError)throw Error("Endpoint failed; do not repeat");
 const H=new Function(load("identity_helper").raw+";return{fileIdentity,gitBlobSha};")(),save=new Function("tools","store","H","repo",load("save_code")+";return save;")(tools,store,H,repo);
 const raw=response.structuredContent.content;store(prefix+"_raw_unsaved",raw);
 const endpoint=await save(prefix+"_endpoint",JSON.stringify(response)+"\n"),log=await save(prefix+"_raw",raw);
 const row=load("transport7_records")[key+".target"].data,F=load(prefix+"_frozen");
 const parser=new Function(load("identity_helper").raw+"\n"+load("zlib_transport_decoder_code")+";return rawTransport;")();
 const D=parser(raw,row,F,{run:intent.data.run,job,head:intent.data.head});store(prefix+"_decoded",D);
 const receipt=await save(prefix+"_receipt",D.receiptText),reconstruction=await save(prefix+"_reconstruction",D.record);
 const cr=await tools.mcp__codex_apps__github_create_blob({repository_full_name:repo,content:D.base64,encoding:"base64"});store(prefix+"_object_creation_response",cr);
 if(cr.isError||cr.structuredContent.sha!==D.identity.git_blob)throw Error("Binary Git object differs");
 const path=row.prefix+"/"+row.object_member;store(prefix+"_object_path",path);
 const entries=[{path,mode:"100644",type:"blob",sha:D.identity.git_blob},...[[row.prefix+"/TRANSPORT_RECEIPT.json",receipt.identity],[row.prefix+"/ROOT_RECONSTRUCTION.json",reconstruction.identity],[row.prefix+"/ORIGINAL_TRANSPORT_LOG.txt",log.identity],[row.prefix+"/ORIGINAL_TRANSPORT_ENDPOINT.json",endpoint.identity],[row.prefix+"/COLLECTION_INTENT.json",intent.identity]].map(([path,id])=>({path,mode:"100644",type:"blob",sha:id.git_blob}))];
 store(prefix+"_payload_entries",entries);
 return{key,run:intent.data.run,job,object:D.identity,receipt:receipt.identity,reconstruction:reconstruction.identity,endpoint:endpoint.identity,log:log.identity,all_original_bytes_verified:true};
}