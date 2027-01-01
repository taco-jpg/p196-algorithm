function checkWeightedTransports(input, identityOf) {
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const clone=x=>JSON.parse(JSON.stringify(x)), checks=[];
 const add=(name,ok,detail)=>checks.push({topic:name.split(":")[0],name,passed:!!ok,...(detail===undefined?{}:{detail})});
 const decoded={};
 add("evidence:exact_six_roles",eq(Object.keys(input.evidence).sort(),Object.keys(input.pins).sort())&&Object.keys(input.evidence).length===6);
 for(const[k,v]of Object.entries(input.evidence)){
  add("evidence:"+k+":shape",eq(Object.keys(v).sort(),["full_text","identity"]));
  add("evidence:"+k+":pin",eq(v.identity,input.pins[k]));
  add("evidence:"+k+":full_text",eq(identityOf(v.full_text),input.pins[k]));
  decoded[k]=JSON.parse(v.full_text);
 }
 const zero=["compiler_invocations","checker_invocations","source_entries","provider_rebuilds","original_job_log_endpoint_reads","repository_mutations","archive_extractions_to_filesystem","non_object_tar_file_contents_read","request_retries"];
 function row(d,index,emit){
  const e=input.expectations[index],p=input.providers[index],s=e.stem,tr=d[s+"_transport"],rb=d[s+"_physical"],rc=d[s+"_reconstruction"],r=input.original[e.native_receipt_key],c=r.compile_carrier,member="object/"+p.module.replaceAll(".","/")+".olean";
  const out=[],cpt=(name,ok)=>{out.push({name,passed:!!ok});if(emit)add("semantic:"+s+":"+name,ok);};
  cpt("provider_order",e.provider_index===index);
  cpt("raw_object_descriptor",eq(p.transport,{kind:"RAW_GIT",payload:p.object}));
  cpt("native_source_object",eq(r.source,p.source)&&eq(r.object,p.object));
  for(const[k,v]of Object.entries({schema:"P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1",status:"EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION",repository:"taco-jpg/p196-algorithm",source:p.source,object:p.object,controller:e.controller,manifest:e.frozen_manifest,original_full_PASS_receipt:p.qualified_receipt,Root_adoption:p.root_adoption,original_run:p.original_run,original_head:p.original_head,artifact_id:c.artifact_id,artifact_name:c.artifact_name,outer_archive:c.outer_archive,package:c.package,package_member:c.package_member,extracted_member:member,current_run:e.transport_run,current_head:e.transport_head,current_attempt:1,chunk_count:e.chunk_count,chunk_bytes:16384,limits:e.limits})){cpt("transport_"+k,eq(tr[k],v));}
  cpt("original_run_type",Number.isInteger(tr.original_run));
  cpt("current_run_type",typeof tr.current_run==="string");
  cpt("attempt_type",Number.isInteger(tr.current_attempt));
  cpt("chunk_type_and_count",Number.isInteger(tr.chunk_count)&&tr.chunk_count===Math.ceil(p.object.bytes/16384));
  for(const k of zero)cpt("zero_"+k,Number.isInteger(tr[k])&&tr[k]===0);
  cpt("redirect_authorization",tr.signed_redirect_authorization_forwarded===false);
  const am=tr.artifact_metadata;
  for(const[k,v]of Object.entries({id:c.artifact_id,name:c.artifact_name,expired:false,size_in_bytes:c.outer_archive.bytes,digest:"sha256:"+c.outer_archive.sha256,url:"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/"+c.artifact_id,archive_download_url:"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/"+c.artifact_id+"/zip"}))cpt("artifact_"+k,eq(am[k],v));
  cpt("artifact_original_run",am.workflow_run.id===p.original_run&&am.workflow_run.head_sha===p.original_head&&am.workflow_run.head_branch==="main");
  const req=tr.requests;
  cpt("request_count",req.length===4);
  cpt("request_labels",eq(req.map(x=>x.label),["activation_commit","artifact_metadata","artifact_zip","signed_artifact_zip"]));
  cpt("request_status",eq(req.map(x=>x.status),[200,200,302,200]));
  cpt("request_methods",req.every(x=>x.method==="GET"));
  cpt("request_auth",req.slice(0,3).every(x=>x.authorization_attached===true)&&req[3].authorization_attached===false);
  cpt("request_exact_zip_bytes",req[3].bytes===c.outer_archive.bytes);
  cpt("bounded_tar",Number.isInteger(tr.tar_bytes)&&tr.tar_bytes>0&&tr.tar_bytes<=4194304);
  cpt("bounded_unique_members",tr.tar_members.length>=1&&tr.tar_members.length<=16&&new Set(tr.tar_members.map(x=>x.name)).size===tr.tar_members.length);
  cpt("unique_exact_object_member",eq(tr.tar_members.filter(x=>x.name===member),[{bytes:p.object.bytes,name:member}]));
  for(const[k,v]of Object.entries({schema:"P196_ROOT_EXACT_OBJECT_RECONSTRUCTION_V1",status:"COMPLETE_BYTES_CHECKED_RAW_BLOB_CREATED_PHYSICAL_READBACK_PENDING",run_id:Number(e.transport_run),job_id:e.transport_job,run_attempt:1,head:e.transport_head,frozen_manifest:e.frozen_manifest,receipt:input.pins[s+"_transport"],object:p.object,chunk_count:e.chunk_count,original_transport_log:e.original_transport_log,one_based_exact_indices:true,all_chunks_full_SHA256_checked:true,full_object_SHA256_and_Git_identity_checked:true,object_path:e.path,proof_credit_added:0}))cpt("reconstruction_"+k,eq(rc[k],v));
  cpt("reconstruction_numeric_types",Number.isInteger(rc.run_id)&&Number.isInteger(rc.run_attempt)&&Number.isInteger(rc.proof_credit_added));
  cpt("created_exact_raw_blob",rc.exact_raw_blob_create_response.isError===false&&rc.exact_raw_blob_create_response.structuredContent.sha===p.object.git_blob);
  cpt("reconstruction_checks",rc.checks.length>0&&rc.checks.every(x=>x.passed===true));
  for(const[k,v]of Object.entries({schema:"P196_EXACT_RAW_OBJECT_PHYSICAL_READBACK_V1",status:"FULL_BASE64_FILE_READBACK_EXACT",repository:"taco-jpg/p196-algorithm",commit:e.publication,parent:e.publication_parent,path:e.path,request:{repository_full_name:"taco-jpg/p196-algorithm",path:e.path,ref:e.publication,encoding:"base64"},returned_sha:p.object.git_blob,returned_encoding:"base64",complete_decoded_identity:p.object,all_original_reconstructed_bytes_equal:true,reconstruction:input.pins[s+"_reconstruction"],transport_receipt:input.pins[s+"_transport"],original_transport_log:e.original_transport_log,original_run:Number(e.transport_run),original_job:e.transport_job,original_attempt:1,no_new_proof_credit:true}))cpt("physical_"+k,eq(rb[k],v));
  cpt("physical_numeric_types",Number.isInteger(rb.original_run)&&Number.isInteger(rb.original_attempt));
  return out;
 }
 for(let i=0;i<2;i++)row(decoded,i,true);
 const fixtures=[
 ["transport","source.git_blob","0".repeat(40)],["transport","object.sha256","0".repeat(64)],
 ["transport","original_full_PASS_receipt.git_blob","0".repeat(40)],["transport","Root_adoption.git_blob","0".repeat(40)],
 ["transport","controller.git_blob","0".repeat(40)],["transport","manifest.git_blob","0".repeat(40)],
 ["transport","original_run","53166572244"],["transport","current_run",53186598164],
 ["transport","current_attempt",true],["transport","artifact_id",0],["transport","package.bytes",1],
 ["transport","outer_archive.sha256","0".repeat(64)],["transport","chunk_count",1],
 ["transport","provider_rebuilds",1],["transport","compiler_invocations",false],
 ["transport","original_job_log_endpoint_reads",1],["transport","request_retries",1],
 ["transport","signed_redirect_authorization_forwarded",true],["transport","requests.3.authorization_attached",true],
 ["transport","requests.2.status",404],["transport","tar_bytes",4194305],
 ["reconstruction","object.git_blob","0".repeat(40)],["reconstruction","one_based_exact_indices",false],
 ["reconstruction","proof_credit_added",1],["reconstruction","checks.0.passed",false],
 ["physical","status","METADATA_ONLY"],["physical","returned_encoding","utf-8"],
 ["physical","commit","0".repeat(40)],["physical","request.encoding","utf-8"],
 ["physical","complete_decoded_identity.bytes",1],["physical","all_original_reconstructed_bytes_equal",false],
 ["physical","original_attempt",true],["physical","transport_receipt.git_blob","0".repeat(40)],
 ["physical","no_new_proof_credit",false]
 ];
 for(let i=0;i<2;i++)for(const[part,path,value]of fixtures){
  const mutant=clone(decoded),keys=path.split(".");let at=mutant[input.expectations[i].stem+"_"+part];for(const k of keys.slice(0,-1))at=at[k];at[keys.at(-1)]=value;
  let rejected=false;try{rejected=row(mutant,i,false).some(x=>!x.passed);}catch(_){rejected=true;}
  add("negative:"+input.expectations[i].stem+":"+part+"."+path,rejected);
 }
 const marks=["checked(raw, pin","original_job_log_endpoint_reads","repository_mutations","non_object_tar_file_contents_read","WEIGHTED_TRANSPORT_EVIDENCE_PINS","P196_ROOT_EXACT_OBJECT_RECONSTRUCTION_V1","P196_EXACT_RAW_OBJECT_PHYSICAL_READBACK_V1",'type(tr["current_run"]) is not str','type(tr["current_attempt"]) is not int','tr["signed_redirect_authorization_forwarded"] is not False','rb["all_original_reconstructed_bytes_equal"] is not True','rc["full_object_SHA256_and_Git_identity_checked"] is not True',"return decoded"];
 for(const s of marks)add("source:required_"+s,input.helper.includes(s));
 for(const s of ["Popen(","urlopen(","requests.get(","create_file(","write_bytes(","available.add("])add("source:no_"+s,!input.helper.includes(s));
 const failed=checks.filter(x=>!x.passed);
 return {schema:"P196_WEIGHTED_TWO_ORIGINAL_TRANSPORTS_AUTHOR_CHECKS_V1",status:failed.length?"FINDINGS":"PASS",comparisons:checks.length,negative_fixtures:fixtures.length*2,topics:[...new Set(checks.map(x=>x.topic))],checks,failed,python_executed:false,binary_payloads_acquired:0,endpoint_calls:0,proof_executions:0};
}