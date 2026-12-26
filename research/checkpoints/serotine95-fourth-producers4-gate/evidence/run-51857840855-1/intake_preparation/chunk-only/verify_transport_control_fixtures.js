
function testBound385cTransportControlsFixtures(review,U,D,input){
 const clone=x=>JSON.parse(JSON.stringify(x)),out=[];
 const H=s=>{const b=U.utf8encode(s),g=D.gitCreate(b.length);D.update(g,b);return {bytes:b.length,sha256:U.sha256(b),git_blob:D.finish(g)};};
 const b64=b=>{const a="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",parts=[];for(let i=0;i<b.length;i+=3){const n=(b[i]<<16)|((b[i+1]||0)<<8)|(b[i+2]||0);parts.push(a[(n>>>18)&63]+a[(n>>>12)&63]+(i+1<b.length?a[(n>>>6)&63]:"=")+(i+2<b.length?a[n&63]:"="));}return parts.join("");};
 const E=clone(input.expected),S=clone(input.storage),CP=E.transport_request_template.carrier_prefix;
 const request=clone(E.transport_request_template);Object.assign(request,{status:"FROZEN",root_control_review:"PASS",expected_activation_parent_sha:"1".repeat(40),root_control_review_evidence:{commit:"2".repeat(40),path:"synthetic-fixture/root-review.json",bytes:2,sha256:"3".repeat(64),git_blob:"4".repeat(40)}});
 const b={schema:"p196-bound385c-exact-transport-controls-v1",files:{}};
 const paths=S.control_provenance.exact_repository_paths;
 const encode=(text)=>({...H(text),encoding:"base64",content:b64(U.utf8encode(text))});
 for(const p of paths)b.files[p]=encode(p===paths[0]?JSON.stringify(request):input.controls[p]);
 const names=["activation-commit.json","original-run.json","original-job.json","original-artifact.json"];
 const api={
  "activation-commit.json":{sha:"5".repeat(40),parents:[{sha:"1".repeat(40)}],tree:{sha:"6".repeat(40)}},
  "original-run.json":{id:E.run,run_attempt:1,head_sha:E.head,head_branch:"research/serotine95-mixed-prefix-20261224",status:"completed",conclusion:"failure",event:"push"},
  "original-job.json":{id:E.job,run_id:E.run,head_sha:E.head,status:"completed",conclusion:"failure"},
  "original-artifact.json":{id:E.artifact,size_in_bytes:E.archiveBytes,digest:"sha256:"+E.archiveSHA,expired:false,workflow_run:{id:E.run,head_sha:E.head}}
 };
 const I={expected:E,carrier:{commit:"7".repeat(40),prefix:CP},map:{member_count:1},apiJob:api[names[2]],apiArtifact:api[names[3]],transportApiFiles:{}},F={files:{}},R={archival_activation_head:"5".repeat(40)};
 const pin=(obj,path,role)=>{const content=JSON.stringify(obj),p=H(content);F.files[path]={...p,role};return {commit:I.carrier.commit,path:CP+"/"+path,content,...p,api_git_blob:p.git_blob};};
 I.controlBundleFile=pin(b,"transport/CONTROL_BUNDLE.json","exact-archival-activation-control-bundle");
 for(const n of names)I.transportApiFiles[n]=pin(api[n],"transport/"+n,"unchanged-github-api-response");
 for(const p of ["ORIGINAL_MEMBERS.json","CRITICAL_MEMBERS.json","archive_parts/CHUNKS.json",...Array.from({length:27},(_,i)=>"archive_parts/part-"+String(i).padStart(4,"0")+".bin"),"members/synthetic-fixture.txt"])F.files[p]={bytes:1,sha256:"8".repeat(64),git_blob:"9".repeat(40),role:"synthetic-fixture"};
 const base={I,S,F,R};
 const refreshBundle=x=>{const text=JSON.stringify(x.B),p=H(text);Object.assign(x.I.controlBundleFile,{content:text,...p,api_git_blob:p.git_blob});x.F.files["transport/CONTROL_BUNDLE.json"]={...p,role:"exact-archival-activation-control-bundle"};};
 const changeRequest=(x,fn)=>{const r=JSON.parse(U.utf8decode(U.b64decode(x.B.files[paths[0]].content)));fn(r);x.B.files[paths[0]]=encode(JSON.stringify(r));refreshBundle(x);};
 const changeAPI=(x,n,fn)=>{const a=JSON.parse(x.I.transportApiFiles[n].content);fn(a);const text=JSON.stringify(a),p=H(text);Object.assign(x.I.transportApiFiles[n],{content:text,...p,api_git_blob:p.git_blob});x.F.files["transport/"+n]={...p,role:"unchanged-github-api-response"};if(n===names[2])x.I.apiJob=a;if(n===names[3])x.I.apiArtifact=a;};
 const cases=[
  ["valid_exact_four_control_bundle",null,true],
  ["missing_control",x=>{delete x.B.files[paths[1]];refreshBundle(x);},false],
  ["extra_control",x=>{x.B.files["unexpected.py"]=encode("x");refreshBundle(x);},false],
  ["invalid_base64",x=>{x.B.files[paths[1]].content="!!!!";refreshBundle(x);},false],
  ["wrong_decoded_size",x=>{x.B.files[paths[1]].bytes++;refreshBundle(x);},false],
  ["wrong_decoded_hash",x=>{x.B.files[paths[1]].sha256="0".repeat(64);refreshBundle(x);},false],
  ["different_reviewed_controller",x=>{x.B.files[paths[1]]=encode(input.controls[paths[1]]+"\n");refreshBundle(x);},false],
  ["changed_original_artifact",x=>changeRequest(x,r=>r.original.artifact_id++),false],
  ["unfrozen_request",x=>changeRequest(x,r=>r.status="UNFROZEN"),false],
  ["missing_parent",x=>changeRequest(x,r=>r.expected_activation_parent_sha=null),false],
  ["missing_root_review_git",x=>changeRequest(x,r=>delete r.root_control_review_evidence.git_blob),false],
  ["wrong_controller_request_hash",x=>changeRequest(x,r=>r.controller_sha256="0".repeat(64)),false],
  ["false_original_run_success",x=>changeAPI(x,names[1],r=>r.conclusion="success"),false],
  ["wrong_original_job_head",x=>changeAPI(x,names[2],r=>r.head_sha="0".repeat(40)),false],
  ["wrong_original_artifact_id",x=>changeAPI(x,names[3],r=>r.id++),false],
  ["wrong_original_artifact_digest",x=>changeAPI(x,names[3],r=>r.digest="sha256:"+"0".repeat(64)),false],
  ["unbound_inventory_pin",x=>{x.F.files["transport/CONTROL_BUNDLE.json"].sha256="0".repeat(64);},false],
  ["wrong_carrier_path",x=>{x.I.controlBundleFile.path+="/other";},false],
  ["extra_inventory_file",x=>{x.F.files["transport/extra.json"]={bytes:1,sha256:"0".repeat(64),git_blob:"0".repeat(40)};},false],
  ["extra_api_metadata_input",x=>{x.I.transportApiFiles["extra.json"]=x.I.transportApiFiles[names[0]];},false],
  ["wrong_acquisition_partition",x=>changeRequest(x,r=>r.original_artifact_acquisitions={prior:1,current:1,total:2}),false],
  ["wrong_activation_parent",x=>changeAPI(x,names[0],r=>r.parents[0].sha="0".repeat(40)),false],
  ["noncanonical_base64_whitespace",x=>{x.B.files[paths[2]].content+="\n";refreshBundle(x);},false],
  ["extra_request_key",x=>changeRequest(x,r=>r.extra=true),false]
 ];
 for(const [id,mutate,expected] of cases){const x=clone(base);x.B=JSON.parse(x.I.controlBundleFile.content);if(mutate)mutate(x);let accepted=false,error=null,failed=[];try{const r=review(x.I,U,x.S,x.F,x.R);accepted=r.checks_failed===0;failed=r.checks.filter(c=>c.status!=="PASS").map(c=>c.id);}catch(e){error=String(e.message||e);}out.push({id,expected:expected?"ACCEPT":"REJECT",actual:accepted?"ACCEPT":"REJECT",status:accepted===expected?"PASS":"FAIL",failed_checks:failed,error});}
 return {schema:"p196-bound385c-transport-control-synthetic-fixtures-v1",status:out.every(x=>x.status==="PASS")?"PASS":"FAIL",checks:out,checks_passed:out.filter(x=>x.status==="PASS").length,checks_failed:out.filter(x=>x.status!=="PASS").length,accepted_cases:out.filter(x=>x.actual==="ACCEPT").length,rejected_cases:out.filter(x=>x.actual==="REJECT").length,synthetic_metadata_only:true,original_payload_reads:0,original_core_invocations:0,original_storage_validator_invocations:0,new_native_calls:0};
}
