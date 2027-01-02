function testLiteral89RecoveryFrames(cfg,controller,make,decode) {
 const checks=[],clone=x=>JSON.parse(JSON.stringify(x)),ok=(v,n)=>{checks.push({name:n,passed:!!v});if(!v)throw Error(n);};
 const reject=(name,f,code)=>{let e=null;try{f();}catch(x){e=String(x.message||x);}ok(e!==null&&(!code||e===code),name);};
 const base=make(cfg,controller),out=decode(base.log,base.expected);
 ok(out.records.length===7,"seven original records");
 ok(out.records.every(x=>x.full_text===base.recordTexts[x.path]),"all raw UTF8 bytes retained exactly");
 ok(out.records.some(x=>x.path==="targets/target006.json"),"unentered original path retained");
 ok(out.original_statuses.targets[5].invocations===0&&out.original_statuses.targets[5].status==="UNENTERED_BLOCKED","target6 status comes from its literal record");
 ok(out.original_statuses.targets.slice(0,5).every(x=>x.status==="FIXTURE_ENTERED_ONLY"),"synthetic statuses are not promoted to mathematical PASS");
 const redirected=make(cfg,controller,null,r=>{r.requests[2].status=302;r.requests.push({label:"signed_artifact_zip",method:"GET",authorization_attached:false,status:200});});
 ok(decode(redirected.log,redirected.expected).records.length===7,"exact single unsigned-host redirect");
 const recordNeg=[
 ["wrong original summary run",o=>o["summary.json"].run_id="1","original_summary_identity"],
 ["wrong original summary head",o=>o["summary.json"].head="0".repeat(40),"original_summary_identity"],
 ["missing summary target",o=>o["summary.json"].targets.pop(),"original_summary_target_count"],
 ["wrong selected source coherently",o=>{o["summary.json"].targets[0].source={...o["summary.json"].targets[0].source,git_blob:"0".repeat(40)};o["target001.json"].source=o["summary.json"].targets[0].source;},"original_summary_target_identity"],
 ["wrong selected module coherently",o=>{o["summary.json"].targets[0].module="P196.Other";o["target001.json"].module="P196.Other";},"original_summary_target_identity"],
 ["missing target6 original record",o=>delete o["targets/target006.json"],"record_catalogue"],
 ["duplicate root and nested target record",o=>o["targets/target001.json"]=clone(o["target001.json"]),"record_catalogue"],
 ["receipt versus summary status differs",o=>o["target001.json"].status="ALTERED","original_summary_receipt_join"],
 ["boolean invocation coherently",o=>{o["target001.json"].invocations=false;o["summary.json"].targets[0].invocations=false;},"original_receipt_status_shape"],
 ["changed receipt source head",o=>o["target001.json"].source_commit="0".repeat(40),"original_receipt_head"],
 ["wrong original binding run",o=>o["target001.json"].original_entry.binding.run_id="1","original_receipt_binding_identity"],
 ["wrong original binding job type",o=>o["target001.json"].original_entry.binding.job_id=String(cfg.original_job),"original_receipt_binding_identity"],
 ["wrong original binding controller",o=>o["target001.json"].original_entry.binding.controller={...cfg.original_controller,git_blob:"0".repeat(40)},"original_receipt_binding_identity"],
 ["boolean original attempt",o=>o["target001.json"].original_entry.binding.run_attempt=true,"original_receipt_binding_identity"]
 ];
 for(const[name,mut,reason]of recordNeg)reject(name,()=>{const f=make(cfg,controller,mut);decode(f.log,f.expected);},reason);
 const receiptNeg=[
 ["wrong actual transport head",r=>r.current_head="0".repeat(40),"actual_recovery_context"],
 ["numeric actual run",r=>r.current_run=99900000001,"actual_recovery_context"],
 ["wrong actual manifest",r=>r.manifest={...r.manifest,git_blob:"0".repeat(40)},"actual_recovery_context"],
 ["recovery attempt2",r=>r.current_attempt=2,"actual_recovery_context"],
 ["original endpoint counter nonzero",r=>r.original_job_log_endpoint_reads=1,"zero_side_effect_original_job_log_endpoint_reads"],
 ["compiler counter nonzero",r=>r.compiler_invocations=1,"zero_side_effect_compiler_invocations"],
 ["filesystem extraction counter nonzero",r=>r.archive_extractions_to_filesystem=1,"zero_side_effect_archive_extractions_to_filesystem"],
 ["retry counter nonzero",r=>r.request_retries=1,"zero_side_effect_request_retries"],
 ["authorization forwarding",r=>r.signed_redirect_authorization_forwarded=true,"signed_host_authority"],
 ["extra HTTP request",r=>r.requests.push({label:"extra",method:"GET",authorization_attached:false,status:200}),"bounded_request_status"],
 ["wrong original metadata digest",r=>r.artifact_metadata.digest="sha256:"+"0".repeat(64),"original_artifact_metadata"],
 ["wrong original artifact job run",r=>r.artifact_metadata.workflow_run.id=1,"original_artifact_metadata"],
 ["wrong original archive endpoint",r=>r.artifact_metadata.archive_download_url+="?other","original_artifact_metadata"],
 ["unsafe single backslash tar path",r=>r.tar_members.push({name:"bad"+String.fromCharCode(92)+"path",bytes:0}),"tar_inventory_member"],
 ["unsafe NUL tar path",r=>r.tar_members.push({name:"bad"+String.fromCharCode(0)+"path",bytes:0}),"tar_inventory_member"],
 ["unsafe parent tar path",r=>r.tar_members.push({name:"../bad",bytes:0}),"tar_inventory_member"],
 ["tar record byte mismatch",r=>r.tar_members[0].bytes++,"original_member_inventory_join"],
 ["selected raw bytes rewrite flag",r=>r.original_member_bytes_rewritten=true,"carrier_joins"]
 ];
 for(const[name,mut,reason]of receiptNeg)reject(name,()=>{const f=make(cfg,controller,null,mut);decode(f.log,f.expected);},reason);
 const render=frames=>frames.map(f=>cfg.frame_prefix+JSON.stringify(f)).join("\n")+"\n";
 let fs=clone(base.frames);fs[1].index=2;reject("chunk wrong index",()=>decode(render(fs),base.expected),"chunk_identity");
 fs=clone(base.frames);fs[1].sha256="0".repeat(64);reject("chunk hash mismatch",()=>decode(render(fs),base.expected),"chunk_bytes");
 fs=clone(base.frames);fs.splice(1,1);reject("missing chunk",()=>decode(render(fs),base.expected),"payload_bounds");
 fs=clone(base.frames);fs[0].extra=true;reject("extra begin field",()=>decode(render(fs),base.expected),"begin_frame");
 fs=clone(base.frames);fs.at(-1).receipt.git_blob="0".repeat(40);reject("complete receipt binding mismatch",()=>decode(render(fs),base.expected),"complete_frames");
 reject("missing independent context",()=>decode(base.log,{}),"required_independent_transport_context");
 reject("unselected controller context",()=>decode(base.log,{...base.expected,controller:{...controller,git_blob:"0".repeat(40)}}),"required_independent_transport_context");
 return{schema:"P196_LITERAL89_ORIGINAL_RECOVERY_FRAME_TESTS_V1",status:"PASS_SYNTHETIC_FIXTURES_ONLY",checks,check_count:checks.length,positive_count:6,negative_count:checks.length-6,Python_executed:false,network_calls:0,native_processes:0,source_claims:0,fixture_authority:false};
}
