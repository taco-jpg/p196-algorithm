function resolveReviewerSelectors(){
 const K="Sparse10805Actual:",L=n=>load(K+n),E=p=>L("export:"+p);
 const T=eval("("+L("comparison_common_code")+")")(K+"checks:reviewer_resolution",{manifest:L("manifest").pin,binding:L("actual_binding").pin,compile_dispatch:E("compile_dispatch.log").pin,compiler_receipt:E("compiler_stage/receipt.json").pin,compiler_log:E("compiler_stage/compiler.log").pin}),{eq}=T;
 const b=L("actual_binding").data,m=L("manifest").data,d=L("decoded_complete").data;
 eq("R01_three_field_pin",{bytes:b.original.bytes,sha256:b.original.sha256,git_blob:b.original.git_blob},m.original);
 eq("R01_custody_commit",b.original.custody_commit,d.original_identity.custody_commit);
 eq("R01_custody_path",b.original.path,d.original_identity.path);
 const summary=L("compile_dispatch_line:0"),receipt=E("compiler_stage/receipt.json").data,mirrors=E("compiler_stage/mirrors.json").data;
 eq("R02_primary_receipt",summary.primary_receipt,receipt.stage_path+"/receipt.json");
 eq("R02_workspace_receipt",summary.workspace_receipt,receipt.workspace_attempt+"/receipt.json");
 eq("R02_complete_summary",summary,{primary_receipt:receipt.stage_path+"/receipt.json",workspace_receipt:receipt.workspace_attempt+"/receipt.json",...receipt,mirrors:mirrors.mirrors});
 const raw=E("compile_dispatch.log").raw;
 eq("R02_compiler_log_after_summary",raw.slice(raw.indexOf("\n")+1),E("compiler_stage/compiler.log").raw+"\n");
 const result=T.finish({resolved_incidents:["SPARSE-ACTUAL-REVIEW-R01","SPARSE-ACTUAL-REVIEW-R02"],subject_findings:[],previous_successful_comparisons_replayed:0});
 if(result.failed_comparisons===0){const incidents=L("reviewer_incidents").map(x=>({...x,status:"RESOLVED_REVIEWER_ONLY_NO_SUBJECT_CHANGE",resolution_record:"checks/reviewer_selector_resolution.json"}));store(K+"reviewer_incidents",incidents);}
 return result;
}
