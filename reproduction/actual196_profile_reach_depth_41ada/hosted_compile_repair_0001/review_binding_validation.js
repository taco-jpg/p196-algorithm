function verify(c,H,U){
 const checks=[];const ok=(v,l)=>{if(!v)throw Error(l);checks.push(l)};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const inv=(d,parent,next,label)=>{let raw=next;ok(H(raw)===d.sha256,label+" result pin");for(const e of [...d.edits].reverse()){ok(H(raw)===e.after_sha256,label+" after");for(const p of [...e.result_positions].reverse()){ok(raw.slice(p,p+e.new.length)===e.new,label+" inserted literal");raw=raw.slice(0,p)+e.old+raw.slice(p+e.new.length);}ok(H(raw)===e.before_sha256,label+" before");}ok(raw===parent,label+" exact inverse");};
 inv(c.derivations.installer,c.old["install_new_source.py"],c.files["install_new_source.py"],"installer");
 inv(c.derivations.plan,c.old["plan.json"],c.files["plan.json"],"plan");
 inv(c.derivations.coordinator,c.old["run_first_compile.py"],c.files["run_first_compile.py"],"coordinator");
 const http=c.http_derivation;
 inv(http,c.files["history/http_status_diagnostic_0001/run_first_compile.py"],c.files["run_first_compile.py"],"numeric HTTP diagnostic");
 ok(http.edits.length===2&&c.derivations.coordinator.edits.length===3,"one plan pin plus two HTTP diagnostic edits");
 ok(c.files["run_first_compile.py"].split("import urllib.error\n").length===2,"one urllib.error import");
 ok(c.files["run_first_compile.py"].split("'http_status': error.code if isinstance(error, urllib.error.HTTPError) else None,").length===2,"one numeric HTTP status field");
 ok(http.edits[1].new.replace(http.edits[1].old,"").trim()==="'http_status': error.code if isinstance(error, urllib.error.HTTPError) else None,","only numeric status added to failure data");
 inv(c.derivations.dispatch_template,c.old["dispatch.unbound.json"],c.files["dispatch.unbound.json"],"dispatch");
 const p=JSON.parse(c.files["plan.json"]),op=JSON.parse(c.old["plan.json"]),d=JSON.parse(c.files["dispatch.unbound.json"]),od=JSON.parse(c.old["dispatch.unbound.json"]);
 const cr=JSON.parse(c.compile_raw),hr=JSON.parse(c.hosted_raw);
 ok(H(c.compile_raw)==="c71a5a62bb9cc5ef315c7ca60db1b32ceb4fb8017e05d197aabfec98e69feab0","exact compile review");
 ok(H(c.hosted_raw)==="915e80622732245aad5934407bea9fe3423fbc07f68159edc4c5376fe23bc820","exact hosted source review");
 ok(cr.status==="PASS_PROFILE_REACH_DEPTH_REPAIR_FIRST_COMPILE_SOURCE"&&cr.reviewed_commit==="0a3078842a446cbc25d657dfae9c5b4d9c08c1c2","compile review scope");
 ok(hr.status==="PASS_PROFILE_REACH_DEPTH_HOSTED_REPAIR_COMPILE_PACKET"&&hr.reviewed_commit==="a0ef454b6cfe3ca5eb6d2043b06fd7f03a353341","hosted source review scope");
 for(const k of ["source_sha256","harness_sha256","execution_inputs_sha256","inventory_sha256","endpoint_plan_sha256"]){ok(cr[k]===op[k],"compile review actual "+k);if(k!=="endpoint_plan_sha256")ok(hr[k]===op[k],"hosted review actual "+k);}
 ok(cr.plan_sha256===op.original_compile_plan_sha256&&cr.plan_sha256===H(c.phase_files["first_compile_plan.json"]),"unchanged phase plan");
 ok(hr.plan_sha256===H(c.old["plan.json"])&&hr.coordinator_sha256===H(c.old["run_first_compile.py"])&&hr.installer_sha256===H(c.old["install_new_source.py"])&&hr.source_manifest_sha256===H(c.old["source_manifest.json"]),"original reviewed hosted pins");
 ok(p.compile_operations_review_sha256===H(c.compile_raw),"compile pin bound");
 ok(p.preliminary_hosted_source_review_sha256===H(c.hosted_raw),"preliminary hosted pin bound separately");
 ok(p.independent_hosted_review_sha256===null,"final hosted review not invented");
 ok(p.installer_sha256===H(c.files["install_new_source.py"]),"installer hash in plan");
 ok(c.files["install_new_source.py"].includes("REVIEW_SHA = '"+H(c.compile_raw)+"'"),"only actual compile review installed");
 ok(c.files["run_first_compile.py"].includes("PLAN_SHA = '"+H(c.files["plan.json"])+"'"),"coordinator exact new plan");
 for(const k of Object.keys(op)){if(["status","compile_operations_review_sha256","installer_sha256","unresolved"].includes(k))continue;ok(eq(p[k],op[k]),"unchanged plan "+k);}
 ok(eq(p.unresolved.slice(1),op.unresolved.slice(1)),"remaining unresolved statements unchanged");
 ok(Object.keys(p).filter(k=>!Object.hasOwn(op,k)).join(",")==="preliminary_hosted_source_review_sha256","sole added plan field");
 for(const k of Object.keys(od)){if(["plan_sha256","coordinator_sha256","installer_sha256"].includes(k))continue;ok(eq(d[k],od[k]),"unchanged dispatch "+k);}
 ok(d.plan_sha256===H(c.files["plan.json"])&&d.coordinator_sha256===H(c.files["run_first_compile.py"])&&d.installer_sha256===H(c.files["install_new_source.py"]),"dispatch future source pins");
 ok(d.expected_parent===null&&d.independent_review_sha256===null&&d.actual_run_id===null&&d.actual_source_commit===null&&d.actual_object===null,"activation and actual identities remain null");
 ok(!Object.hasOwn(c.files,"dispatch.json")&&!Object.hasOwn(c.files,"independent_hosted_review.json"),"no executable dispatch or fabricated final review");
 for(const pth of ["install_new_source.py","plan.json","run_first_compile.py","dispatch.unbound.json","source_manifest.json"])ok(c.files["history/review_binding_0001/"+pth]===c.old[pth],"preserved replaced original "+pth);
 for(const pth of ["requirements.json","restore_inputs.py","print_retained_diagnostics.py","workflow.yml.draft","history/parent_source_inventory.json","history/original_failure_boundary.json","history/original_failure/receipt.json","history/original_failure/compiler.log","history/original_failure/source.lean.txt","history/original_failure/custody_readback.json"]){ok(!Object.hasOwn(c.files,pth),"invariant current original "+pth);}
 ok(Object.keys(c.phase_blobs).length===107,"all107 phase files unchanged");
 for(const [pth,pin]of Object.entries(c.phase_blobs))ok(/^[0-9a-f]{40}$/.test(pin.sha)&&/^[0-9a-f]{64}$/.test(pin.sha256)&&pin.bytes>0,"preserved phase identity "+pth);
 ok(p.accepted_dependencies===79&&p.target_closure===80&&p.protected_paths===819&&p.distinct_payloads===542,"79/80/819/542 unchanged");
 ok(p.first_timeout_seconds===60&&p.per_attempt_maximum_seconds===1200&&p.address_space_limit_bytes===8589934592&&p.lean_threads===1&&p.stack_kib===262144,"strict caps unchanged");
 ok(p.first_compile_run_id===null&&p.first_compile_job_id===null&&p.first_compile_source_commit===null&&p.first_compile_artifact_id===null&&p.actual_compile_receipt===null&&p.actual_object===null,"future outcome wholly unbound");
 ok(c.binding.final_hosted_execution_review===null&&c.binding.dispatch===null&&c.binding.full_kernel_acceptance===false,"root final boundary remains pending");
 return {schema:"p196-depth-repair-review-binding-metadata-readback-v1",status:"PASS_EXACT_REVIEW_BINDING_SOURCE_ONLY",checks:checks.length,check_labels:checks,installer_edits:1,coordinator_edits:3,plan_edits:5,dispatch_template_edits:3,unchanged_phase_files:107,accepted_dependencies:79,target_closure:80,original_protected_paths:819,original_distinct_payloads:542,original_failed_attempt_preserved:true,actual_run:null,actual_object:null,final_execution_review:null,AST_calls:0,restoration_calls:0,compiler_calls:0,checker_calls:0,old_proof_replays:0,controls:0,workflow_activations:0};
}
