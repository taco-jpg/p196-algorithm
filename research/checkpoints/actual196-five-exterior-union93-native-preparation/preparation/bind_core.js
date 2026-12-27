"use strict";
function bindFiveCore(input,H,R){
 const J=x=>JSON.stringify(x,null,2)+"\n",checks=[],ck=(name,v)=>{checks.push({name,passed:!!v});if(!v)throw Error(name);};
 const m=input.core_metadata,c=JSON.parse(input.old_contract),r=JSON.parse(input.old_readiness);
 ck("actual current core",m.sha==="c8d4d76d4e8f443e177cb9f7a5ce12fa06d07d61");
 ck("actual current tree",m.tree.sha==="80376e29af1fac7f554fc5f113e8a05c9fefaafc");
 ck("sole actual data parent",R.same(m.parents.map(x=>x.sha),["1c9ae13d38434de8392f238ac8e7f1f2f8008dc3"]));
 ck("unbound prior core contract",c.reviewed_commit===null&&c.source_identity_binding_pending===true);
 ck("current24 roles",Object.keys(c.roles).length===24);
 ck("fixed5 full5 stage15 providers93",c.new_module_count===5&&c.new_endpoint_count===5&&c.new_native_stages===15&&c.old_module_count===93);
 ck("prior readiness pending",r.current_runtime_commit===null&&r.source_identity_binding_pending===true);
 c.reviewed_commit=m.sha;c.source_identity_binding_pending=false;
 r.current_runtime_commit=m.sha;r.source_identity_binding_pending=false;
 r.status="PREPARED_INACTIVE_CORE_BOUND_CURRENT_CONTROLS_PENDING";
 r.blockers=["Fresh Root and independent current control reviews are required before activation."];
 ck("no current source approval invented",c.current_root_control===null&&c.current_independent_control===null&&c.current_approval===false);
 ck("no activation inferred",c.activation_base===null&&r.activation_base===null&&r.current_root_control===null&&r.current_independent_control===null);
 const contract=J(c),ready=J(r),cd=R.leaves(JSON.parse(input.old_contract),c),rd=R.leaves(JSON.parse(input.old_readiness),r);
 ck("only two contract fields",R.same(cd.map(x=>x.path).sort(),["$.reviewed_commit","$.source_identity_binding_pending"]));
 ck("only four readiness fields",R.same(rd.map(x=>x.path).sort(),["$.blockers.0","$.current_runtime_commit","$.source_identity_binding_pending","$.status"]));
 ck("24 role bodies untouched",R.same(c.roles,JSON.parse(input.old_contract).roles));
 ck("source and runtime checks separately bound",input.source_checks===215&&input.runtime_checks===407);
 const files={"CONTROL_REVIEW_CONTRACT.json":contract,"READINESS.json":ready};
 files["CORE_BINDING.json"]=J({schema:"p196-five-actual-core-binding-v1",status:"ACTUAL_INACTIVE_CORE_BOUND_CURRENT_CONTROLS_PENDING",core:m,
 actual_data_snapshot:"1c9ae13d38434de8392f238ac8e7f1f2f8008dc3",current_core_manifest:input.current_core_manifest,
 core_readback_receipt:{path:input.prefix+"/CORE_READBACK_RECEIPT.json",...input.core_readback_pin},
 bound_contract:H(contract),source_preparation_checks:215,runtime_author_checks:407,checks_failed:0,
 mathematical_source_changes:0,current_runtime_changes:0,scope_source_commit:null,activation_base:null,current_root_control:null,current_independent_control:null,
 fresh_controls_required:["Root","independent"],no_native_acceptance_claim:true,original_endpoint_requests:0,opaque_payload_reads:0,ref_mutations:0});
 files["BINDING_DELTA.json"]=J({schema:"p196-five-core-binding-delta-v1",core:m.sha,
 contract:{before:input.old_contract,after:contract,before_pin:H(input.old_contract),after_pin:H(contract),leaf_changes:cd},
 readiness:{before:input.old_readiness,after:ready,before_pin:H(input.old_readiness),after_pin:H(ready),leaf_changes:rd},
 controller_workflow_source_audit_provider_cache_changes:0,scope_changed:false,source_native_pending:true});
 const report={schema:"p196-five-binding-author-checks-v1",status:"PASS_ACTUAL_CORE_BINDING",checks_passed:checks.length,checks_failed:0,checks,source_checks_separate:215,runtime_checks_separate:407,native_executions:0,ref_mutations:0};
 files["BINDING_CHECKS.json"]=J(report);return{files,report};
}
