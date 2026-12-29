"use strict";
function canon(v){return Array.isArray(v)?"["+v.map(canon).join(",")+"]":v&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}":JSON.stringify(v);}
function run(I){
const checks=[],ck=(label,v)=>checks.push({label,pass:!!v}),eq=(a,b)=>canon(a)===canon(b),b=I.binding,c=I.contract,m=b.manifest;
ck("actual executable identity",b.source_commit===I.source_commit&&b.source_actual_metadata.sha===b.source_commit&&b.source_actual_metadata.tree.sha===b.source_tree);
ck("actual sole DATA ancestry",b.source_actual_metadata.parents.length===1&&b.source_actual_metadata.parents[0].sha===b.data_commit);
let tree=b.source_tree;const parts=b.preparation_prefix.split("/");for(let i=0;i<parts.length;i++){const r=b.preparation_path_chain[i];ck("actual preparation path "+i,r.tree===tree&&r.path===parts[i]&&r.type==="tree");tree=r.sha;}
ck("actual preparation subtree",tree===b.preparation_tree&&I.leaves.preparation_tree===tree);
ck("current8/19/24/139",m.scope.modules===8&&m.scope.endpoints===19&&m.scope.stages===24&&m.scope.old===139&&m.scope.prospective===147);
ck("current147/287 graph",m.graph.nodes===147&&m.graph.edges===287);
ck("contract exact source",c.reviewed_commit===b.source_commit&&c.actual_source_tree===b.source_tree&&c.actual_preparation_tree===b.preparation_tree&&c.source_identity_binding_pending===false);
ck("contract schema","p196-next-eight-low-high-return-control-review-v1"===c.required_report_schema&&c.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
ck("contract scope",c.new_module_count===8&&c.new_endpoint_count===19&&c.new_native_stages===24&&c.old_module_count===139);
ck("contract target hash",c.target_descriptor_sha256===b.target_descriptor_sha256);
ck("current author exclusion",c.excluded_runtime_author_agent===b.excluded_current_control_author&&b.excluded_current_control_author==="/root/native117_retry");
ck("controls pending",b.current_control_approval===false&&c.current_approval===false&&b.future_activation===null&&eq(c.controls_required,["root","independent"])&&c.distinct_reviewer_strings_required===true);
ck("complete roles",Object.keys(b.roles).length===98&&eq(c.roles,b.roles));
ck("complete input pins",Object.keys(b.input_pins).length===95&&eq(b.input_pins,m.input_pins));
const by=Object.fromEntries(I.leaves.leaves.map(x=>[x.path,x]));
for(const [p,pin]of Object.entries(m.files)){const x=by[p];ck("actual core file "+p,!!x&&x.sha===pin.git_blob&&x.size===pin.bytes&&x.mode==="100644");}
for(const [role,pin]of Object.entries(b.roles)){const p=pin.path.slice(b.preparation_prefix.length+1),x=by[p];ck("actual role "+role,pin.path===b.preparation_prefix+"/"+p&&!!x&&x.sha===pin.git_blob&&x.size===pin.bytes);}
for(const [p,pin]of Object.entries(b.input_pins)){const x=by[p];ck("actual input "+p,!!x&&x.sha===pin.git_blob&&x.size===pin.bytes);}
ck("literal complete source targets",eq(b.targets,I.scope.targets)&&b.targets.length===8&&b.targets.reduce((n,t)=>n+t.endpoints.length,0)===19);
ck("five freeze fields",eq([...c.freeze_fields].sort(),["activation_base","independent_control_review","root_control_review","source_commit","status"]));
for(const field of ["base138_restoration_preserved","received_task33_ready","accepted_task33_import_only","task33_historical124_context_exact_subset","separate_next2_acceptance_preserved"])ck("current control requirement "+field,c.required_literals[field]===true);
for(const k of ["original_requests","opaque_body_reads","native_calls","parser_invocations","ref_mutations","source_audit_changes"])ck("zero "+k,b[k]===0);
const failures=checks.filter(x=>!x.pass);return{schema:"p196-eight-low-high-return-actual-binding-checks-v1",checks_passed:checks.length-failures.length,checks_failed:failures.length,failures,checks};
}
module.exports={run};
