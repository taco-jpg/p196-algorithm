"use strict";
const {H}=require("./hash_runtime.cjs");
const {assignment}=require("./build_runtime.cjs");
function check(I){
 const rows=[],ok=(name,test)=>rows.push({name,passed:!!test}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 let inv=I.runtime.controller;
 for(const f of I.runtime.controller_frames.slice().reverse()){ok("controller frame "+f.label,inv.slice(f.start_utf16,f.start_utf16+f.new.length)===f.new);inv=inv.slice(0,f.start_utf16)+f.old+inv.slice(f.start_utf16+f.new.length);}
 ok("complete controller inverse",inv===I.baseline_controller);
 let wf=I.runtime.workflow;for(const f of I.runtime.workflow_frames.slice().reverse()){if(wf.slice(f.start_utf16,f.start_utf16+f.new.length)!==f.new)throw Error("workflow inverse");wf=wf.slice(0,f.start_utf16)+f.old+wf.slice(f.start_utf16+f.new.length);}
 ok("complete workflow inverse",wf===I.baseline_workflow);
 ok("literal native stage",I.runtime.controller.includes(I.native_stage)&&I.baseline_controller.includes(I.native_stage)&&H(I.native_stage).bytes===5290);
 const old=assignment(I.baseline_controller,"INPUT_PINS").value,cur=assignment(I.runtime.controller,"INPUT_PINS").value,changed=Object.keys(old).filter(k=>!eq(old[k],cur[k])).sort();
 ok("six exact changed input pins",eq(changed,["FULL_TYPE_INVENTORY.json","GIT_ORIGIN_CACHE_MANIFEST.json","ORIGIN_CACHE_BINDING.json","PROJECT_CLOSURE.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json","git_origin_cache.py"].sort()));
 ok("all99 current input pins",Object.keys(cur).length===99&&changed.every(k=>eq(cur[k],H(I.files[k]))));
 ok("all102 current control roles",Object.keys(I.contract.roles).length===102&&Object.values(I.contract.roles).every(p=>{const rel=p.path.slice(I.prefix.length+1);return !(rel in I.files)||eq({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob},H(I.files[rel]));}));
 ok("literal source review helper",I.source_review_helper.git_blob==="4284e5a7adecc42581b3c445a9fbf6fc4707163a");
 ok("exact current copy and executable counts",assignment(I.runtime.controller,"CONTROL_FILES").value.length===120&&assignment(I.runtime.controller,"EXECUTABLE_INPUT_FILES").value.length===111);
 ok("existing control predicates and freeze fields literal",eq(I.contract.required_literals,I.baseline_contract.required_literals)&&eq(I.contract.freeze_fields,I.baseline_contract.freeze_fields));
 ok("current nonauthor controls pending",I.contract.current_approval===false&&I.contract.reviewed_commit===null&&I.contract.excluded_runtime_author_agent==="/root/m191_runtime");
 ok("current source data verified",I.data_checks.checks_passed===49&&I.data_checks.checks_failed===0);
 return{schema:"p196-next-two-runtime-author-checks-v1",checks_passed:rows.filter(r=>r.passed).length,checks_failed:rows.filter(r=>!r.passed).length,checks:rows,native_acceptance:false,current_approval:false,qualification:"Current runtime source/delta checks only; all accepted proof 和 transport mechanisms are reused without execution."};
}
module.exports={check};
