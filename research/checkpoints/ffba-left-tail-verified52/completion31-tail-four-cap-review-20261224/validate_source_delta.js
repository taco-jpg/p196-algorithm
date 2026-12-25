function validateTailEvidence(i,H,r,old,ck){
const p=i.packet,n=r.module.split(".").pop(),g=JSON.parse(i.gateText),t=g.targets.find(x=>x.module===r.module);
const frozen=i.originalSourcePacket["source_text/"+r.module.replaceAll(".","/")+".lean.txt"];
if(r.kind==="ACTUAL_ORIGINAL31_PROOF_REPAIR"){
const rt=p[n+"/history/receipt.json"],a=JSON.parse(rt),log=p[n+"/history/compile.log"];
ck(n+".failed",t?.status==="FAILED_NOT_ACCEPTED"&&a.passed===false&&a.steps[0].exit_code===1);
ck(n+".receipt_source",a.source_sha256===H.sha256(old)&&t.source_sha256===H.sha256(old));
ck(n+".receipt_gate",H.sha256(rt)===t.builder_receipt_sha256);
ck(n+".log_receipt",H.sha256(log)===a.steps[0].log_sha256);
ck(n+".frozen_source",old===frozen);
}else if(r.original_status==="BLOCKED_MISSING_ACCEPTED_IMPORTS"){
ck(n+".blocked",t?.status==="BLOCKED_MISSING_ACCEPTED_IMPORTS");ck(n+".frozen_source",old===frozen);
ck(n+".no_own_failure",r.own_compile_failure_claimed===false&&!p[n+"/history/receipt.json"]&&!p[n+"/history/compile.log"]);
}else{
ck(n+".outside31",!t&&r.original_status==="OUTSIDE31_UNEXECUTED_SOURCE_ONLY");
ck(n+".no_own_failure",r.own_compile_failure_claimed===false&&!p[n+"/history/receipt.json"]&&!p[n+"/history/compile.log"]);
}
}
function validateTailDelta(i,H){
const p=i.packet,b=i.binding,g=JSON.parse(i.gateText),m=JSON.parse(p["manifest.json"]),checks=[],headers=[];
const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
ck("actual_commit",i.commit.sha===b.commit);
ck("actual_tree",i.commit.tree.sha===b.tree);
ck("parents",JSON.stringify(i.commit.parents.map(x=>x.sha))===JSON.stringify(b.ordered_parents));
const bs=i.tree.tree.filter(x=>x.type==="blob");
ck("33_complete_files",bs.length===33&&Object.keys(p).length===33&&!i.tree.truncated);
for(const r of b.files){
ck(r.relative_path+".blob",bs.find(x=>x.path===r.relative_path)?.sha===r.git_blob_sha);
ck(r.relative_path+".hash",H.sha256(p[r.relative_path])===r.sha256);
ck(r.relative_path+".bytes",H.utf8(p[r.relative_path]).length===r.utf8_bytes);
}
ck("original_gate",p["history/original31_gate.json"]===i.gateText);
ck("original_root_review",p["history/original31_root_review.json"]===i.rootReviewText);
ck("accepted461",i.core.pairs.length===461);
let endpoints=0;
for(const r of m.source_rows){
const n=r.module.split(".").pop(),old=p[n+"/history/source.before.lean"],now=p[r.source_path],a=H.inspectLeanSource(old),d=H.inspectLeanSource(now);
ck(n+".old_hash",H.sha256(old)===r.before_source_sha256);
ck(n+".new_hash",H.sha256(now)===r.source_sha256);
ck(n+".not_accepted",!i.core.pairs.some(x=>x.module===r.module));
let f=old,v=now;
for(const [x,y] of r.exact_replacements){ck(n+".unique_before."+x,f.split(x).length===2);ck(n+".unique_after."+y,v.split(y).length===2);f=f.replace(x,y);v=v.replace(y,x);}
ck(n+".forward",f===now);ck(n+".inverse",v===old);
ck(n+".imports",JSON.stringify(a.imports)===JSON.stringify(d.imports));
const op=s=>s.split("\n").filter(x=>x.startsWith("set_option "));
ck(n+".options",JSON.stringify(op(old))===JSON.stringify(op(now)));
ck(n+".audits",JSON.stringify(a.audits)===JSON.stringify(d.audits)&&JSON.stringify(d.audits)===JSON.stringify(r.endpoints));
ck(n+".declarations",JSON.stringify(Object.keys(a.declarations))===JSON.stringify(Object.keys(d.declarations)));
for(const name of Object.keys(a.declarations)){ck(name+".header",a.declarations[name].header===d.declarations[name].header);headers.push({module:r.module,name,header:a.declarations[name].header,unchanged:true});}
endpoints+=d.audits.length;
validateTailEvidence(i,H,r,old,ck);
}
ck("12_headers",headers.length===12);ck("9_audits",endpoints===9);
for(const d of JSON.parse(p["dependency_bindings.json"]))if(d.accepted_tuple){const a=i.core.pairs.find(x=>x.module===d.module),e=d.accepted_tuple;ck(d.module+".tuple",!!a&&a.source_sha256===e.source_sha256&&a.object_sha256===e.object_sha256&&JSON.stringify(a.imports)===JSON.stringify(e.imports));}
return {status:"PASS_STATIC_TEXT_DELTA_AND_INTERFACE_CHECKS",checks,check_count:checks.length,headers,header_count:headers.length,endpoint_audit_count:endpoints,native_execution:false,proof_execution:false,numerical_query:false};
}
