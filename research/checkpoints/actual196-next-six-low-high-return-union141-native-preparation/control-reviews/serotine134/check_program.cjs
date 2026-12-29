"use strict";
const U=require("./review_utils.cjs");
function checkProgram(I){
 const F=I.files,B=I.baseline,Q=[],c=(name,p)=>Q.push({name,pass:p===true}),eq=(n,a,b)=>c(n,U.same(a,b));
 const code=F["prepare_next_history_gate.py"],D=JSON.parse(F["PROGRAM_DELTA.json"]),R=JSON.parse(F["RESTORATION_DELTA.json"]);
 function frame(name,before,after,part){const r=U.frames(before,after,part.frames);c(name+"/before-pin",U.pin(before,part.before));c(name+"/after-pin",U.pin(after,part.after));r.forward.forEach((p,i)=>c(name+"/forward/"+i,p));r.inverse.forEach((p,i)=>c(name+"/inverse/"+i,p));c(name+"/whole-forward",r.forward_exact);c(name+"/whole-inverse",r.inverse_exact);}
 frame("controller",B.controller,code,D.controller);frame("reader",B.reader,F["git_origin_cache.py"],D.reader);frame("workflow",B.workflow,F["research-serotine95-next-history.yml.txt"],D.workflow);
 frame("installer",B.restorer,F["restore_received_task51_high_family.py"],{before:R.donor,after:R.current,frames:R.frames});
 const A=U.topBlocks(B.controller),C=U.topBlocks(code),AM=U.methodBlocks(A.NativeGate),CM=U.methodBlocks(C.NativeGate);
 eq("controller-names",Object.keys(C),Object.keys(A));eq("method-names",Object.keys(CM),Object.keys(AM));eq("literal-controller-count",Object.keys(A).filter(k=>A[k]===C[k]).length,23);eq("literal-method-count",Object.keys(AM).filter(k=>AM[k]===CM[k]).length,5);
 c("strict-stage-literal",AM.stage===CM.stage);eq("strict-stage-pin",U.H(CM.stage),{bytes:5290,sha256:"70080dd2d6620a526914134aa1823674e0bb9be56857b2817c4f62e409ff6edc",git_blob:"c42ff67d89c91817eccde743721f1a97c8fcdb7d"});
 const ab=U.topBlocks(B.restorer),ac=U.topBlocks(F["restore_received_task51_high_family.py"]);for(const n of ["require","sha","pins","no_duplicates","parse","relative","read_pinned","pair_pin","write_new"])c("installer-utility/"+n,ab[n]===ac[n]);
 c("fixed-caps",code.includes("CAP=8*1024**3")&&code.includes("BUDGET=1200")&&A.native_limits===C.native_limits&&A.child_limits===C.child_limits);
 c("ready-latch",code.includes("RECOVERY_INPUTS_READY=True")&&!code.includes("RECOVERY_INPUTS_READY=False"));
 const schema=JSON.parse(F["SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]).schema,required=F["source_review_contract.py"].match(/require\(schemas\["schema"\] == "([^"]+)"/)?.[1];
 eq("helper-schema-data-link",required,schema);eq("current-six-schema",schema,"p196-next-six-source-review-schema-allowlist-v1");c("controller-schema-data-link",code.includes('assert schemas["schema"]=="'+schema+'"'));
 const K=JSON.parse(F["schema-repair/SOURCE_CORRECTION.json"]);frame("schema-helper",I.rejected.helper,F["source_review_contract.py"],K.helper);frame("schema-pin",I.rejected.controller,code,K.controller);
 c("single-schema-literal-correction",I.rejected.helper.replace("p196-next-eight-source-review-schema-allowlist-v1","p196-next-six-source-review-schema-allowlist-v1")===F["source_review_contract.py"]);
 const bm=JSON.parse(B.manifest);c("literal-original-provider",U.pin(F["original_provider.py"],bm.roles.original_provider));c("literal-received-validator",U.pin(F["validate_received_originals.py"],bm.roles.received_original_validator));
 for(const [role,p]of Object.entries(bm.roles)){if(p.path.endsWith(".py")&&!["controller","origin_cache_adapter","source_review_contract","original_provider","received_original_validator"].includes(role)&&JSON.parse(F["CORE_MANIFEST.json"]).roles[role]){const path=JSON.parse(F["CORE_MANIFEST.json"]).roles[role].path.slice(I.prefix.length+1);c("literal-historical-program/"+role,U.pin(F[path],p));}}
 return Q;
}
module.exports={checkProgram};
