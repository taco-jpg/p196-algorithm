function reproduceReview(readOwn,readGit,H) {
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(s,p)=>["bytes","sha256","git_blob"].every(k=>H(s)[k]===p[k]);
 const manifest=JSON.parse(readOwn("REVIEW_CONTEXT_MANIFEST.json")),references=JSON.parse(readOwn("INPUT_REFERENCES.json"));
 const pieces=manifest.parts.map(p=>{const s=readOwn(p.path);if(!pin(s,p))throw Error("Context part hash "+p.path);return s;});
 const text=pieces.join("");if(!pin(text,manifest.whole))throw Error("Whole context hash");
 const X=JSON.parse(text),J=X.core,D=X.documentary;
 const get=r=>{const s=readGit(r.commit,r.path,r);if(typeof s!=="string"||!pin(s,r))throw Error("Immutable input mismatch "+r.path);return s;};
 J.files=Object.fromEntries(references.core.map(r=>[r.name,get(r)]));
 D.after=Object.fromEntries(references.documentary_after.map(r=>[r.name,get(r)]));
 D.before=Object.fromEntries(references.documentary_before.map(r=>[r.name,r.absent?null:get(r)]));
 for(const r of references.root_review)get(r);
 const fn=n=>Function("return ("+readOwn(n)+")")();
 const PY=Function(readOwn("python_regions.js")+"\nreturn pythonRegions;")();
 const core=fn("check_core.js")(J,H,PY,fn("check_sources.js"),fn("reconstruct_selection.js"));
 const documentary=fn("check_documentary.js")(D,H);
 const report=JSON.parse(readOwn("COMBINED_REVIEW.json")),contract=fn("check_contract.js")(report,JSON.parse(D.after["CONTROL_REVIEW_CONTRACT.json"]),H,{core,documentary});
 for(const [n,v] of [["CORE_CHECKS.json",core],["DOCUMENTARY_CHECKS.json",documentary],["REPORT_CONTRACT_CHECKS.json",contract]])if(!same(v,JSON.parse(readOwn(n))))throw Error("Returned checker result differs "+n);
 if(core.checks_failed||documentary.checks_failed||contract.checks_failed)throw Error("Current review has a failed check");
 return{schema:"p196-r126-reordered-five-returned-text-reproduction-v1",core_checks:core.checks_passed,documentary_checks:documentary.checks_passed,native_contract_checks:contract.checks_passed,checks_failed:0,core_file_versions:references.core.length,joint_file_versions:references.documentary_after.length,root_review_file_versions:references.root_review.length,complete_context_hash:manifest.whole,current_source_core:J.identity.current_control_core,current_joint_final:J.identity.current_final,compiler_invoked:false,controller_invoked:false,original_parser_invoked:false,binary_read:false,ref_mutation:false};
}
