return function(H,T,INPUTraw){
 const I=JSON.parse(INPUTraw),R={},P={},checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function test(name,ok){checks.push({name,pass:ok===true});if(ok!==true)throw Error(name);}
 test("Exact actual input",I.schema==="p196.common03.two-source-independent-actual-input.v1"&&I.records.length===4);
 for(const r of I.records){test("Whole record "+r.role,!Object.hasOwn(R,r.role)&&eq(H.pin(r.complete_utf8),r.identity));R[r.role]=r.complete_utf8;P[r.role]=r.identity;}
 test("Exact independent source proof",P["source-review-result"].git_blob==="daf19edcffbe786c04678a72a0ca6c9454dcf8ef");
 test("Exact projected source operation packet",P["physical-proposal"].git_blob==="023676b9d6e5175b77352974c9c8b48c3168e706");
 test("Exact fresh after commit",P["actual-after-commit"].git_blob==="e57f47422ff7202ed76121a5855eb5b1ba0ccbba");
 test("Exact fresh after root",P["actual-after-root"].git_blob==="ba338ea4914b5a11a14547fe70fa6f42981d9e27");
 const s=JSON.parse(R["source-review-result"]),p=JSON.parse(R["physical-proposal"]),c=JSON.parse(R["actual-after-commit"]),t=JSON.parse(R["actual-after-root"]);
 test("All316 independent checks",s.conditions===316&&s.checks.length===316&&s.checks.every(x=>x.pass));
 test("Exact materialized commit",c.sha==="09ba20ed4e311a3aff58ee99c63c56d46b18230f");
 test("Exact sole selected parent",eq(c.parents.map(x=>x.sha),["07f80453869d3ddc8a6612655add77908eef20e5"]));
 test("Exact root edge",c.tree.sha===t.sha&&t.sha===s.independently_projected_after.root);
 test("Whole complete native root",t.truncated===false&&T(H,t.tree).sha===t.sha);
 const tuple=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha,...(Object.hasOwn(e,"size")?{size:e.size}:{})});
 test("All actual root tuples equal independent projection",eq(t.tree.map(tuple),p.computed_after_directories[""].entries.map(tuple)));
 test("Actual Lean joins independent whole projection",t.tree.find(x=>x.path==="lean").sha===s.independently_projected_after.Lean);
 test("Exactly2M without path cardinality change",p.operations.length===2&&p.operations.every(x=>x.op==="M"&&x.before.mode===x.after.mode&&x.before.type===x.after.type)&&p.counts.A===0&&p.counts.D===0&&p.counts.R===0);
 test("Base-declared count retained",p.base.declared_files===121874&&p.target.declared_files===121874);
 test("Whole inverse retained",s.whole_inverse==="ad46eb0a4fa763e519b7459809f9d994fd10b7b4");
 return JSON.stringify({schema:"p196.common03.two-source-independent-actual-result.v1",status:"PASS_ACTUAL_ROOT_AND_EXACT_SOURCE_PROJECTION",input:H.pin(INPUTraw),conditions:checks.length,checks,commit:c.sha,parent:c.parents[0].sha,root:t.sha,Lean:s.independently_projected_after.Lean,base_declared_files_retained:121874,operations:p.operations,source_review:P["source-review-result"],native_execution:false,current_native_acceptance:null,product_reuse_admission:null,original_endpoint_requests:0,ref_writes:0,qualification:"Fresh actual commit/root bind the complete independently proven nine-directory2M projection and inverse. This is structural/source review only, not compilation, official replay, or an independently repeated global leaf census."},null,2)+"\n";
};