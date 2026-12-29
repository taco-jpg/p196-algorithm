function review228PrivateRepair(files,H,U){
 const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ck=(name,pass,details)=>checks.push({name,pass:!!pass,...(details===undefined?{}:{details})});
 const old=files["history/OriginalSource.lean"],cur=files["source/OneEightLow111SmallSurvivorSuccessor.lean"],audit=files["source/OneEightLow111SmallSurvivorSuccessorAudit.lean"];
 const delta=JSON.parse(files["PRIVATE_PROOF_DELTA.json"]),report=JSON.parse(files["AUTHOR_REPAIR_REPORT.json"]),hook=JSON.parse(files["ACTUAL_COMPILE_FAILURE_HOOK.json"]);
 const prior=JSON.parse(files["reference/PRIOR_INDEPENDENT_SOURCE_REVIEW.json"]);
 const pin=(s,p)=>["bytes","sha256","git_blob_sha1"].every(k=>H.fingerprint(s)[k]===p[k]);
 ck("original source exact frozen binding",pin(old,{bytes:14257,sha256:"8f725f907849a2699077144da82dd70ce9acf8dd0b50ebd016e5a0b3fdddd9bb",git_blob_sha1:"5f66930b6c62b6fec04ec0d60e4059fd7faab1ee"}));
 ck("current source exact repaired binding",pin(cur,{bytes:14633,sha256:"45e4c5f2f8cb1d60494ada161bfaf356b52631a954efecd90f7cc3721cdfc489",git_blob_sha1:"1a17abdd414655d401c1c4517140ec49e3f2457f"}));
 ck("complete full17 audit exact unchanged binding",pin(audit,{bytes:5634,sha256:"7bc74b91e55692bb45509d0bab9f1941cf2959ef9f31c828403d6cdc38c05df8",git_blob_sha1:"a7a035a93585db5c063a657a3c6ad6c4631e70c1"}));
 ck("delta pins bind exact old new and complete audit",pin(old,delta.source_before)&&pin(cur,delta.source_after)&&pin(audit,delta.audit_unchanged));
 ck("one unique old private proof preimage",delta.count===1&&old.split(delta.before).length-1===1);
 ck("one unique repaired private proof image",cur.split(delta.after).length-1===1);
 ck("whole forward source equality",old.replace(delta.before,delta.after)===cur);
 ck("whole inverse source equality",cur.replace(delta.after,delta.before)===old);
 ck("exact376-byte proof-only expansion",H.fingerprint(cur).bytes-H.fingerprint(old).bytes===376);
 const od=U.decls(old),cd=U.decls(cur),o=od.find(x=>x.name==="next_low011_ranges"),c=cd.find(x=>x.name==="next_low011_ranges");
 ck("same complete14 declaration list",od.length===14&&same(od.map(x=>[x.kind,x.name,x.private]),cd.map(x=>[x.kind,x.name,x.private])));
 for(let k=0;k<od.length;k++){
  ck("unchanged entire declaration header: "+od[k].name,od[k].header===cd[k].header);
  if(od[k].name!=="next_low011_ranges")ck("unchanged entire declaration body: "+od[k].name,od[k].block===cd[k].block);
 }
 ck("selected theorem remains private with same full type",o.private===true&&c.private===true&&o.header===c.header);
 ck("replacement covers precisely the selected proof body",o.body===" by\n"+delta.before&&c.body===" by\n"+delta.after);
 const options=s=>s.split("\n").filter(x=>/^(?:import|open|set_option|namespace|end|#)/.test(x));
 ck("all imports namespaces options and commands byte-exact",same(options(old),options(cur)));
 const pub=cd.filter(x=>x.kind==="theorem"&&!x.private),lit=U.decls(audit).filter(x=>x.kind==="theorem"&&!x.private);
 ck("unchanged original17 public and full17 literal arities",pub.length===1&&lit.length===1&&U.telescope(pub[0].header).args.length===17&&U.telescope(lit[0].header).args.length===17);
 const cmds=s=>s.split("\n").filter(x=>x.startsWith("#"));
 ck("complete original2 plus2 ordered commands retained",same(cmds(cur),cmds(old))&&cmds(cur).length===2&&cmds(audit).length===2&&cmds(cur)[0]==="#check same_small_low110_surviving_next_support"&&cmds(cur)[1]==="#print axioms same_small_low110_surviving_next_support");
 const uLine=delta.after.split("\n").find(x=>x.includes("have uu :"));
 const vals=[...uLine.matchAll(/u=(\d+)/g)].map(x=>Number(x[1]));
 ck("all13 bounded Nat values covered exactly once",same(vals,[0,1,2,3,4,5,6,7,8,9,10,11,12]));
 const rcasesU=delta.after.split("\n").find(x=>x.includes("rcases uu with"));
 ck("thirteen explicit u substitution branches",rcasesU.split("rfl").length-1===13&&rcasesU.trimEnd().endsWith("<;>"));
 for(const bit of ["a","b","c"]){
  ck("exact exhaustive bit dichotomy "+bit,delta.after.includes("have "+bit+bit+" : "+bit+"=0 ∨ "+bit+"=1 := by omega"));
  ck("exact independent bit substitution split "+bit,delta.after.includes("rcases "+bit+bit+" with rfl | rfl <;>"));
 }
 ck("all original Nat bound hypotheses remain available",c.header.includes("(uBound : u≤12) (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)"));
 ck("substitution order follows original defining equations",delta.after.includes("subst t r x y z <;> decide")&&c.header.includes("(uh : (u+a)/10=x) (th : (t+b)/10=y) (rh : (r+c)/10=z)")&&c.header.includes("(et : t=u%10+(u+a)%10)")&&c.header.includes("(er : r=(t+1)%10+(t+b)%10)"));
 ck("only bounded-dichotomy omega and final kernel decide in repair",(delta.after.match(/\bomega\b/g)||[]).length===4&&(delta.after.match(/\bdecide\b/g)||[]).length===1&&!/\b(?:sorry|admit|axiom|native_decide|run_tac|unsafe)\b/.test(delta.after));
 ck("complete five range implications retained",c.header.split(" → ").length-1===5);
 ck("strict source options not disabled",cur.includes("set_option autoImplicit false")&&cur.includes("set_option Elab.async false")&&!/set_option\s+warningAsError\s+false|set_option\s+linter.*false/.test(cur));
 ck("actual failure run and source-only repair exact",report.status==="SOURCE_ONLY_UNCOMPILED_REPAIR"&&report.original_run.run_id===52519490958&&report.original_run.job_id===162485009231&&report.original_run.head==="cc543957bb4e435f6f2d833db035925b4c7f0d34"&&report.original_run.compile_returncode===1&&report.original_run.component_admitted===false);
 ck("later native gates remain unrun",report.original_run.replay==="UNRUN"&&report.original_run.full_literal_audit==="UNRUN");
 ck("hook actual stage and rc1 retained",hook.status==="FAILED_ACTUAL_STAGE"&&hook.returncode===1&&hook.label==="01_OneEightLow111SmallSurvivorSuccessor_compile");
 ck("four exact original line97 omega errors in hook",hook.log_excerpt.split("OneEightLow111SmallSurvivorSuccessor.lean:97:4: error: omega could not prove the goal:").length-1===4&&old.split("\n")[96].trim()==="omega");
 ck("hook original2621 read distinguished from rendered2620 excerpt",hook.source_log_bytes_read===2621&&hook.source_log_bytes_total===2621&&hook.excerpt_truncated===false&&H.fingerprint(hook.log_excerpt).bytes===2620&&report.failure_log_qualification.original_raw_log_still_required===true);
 ck("rejected elaboration sorryAx is preserved not admitted",hook.log_excerpt.includes("sorryAx")&&report.original_run.component_admitted===false);
 ck("leaf36.694869217 remains leaf-only with whole-wrapper unknown",hook.stage_elapsed_ns===36694869217&&hook.stage_elapsed_seconds==="36.694869217"&&hook.charge_scope==="closed_leaf_stage"&&report.whole_wrapper_seconds===null&&report.leaf_seconds_included_not_added_separately==="36.694869217"&&report.failure_log_qualification.whole_wrapper_cost_still_required===true);
 ck("Root diagnostic explicitly not Lean authority",report.diagnostic_is_not_Lean_authority===true&&report.checks.some(x=>x.name==="all104 scalar diagnostic cases true"&&x.pass===true));
 ck("author report exact same current delta",same(report.proof_only_delta,delta));
 ck("prior116 source observations preserved without rerun",prior.status==="PASS_SOURCE_ONLY_NATIVE_PENDING"&&prior.current_data.count===116&&prior.manual_assessments.length===18&&prior.execution.native===0);
 return {schema:"p196-cap228-repair01-current-comparisons-v1",status:checks.every(x=>x.pass)?"PASS":"FINDINGS",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,whole_inverse:{original:H.fingerprint(old),current:H.fingerprint(cur),audit:H.fingerprint(audit),before:delta.before,after:delta.after},execution:{current_delta_data:1,prior116_source_suite:0,controls1228:0,Root104_diagnostic:0,controller:0,helper:0,native:0,environment_probe:0,provider:0,ref:0}};
}