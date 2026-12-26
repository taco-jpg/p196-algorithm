function validate(d,H){
 const checks=[];const ck=(id,b)=>{checks.push({id,passed:!!b});if(!b)throw Error(id);};
 const s=d["RootEightPhaseThirtyFiveZeroResidualControl.lean"],z=H.inspectLeanSource(s),r=JSON.parse(d["registry.json"]),b=JSON.parse(d["accepted_dependency_bindings.json"]),c=JSON.parse(d["authority/core580.json"]);
 ck("source_sha",H.sha256(s)==="a01a00191c7d3a65694cc65308f16eecd04c1f32c1590e42f82949bcf1df4789");ck("source_bytes",H.utf8(s).length===3824);ck("source_blob",H.gitBlobOfText(s,H.utf8)==="bb9f7b6fcf5ec7a7cd00011707f8de1280275454");
 ck("single_import",JSON.stringify(z.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFiveOnePullback"]));
 ck("four_headers",Object.keys(z.declarations).length===4);ck("three_audits",z.audits.length===3);
 for(const e of r.endpoints)ck("endpoint:"+e.name,z.declarations[e.name]?.header===e.complete_header);
 ck("no_sorry_eval_native",!/(\bsorry\b|\badmit\b|^\s*axiom\s|#eval|native_decide)/m.test(s));
 ck("native_pending",r.status==="SOURCE_ONLY_NATIVE_PENDING");
 ck("core580_sha",H.sha256(d["authority/core580.json"])==="dce19637a90aaf8c549e5485f772c1541a8ce3b091b9250849ce5f646e8ce8e0");
 ck("nine_supplier_snapshots",b.tuples.length===9);
 for(const x of b.tuples){const p=c.pairs.find(y=>y.module===x.module),t=d[x.path];ck("tuple:"+x.module,!!p&&p.source_sha256===x.source_sha256&&p.object_sha256===x.object_sha256&&JSON.stringify(p.imports)===JSON.stringify(x.imports));ck("source:"+x.module,H.sha256(t)===x.source_sha256);ck("bytes:"+x.module,H.utf8(t).length===x.bytes);ck("blob:"+x.module,H.gitBlobOfText(t,H.utf8)===x.git_blob);ck("imports:"+x.module,JSON.stringify(t.split("\n").filter(v=>v.startsWith("import ")).map(v=>v.slice(7).trim()))===JSON.stringify(x.imports));}
 const api=JSON.parse(d["api_contracts.json"]);ck("ten_definitions",Object.keys(api).length===10);
 for(const[k,t]of Object.entries(api))ck("complete_api:"+k,Object.entries(d).some(([p,x])=>p.startsWith("support/")&&x.includes(t)));
 const words={A:"[12,16,16]",K:"[9,12,16,16]",M:"[6,14,14]",L:"[0,6,14,14]",N:"[6,11,10]",J:"[0,6,11,10]",U:"[10,0,13,3,2]",V:"[6,1,4,7,5]",R:"[12,2,8,14,10]",P:"[11,5,10,13,6,9]"};
 for(const[n,w]of Object.entries(words))ck("literal_control:"+n,s.includes("abbrev "+n+" : List Nat := "+w));
 for(const[t,n]of [["phase34AfterCell 0 M=N++[10]","terminal10"],["phase36AfterFourteen U=V++[4]","terminal4"],["phase8Prefix (R++[8]) 8=P++[16]","terminal8_16"],["exitCarry P 0=0 ∧ exitCarry P 0≠1","forward_rejection"],["exitCarry N 0=1 ∧ exitCarry N.reverse 1=0","actual_N_ports"],["exitCarry A 1=1 ∧ exitCarry A.reverse 1=1","actual_A_ports"],["List.not_mem_nil,or_false","empty_membership_closed"]])ck(n,s.includes(t));
 ck("no_returning_cycle_assumed",!s.includes("(h : ReturningLeftCap"));
 return {status:"PASS_AUTHOR_TEXT_HASH_API_ONLY",checks_passed:checks.length,checks,proof_or_control_evaluated:false,compiler_calls:0,checker_calls:0,object_reads:0,numerical_census_calls:0};
}
