(function validate(packet,b,H){
const results=[],check=(id,ok,detail)=>results.push({id,pass:!!ok,detail});
const s=packet["source/RootEightPhaseTwentySevenNineNineSecond.lean"],old=packet["history/LateSecondPorts_b1a7_unexecuted.lean.txt"],i=H.inspectLeanSource(s),j=H.inspectLeanSource(old);
check("current-sha",H.sha256(s)===b.current.sha256,b.current.sha256);
check("current-bytes",H.utf8(s).length===17017,17017);
check("preimage-sha",H.sha256(old)===b.preimage.sha256,b.preimage.sha256);
check("sole-namespace-delta",s.replace("open N76UniformCapAccounting\n","")===old,"Every other byte exact");
check("ten-headers",Object.keys(i.declarations).length===10,10);
for(const[n,d]of Object.entries(j.declarations))check(n,i.declarations[n]?.header===d.header,"Literal header");
check("five-audits",i.audits.length===5&&JSON.stringify(i.audits)===JSON.stringify(j.audits),i.audits);
check("imports",JSON.stringify(i.imports)===JSON.stringify(j.imports),i.imports);
for(const line of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"])check(line,s.includes(line)&&old.includes(line),"Unchanged");
check("no-holes",!/\b(?:sorry|admit|native_decide|run_tac|evalTactic)\b|^\s*(?:axiom|opaque)\s/m.test(s),"Text scan");
for(const r of b.support_sources){const t=packet[r.path];check(r.module+":sha",H.sha256(t)===r.sha256,r.sha256);check(r.module+":size",H.utf8(t).length===r.utf8_bytes,r.utf8_bytes);if(r.accepted514_pair){check(r.module+":accepted",r.accepted514_pair.source_sha256===r.sha256,r.accepted514_pair);check(r.module+":imports",JSON.stringify(H.inspectLeanSource(t).imports)===JSON.stringify(r.accepted514_pair.imports),"Accepted source import list");}}
for(const[k,m]of [["second","RootEightPhaseTwentyThreeNineNineSecond"],["third","RootEightPhaseNineteenThirdFour"]]){const t=packet["evidence/"+k+"_receipt.json"],r=JSON.parse(t),a=b.supplementary_original_acceptances.find(x=>x.module.endsWith("."+m));check(k+":receipt-hash",H.sha256(t)===a.receipt_sha256,a.receipt_sha256);check(k+":source",r.source_sha256===a.source_sha256,a.source_sha256);check(k+":passed",r.passed&&r.source_unchanged&&r.axiom_audit_passed,"Existing original receipt");check(k+":steps",r.steps.length===2&&r.steps.every(x=>x.exit_code===0),"Compile/replay metadata only");check(k+":audits",Object.keys(r.axioms).length===2,2);}
const r=JSON.parse(packet["evidence/current_original_receipt.json"]);
check("current-receipt-source",r.source_sha256===b.current.sha256,r.source_sha256);check("current-original-pass",r.passed&&r.source_unchanged&&r.axiom_audit_passed,"Root original acceptance adopted separately");check("current-five-audits",JSON.stringify(Object.keys(r.axioms))===JSON.stringify(i.audits),i.audits);
return{schema:"p196-independent-text-api-validation/v1",status:results.every(x=>x.pass)?"PASS":"FAIL",checks:results.length,passed:results.filter(x=>x.pass).length,failed:results.filter(x=>!x.pass),results,execution:{compiler_calls:0,checker_calls:0,proof_replays:0,object_reads:0,numeric_searches:0,archive_reads:0,intake_calls:0}};
})
