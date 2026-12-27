function checkCompleteCases(p,H){
 const checks=[],ck=(id,pass)=>checks.push({id,pass:!!pass}),eq=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const s=p.source.text,a=p.api,own=a.own.slice(p.base_api.own.length),by=Object.fromEntries(own.map(r=>[r.name,r]));
 ck("new-whole",eq(H.pin(s),p.source.pin));ck("base-own-preserved",JSON.stringify(a.own.slice(0,p.base_api.own.length))===JSON.stringify(p.base_api.own));
 ck("all-called-preserved",JSON.stringify(a.called)===JSON.stringify(p.base_api.called));ck("base-whole-preserved",JSON.stringify(a.whole_sources.slice(0,p.base_api.whole_sources.length))===JSON.stringify(p.base_api.whole_sources));
 for(const r of own){const n=r.name;ck(n+":source",eq(r.source,p.source.pin));ck(n+":full",r.type+r.separator+r.body===r.full);
 ck(n+":full-pin",eq(H.pin(r.full),r.full_pin));ck(n+":type-pin",eq(H.pin(r.type),r.type_pin));ck(n+":body-pin",eq(H.pin(r.body),r.body_pin));
 ck(n+":span",s.slice(r.span.char_start,r.span.char_end)===r.full);ck(n+":byte-start",H.utf8(s.slice(0,r.span.char_start)).length===r.span.byte_start);ck(n+":byte-end",H.utf8(s.slice(0,r.span.char_end)).length===r.span.byte_end);}
 ck("nine-additive-declarations",own.length===9);ck("seventeen-total",a.own.length===17);ck("nineteen-called",a.called.length===19);ck("eleven-wholes",a.whole_sources.length===11);
 const prints=[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);ck("four-new-prints",prints.length===4);ck("eleven-total-prints",a.prints.length===11);
 ck("exact-new-print-names",JSON.stringify(prints)===JSON.stringify(own.filter(r=>r.kind==="theorem").map(r=>r.name)));
 ck("one-exact-import",JSON.stringify([...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify(["P196.W20ScalarT240.Terminal73OutgoingFourth"]));
 ck("no-holes",!/(^|\s)(sorry|admit)(\s|$)/m.test(s));ck("no-new-axiom",!/^axiom\s/m.test(s));ck("no-native-query",!/native_decide|run_tac|#eval/.test(s));ck("no-finite-kernel-enumeration",!s.includes("decide"));
 const norm=x=>x.replace(/\s+/g," ").trim();
 for(const [newName,oldName]of[["LowSeventeen","run_seventeen_low_inlet"],["HighEighteen","run_eighteen_high_inlet"]]){
  const r=p.base_api.own.find(r=>r.name===oldName),at=r.type.lastIndexOf(" :\n"),out=r.type.slice(at+3).replace(/\(trace 3\)\./g,"s.").replace(/\(trace 4\)\./g,"n.");
  ck(newName+":exact-prior-result-type",at>=0&&norm(out)===norm(by[newName].body));
 }
 const cases=by.CompleteCases.body;
 for(const [t,u,name]of[[17,0,"LowSeventeen"],[17,1,"HighSeventeen"],[18,0,"LowEighteen"],[18,1,"HighEighteen"]])ck("case:"+t+":"+u,cases.includes("A.getD 2 0 = "+t+" ∧ s.hiA = "+u+" ∧ "+name+" A B C D s n"));
 ck("four-cases-only",cases.split("∨").length===4);
 for(const n of ["caps_large_third_complete","caps_large_third_carry_thresholds"]){ck(n+":caps",by[n].type.includes("(hc : capsB width rows = true)"));ck(n+":base",by[n].type.includes("(hb : b = 0 ∨ b = 80 ∨ b = 160)"));ck(n+":width5",by[n].type.includes("(hw : 5 ≤ width)"));ck(n+":same-actual-run",by[n].body.includes("Run b width A B C D trace := caps_run width rows hc b hb"));ck(n+":actual-trace",by[n].body.includes("let trace := actualState b A B C D"));}
 ck("incoming17-bound",by.caps_large_third_complete.body.includes("Terminal73IncomingColumns.caps_third73_seventeen_next_ge_eight"));
 ck("incoming18-bound",by.caps_large_third_complete.body.includes("Terminal73IncomingColumns.caps_third73_eighteen_next_le_nine"));
 ck("all-four-generic-branches",["run_seventeen_low_inlet","run_seventeen_high_inlet","run_eighteen_low_inlet","run_eighteen_high_inlet"].every(n=>by.caps_large_third_complete.body.includes(n)));
 for(const n of ["HighSeventeen","LowEighteen"]){ck(n+":same-next-highB",by[n].body.includes("s.hiB = (B.getD 3 0 + n.hiB) / 10"));ck(n+":same-next-highC",by[n].body.includes("s.hiC = (C.getD 3 0 + n.hiC) / 10"));ck(n+":actual-later-coefficient",by[n].body.includes("D.getD 2 0"));}
 ck("native-zero",p.native_invocations===0);ck("physical-zero",p.physical_evaluations===0);ck("interrupted-query-no-retry",p.query_status==="INVOKED_OUTCOME_UNAVAILABLE_NO_RETRY");
 return{schema:"p196-terminal73-outgoing-fourth-complete-static-v1",status:checks.every(c=>c.pass)?"STATIC_SOURCE_API_PASS_NATIVE_NOT_INVOKED":"STATIC_FINDINGS",count:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),checks};
}
