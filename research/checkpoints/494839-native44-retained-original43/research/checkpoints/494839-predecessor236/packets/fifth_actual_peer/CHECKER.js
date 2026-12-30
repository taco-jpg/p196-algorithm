function(A,H){
function checkSourceApi(A,H){
 const checks=[],ck=(id,pass)=>checks.push({id,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("own-count",A.own.length===A.counts.own);ck("called-count",A.called.length===A.counts.called);ck("whole-count",A.whole_sources.length===A.counts.whole_sources);ck("print-count",A.prints.length===A.counts.prints);
 ck("own-names-unique",new Set(A.own.map(r=>r.qualified_name)).size===A.own.length);
 for(const s of A.whole_sources){ck("source:"+s.module,eq(H.pin(s.source_text),s.pin));}
 for(const r of [...A.own,...A.called]){
  const s=A.whole_sources.find(s=>s.pin.git_blob===r.source.git_blob),a=r.span.byte_start??r.span.start_byte,b=r.span.byte_end??r.span.end_byte;
  ck("source-found:"+r.qualified_name,!!s);if(!s)continue;
  ck("full-span:"+r.qualified_name,H.sha256Bytes(H.utf8(s.source_text).slice(a,b))===r.full_pin.sha256);
  ck("full-identity:"+r.qualified_name,eq(H.pin(r.full),r.full_pin));
  ck("type-identity:"+r.qualified_name,eq(H.pin(r.type),r.type_pin));
  ck("body-identity:"+r.qualified_name,eq(H.pin(r.body),r.body_pin));
  ck("whole-decomposition:"+r.qualified_name,r.type+r.separator+r.body===r.full);
 }
 for(const p of A.prints){ck("print-own:"+p.name,A.own.some(r=>r.qualified_name===p.name&&r.module===p.module));ck("print-exact:"+p.name,A.whole_sources.find(s=>s.module===p.module).source_text.includes(p.command+"\n"));}
 for(const mod of new Set(A.own.map(r=>r.module))){
  const s=A.whole_sources.find(s=>s.module===mod);
  ck("no-holes:"+mod,!/\b(?:sorry|admit|native_decide)\b|^\s*axiom\s/m.test(s.source_text));
  ck("autoImplicit:"+mod,s.source_text.includes("set_option autoImplicit false"));
  ck("async:"+mod,s.source_text.includes("set_option Elab.async false"));
 }
 return{schema:"p196-terminal73-incoming-trap-source-api-comparison-v1",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks};
}

function review(A,H){
 const base=checkSourceApi(A,H),checks=base.checks.slice(),ck=(id,p)=>checks.push({id,pass:!!p});
 const own=A.own.find(x=>x.name==="caps_third11_four_nine_fifth"),helper=A.own.find(x=>x.name==="take4_of_pair");
 const callee=n=>A.called.find(x=>x.name===n);
 const source=A.whole_sources.find(x=>x.module===own.module).source_text;
 const includes=(id,t)=>ck(id,own.full.includes(t));
 ck("subject-pin",own.source.git_blob==="e5ca8d2259a65cdbddf1980a5e1792ab53c8d559");
 ck("complete-let-type",own.type.includes("let s := actualState b A B C D")&&own.type.endsWith("(A.getD 3 0=9 → 4≤A.getD 4 0 ∧ A.getD 4 0≤8)"));
 ck("same-exact-conclusion",own.type.slice(own.type.indexOf("    10≤B.getD"))===callee("run_eleven_seven_fifth").type.slice(callee("run_eleven_seven_fifth").type.indexOf("    10≤B.getD")));
 const values=r=>[...r.type.matchAll(/getD 4 0\s*=\s*(\d+)/g)].map(x=>+x[1]);
 ck("ten-late-literals-exact",JSON.stringify(values(callee("caps_phase76_zero_seven_fifth_cover")))===JSON.stringify([2,3,4,7,8,11,12,13,16,17]));
 ck("late-callee-premise-exact",JSON.stringify(values(callee("caps_phase76_zero_seven_fifth_cover")))===JSON.stringify(values(callee("run_eleven_seven_fifth"))));
 ck("exact-three-imports",JSON.stringify([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify(["P196.W20ScalarT240.Terminal73ElevenFifthEquations","P196.W20ScalarT240.Terminal73ElevenBoundary","P196.W20ScalarT240.Terminal77SevenFourth"]));
 includes("actual-caps-premise","(hc : capsB width rows=true)");
 includes("allowed-base-premise","(hb : b=0 ∨ b=80 ∨ b=160)");
 includes("width-at-least-five","(hw : 5≤width)");
 includes("third-eleven-premise","(hz : (rows.getD (b+73) []).getD 2 0=11)");
 includes("fourth-four-or-nine-only","(four : (rows.getD (b+73) []).getD 3 0=4 ∨\n      (rows.getD (b+73) []).getD 3 0=9)");
 for(const [l,p]of [["A",73],["B",74],["C",75],["D",76]])includes("same-row-"+l,"let "+l+" := rows.getD (b+"+p+") []");
 includes("same-canonical-state","let s := actualState b A B C D");
 includes("same-canonical-run","have run : Run b width A B C D s := caps_run width rows hc b hb (by omega)");
 includes("same-third-profile","caps_third11_profile_refined width rows hc b hb (by omega) hz");
 includes("actual-ha3","have ha3 : (s 3).hiA=0 := third.1");
 includes("actual-D-third","have d2 : D.getD 2 0=0 := third.2.2");
 includes("same-fourth-profile","Terminal73ElevenBoundary.caps_third11_fourth_profile\n    width rows hc b hb hw hz");
 includes("complete-three-profile-split","rcases f with p3 | p8 | p49");
 includes("reject-three-using-premise","have y3 : A.getD 3 0=3 := p3.1");
 includes("reject-eight-using-premise","have y8 : A.getD 3 0=8 := p8.1");
 includes("retained-profile-complete","rcases p49 with ⟨_yf,ha,b9,_v,hb',c13,w0,t7⟩");
 includes("selected-high-B-not-changed","(s 4).hiB=1");
 includes("selected-high-C-not-changed","(s 4).hiC=0");
 includes("actual-D-length-selector","have dlen : D.length=width := run.2.2.2.2.1");
 includes("actual-prefix-selector","have prefixes : Prefixes A B C D := run.2.2.2.2.2.1");
 includes("actual-D-pair","rcases prefixes with ⟨_pa,_lo,_hi,_pb,_pc,pd⟩");
 includes("actual-D-take4-construction","take4_of_pair D 1 2 0 7 (by omega) pd d2 d3");
 includes("same-caps-late-call","Terminal77SevenFourth.caps_phase76_zero_seven_fifth_cover\n    width rows hc b hb hw entry");
 includes("same-run-final-call","exact run_eleven_seven_fifth b width A B C D s run hw hz ha3\n    four ha4 b3 hb4 c3 hc4 late");
 ck("take4-helper-exact-type",helper.type.endsWith("q.take 4=[a,b,x,t]"));
 ck("typed-head-congruences",helper.body.includes("have hu : u=a := congrArg")&&helper.body.includes("have hv : v=b := congrArg"));
 ck("no-target-assumptions-added",!own.type.includes("h27")&&!own.type.includes("h36")&&!own.type.includes("Certificate")&&!own.type.includes("Fin8"));
 ck("no-classical-tactic-portability-risk",!source.includes("by_contra"));
 ck("exact-eight-million-heartbeats",source.includes("set_option maxHeartbeats 8000000"));
 return{schema:"p196-eleven-fifth-actual-independent-comparison-v1",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks};
}
return review(A,H);
}