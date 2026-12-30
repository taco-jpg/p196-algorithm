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
 const b=checkSourceApi(A,H),checks=b.checks.slice(),ck=(id,p)=>checks.push({id,pass:!!p});
 const one=A.own.find(x=>x.name==="caps_third11_three_eight_one_cut");
 const all=A.own.find(x=>x.name==="caps_third11_fourth_four_or_seven");
 const get=n=>A.called.find(x=>x.name===n);
 const inc=(id,s)=>ck(id,one.full.includes(s));
 ck("subject-pin",one.source.git_blob==="877266c87c61a4696a55ac77d35e11dac940855d");
 inc("actual-caps","(hc : capsB width rows=true)");
 inc("allowed-base","(hb : b=0 ∨ b=80 ∨ b=160)");
 inc("width-five","(hw : 5≤width)");
 inc("third-eleven","(hz : (rows.getD (b+73) []).getD 2 0=11)");
 inc("entry-fourth-three-or-eight","(four : (rows.getD (b+73) []).getD 3 0=3 ∨\n      (rows.getD (b+73) []).getD 3 0=8)");
 inc("same-actual-run","have run : Run b width A B C D s := caps_run width rows hc b hb (by omega)");
 inc("exact-third-profile","caps_third11_profile_refined width rows hc b hb (by omega) hz");
 inc("exact-fourth-profile","caps_third11_fourth_profile width rows hc b hb hw hz");
 inc("same-state-profile","change FourthProfile (A.getD 3 0) (s 4).hiA");
 inc("all-three-source-branches","rcases f with p3 | p8 | p49");
 inc("branch-eight-B-source","Or.inl p3.2.2.1");
 inc("branch-seventeen-B-source","Or.inr p8.2.2.1");
 inc("reject-four-nine-with-entry","have yf : A.getD 3 0=3 ∨ A.getD 3 0=8 := four");
 inc("same-D-third-zero","have d2 : D.getD 2 0=0 := third.2.2");
 inc("same-D-pair","rcases prefixes with ⟨_pa,_lo,_hi,_pb,_pc,pd⟩");
 inc("same-D-length","have dlen : D.length=width := run.2.2.2.2.1");
 inc("same-bounded-cut-four","have bounded : Bounded (s 4) := run.2.2.2.2.2.2.2.2.2.1 4 (by omega)");
 inc("binary-HC-selector","have wb : (s 4).hiC≤1 := bounded.2.2.2.2.2.1");
 inc("zero-case-exact","by_cases w0 : (s 4).hiC=0");
 inc("zero-D-entry","take4_of_pair D 1 2 0 3 (by omega) pd d2 d3");
 inc("generic-late-call","caps_phase76_1203_fifth_cover width rows hc b hb hw entry");
 inc("generic-large-B-eight","run_one_zero_fifth_cover b width A B C D s run hw\n          b8 selected.2.1 w0");
 inc("generic-large-B-seventeen","run_seventeen_eleven_zero_fifth b width A B C D s run hw\n          b17 selected.2.1 w0");
 inc("one-D-entry","take4_of_pair D 1 2 0 4 (by omega) pd d2 d3");
 ck("late-helper-no-third15-premise",!get("caps_phase76_1203_fifth_cover").type.includes("=15")&&!get("caps_phase76_1203_fifth_cover").type.includes("(hz"));
 ck("eight-core-no-third15-premise",!get("run_one_zero_fifth_cover").type.includes("(hz")&&!get("run_one_zero_fifth_cover").type.includes("=15"));
 ck("eight-core-three-values",get("run_one_zero_fifth_cover").type.endsWith("D.getD 4 0=9 ∨ D.getD 4 0=17 ∨ D.getD 4 0=18"));
 ck("seventeen-core-four-values",get("run_seventeen_eleven_zero_fifth").type.endsWith("D.getD 4 0=9 ∨ D.getD 4 0=16 ∨ D.getD 4 0=17 ∨ D.getD 4 0=18"));
 ck("late-range-keeps-all-values",get("caps_phase76_1203_fifth_cover").type.includes(".getD 4 0≤6 ∨")&&get("caps_phase76_1203_fifth_cover").type.endsWith(".getD 4 0≤15)"));
 ck("final-cover-width-five",all.type.includes("(hw : 5≤width)"));
 ck("final-cover-same-third",all.type.includes("(hz : (rows.getD (b+73) []).getD 2 0=11)"));
 ck("final-cover-four-seven",all.type.endsWith("(rows.getD (b+76) []).take 4=[1,2,0,4] ∨\n    (rows.getD (b+76) []).take 4=[1,2,0,7]"));
 ck("all-profile-branches-retained",all.body.includes("rcases f with p3 | p8 | p49"));
 ck("seven-selector-exact",all.body.includes("have d3 : D.getD 3 0=7 := p49.2.2.2.2.2.2.2"));
 ck("no-third15-consumer-call",!one.body.includes("caps_third15"));
 ck("no-beta-rewrite-pattern",!one.body.includes("rw [take_getD"));
 ck("no-unavailable-by-contra",!A.whole_sources.find(s=>s.module===one.module).source_text.includes("by_contra"));
 return{schema:"p196-eleven-one-cut-independent-comparison-v1",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks};
}
return review(A,H);
}