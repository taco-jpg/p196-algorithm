function checkChildTenSixFifteenFourNine437(I,U,P,AP){
 const rows=[],N=s=>s.replace(/\s+/g,""),eq=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const valid=w=>eq(U.rawIdentity(U.utf8Encode(w.body,33554432)),w.record);
 const test=(id,topic,f)=>{try{rows.push({id,topic,status:f()?"PASS":"FAIL"});}catch(e){rows.push({id,topic,status:"ERROR",error:String(e)});}};
 const S=JSON.parse(I.subject.body),get=r=>S.pool[S.roles[r]],E=I.expected,s=get("source").body,a=get("audit").body,d=P(s,E.endpoint),audits=AP(a),proof=N(d.proof),has=t=>proof.includes(N(t));
 const first=JSON.parse(get("first_complete").body),inv=JSON.parse(get("inverse").body),manual=JSON.parse(I.manual.body),history=JSON.parse(get("history").body);
 test("01","Complete independent wrappers",()=>["subject","source","audit","author_index","author_review","author_checks","manual","parser","audit_parser","utility"].every(k=>valid(I[k])));
 test("02","Fourteen whole direct author bodies and exact roles",()=>Object.keys(S.pool).length===14&&S.whole_bodies===14&&Object.entries(S.pool).every(([k,w])=>valid(w)&&k===w.record.computed_git_blob)&&Object.values(S.roles).every(k=>!!S.pool[k]));
 test("03","Exact selected pair and unchanged FirstComplete",()=>get("source").record.computed_git_blob===E.source&&get("audit").record.computed_git_blob===E.audit&&s===I.source.body&&a===I.audit.body&&first.source.body===s&&first.audit.body===a&&eq(first.source.record,I.source.record)&&eq(first.audit.record,I.audit.record)&&first.source_comparison_invocations===0);
 test("04","Only canonical provider and exact prefix-core imports",()=>JSON.stringify([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.ChildTenSixOrFifteenFourNongrowth"])&&get("foundation").record.computed_git_blob===E.provider&&get("parent_source").record.computed_git_blob===E.parent_source&&get("parent_audit").record.computed_git_blob===E.parent_audit);
 test("05","Literal full8 caller without terminal assumption",()=>N(d.header)===N(E.header)&&JSON.stringify(d.args)===JSON.stringify(E.args));
 test("06","Six common facts and all three correlated eight-field rows",()=>N(d.result)===N(E.result)&&E.common_fields.length===6&&E.rows.length===3&&E.rows.every(x=>x.length===8));
 test("07","Complete imported full8 type/result",()=>audits.length===1&&N(audits[0].header)===N(d.header)&&N(audits[0].result)===N(d.result)&&JSON.stringify(audits[0].args)===JSON.stringify(E.args));
 test("08","Exact audit application and endpoint query",()=>N(audits[0].proof)===N(E.endpoint+" "+E.args.join(" "))&&a.startsWith("import "+E.module+"\n")&&a.includes("#print axioms "+E.module+"."+E.endpoint));
 test("09","Exactly eight private declarations and one public endpoint",()=>JSON.stringify([...s.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]))===JSON.stringify(E.helpers.map(x=>x.name))&&JSON.stringify([...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]))===JSON.stringify([E.endpoint]));
 for(const h of E.helpers)test("helper-"+h.name,"Complete manually reviewed "+h.kind+" contract",()=>{
   const z=P(s,h.name);return N(z.type)===N(h.type)&&(h.kind==="adapter"||N(z.proof)==="byomega");
 });
 test("10","Both adapter proofs retain the same reflected shift and Foundation operands",()=>{
   const c=N(P(s,"fringe_carry_equations").proof),e=N(P(s,"fringe_nongrowing_equation").proof),idx=N("have hIndex : N-1-i=N-(i+1) := by omega");
   return c.includes(idx)&&e.includes(idx)&&c.includes(N("simpa only [backCarry,hIndex] using folded_carry_transition q N i hi hq.2.2.2.1"))&&e.includes(N("simpa only [backCarry,hIndex] using next_column_no_overflow q N i hi hq.2.2.2.1 hZero"));
 });
 test("11","One exact parent call derives nongrowth from N>=4",()=>has("have hN3 : 3≤N := Nat.le_trans (by decide : 3≤4) hN")&&has("child_ten_six_or_fifteen_four_nongrowth q N hq hN3 h0 h1 h2")&&d.proof.split("child_ten_six_or_fifteen_four_nongrowth").length===2);
 test("12","Room and actual zero initial carries",()=>has("obtain ⟨hOne,hTwo,hThree⟩ := fringe_rooms N hN")&&has("have hLowZero : carry q 0=0 := rfl")&&has("have hBackZero : backCarry q N 0=0 := by simpa only [backCarry,Nat.sub_zero] using hZero"));
 test("13","Index0 quotients, balance and outer helper",()=>has("fringe_carry_equations q N 0 hq hq.1")&&has("fringe_nongrowing_equation q N 0 hq hq.1 hZero")&&has("simp only [h0,hLowZero,hBackZero,Nat.add_zero] at hEqZero")&&has("fringe_outer_phase (q 0) (carry q 1) (backCarry q N 1) (backCarry_bounded q N 1 hq.2.2.1) hCOne hBZero hEqZero"));
 test("14","Index1 SAME correlated second phase",()=>has("fringe_carry_equations q N 1 hq hOne")&&has("fringe_nongrowing_equation q N 1 hq hOne hZero")&&has("fringe_second_phase (nextColumns q N 1) (q 1) (carry q 2) (backCarry q N 2) h1 (backCarry_bounded q N 2 hq.2.2.1) hCTwo hBOne hEqOne"));
 test("15","Index2 uses current back2 and next reflected bit3",()=>has("fringe_carry_equations q N 2 hq hTwo")&&has("fringe_nongrowing_equation q N 2 hq hTwo hZero")&&has("fringe_third_phase (q 2) (carry q 3) (backCarry q N 2) (backCarry q N 3) (backCarry_bounded q N 3 hq.2.2.1) hCThree hBTwo hEqTwo"));
 test("16","Index3 retains low3 and actual reflected bit4",()=>has("fringe_carry_equations q N 3 hq hThree")&&has("fringe_nongrowing_equation q N 3 hq hThree hZero")&&has("simp only [hBackThree] at hBThree")&&has("simp only [h3,hBackThree,Nat.add_zero] at hEqThree")&&has("have hBackFourBound := backCarry_bounded q N 4 hq.2.2.1"));
 test("17","Exactly the six common witnesses",()=>has("refine ⟨hZero,hQZero,hLowOne,hLowTwo,hBackOne,hBackThree,?_⟩"));
 test("18","Child6 retains its full low-zero correlated row",()=>has("simpa only [hBackTwo,Nat.mul_zero,Nat.zero_add] using hQTwoForm")&&has("have hLowThree : carry q 3=0 := hLowThreeForm.trans hBackTwo")&&has("fringe_fourth_low_zero (q 3) (carry q 4) (backCarry q N 4) hBackFourBound hCFour hBThree hEqThree")&&has("exact Or.inl ⟨hChildOne,hQOne,hQTwo,hQThree, hLowThree,hLowFour,hBackTwo,hBackFour⟩"));
 test("19","Child15 retains both complete low-one rows",()=>has("simpa only [hBackTwo,Nat.mul_one] using hQTwoForm")&&has("have hLowThree : carry q 3=1 := hLowThreeForm.trans hBackTwo")&&has("fringe_fourth_low_one (q 3) (carry q 4) (backCarry q N 4) hBackFourBound hCFour hBThree hEqThree")&&has("exact Or.inr (Or.inl ⟨hChildOne,hQOne,hQTwo,hQThree, hLowThree,hLowFour,hBackTwo,hBackFour⟩)")&&has("exact Or.inr (Or.inr ⟨hChildOne,hQOne,hQTwo,hQThree, hLowThree,hLowFour,hBackTwo,hBackFour⟩)"));
 test("20","No public omega, new axiom or proof placeholder",()=>!/\b(?:omega|sorry|admit|native_decide)\b/.test(d.proof)&&!/^axiom\b/m.test(s)&&s.includes("set_option autoImplicit false"));
 test("21","Closed parent review is bound with its original qualifications",()=>{
   const r=JSON.parse(get("parent_peer_review").body);
   return get("parent_peer_index").record.computed_git_blob===E.parent_peer_index&&get("parent_peer_review").record.computed_git_blob===E.parent_peer_review&&r.comparison.effective_original_observations===33&&r.comparison.whole_replays===0&&r.comparison.first_pass_claim===false;
 });
 test("22","Author aborted-message and read-only shape error retained",()=>history.preparation.length===2&&history.preparation[0].status==="ABORTED_BEFORE_DISPATCH"&&history.preparation[1].status==="PREPARATION_ERROR_BEFORE_COMPARISON"&&history.preparation[1].error==="TypeError: inv.pool.map is not a function"&&history.preparation.every(x=>x.comparison_invocations===0)&&history.source_corrections.length===0);
 test("23","Author first49 receipt preserved without replay",()=>{
   const c=JSON.parse(I.author_checks.body);return c.total===49&&c.passed===49&&c.failed===0;
 });
 test("24","Complete2/2/2/3 creation inverse identities",()=>inv.counts.pairs===2&&inv.counts.stages===2&&inv.counts.positions===2&&inv.counts.pooled_bodies===3&&Object.entries(inv.pool).every(([k,w])=>valid(w)&&w.record.computed_git_blob===k));
 test("25","Whole forward/reverse source and audit creation",()=>inv.pairs.length===2&&inv.pairs.every((x,k)=>{
   const b=inv.pool[x.before].body,z=inv.pool[x.after].body,t=x.stages;
   return b===""&&z===[s,a][k]&&t.length===1&&t[0].offset===0&&inv.pool[t[0].remove].body===""&&inv.pool[t[0].insert].body===z&&b+z===z&&z.slice(z.length)==="";
 })&&inv.selected_changes_after_first_publication===0);
 test("26","Five scalar assessments,three adapters/index and14 topics",()=>manual.helper_assessments.length===8&&manual.helper_assessments.filter(x=>x.kind==="scalar").length===5&&Math.max(...manual.helper_assessments.map(x=>x.nat_values))===4&&manual.topics.length===14&&manual.disclosure.includes("Did not author"));
 test("27","Source-only boundary and zero replay",()=>I.operations.author_or_ancestor_replay===0&&I.operations.native===0&&I.operations.model_enumeration===0&&I.operations.original_intake===0&&I.operations.ref_mutation===0);
 const failures=rows.filter(x=>x.status!=="PASS");
 return{schema:"p196.child-ten-six-or-fifteen-four-nine.independent437-checks.v1",status:failures.length?"FAIL_SOURCE_API_REVIEW":"PASS_SOURCE_API_REVIEW",total:rows.length,passed:rows.length-failures.length,failed:failures.length,failures,observations:rows,selected:{source:E.source,audit:E.audit},scope:I.scope,qualification:"Necessary SAME-row predecessor restrictions only; source/API comparison following manual proof review, with no native/model or ancestor replay."};
}
