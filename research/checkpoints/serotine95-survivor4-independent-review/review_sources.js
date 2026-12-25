function reviewSurvivor4Sources(x,U,G) {
 const finite=[],actual=[];
 const add=(arr,name,pass,detail)=>arr.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const fp=(name,pass,detail)=>add(finite,name,pass,detail),ap=(name,pass,detail)=>add(actual,name,pass,detail);
 const bytes=s=>U.utf8encode(s),hash=s=>U.sha256(bytes(s)),git=s=>G(bytes(s));
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const types=x.types,fs=x.finite_source.content,fa=x.finite_audit.content,as=x.actual_source.content,aa=x.actual_audit.content;
 const list=x.lists;
 for(const [kind,arr] of [["finite",finite],["actual",actual]]) {
  const s=x[kind+"_source"],a=x[kind+"_audit"],spec=x[kind+"_spec"].data;
  add(arr,"actual source commit is exact paired origin",s.commit==="8b181914fcb02614eeeeb0e862af6e089e09ba09");
  add(arr,"actual audit commit is exact paired origin",a.commit===s.commit);
  add(arr,"complete source size/SHA matches author specification",s.bytes===spec.source.bytes&&s.sha256===spec.source.sha256);
  add(arr,"complete audit size/SHA matches author specification",a.bytes===spec.audit.bytes&&a.sha256===spec.audit.sha256);
  add(arr,"complete source Git identity independently computed",git(s.content)===s.git_blob&&s.git_blob===s.api_git_blob);
  add(arr,"complete audit Git identity independently computed",git(a.content)===a.git_blob&&a.git_blob===a.api_git_blob);
  add(arr,"exact full expanded public/audit type",types[kind].raw===types[kind+"_audit"].raw);
  add(arr,"canonical full type is exact raw type trimmed",types[kind].trim===types[kind].raw.trim());
  add(arr,"author raw full type is byte-exact",types[kind].raw===spec.full_public_type);
  add(arr,"author full type size/hash is exact",bytes(types[kind].raw).length===spec.full_type_identity.bytes&&hash(types[kind].raw)===spec.full_type_identity.sha256);
  add(arr,"one public theorem",([...s.content.matchAll(/^theorem /gm)]).length===1);
  add(arr,"one expanded imported audit",([...a.content.matchAll(/^example\n/gm)]).length===1);
  add(arr,"source full namespace matches canonical module",s.content.includes("namespace "+spec.module+"\n")&&s.content.includes("end "+spec.module+"\n"));
  add(arr,"audit imports only the intended target",eq([...a.content.matchAll(/^import (\S+)/gm)].map(m=>m[1]),[spec.module]));
  add(arr,"source axiom query is exact canonical endpoint",eq([...s.content.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]),[spec.endpoint]));
  add(arr,"audit axiom query is exact canonical endpoint",eq([...a.content.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]),[spec.endpoint]));
  add(arr,"no admitted or unsafe declaration",!/(?:^|\s)(?:sorry|admit|axiom|unsafe|native_decide|implemented_by|sorryAx)(?:\s|$)/m.test(s.content+a.content));
  for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]) add(arr,"source/audit preserves option: "+option,s.content.includes(option)&&a.content.includes(option));
 }
 fp("Std is the sole finite import",eq([...fs.matchAll(/^import (\S+)/gm)].map(m=>m[1]),["Std"]));
 fp("finite sixteen input exact prior finite16 output",eq(list.finite[0].rows,list.old_finite16.at(-1).rows));
 fp("private and public sixteen input list identical",list.finite[0].body===list.finite[2].body);
 fp("private and public four output list identical",list.finite[1].body===list.finite[3].body);
 fp("audit has exactly the same input and output lists",list.finite_audit[0].body===list.finite[2].body&&list.finite_audit[1].body===list.finite[3].body);
 fp("literal sixteen input has sixteen distinct tuples",list.finite[0].rows.length===16&&new Set(list.finite[0].rows.map(JSON.stringify)).size===16);
 fp("literal output has exactly four distinct tuples",eq(list.finite[1].rows,[[9,9,9,14],[9,9,9,15],[9,9,9,16],[9,9,9,18]]));
 const filtered=list.finite[0].rows.filter(q=>q[0]!==4&&(q[0]!==9||q[1]!==7)&&(q[0]!==9||q[1]!==8));
 fp("literal predicate filter yields exactly the published four rows",eq(filtered,list.finite[1].rows));
 fp("only six fourth4 rows removed",list.finite[0].rows.filter(q=>q[0]===4).length===6);
 fp("only one nine7 row removed",list.finite[0].rows.filter(q=>q[0]===9&&q[1]===7).length===1);
 fp("only five nine8 rows removed",list.finite[0].rows.filter(q=>q[0]===9&&q[1]===8).length===5);
 fp("right-associated tuple projections select first and second entries",fs.includes("q.1 ≠ 4 ∧ (q.1 = 9 → q.2.1 ≠ 7) ∧\n        (q.1 = 9 → q.2.1 ≠ 8)"));
 fp("private exact filter equality uses kernel decision",fs.includes("        (q.1 = 9 → q.2.1 ≠ 8))) = survivors4 := by\n  decide +kernel"));
 fp("public proof uses exact Boolean reflection and membership API",types.finite.proof.trim()==="change (a, b, c, d) ∈ survivors4\n  rw [← filtered_candidates4]\n  exact List.mem_filter.mpr ⟨h16, decide_eq_true_iff.mpr ⟨h4, h7, h8⟩⟩");
 fp("eight explicit finite audit arguments in original order",fa.includes("exact candidate16_filter4 a b c d h16 h4 h7 h8"));
 fp("no project-dependent actual-orbit assertion in finite source",!fs.includes("orbit ")&&!fs.includes("Canonical ")&&!fs.includes("iterPairs"));
 const module="P196.Actual196NongrowthAdjacency.";
 ap("five actual project imports are exact",eq([...as.matchAll(/^import (\S+)/gm)].map(m=>m[1]),[module+"OuterElevenNineActual196FifthTuple16",module+"OuterSevenFourNineFourthFourExclusion",module+"OuterSevenFourNineNineSevenExclusion",module+"OuterSevenFourNineNineEightExclusion",module+"OuterElevenNineFifthTupleSurvivor4"]));
 ap("original eight-argument block preserved byte-for-byte",x.argument_block===x.original_argument_block);
 ap("original eight-argument block is exactly 622 UTF8 bytes",bytes(x.argument_block).length===622&&hash(x.argument_block)==="ceafe0f1eadefb4f1b1cd9c3c909d51cfc106da2ebac5dadef789b77168b494d");
 ap("five original private helpers unchanged",x.helper_block===x.original_helper_block&&([...x.helper_block.matchAll(/^private theorem /gm)]).length===5);
 ap("helper block exact 4767-byte identity",bytes(x.helper_block).length===4767&&hash(x.helper_block)==="3acbb01ed4ebfe0ac02e3cbdc05d412f98981ed0a37cec5928265c0206885f6d");
 ap("helper body agrees with author specification",x.helper_block===x.actual_spec.data.helper_exact_body);
 ap("actual tuple row and column coordinates are unchanged",types.actual.raw.includes("(columnSum (D 0) (W 0) 3, columnSum (D 0) (W 0) 4,\n      columnSum (D 6) (W 6) 3, columnSum (D 6) (W 6) 4)"));
 ap("actual source/audit output is the finite four rows",eq(list.actual[0].rows,list.finite[1].rows)&&eq(list.actual_audit[0].rows,list.finite[1].rows));
 ap("actual16 is called once with original eight arguments",as.split("OuterElevenNineActual196FifthTuple16.actual196_nine_step_surviving_fifth_tuple_cover16").length===2&&as.includes("      T D W hT hcanonical hclock hheads hterminal\n  have hwidth"));
 ap("width comes from actual16 result",as.includes("have hwidth : 5 ≤ W 0 := hcover.1"));
 ap("three-before-window uses the original hT premise",as.includes("have ht : 3 ≤ T - 9 := three_before_window T hT"));
 ap("initial canonical row comes from supplied canonical history",as.includes("have hc0 : Canonical (orbit 196 (T - 9)) (D 0) (W 0) :=\n    hcanonical ⟨0, by decide⟩"));
 ap("same supplied first two heads used",as.includes("have h0 : columnSum (D 0) (W 0) 0 = 7 :=\n    (hheads ⟨0, by decide⟩).1")&&as.includes("have h1 : columnSum (D 0) (W 0) 1 = 4 :=\n    (hheads ⟨0, by decide⟩).2"));
 ap("same actual Head74 API supplies prior third support",as.includes("OuterSevenFourThirdSupport.actual196_head74_third_support\n      (T - 9) (D 0) (W 0) ht hc0 h0 h1).2"));
 ap("orbit_add reuses supplied canonical rows",as.includes("rw [← LychrelCertificates.orbit_add 196 (T - 9) k.val]\n    exact hcanonical k"));
 ap("original alignment helper derives third9 on SAME history",as.includes("canonical_initial_third_nine (orbit 196 (T - 9))\n      D W hcanonical' hwidth hclock hheads hsupport"));
 const exclusions=[
 ["fourth4","OuterSevenFourNineFourthFourExclusion","actual196_head749_fourth_ne_four","hf4"],
 ["nine7","OuterSevenFourNineNineSevenExclusion","actual196_head749_fourth_nine_fifth_ne_seven","hf7"],
 ["nine8","OuterSevenFourNineNineEightExclusion","actual196_head749_fourth_nine_fifth_ne_eight","hf8"]
 ];
 for(const [key,mod,endpoint,local] of exclusions){
  ap(key+" exact one call with SAME eight actual arguments",as.split(mod+"."+endpoint).length===2&&as.includes("have "+local+" :=\n    "+module+mod+"."+endpoint+"\n      (T - 9) (D 0) (W 0) ht hc0 h0 h1 hthird"));
  const report=x.dependencies[key].report;
  ap(key+" genuine reviewed source origin",report.reviewed_commit===x.actual_spec.data.dependency_source_pairs[key]);
  ap(key+" prior review has no failures/blockers",report.checks_failed===0&&report.blockers.length===0&&report.status==="SOURCE_API_PASS_NATIVE_PENDING");
 }
 ap("finite result consumes unchanged row coordinates and all three exclusions",as.includes("OuterElevenNineFifthTupleSurvivor4.candidate16_filter4\n      (columnSum (D 0) (W 0) 3) (columnSum (D 0) (W 0) 4)\n      (columnSum (D 6) (W 6) 3) (columnSum (D 6) (W 6) 4)\n      hcover.2 hf4 hf7 hf8"));
 ap("eight actual audit arguments remain exact",aa.includes("exact actual196_nine_step_surviving_fifth_tuple_cover4 T D W hT hcanonical hclock hheads hterminal"));
 ap("prior actual16 review covers exact cached source",x.actual16_review.reviewed_commit===x.actual16_source.commit&&x.actual16_review.source.sha256===x.actual16_source.sha256&&x.actual16_review.checks_failed===0);
 ap("all actual public bound expressions derive from original hypotheses",!x.argument_block.includes("hthird")&&!x.argument_block.includes("hwidth")&&!x.argument_block.includes("h4 :")&&!x.argument_block.includes("h7 :")&&!x.argument_block.includes("h8 :"));
 return {schema:"p196-survivor4-independent-static-review-v1",finite:{checks:finite,checks_passed:finite.filter(c=>c.pass).length,checks_failed:finite.filter(c=>!c.pass).length},actual:{checks:actual,checks_passed:actual.filter(c=>c.pass).length,checks_failed:actual.filter(c=>!c.pass).length}};
}