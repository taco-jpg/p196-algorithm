function validate(input,H) {
 const checks=[],check=(id,ok,detail)=>checks.push({id,pass:!!ok,detail});
 const files=input.files,name="RootEightThirteenTwelveFourteenLateSecond.lean";
 const s=files[name],before=files["original_author_packet/"+name],inspect=H.inspectLeanSource,si=inspect(s),bi=inspect(before);
 check("current-source-digest",H.sha256(s)===input.expected.current_sha,H.sha256(s));
 check("current-source-utf8-bytes",H.utf8(s).length===input.expected.current_bytes,H.utf8(s).length);
 check("original-source-digest",H.sha256(before)===input.expected.original_sha,H.sha256(before));
 check("one-preflight-site",before.split(input.delta.before).length===2);
 check("forward-delta-exact",before.replace(input.delta.before,input.delta.after)===s);
 check("inverse-delta-exact",s.replace(input.delta.after,input.delta.before)===before);
 check("public-and-private-declaration-count",Object.keys(si.declarations).length===7);
 for(const[key,d]of Object.entries(bi.declarations))check("unchanged-header:"+key,si.declarations[key]?.header===d.header,H.sha256(d.header));
 check("unchanged-imports",JSON.stringify(si.imports)===JSON.stringify(bi.imports));
 check("only-reviewed-direct-import",JSON.stringify(si.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveFourteenNextHead"]));
 check("four-audits",si.audits.length===4);
 check("unchanged-audits",JSON.stringify(si.audits)===JSON.stringify(bi.audits));
 check("unchanged-options",JSON.stringify(s.match(/^set_option .+$/gm))===JSON.stringify(before.match(/^set_option .+$/gm)));
 check("unchanged-four-million-heartbeats",s.includes("set_option maxHeartbeats 4000000"));
 check("no-proof-placeholder-or-axiom",!/\b(sorry|admit|axiom|native_decide)\b/.test(s));
 check("no-unbound-by-contra",!/\bby_contra\b/.test(s));
 check("no-simp-procedure-in-rw",!/\b(?:rw|rewrite)\s*\[[^\]\n]*Nat\.reduce(?:Mod|Div|Eq|Add)/.test(s));
 check("no-eval-tactic-private-alias",!/\b(?:run_tac|evalTactic)\b/.test(s));
 for(const row of input.original_readbacks){
  const f=files["original_author_packet/"+row.path];
  check("original-file-hash:"+row.path,H.sha256(f)===row.sha256,row.git_blob);
  check("original-file-size:"+row.path,H.utf8(f).length===row.utf8_bytes);
 }
 for(const row of input.current_readbacks){
  const f=files["current_author_packet/"+row.relative_path];
  check("current-file-hash:"+row.relative_path,H.sha256(f)===row.source_sha256,row.git_blob_sha);
  check("current-file-size:"+row.relative_path,H.utf8(f).length===row.utf8_bytes&&row.utf8_bytes===row.actual_tree_size);
 }
 check("current-source-publication-readback",files["current_author_packet/"+name]===s);
 check("actual-current-commit",input.current_commit.sha==="aea287e55bea24cb245c249e07063be72f01d68e");
 check("actual-current-tree",input.current_commit.tree.sha==="cea212e4a14a4a83dd62e448c88dc0bd84befa70");
 check("actual-original-parent",JSON.stringify(input.current_commit.parents.map(x=>x.sha))===JSON.stringify(["4dde24d5bb512f6846e965df47a6c95da1214dfc"]));
 const correction=JSON.parse(files["current_author_packet/correction.json"]);
 check("preflight-not-observed-native-failure",correction.observed_compiler_failure===false&&correction.compiler_calls===0&&correction.checker_calls===0);
 for(const row of input.support_rows){
  check("support-hash:"+row.path,H.sha256(files[row.path])===row.source_sha256);
  check("support-bytes:"+row.path,H.utf8(files[row.path]).length===row.utf8_bytes);
  if(row.accepted501_tuple){
   check("accepted-tuple-source:"+row.path,row.accepted501_tuple.source_sha256===row.source_sha256,row.accepted501_tuple.object_sha256);
   check("accepted-tuple-imports:"+row.path,JSON.stringify(inspect(files[row.path]).imports)===JSON.stringify(row.accepted501_tuple.imports));
  }
 }
 const parent=files["support/RootEightThirteenTwelveFourteenLateReverse.lean"],pi=inspect(parent);
 const old="UniformCapLeftTailDynamics.returning_phase10_twelve_one_fourteen_late_reverse",current="UniformCapLeftTailDynamics.returning_phase10_twelve_one_fourteen_late_second";
 const prefix=pi.declarations[old].header.replace("returning_phase10_twelve_one_fourteen_late_reverse","returning_phase10_twelve_one_fourteen_late_second").replace(/\s*:=\s*$/,"");
 check("full-71-field-parent-header-literal-prefix",si.declarations[current].header.startsWith(prefix));
 function listBetween(t,a,b){const x=t.indexOf(a),y=t.indexOf(b,x);if(x<0||y<0)throw Error("missing tuple delimiters");return t.slice(x+a.length,y).replace(/\s/g,"").split(",");}
 const names=listBetween(s,"  obtain ⟨hold,","⟩ :=\n    returning_phase10_twelve_one_fourteen_late_reverse");names.unshift("hold");
 const parentBody=parent.slice(pi.declarations[old].start),pe=parentBody.lastIndexOf("  exact ⟨"),parentNames=parentBody.slice(pe+9,parentBody.indexOf("⟩",pe)).replace(/\s/g,"").split(",");
 const re=s.lastIndexOf("  exact ⟨hold,"),ret=s.slice(re+9,s.indexOf("⟩",re)).replace(/\s/g,"").split(",");
 check("all-71-old-witnesses-consumed",names.length===71&&JSON.stringify(names)===JSON.stringify(parentNames));
 check("all-71-old-witnesses-returned-in-order",ret.length===72&&JSON.stringify(ret.slice(0,-1))===JSON.stringify(names)&&ret[71]==="hnew");
 const early=files["support/RootEightThirteenTwelveFourteenNextHead.lean"],eb=s.indexOf("  obtain ⟨U,a,A,b,B,v,C,u,D,x,E,q,",s.indexOf("private theorem same_cap_fourteen_tail_nine")),ee=s.indexOf("⟩ :=\n    returning_phase10_twelve_one_fourteen_next_head",eb);
 const ens=s.slice(eb+10,ee).replace(/\s/g,"").split(","),er=early.lastIndexOf("  exact ⟨"),ers=early.slice(er+9,early.indexOf("⟩",er)).replace(/\s/g,"").split(",");
 check("exact-158-field-early-projection",ens.length===158&&JSON.stringify(ens)===JSON.stringify(ers));
 check("same-F7-early-contract",s.includes("Q h F7 hrow7 R z hz hrow10 V B12 htrace")&&s.includes("exact (hfourteen_next h14).2"));
 check("same-original-B-late-and-unique-calls",s.includes("returning_phase10_twelve_one_phase7_thirteen_twelve\n    Q h R z hz hrow10 V B htrace")&&s.includes("returning_phase10_twelve_one_fourteen_late_reverse\n      Q h R z hz hrow10 V B htrace"));
 const neutral=files["support/RootEightNeutralSixteenEarlierFront.lean"],tick=String.fromCharCode(96);
 check("exact-private-phase8-alias-target",parent.includes(tick+"P196.UniformCapLeftTailDynamics.RootEightNeutralSixteenEarlierFront\n    "+tick+"UniformCapLeftTailDynamics.NeutralSixteenEarlierFront.phase8_residual_cons"));
 check("private-phase8-signature",neutral.includes("private theorem phase8_residual_cons (L : List Nat) (m k x : Nat) :"));
 check("first-neutral-peel-actual-arguments",s.includes("ffba_fourteen_late_phase8_cons (9::G) 9 0 6"));
 check("second-neutral-peel-actual-arguments",s.includes("ffba_fourteen_late_phase8_cons G 9 0 9"));
 check("full-terminal16-after-two-peels",s.includes("D=15::18::D2 ∧ phase8Residual G 0 9=D2++[16]"));
 check("short-D-boundaries-present",s.includes("cases D with\n  | nil => simp at hpeel")&&s.includes("| nil => simp at hpeel\n    | cons j D2"));
 check("full-A-z14-boundary",s.includes("(hfull : A++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned (15::18::D2) 1 1)"));
 check("actual-D2-reverse-inlet1",s.includes("let c := exitCarry D2.reverse 1"));
 check("short-A-head-and-second-cases",s.includes("have hh := congrArg (fun W : List Nat => W.headD 0) hword")&&s.includes("have hh := congrArg (fun W : List Nat => W.tail.headD 0) hword"));
 check("actual-late-reverse-inlet-z",s.includes("exitCarry (a::A2).reverse ((z+1)/10)=1"));
 check("same-residual-image-whole-word",s.includes("(hTword : T=residualImage A 8 z)"));
 check("corrected-second-cell-simp",s.includes(input.delta.after)&&!s.includes(input.delta.before));
 check("actual-T-tail-outlet-proved",s.includes("have hbound : exitCarry (n::P).reverse 1≤1")&&s.includes("have hr : exitCarry T.tail.reverse 1=1"));
 check("no-short-F-omission",s.includes("cases F with\n  | nil => simp at h14")&&s.includes("| nil => simp at h9"));
 check("same-bounded-D2",s.includes("exact List.mem_cons_of_mem 15 (List.mem_cons_of_mem 18 hx)"));
 check("phase9-third-row-same-A-map",s.includes("A++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned D 1 1"));
 check("phase9-rejected-rows-use-same-Q9",s.includes("(h9word.symm.trans hh.2.2.1)"));
 check("true-F14-E-tail-outlet",s.includes("have hEr0 : exitCarry E.tail.reverse 0=0"));
 check("same-F-hrow7-supplied",s.includes("Q h F hrow7 R z hz hrow10 V B htrace h14"));
 check("TwoFourteenRows-projection",s.includes("have hh := hold14.2.2.2.2.2.2")&&s.includes("have hr := hdata.2.2.1"));
 check("final-original-B-second15",si.declarations[current].header.endsWith("(Q 13).tail.tail.headD 0=8 ∧ B.tail.headD 0=15) :="));
 const reviewPins={
 "adopted_reviews/next_head_cap_review.json":"817b0e3c6df53cc22bc95f4aa4b378cd43cd66ab2cc160522f02f7e1f8e9a5ec",
 "adopted_reviews/late_reverse_cap_review.json":"d1b8432a4155e206f5a01a03aaa67b3a9c1676b360b1c31e0580efa6ad8a0c01",
 "adopted_reviews/seven_linked_cap_review.json":"97b313503b1b7427dc89463af2ce2ce80dcb22a151c8f330cc42de1de4a56ebc"};
 for(const[path,pin]of Object.entries(reviewPins))check("adopted-full-review:"+path,H.sha256(files[path])===pin);
 const failed=checks.filter(x=>!x.pass);
 return{schema:"p196-fourteen-late-second-cap-data-validation/v1",status:failed.length?"FAIL":"PASS_V8_TEXT_HASH_API",check_count:checks.length,failed_count:failed.length,checks,execution:input.execution,mathematical_proof_execution:false};
}
