function checkPropositionalRepair(I,H,P){
 const checks=[],C=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),a=P.declarations(I.before),b=P.declarations(I.source),d=I.delta;
 C("before full failed source pin",eq(H(I.before),I.pins.before));C("current full source pin",eq(H(I.source),I.pins.source));C("entire audit pin unchanged",eq(H(I.audit),I.pins.audit));
 C("exact13 bytes added",H(I.source).bytes-H(I.before).bytes===13);
 C("exact unique private source frame",I.before.split(d.complete_before).length===2&&I.before.replace(d.complete_before,d.complete_after)===I.source);
 C("whole inverse restores failed source",I.source.split(d.complete_after).length===2&&I.source.replace(d.complete_after,d.complete_before)===I.before);
 C("one propositional normalization insertion",d.complete_after===d.complete_before.replace(d.before_line,d.after_line)&&d.after_line===d.before_line.replace("at * <;> omega","at * <;> simp_all <;> omega"));
 C("seventeen declarations preserved",a.length===17&&b.length===17);
 for(let n=0;n<17;n++){C("whole header "+a[n].name,a[n].name===b[n].name&&a[n].prefix===b[n].prefix&&a[n].raw_type===b[n].raw_type);if(a[n].name!==d.private_declaration)C("unchanged other whole declaration "+a[n].name,a[n].whole===b[n].whole);}
 const pub=b.filter(x=>!x.private),aud=P.auditExamples(I.audit);C("full public/audit one",pub.length===1&&aud.length===1&&pub[0].raw_type===aud[0].raw_type);
 const args=P.explicitArguments(pub[0].raw_type),ep="P196.Actual196NongrowthAdjacency.FourElevenEvenThirdIncomingProfile."+pub[0].name;
 C("all thirteen caller arguments",args.length===13&&args.join(" ")==="k W b c d hk hcanon hW hbb hcb h0 h1 h2");
 C("full application exact",aud[0].body.trim().replace(/^by\s+exact\s+/,"")===ep+" "+args.join(" "));
 C("full raw type remains2911",H(pub[0].raw_type).bytes===2911&&eq(H(pub[0].raw_type),I.pins.public_raw_type));
 C("full trimmed type remains2905",H(pub[0].raw_type.trim()).bytes===2905&&eq(H(pub[0].raw_type.trim()),I.pins.public_trimmed_type));
 C("five bit splits retained",["hbCases","hcCases","huCases","hvCases","htCases"].every(x=>d.complete_after.includes("rcases "+x+" with rfl | rfl")));
 C("numeric normalization retained",d.complete_after.includes("simp only [Nat.zero_add, Nat.add_zero, Nat.reduceMul,")&&d.complete_after.includes("Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod] at *"));
 C("no additional imports",eq(I.source.split("\n").filter(x=>x.startsWith("import ")),["import P196.Foundations.LychrelDigitSums"]));
 C("no proof escapes/new axioms",!/\b(?:sorry|admit|native_decide|unsafe|axiom)\b/.test(I.source.replace(/--[^\n]*/g,"")));
 C("failed native evidence exact identity",I.failed.identity.head==="4d109e84a384e302a7537f3eacdabe0fb40bc592"&&I.failed.identity.run_id===52054649266&&I.failed.identity.job_id===160953487646&&I.failed.identity.run_attempt===1);
 C("failure not accepted",I.failed.status==="TRANSCRIPT_VALID_NO_ACCEPTED_MODULE"&&I.failed.accepted_module_count===0&&I.failed.partition.accepted.length===0&&I.failed.partition.unattempted.length===4);
 C("saved parser checks97 not rerun",I.failed.checks_passed===97&&I.failed.checks_failed===0);
 C("original/parser latch closed exactly once",I.latch.original_terminal_requests===1&&I.latch.original_parser_invocations===1&&I.latch.terminal_state==="CLOSED1_BODY_SAVED"&&I.latch.parser_state==="CLOSED1_RESULT_SAVED");
 C("old report is source review only",I.prior_review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&I.prior_review.native_acceptance===false&&I.prior_review.source.sha256===I.pins.before.sha256);
 C("old raw API reused exactly",I.prior_review.raw_public_types[ep]===pub[0].raw_type&&I.prior_review.raw_expanded_types[ep]===aud[0].raw_type);
 C("current proof not claimed native",d.native_acceptance===false&&d.formal_statement_changed===false&&d.scalar_census===0&&d.accepted_proof_replays===0);
 return{schema:"p196-four-even-propositional-repair-author-checks-v1",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length};
}
