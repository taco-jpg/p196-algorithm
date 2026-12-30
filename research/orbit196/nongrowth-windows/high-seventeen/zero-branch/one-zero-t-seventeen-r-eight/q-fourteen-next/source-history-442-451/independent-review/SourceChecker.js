function reviewQX14SuccessorSource437(I,U){
  const checks=[];
  const req=(name,pass,detail=null)=>checks.push({name,pass:!!pass,...(detail===null?{}:{detail})});
  const identity=body=>U.rawIdentity(U.utf8Encode(body,33554432));
  const same=(a,b)=>!!a&&!!b&&a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
  for(const[role,w]of Object.entries(I.documents))req("document."+role,same(identity(w.body),w.record));
  const A=JSON.parse(I.documents.author_input.body),pool=A.pool;
  req("author_input.fixed_identity",I.documents.author_input.record.computed_git_blob===I.author_input_pin);
  req("author_input.complete_pool",Object.keys(pool).length===I.author_body_count);
  for(const[sha,w]of Object.entries(pool))req("author_body."+sha,same(identity(w.body),w.record)&&sha===w.record.computed_git_blob);
  const all=new Map(Object.values(I.documents).map(w=>[w.record.computed_git_blob,w]));
  for(const[sha,w]of Object.entries(pool))all.set(sha,w);
  const get=sha=>{const w=all.get(sha);if(!w)throw Error("missing complete body "+sha);return w;};
  const pins={
    source:"5709793f8f278e434a5fb4bb9a82e0651c4b0cc4",
    audit:"c26996f1e7b002a54d8ce9064544f08cf1718b91",
    first_complete:"267605d99a21912473cc8b47188554a0fbbe5309",
    parent_source:"dd67b21adab12fca71a76ac8dc7e11e112d256d1",
    parent_audit:"7f9af5aaf46dfcfc16f257f1d200f9aecbad3bd8",
    leading_source:"237a64501bdcf1c3d189ec0a4158da9113407360",
    leading_audit:"c2cdda11d106f2134c221e366f1deb5b8cd5eece",
    guard:"a10df83304707039c299ff7737d31a057e5f1749"
  };
  for(const[role,sha]of Object.entries(pins))req("selected."+role,get(sha).record.computed_git_blob===sha);
  req("parser.declaration_pin",I.documents.declaration_parser.record.computed_git_blob==="ffe634677926ac12ccb77c1fbb295388affd187e");
  req("parser.span_pin",I.documents.span_parser.record.computed_git_blob==="432f5219f7ef5286d15bab731573bf3c8a0eb84c");
  req("parser.lexical_pin",I.documents.lexical.record.computed_git_blob==="251952b0ae14fbfcc69f52ffee8d84aa61a7220a");
  const D=Function("return ("+I.documents.declaration_parser.body+")")();
  const span=Function("return ("+I.documents.span_parser.body+")")();
  const X=Function("return ("+I.documents.lexical.body+")")()();
  const compact=s=>X.strip(s).replace(/\s+/g,""),eq=(a,b)=>compact(a)===compact(b);
  const project=(s,path)=>{for(const bit of path.split(".").filter(Boolean)){const a=X.split(X.strip(s),"∧");if(a.length<2)throw Error("projection is not conjunction");s=bit==="1"?a[0]:a.slice(1).join(" ∧ ");}return s;};
  const apply=s=>X.split(X.strip(s),"→").slice(1).join(" → ");
  const S=get(pins.source).body,Au=get(pins.audit).body,P=get(pins.parent_source).body;
  const FC=JSON.parse(get(pins.first_complete).body);
  const name="three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_q_fourteen_next";
  const parentName="three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_q_seventeen_next";
  const moduleName="P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFourteenNext";
  const parentModule="P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QSeventeenNext";
  const d=D(S,name),p=D(P,parentName);
  req("first_complete.whole_selected_pair",FC.source_body===S&&FC.audit_body===Au);
  req("original63.literal_header",d.header===p.header&&d.args.length===63&&JSON.stringify(d.args)===JSON.stringify(p.args));
  const result=X.split(d.result,"∧");
  req("result.whole_parent",result.length===2&&eq(result[0],p.result));
  const branch=X.split(result[1],"→");
  req("branch.exact_four_returned_inlets",branch.length===5&&eq(branch[0],"d(i+7)=17")&&eq(branch[1],"r(i+7)=8")&&eq(branch[3],"q(i+8)=14"));
  req("branch.SAME_guardT",eq(branch[2],"_root_.Direct196Nongrowth.DoubleLowGuard(s(i+7))(carry s(i+7)+backCarry s(L+4)(i+8))(carry v(i+7)+backCarry v(L+4)(i+8))"));
  const groups=X.split(branch[4],"∧");
  const expected=[
    "i+9<L","d(i+9)=12","u(i+9)=4","r(i+9)=8","q(i+9)=18","s(i+9)=14",
    "v(i+9)=9+backCarry s(L+4)(i+10)","e(i+9)=8",
    "(a(i+9)=3∧carry a(i+10)=0∧backCarry a(L+1)(i+9)=0)∨(a(i+9)=12∧carry a(i+10)=1∧backCarry a(L+1)(i+9)=1)",
    "_root_.Direct196Nongrowth.DoubleLowGuard(s(i+9))(carry s(i+9)+backCarry s(L+4)(i+10))(carry v(i+9)+backCarry v(L+4)(i+10))",
    "carry d(i+9)=0∧carry u(i+9)=0∧carry r(i+9)=1∧carry q(i+9)=1∧carry s(i+9)=1∧carry v(i+9)=0",
    "backCarry d(L+3)(i+9)=1∧backCarry u(L+3)(i+9)=0∧backCarry r(L+3)(i+9)=0∧backCarry q(L+3)(i+9)=1∧backCarry s(L+4)(i+9)=1∧backCarry v(L+4)(i+9)=1",
    "carry d(i+10)=1∧backCarry d(L+3)(i+10)=0∧carry u(i+10)=0∧backCarry u(L+3)(i+10)=0∧carry r(i+10)=0∧backCarry r(L+3)(i+10)=1∧carry q(i+10)=1∧carry s(i+10)=1∧carry e(i+10)=0∧backCarry e(L+2)(i+9)=0"
  ];
  req("result.thirteen_exact_groups",groups.length===13);
  expected.forEach((g,k)=>req("result.group."+String(k+1).padStart(2,"0"),eq(groups[k],g)));
  const fq=parentModule+"."+parentName,at=d.proof.indexOf(fq),end=d.proof.indexOf("\n  refine",at);
  req("parent.once_all63",at>=0&&d.proof.indexOf(fq,at+fq.length)<0&&JSON.stringify(X.atoms(d.proof.slice(at+fq.length,end)))===JSON.stringify(p.args));
  req("parent.first_conjunct_literal",d.proof.includes("refine ⟨hWhole, ?_⟩"));
  const common=apply(project(apply(project(apply(project(p.result,"1.1.1.2")),"2")),"2"));
  const cg=X.split(common,"∧"),upstream=apply(project(p.result,"1.1.1.1.2"));
  req("projection.common14",cg.length===14&&eq(cg[0],"i+8<L"));
  req("projection.X_low_reflected",eq(cg[5],"carry d(i+8)=1∧carry u(i+8)=1∧carry r(i+8)=0∧carry q(i+8)=1∧backCarry d(L+3)(i+8)=0∧backCarry u(L+3)(i+8)=0∧backCarry r(L+3)(i+8)=1"));
  req("projection.E_X_reflected",eq(project(upstream,"2.2.2.1.2.2.2"),"backCarry e(L+2)(i+8)=1"));
  req("projection.exact_source_paths",d.proof.includes("(((hWhole.1.1.1.2 hDT).2 hRT).2 hGuardT)")&&d.proof.includes("hWhole.1.1.1.1.2 hDT")&&d.proof.includes("hUpstream.2.2.2.1.2.2.2"));
  const noNine=apply(apply(apply(project(p.result,"1.1.2"))));
  req("projection.DX_nine_excluded",eq(X.split(noNine,"∧")[0],"d(i+8)≠9")&&d.proof.includes("(hWhole.1.1.2 hDT hRT hGuardT).1 hNine.1"));
  req("maps.current_widths",["hQS (i+9) hY3","hRQ (i+9) hY3","hUR (i+9) hY3","hDU (i+9) hY3","hAE (i+9) hY1","hED (i+9) hY2","hSV (i+9) hY4"].every(x=>d.proof.includes(x)));
  req("maps.no_F_at_boundary",!/column_constraints f L \(i\+9\)|growing_balance f L \(i\+9\)/.test(d.proof));
  req("maps.E_operand_order",d.proof.includes("growing_balance e (L+2) (i+9) he hYPos hY2 hEG")&&!d.proof.includes("growing_balance e (L+2) (i+9) hYPos hY2 hEG he"));
  req("maps.EA_phase_preservation",d.proof.includes("rcases hECase.2.2 with hLow | hHigh")&&d.proof.includes("apply q14_a_cancel"));
  const leading=D(get(pins.leading_source).body,"three_growing_leading_columns");
  const lf="P196.Direct196Nongrowth.GrowingLeadingColumns.three_growing_leading_columns";
  const lat=d.proof.indexOf(lf),lend=d.proof.indexOf("\n  have hYNe",lat);
  req("leading.full12_inlets",leading.args.length===12&&JSON.stringify(X.atoms(d.proof.slice(lat+lf.length,lend)))===JSON.stringify(leading.args));
  req("leading.a0_exact_projection",eq(project(leading.result,"2.1"),"a 0=9")&&d.proof.includes("(admissible_last a L ha).trans hLeading.2.1"));
  req("room.excludes_equality_after_AY",d.proof.indexOf("have hYNe")>d.proof.indexOf("have hAY")&&d.proof.includes("q14_a_not_nine (a (i+9)) hAValues hAY9")&&d.proof.includes("small_strict_room (i+9) L hYLe hYNe"));
  req("guard.Y_derived_after_SV_ports",d.proof.indexOf("have hGuardY")>d.proof.indexOf("have hSY")&&d.proof.includes("q14_guard (backCarry s (L+4) (i+10))"));
  req("guard.no_new_Y_inlet",!d.header.includes("hGuardY")&&!d.header.includes("i+9"));
  req("guard.free_next_S",groups[6].includes("backCarry s (L+4) (i+10)")&&!/backCarry s \(L\+4\) \(i\+10\)\s*=\s*[01]/.test(branch[4]));
  req("copies.exact12",FC.copied_declarations.length===12);
  for(const copy of FC.copied_declarations){
    const donorPin=typeof copy.donor==="string"?copy.donor:copy.donor.computed_git_blob;
    const donor=get(donorPin);
    req("copy."+copy.name,span(S,copy.name).trim()+"\n"===copy.body&&span(donor.body,copy.name).trim()+"\n"===copy.body);
    if(copy.record)req("copy_record."+copy.name,same(identity(copy.body),copy.record));
  }
  const helperNames=[...S.matchAll(/^private theorem (q14_\w+)/gm)].map(x=>x[1]);
  req("new_helpers.exact19",helperNames.length===19&&JSON.stringify(helperNames)===JSON.stringify(I.manual_helper_assessments.map(x=>x.name)));
  for(const h of I.manual_helper_assessments){
    const hd=D(S,h.name),body=span(S,h.name).trim()+"\n";
    const valueArgs=[...hd.header.matchAll(/\(([^():]+):\s*Nat\s*\)/g)].flatMap(m=>m[1].trim().split(/\s+/));
    req("helper."+h.name,h.header===hd.header&&eq(h.result,hd.result)&&h.body===body&&same(identity(body),h.record));
    req("helper_bound."+h.name,valueArgs.length===h.nat_arguments&&valueArgs.length<=5&&typeof h.assessment==="string");
  }
  const marks=[...Au.matchAll(/^example\b/gm)].map(x=>x.index),audits=[];
  req("audit.five_full_interfaces",marks.length===5);
  for(let k=0;k<marks.length;k++){
    const stop=marks[k+1]??Au.indexOf("#print",marks[k]);
    const block=Au.slice(marks[k],stop).trim().replace(/^example\b/,"theorem audit"+k);
    const split=block.indexOf(":=");
    const ad=D(block.slice(0,split)+":= by\n  exact "+block.slice(split+2).trim(),"audit"+k);
    audits.push(ad);
    req("audit."+k+".arity",ad.args.length===63+k&&JSON.stringify(ad.args.slice(0,63))===JSON.stringify(d.args));
    let wanted=k===0?d.result:result[1];
    for(let j=0;j<k;j++)wanted=apply(wanted);
    req("audit."+k+".type",eq(ad.result,wanted));
    req("audit."+k+".original_header",ad.header.startsWith(d.header));
    const afq=moduleName+"."+name,begin=ad.proof.indexOf(afq);
    const stopArgs=k===0?ad.proof.length:ad.proof.indexOf(").2",begin);
    req("audit."+k+".all63_operands",begin>=0&&ad.proof.indexOf(afq,begin+afq.length)<0&&JSON.stringify(X.atoms(ad.proof.slice(begin+afq.length,stopArgs)))===JSON.stringify(d.args));
    const wantedTail=["","hDT","hDT hRT","hDT hRT hGuardT","hDT hRT hGuardT hQX"][k];
    req("audit."+k+".returned_application",k===0||ad.proof.endsWith(").2 "+wantedTail));
  }
  req("audit.qualified_axiom_query",Au.trim().endsWith("#print axioms "+moduleName+"."+name));
  req("source.imports_exact",[...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]).join("|")===parentModule+"|P196.Direct196Nongrowth.GrowingLeadingColumns");
  req("source.public_solver_free",!/\b(?:omega|unfold|aesop|simp_all)\b/.test(d.proof));
  req("source.no_admission_shortcut",!/\b(?:sorry|admit|native_decide)\b/.test(S+Au));
  const inv=JSON.parse(I.documents.inverse.body);
  req("inverse.counts",inv.counts.pairs===2&&inv.counts.stages===2&&inv.counts.positions===2&&inv.counts.pooled_bodies===3);
  for(const[sha,w]of Object.entries(inv.pool))req("inverse.pool."+sha,same(identity(w.body),w.record)&&sha===w.record.computed_git_blob);
  let stages=0,positions=0;
  for(const pair of inv.pairs){
    const first=inv.pool[pair.before.computed_git_blob],last=inv.pool[pair.after.computed_git_blob];
    req("inverse."+pair.role+".whole_records",same(identity(first.body),pair.before)&&same(identity(last.body),pair.after)&&pair.after.computed_git_blob===pins[pair.role]);
    let current=first.body;
    for(const stage of pair.stages){
      stages++;positions+=stage.positions.length;
      const before=inv.pool[stage.before].body,after=inv.pool[stage.after].body;
      req("inverse."+pair.role+".stage_join",current===before&&identity(before).computed_git_blob===stage.before&&identity(after).computed_git_blob===stage.after);
      let forward=before,reverse=after;
      for(const pos of [...stage.positions].sort((x,y)=>y.before_start-x.before_start)){
        req("inverse."+pair.role+".before_span",forward.slice(pos.before_start,pos.before_start+pos.removed.length)===pos.removed);
        forward=forward.slice(0,pos.before_start)+pos.inserted+forward.slice(pos.before_start+pos.removed.length);
      }
      for(const pos of [...stage.positions].sort((x,y)=>y.after_start-x.after_start)){
        req("inverse."+pair.role+".after_span",reverse.slice(pos.after_start,pos.after_start+pos.inserted.length)===pos.inserted);
        reverse=reverse.slice(0,pos.after_start)+pos.removed+reverse.slice(pos.after_start+pos.inserted.length);
      }
      req("inverse."+pair.role+".forward_reverse",forward===after&&reverse===before);current=after;
    }
    req("inverse."+pair.role+".final",current===last.body);
  }
  req("inverse.actual_census",inv.pairs.length===2&&stages===2&&positions===2&&Object.keys(inv.pool).length===3&&inv.selected_pair_changes_after_first_complete===0);
  const operandMap=JSON.parse(I.documents.map.body);
  req("map.literal_header_args",operandMap.literal_header===d.header&&JSON.stringify(operandMap.ordered_arguments)===JSON.stringify(d.args));
  req("map.complete_result_proof",operandMap.complete_result===d.result&&operandMap.complete_public_proof.replace(/^by\s*/,"")===d.proof&&eq(operandMap.whole_parent_result,p.result));
  req("map.branch_and_output",eq(operandMap.conditional,result[1])&&eq(operandMap.new_output,branch[4])&&eq(operandMap.guard,branch[2])&&eq(operandMap.guard_Y,groups[9]));
  req("map.no_added_inlets",operandMap.new_caller_hypotheses.length===0&&operandMap.original_arity===63&&JSON.stringify(operandMap.audit_arities)==="[63,64,65,66,67]");
  req("history.prepublication_order_preserved",FC.prepublication_proof2_body.includes("growing_balance e (L+2) (i+9) hYPos hY2 hEG he")&&FC.preparation.some(x=>x.old==="growing_balance e (L+2) (i+9) hYPos hY2 hEG he"&&x.selected==="growing_balance e (L+2) (i+9) he hYPos hY2 hEG"));
  const index=JSON.parse(I.documents.author_index.body),review=JSON.parse(I.documents.author_review.body),authChecks=JSON.parse(I.documents.author_checks.body),authIntent=JSON.parse(I.documents.author_intent.body);
  req("author.sole_frozen_index",I.documents.author_index.record.computed_git_blob==="08b37b4397e813baea25f70915a93acb4b4e878d"&&index.publication_file_count_including_index===11&&index.publication_files.length===10);
  req("author.complete_input_join",same(index.complete_input,I.documents.author_input.record)&&same(review.complete_input,I.documents.author_input.record)&&same(authIntent.input,I.documents.author_input.record));
  req("author.saved195_only",authChecks.count===195&&authChecks.failures.length===0&&authChecks.checks.length===195&&authChecks.checks.every(x=>x.pass)&&index.source_comparison.invocations===1&&review.source_comparison.invocations===1);
  req("author.intent_and_result_joins",same(index.source_comparison.checks,I.documents.author_checks.record)&&same(review.source_comparison.checks,I.documents.author_checks.record)&&same(index.source_comparison.intent,I.documents.author_intent.record)&&index.source_comparison.intent_event===13579&&authIntent.prior_dispatches===0);
  req("author.unchanged_selected_pair",same(index.selected.source,get(pins.source).record)&&same(index.selected.audit,get(pins.audit).record)&&same(review.selected.source,get(pins.source).record)&&same(review.selected.audit,get(pins.audit).record));
  for(const row of index.publication_files)req("author.publication."+row.path.split("/").pop(),same(get(row.record.computed_git_blob).record,row.record));
  const parentPeer=JSON.parse(get(A.refs.parent_peer_review).body),parentIndex=JSON.parse(get(A.refs.parent_peer_index).body),leadingPeer=JSON.parse(get(A.refs.leading_peer).body);
  req("parent.closed_exact_source",same(parentPeer.selected.source,get(pins.parent_source).record)&&same(parentIndex.selected.source,get(pins.parent_source).record)&&same(parentPeer.selected.audit,get(pins.parent_audit).record));
  req("parent.closed_source_scope",parentPeer.comparisons.passed===198&&parentPeer.comparisons.failed===0&&parentPeer.native_result===null&&parentPeer.object===null);
  req("leading.closed_exact_pair",same(leadingPeer.selected.source,get(pins.leading_source).record)&&same(leadingPeer.selected.audit,get(pins.leading_audit).record)&&leadingPeer.source_comparisons===27&&leadingPeer.native_result===null);
  req("author.explicit_guard_and_foundation",A.refs.guard===pins.guard&&!!pool[pins.guard]&&A.refs.foundation==="8a865176625283648a8a20dd2411ed77670eb0a2"&&!!pool[A.refs.foundation]);
  req("author.preparation_history_retained",review.history.input_preparation.initial_build.includes("guard")&&review.history.post_first_pair_source_edits===0&&review.history.dispatch.count===1);
  req("author.pending_peer_history_preserved",index.independent_review.owner===437&&index.independent_review.status==="ACTIVE");
  req("native.status_null",A.native_result===null&&A.object===null&&A.observed_axioms===null&&review.native_result===null&&review.object===null);
  req("review.manual_scope",I.manual_topics.length===16&&I.manual_helper_assessments.length===19);
  req("review.forbidden_operations_zero",Object.values(I.operations).every(x=>x===0));
  const failed=checks.filter(x=>!x.pass);
  return{schema:"p196-independent437-qx14-successor-source-checks-v1",status:failed.length?"FAIL_SOURCE_ONLY":"PASS_INDEPENDENT_SOURCE_ONLY_UNCOMPILED",selected:{source:get(pins.source).record,audit:get(pins.audit).record},checks,failed,passed:checks.length-failed.length,manual_topics:16,new_helper_assessments:19,qualification:"Exact new source/interface/inverse review only; no Lean elaboration, native execution, finite search or closed checker replay.",check_count:checks.length};
}