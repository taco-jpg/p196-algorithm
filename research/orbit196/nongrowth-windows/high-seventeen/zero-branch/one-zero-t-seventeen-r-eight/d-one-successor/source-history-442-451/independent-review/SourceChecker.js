function reviewD1SuccessorSource437(I,U){
 const checks=[];
 const req=(name,pass,detail=null)=>checks.push({name,pass:!!pass,...(detail===null?{}:{detail})});
 const identity=body=>U.rawIdentity(U.utf8Encode(body,33554432));
 const same=(a,b)=>a&&b&&a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 for(const [role,w]of Object.entries(I.documents))req("document."+role,same(identity(w.body),w.record));
 const A=JSON.parse(I.documents.author_input.body);
 req("author_input.fixed_identity",I.documents.author_input.record.computed_git_blob==="4f702d132194b000253126347c40fd9e0ba855d5");
 req("author_input.complete78",Object.keys(A.pool).length===78&&A.whole_body_count===78);
 for(const[sha,w]of Object.entries(A.pool))req("author_body."+sha,same(identity(w.body),w.record)&&sha===w.record.computed_git_blob);
 const get=role=>{const w=A.pool[A.roles[role]];if(!w)throw Error("missing selected author role "+role);return w;};
 const pinned={source:"364c4c20eab1ba60784a0eba7a484a54d579c293",audit:"fa7816b507eab644026d7bad3f4701f0383eb7b1",parent_source:"3b66f6b328f31b03122074faaae7acfc1a3255c1",parent_audit:"e049309ff5f7947e76a74c17202dbd24d321e7e8",rt8_source:"51ad0546c570be25a69af9a4914995ed8915cf71",next_t_source:"3a3eedfdeee6ca698b8493a0313cd71fbfda7193",foundation:"8a865176625283648a8a20dd2411ed77670eb0a2"};
 for(const[role,sha]of Object.entries(pinned))req("selected."+role,A.roles[role]===sha&&get(role).record.computed_git_blob===sha);
 req("parser.declaration_pin",I.documents.declaration_parser.record.computed_git_blob==="ffe634677926ac12ccb77c1fbb295388affd187e");
 req("parser.span_pin",I.documents.span_parser.record.computed_git_blob==="432f5219f7ef5286d15bab731573bf3c8a0eb84c");
 req("parser.lexical_pin",I.documents.lexical.record.computed_git_blob==="251952b0ae14fbfcc69f52ffee8d84aa61a7220a");
 const D=Function("return ("+I.documents.declaration_parser.body+")")();
 const span=Function("return ("+I.documents.span_parser.body+")")();
 const X=Function("return ("+I.documents.lexical.body+")")()();
 const compact=s=>X.strip(s).replace(/\s+/g,""),eq=(a,b)=>compact(a)===compact(b);
 const S=get("source").body,Au=get("audit").body,P=get("parent_source").body;
 const d=D(S,A.endpoint),p=D(P,A.parent_endpoint),map=JSON.parse(get("operand_map").body),inv=JSON.parse(get("inverse").body),history=JSON.parse(get("history").body);
 req("original63.literal_header",d.header===p.header&&d.header===map.original_header);
 req("original63.exact_names",d.args.length===63&&JSON.stringify(d.args)===JSON.stringify(p.args));
 const result=X.split(d.result,"∧");
 req("result.whole_parent",result.length===2&&eq(result[0],p.result));
 const branch=X.split(result[1],"→");
 req("branch.exact_four_conditions",branch.length===5&&eq(branch[0],"d (i+7)=17")&&eq(branch[1],"r (i+7)=8")&&eq(branch[3],"d (i+8)=1"));
 req("branch.SAME_guardT",eq(branch[2],"_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7)) (carry s (i+7)+backCarry s (L+4) (i+8)) (carry v (i+7)+backCarry v (L+4) (i+8))"));
 const groups=X.split(branch[4],"∧");
 req("result.thirteen_groups",groups.length===13);
 const expectedGroups=[
 "i+9≤L",
 "u(i+8)=4 ∧ r(i+8)=10 ∧ q(i+8)=0 ∧ s(i+8)=9 ∧ v(i+8)=9",
 "e(i+8)=11 ∧ carry e(i+8)=0 ∧ carry e(i+9)=1 ∧ backCarry e(L+2)(i+8)=1",
 null,
 "carry d(i+9)=0 ∧ carry u(i+9)=0 ∧ carry r(i+9)=1 ∧ carry q(i+9)=0 ∧ carry s(i+9)=0 ∧ carry v(i+9)=0",
 "backCarry d(L+3)(i+9)=1 ∧ backCarry u(L+3)(i+9)=1 ∧ backCarry r(L+3)(i+9)=0 ∧ backCarry q(L+3)(i+9)=0 ∧ backCarry s(L+4)(i+9)=1 ∧ backCarry v(L+4)(i+9)=1",
 "d(i+9)=9 ∧ u(i+9)=9 ∧ r(i+9)=9 ∧ q(i+9)=9 ∧ s(i+9)=9 ∧ v(i+9)=9",
 "e(i+9)=7 ∧ carry e(i+10)=0 ∧ backCarry e(L+2)(i+9)=0",
 "(a(i+9)=4 ∧ carry a(i+10)=0 ∧ backCarry a(L+1)(i+9)=0) ∨ (a(i+9)=13 ∧ carry a(i+10)=1 ∧ backCarry a(L+1)(i+9)=1)",
 "carry d(i+10)=0 ∧ carry u(i+10)=0 ∧ carry r(i+10)=1 ∧ carry q(i+10)=0 ∧ carry s(i+10)=0 ∧ carry v(i+10)=0",
 "backCarry d(L+3)(i+10)=1 ∧ backCarry u(L+3)(i+10)=1 ∧ backCarry r(L+3)(i+10)=0 ∧ backCarry q(L+3)(i+10)=0 ∧ backCarry s(L+4)(i+10)=1 ∧ backCarry v(L+4)(i+10)=1",
 "_root_.Direct196Nongrowth.DoubleLowGuard(s(i+9))(carry s(i+9)+backCarry s(L+4)(i+10))(carry v(i+9)+backCarry v(L+4)(i+10))",
 null
 ];
 expectedGroups.forEach((g,k)=>{if(g!==null)req("result.group."+String(k+1).padStart(2,"0"),eq(groups[k],g));});
 req("result.AX_both_phases",eq(groups[3],"carry a(i+8)=0 ∧ ((a(i+8)=3 ∧ carry a(i+9)=0 ∧ backCarry a(L+1)(i+8)=0) ∨ (a(i+8)=12 ∧ carry a(i+9)=1 ∧ backCarry a(L+1)(i+8)=1))"));
 const mapExpected=[
 "e(i+9)+10*carry a(i+10)=a(i+9)+3+backCarry a(L+1)(i+9)",
 "d(i+9)+10*carry e(i+10)=e(i+9)+2+backCarry e(L+2)(i+9)",
 "u(i+9)+10*(carry d(i+10)+1)=2*d(i+9)+backCarry d(L+3)(i+10)",
 "r(i+9)+10*(carry u(i+10)+1)=2*u(i+9)+backCarry u(L+3)(i+10)",
 "q(i+9)+10*carry r(i+10)=2*r(i+9)+1+backCarry r(L+3)(i+10)",
 "s(i+9)+10*carry q(i+10)=q(i+9)+backCarry q(L+3)(i+9)",
 "v(i+9)+10*(carry s(i+10)+1)=2*s(i+9)+backCarry s(L+4)(i+10)"
 ];
 const maps=X.split(groups[12],"∧");req("result.seven_SAME_equations",maps.length===7);
 mapExpected.forEach((g,k)=>req("result.SAME_map."+k,eq(maps[k],g)));
 const fq=A.parent_module+"."+A.parent_endpoint,start=d.proof.indexOf(fq),stop=d.proof.indexOf("\n  refine",start);
 const parentArgs=X.atoms(d.proof.slice(start+fq.length,stop));
 req("parent.once_exact63",start>=0&&d.proof.indexOf(fq,start+fq.length)<0&&JSON.stringify(parentArgs)===JSON.stringify(p.args));
 req("parent.exact_row_projection",d.proof.includes("(hWhole.2 hDT hRT hGuardT).2.2 hDX"));
 const rta=D(get("rt8_source").body,"three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r_eight_guard_next");
 const nta=D(get("next_t_source").body,"three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_next");
 const beSource=A.pool["be01accbe83174dfacc5bf3f40b4413cc4b4ba1a"];
 const be=D(beSource.body,"three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_no_nine");
 req("projection.RX9_BE01_RT8_chain",eq(X.split(p.result,"∧")[0],be.result)&&eq(X.split(be.result,"∧")[0],rta.result));
 req("projection.RT8_nextT_chain",eq(X.split(rta.result,"∧")[0],nta.result));
 const ntbranch=X.split(X.split(nta.result,"∧")[1],"→"),ntgroups=X.split(ntbranch.slice(1).join(" → "),"∧");
 req("projection.T_current_E_bits",eq(ntgroups[3],"carry e(i+7)=0 ∧ carry e(i+8)=0 ∧ backCarry e(L+2)(i+7)=1 ∧ backCarry e(L+2)(i+8)=1"));
 req("projection.T_current_A_bits",eq(ntgroups[4],"carry a(i+7)=1 ∧ carry a(i+8)=0 ∧ backCarry a(L+1)(i+7)=0"));
 req("projection.literal_EA_inlets",d.proof.includes("hEBits.2.1")&&d.proof.includes("hEBits.2.2.2")&&d.proof.includes("hABits.2.1"));
 req("room.no_strict_Y_in_added_result",!compact(branch[4]).includes("i+9<L"));
 req("room.no_F_Y_call",!/column_constraints f L \(i\+9\)|growing_balance f L \(i\+9\)/.test(d.proof));
 req("room.current_widths",["hAE (i+9) hY1","hED (i+9) hY2","hDU (i+9) hY3","hUR (i+9) hY3","hRQ (i+9) hY3","hQS (i+9) hY3","hSV (i+9) hY4"].every(s=>d.proof.includes(s)));
 req("room.exact_predecessor",d.proof.includes("rw [hAE (i+9) hY1,hYPred]")&&d.proof.includes("rw [hED (i+9) hY2,hYPred]")&&d.proof.includes("rw [hQS (i+9) hY3,hYPred]"));
 for(const copy of map.copied_declarations){
  const donor=A.pool[copy.donor.computed_git_blob];if(!donor)throw Error("missing copied donor");
  req("copy."+copy.name,span(S,copy.name).trim()+"\n"===copy.body&&span(donor.body,copy.name).trim()+"\n"===copy.body);
  req("copy_identity."+copy.name,same(identity(copy.body),copy.record)&&same(donor.record,copy.donor));
 }
 req("copy.exact14",map.copied_declarations.length===14);
 const names=[...S.matchAll(/^private theorem (d1_\w+)/gm)].map(x=>x[1]);
 req("new_helpers.exact18",names.length===18&&JSON.stringify(names)===JSON.stringify(I.manual_helper_assessments.map(x=>x.name)));
 for(const h of I.manual_helper_assessments){
  const hd=D(S,h.name),body=span(S,h.name).trim()+"\n";
  req("helper."+h.name,hd.header===h.header&&hd.result===h.result&&body===h.body&&same(identity(body),h.record));
  req("helper_bound."+h.name,hd.args.filter(x=>!x.startsWith("h")).length===h.nat_value_arguments&&h.nat_value_arguments<=5&&typeof h.assessment==="string");
 }
 req("collapse.E_upper_plus_U_lower",d.proof.includes("hDUpper hULower hDMap")&&d.proof.includes("hEcY.2.2.2.2.2.2.1")&&d.proof.includes("hUcY.2.2.2.2.2.2.2.1"));
 req("collapse.A_upper_plus_E_reflection",d.proof.includes("hAcY.2.2.2.2.2.2.1 hAcY.2.2.2.1 hAMap")&&d.proof.includes("hEUpper")&&d.proof.includes("small_f_next_offset_three (a (i+9)) 7"));
 req("guard.external_role_preserved",A.roles.guard==="a10df83304707039c299ff7737d31a057e5f1749"&&!A.pool[A.roles.guard]);
 req("guard.exact_cached_supplement",I.documents.guard_supplement.record.computed_git_blob===A.roles.guard&&I.guard_supplement_qualification==="REFERENCE_ONLY_AUTHOR_ROLE_RESOLVED_FROM_ALREADY_HELD_COMPLETE_SOURCE");
 const gd=D(I.documents.guard_supplement.body,"double_guard_nine");
 req("guard.literal_nine_interface",eq(gd.result,"DoubleLowGuard 9 s t ↔ s = 2 ∨ (s = 1 ∧ 1 ≤ t)"));
 req("guard.Y_derived_after_ports",d.proof.indexOf("have hGuardY")>d.proof.indexOf("rcases hVYNine")&&d.proof.includes("double_guard_nine 1 1")&&d.proof.includes("Or.inr ⟨rfl,Nat.le_refl 1⟩"));
 req("guard.Y_no_inlet",!d.header.includes("hGuardY")&&!d.header.includes("i+9"));
 const marks=[...Au.matchAll(/^example\b/gm)].map(x=>x.index);
 req("audit.two_examples",marks.length===2);
 const audits=marks.map((at,k)=>{const end=marks[k+1]??Au.indexOf("#print",at);return D(Au.slice(at,end).replace(/^example\b/,"theorem audit"+k),"audit"+k);});
 req("audit.full63_type",audits[0].header===d.header&&eq(audits[0].result,d.result));
 req("audit.full67_type",audits[1].header===d.header&&eq(audits[1].result,result[1]));
 const afq=A.module+"."+A.endpoint;
 for(let k=0;k<2;k++){
  const pr=audits[k].proof,at=pr.indexOf(afq),end=k===0?pr.length:pr.indexOf(").2",at);
  const args=X.atoms(pr.slice(at+afq.length,end));
  req("audit."+k+".all63_operands",at>=0&&pr.indexOf(afq,at+afq.length)<0&&JSON.stringify(args)===JSON.stringify(p.args));
 }
 req("audit.four_returned_arguments",audits[1].proof.includes("intro hDT hRT hGuardT hDX")&&audits[1].proof.endsWith(").2 hDT hRT hGuardT hDX"));
 req("audit.qualified_axioms",Au.trim().endsWith("#print axioms "+afq));
 req("source.sole_parent_import",[...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]).join("|")===A.parent_module);
 req("source.no_admission_shortcut",!/\b(?:sorry|admit|native_decide)\b/.test(S+Au));
 req("source.public_solver_free",!/\b(?:omega|unfold|aesop|simp_all)\b/.test(d.proof));
 req("inverse.counts",inv.pair_count===2&&inv.stage_count===2&&inv.position_count===2&&inv.whole_body_count===3);
 for(const[sha,w]of Object.entries(inv.pool))req("inverse.pool."+sha,same(identity(w.body),w.record)&&sha===w.record.computed_git_blob);
 for(const stage of inv.stages){
  const before=inv.pool[stage.before_record.computed_git_blob].body,after=inv.pool[stage.after_record.computed_git_blob].body,pos=stage.position_utf16;
  req("inverse."+stage.role+".records",same(identity(before),stage.before_record)&&same(identity(after),stage.after_record));
  req("inverse."+stage.role+".forward",before.slice(pos,pos+stage.before_text.length)===stage.before_text&&before.slice(0,pos)+stage.after_text+before.slice(pos+stage.before_text.length)===after);
  req("inverse."+stage.role+".reverse",after.slice(pos,pos+stage.after_text.length)===stage.after_text&&after.slice(0,pos)+stage.before_text+after.slice(pos+stage.after_text.length)===before);
 }
 req("history.firstpair_unchanged",history.source_changes_after_first_complete.length===0);
 const idx=JSON.parse(I.documents.author_index.body),ar=JSON.parse(I.documents.author_review.body),ac=JSON.parse(I.documents.author_checks.body);
 req("author.saved247_only",ac.check_count===247&&ac.pass_count===247&&ac.failed.length===0&&idx.source_comparison.invocations===1&&ar.source_comparison.invocations===1);
 req("author.checks_identity_join",same(idx.source_comparison.checks,I.documents.author_checks.record)&&same(ar.source_comparison.checks,I.documents.author_checks.record));
 const late=JSON.parse(I.documents.late_parent_peer_index.body),lr=JSON.parse(I.documents.late_parent_peer_review.body);
 req("late_parent.unchanged_source",late.selected.source.computed_git_blob===pinned.parent_source&&lr.selected.source.computed_git_blob===pinned.parent_source);
 req("late_parent.unchanged_audit",late.selected.audit.computed_git_blob===pinned.parent_audit&&lr.selected.audit.computed_git_blob===pinned.parent_audit);
 req("late_parent.pending_history_preserved",idx.parent.source_peer==="PENDING_AT_FREEZE");
 req("review.manual_scope",I.manual_topics.length===15&&I.manual_helper_assessments.length===18);
 req("review.no_operations",Object.values(I.operations).every(x=>x===0));
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-independent437-d1-successor-source-checks-v1",status:failed.length?"FAIL_SOURCE_ONLY":"PASS_INDEPENDENT_SOURCE_ONLY_UNCOMPILED",selected:A.selected,checks,failed,passed:checks.length-failed.length,manual_topics:15,new_helper_assessments:18,qualification:"This validates exact source bytes/interfaces and records independent mathematical review; no Lean elaboration, native execution, finite search, author247 or ancestor gate was invoked.",check_count:checks.length};
}
