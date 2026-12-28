function verifyG1FourteenIndependent437(I,U,P,X){
"use strict";
const checks=[];
const check=(id,pass,evidence=null)=>{checks.push({id,pass:pass===true,evidence});};
const norm=s=>s.replace(/\s+/g,"");
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const rec=w=>U.rawIdentity(U.utf8Encode(w.body,33554432));
const eqrec=(a,b)=>["bytes","computed_git_blob","sha256"].every(k=>a[k]===b[k]);
const has=(s,t)=>norm(s).includes(norm(t));
const E=I.expected;
for(const [name,w] of Object.entries(I.author))check("review-input-identity:"+name,eqrec(rec(w),w.record));
for(const [name,w] of Object.entries(I.utilities))check("utility-identity:"+name,eqrec(rec(w),w.record));
const A=JSON.parse(I.author.complete_input.body);
const role=name=>A.pool[A.roles[name]];
check("author-input-pin",I.author.complete_input.record.computed_git_blob==="d8ca7947fff2df38d256e7765ce33954c0e3f19c");
check("whole-body-pool-count",Object.keys(A.pool).length===33&&A.inventory.whole_bodies===33);
for(const [key,w] of Object.entries(A.pool))check("whole-body-identity:"+key,eqrec(rec(w),w.record)&&w.record.computed_git_blob===key);
check("every-role-resolves",Object.values(A.roles).every(k=>Object.prototype.hasOwnProperty.call(A.pool,k)));
check("fixed-source",A.selected.source==="2ff13a4a5c505ac0641c97fd5830b340924cb102"&&A.roles.selected_source===A.selected.source&&eqrec(role("selected_source").record,I.selected.source_record));
check("fixed-audit",A.selected.audit==="5d8f88499a5c5ef935ac1e2934b5f4b50398f128"&&A.roles.selected_audit===A.selected.audit&&eqrec(role("selected_audit").record,I.selected.audit_record));
const s=role("selected_source").body,a=role("selected_audit").body;
const parent=role("global_parent").body;
const sd=P(s,E.endpoint),pd=P(parent,E.parent_endpoint);
check("original-eight-argument-names",same(sd.args,E.original_arguments)&&sd.args.length===8);
check("literal-original-header",norm(sd.header)===norm(pd.header));
const result=X.split(sd.result,"∧");
check("two-top-level-conjuncts",result.length===2);
check("whole-parent-result-retained",result.length===2&&norm(X.strip(result[0]))===norm(X.strip(pd.result)));
check("universal-same-witness-consequent",result.length===2&&norm(result[1])===norm(E.consequent));
check("original-parent-call-once",(sd.proof.match(/\bglobal_not_nine_earlier_history\b/g)||[]).length===1&&has(sd.proof,"global_not_nine_earlier_history t ell W d e g hCommon hK3"));
check("old-result-first-conjunct",has(sd.proof,"refine ⟨hOld,?_⟩"));
check("namespace-not-import-prefix",has(s,"namespace "+E.namespace)&&!has(s,"namespace "+E.module));
check("sole-public-endpoint",(s.match(/^theorem\s+/gm)||[]).length===1);
check("selected-import",s.startsWith("import P196.Direct196Nongrowth.K3NotNineEarlierHistoryResidual\n"));
const code=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
check("no-proof-hole-or-added-axiom",!/\b(sorry|admit|axiom|native_decide|sorryAx)\b/.test(code));
for(const [id,snippet] of E.source_calls)check("public-source-join:"+id,has(sd.proof,snippet));
check("same-witness-admissibility",has(sd.proof,"NormalizationBridge.canonical_admissible (orbit 196 (t-6)) p L hp"));
check("finite-only-actual-map",has(sd.proof,"have hActualMap : ∀ i, i<L → nextColumns A N i=u i"));
check("width-next-output-equality-retained",has(sd.proof,"⟨hNL,hSame⟩")&&has(sd.proof,"(nextWidth A N) L hb hpStep"));
check("small-index-room-derived",has(sd.proof,"have hN : 4≤N := by omega")&&has(sd.proof,"have ht : 110≤t := hCommon.1"));
const helpers=[...s.matchAll(/^private theorem\s+(\w+)/gm)].map(x=>x[1]);
check("eleven-private-declarations",same(helpers,E.private_names));
for(const x of I.manual_review.private_declarations){
 const d=P(s,x.name);
 check("manual-declaration-bound:"+x.name,norm(d.declaration)===norm(x.literal_declaration)&&x.status==="PASS_MANUAL_SOURCE_INTAKE");
}
for(let i=0;i<E.scalar_names.length;i++){
 const d=P(s,E.scalar_names[i]),m=/^\(([^:]+):\s*Nat\)/.exec(d.header);
 check("small-scalar-arity:"+E.scalar_names[i],!!m&&m[1].trim().split(/\s+/).length===E.scalar_Nat_counts[i]);
}
const low=P(s,"low_window"),back=P(s,"reflected_window"),grow=P(s,"growing_balance");
check("ordinary-window-same-row",has(low.proof,"(output_bounded q i) (column_equation q i)"));
check("reflected-window-exact-index",has(back.proof,"(output_bounded q (L-1-i))")&&has(back.proof,"(back_column_equation q L i ha.2.2.2.1 hi)"));
check("growing-balance-previous-back",has(grow.result,"backCarry q L (i - 1)")&&has(grow.proof,"next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow")&&has(grow.proof,"L - i + 1 = L - (i - 1)"));
const assembly=P(s,"output_one_nine_seven_fourth_large");
check("lower-assembly-seven-inputs",same(assembly.args,["a","N","ha","hN","h0","h1","h2"]));
check("lower-room-is-four",has(assembly.header,"(hN : 4≤N)")&&norm(assembly.result)===norm("9≤nextColumns a N 3"));
for(const [id,snippet] of E.assembly_calls)check("lower-assembly-join:"+id,has(assembly.proof,snippet));
check("A1-both-branches-kept",has(assembly.proof,"rcases hSecond with ⟨hA1,hLow2,hBack1⟩ | ⟨hA1,hLow2,hBack1⟩"));
check("A1-eight-branch-killed-with-low-inlet",has(assembly.proof,"scalar_seven_after_eight_false (a 2) (carry a 3) (backCarry a N 2) hLowTwo hTwo"));
check("A1-seventeen-keeps-low-back-outputs",has(assembly.proof,"obtain ⟨hA2,hLow3,hBack2⟩"));
check("N-four-terminal-case-not-excluded",!/\b4<N\b/.test(norm(assembly.header)));
check("Remaining-exact-list",has(role("outer_residual").body,E.remaining_definition));
check("only-fourteen-removed",norm(P(s,"scalar_remove_fourteen").result)===norm("z∈[0,2,3,9,11]")&&has(P(s,"scalar_remove_fourteen").header,"(hNo : z≠14)"));
const indexedAudit=a.replace(/^example\b/gm,(()=>{let i=0;return()=> "theorem review_audit_"+i++;})());
const ad0=P(indexedAudit,"review_audit_0"),ad1=P(indexedAudit,"review_audit_1");
check("exactly-two-audit-examples",(a.match(/^example\b/gm)||[]).length===2);
check("full-eight-audit-header",norm(ad0.header)===norm(sd.header));
check("full-eight-audit-result",norm(ad0.result)===norm(sd.result));
check("full-eight-audit-direct-call",norm(ad0.proof)===norm(E.endpoint+" "+E.original_arguments.join(" ")));
check("full-fifteen-audit-binders",same(ad1.args,E.original_arguments.concat(E.consequent_arguments))&&ad1.args.length===15);
check("full-fifteen-audit-conclusion",norm(ad1.result)===norm("columnSum g W 1∈[0,2,3,9,11]"));
check("full-fifteen-audit-projection",norm(ad1.proof)===norm("("+E.endpoint+" "+E.original_arguments.join(" ")+").2 "+E.consequent_arguments.join(" ")));
check("full-imported-audit-module",a.startsWith("import "+E.module+"\n"));
check("both-axiom-queries-retained",[s,a].every(b=>b.includes("#print axioms "+E.endpoint)));
const M=JSON.parse(role("operand_map").body),F=JSON.parse(role("first_complete").body);
check("operand-map-full-endpoint",M.endpoint===E.namespace+"."+E.endpoint&&M.public_arguments===8);
check("operand-map-audits",same(M.audit_examples.map(x=>x.binders),[8,15])&&same(M.audit_examples[1].consequent,E.consequent_arguments));
check("first-complete-source-whole",F.source.body===s&&eqrec(F.source,role("selected_source").record));
check("first-complete-audit-whole",F.audit.body===a&&eqrec(F.audit,role("selected_audit").record));
for(const d of M.dependency_headers)check("direct-supplier-header:"+d.name,eqrec(role(d.role).record,d.source)&&role(d.role).body.includes(d.literal_header));
check("upper-supplier-twelve-operands",same(M.calls.find(x=>x.supplier==="fourteen_fourth_small").arguments,["u","L","hu","by omega","hcU","hcT","hcR","hQEleven","hU1","hU2","hUHigh","hTHigh"]));
check("canonical-transport-seven-operands",same(M.calls.find(x=>x.supplier==="DecimalPrefixObstruction.canonical_columns_agree").arguments,["step (orbit 196 (t-7))","b","p","nextWidth A N","L","hb","hpStep"]));
const inv=JSON.parse(role("construction").body);
check("creation-two-pairs-stages-spans",inv.pairs.length===2&&inv.counts.pairs===2&&inv.counts.stages===2&&inv.counts.positions===2&&inv.counts.complete_bodies===3);
for(const [k,w] of Object.entries(inv.pool))check("creation-body:"+k,eqrec(rec(w),w.record)&&w.record.computed_git_blob===k);
for(const pair of inv.pairs){
 const st=pair.stages[0],span=st.spans[0],before=inv.pool[pair.before].body,after=inv.pool[pair.after].body;
 check("creation-span-shape:"+pair.id,pair.stages.length===1&&st.spans.length===1&&st.before===pair.before&&st.after===pair.after&&typeof pair.before==="string"&&typeof pair.after==="string");
 check("creation-forward:"+pair.id,before.slice(0,span.position)+span.insert+before.slice(span.position+span.remove.length)===after&&before.slice(span.position,span.position+span.remove.length)===span.remove);
 check("creation-reverse:"+pair.id,after.slice(0,span.position)+span.remove+after.slice(span.position+span.insert.length)===before&&after.slice(span.position,span.position+span.insert.length)===span.insert);
 check("creation-absence:"+pair.id,pair.before_exists===false&&pair.after_exists===true&&before===""&&pair.inverse.restore_complete_before_body===true&&pair.inverse.restore_absence===true);
 check("creation-selected-pair:"+pair.id,pair.after===(pair.id==="source"?A.selected.source:A.selected.audit));
}
const ai=JSON.parse(I.author.index.body),ar=JSON.parse(I.author.review.body),h=JSON.parse(I.author.execution_history.body);
for(const [r,w] of [["source",role("selected_source")],["audit",role("selected_audit")],["complete_input",I.author.complete_input],["author_review",I.author.review],["complete_comparison_history",I.author.execution_history]]){
 const row=ai.files.find(x=>x.role===r);
 check("final-author-index:"+r,!!row&&eqrec(row,w.record)&&row.whole_readback===true);
}
const first=JSON.parse(I.author.first_checks.body),focus=JSON.parse(I.author.focused_checks.body),ci=JSON.parse(I.author.checker_inverse.body);
check("author-first-failure-retained",first.check_count===239&&first.failed.length===1&&first.failed[0].id==="full-eight-audit"&&h.first.pass===238&&h.first.dispatches===1);
check("author-focused-nine-reused",focus.check_count===9&&focus.failed.length===0&&same(focus.closed_original_predicates,["full-eight-audit"])&&h.focused.dispatches===1);
check("author-no-whole-replay",h.correction.corrected_main_invocations===0&&h.focused.whole_replays===0&&h.source_audit_changes===0&&ci.corrected_main_invocations===0);
check("author-effective-original-239",h.effective_original_observations===239);
check("author-history-pins",eqrec(h.first.result,I.author.first_checks.record)&&eqrec(h.focused.result,I.author.focused_checks.record)&&eqrec(h.correction.inverse,I.author.checker_inverse.record));
check("author-source-only-dependencies-retained",ar.dependencies.parent075691.includes("SOURCE_ONLY")&&ar.dependencies.unheld_legacy_import.includes("unheld"));
check("review-source-only",I.qualification.native_status==="UNCOMPILED_UNRUN");
check("unheld-transitive-import-qualified",I.qualification.unheld_transitive_import.module==="IncomingPredecessorPrefix"&&I.qualification.unheld_transitive_import.body_held===false);
check("earlier-manual-contribution-disclosed",I.disclosure.reviewer===437&&I.disclosure.source_author===433&&I.disclosure.prior_contribution.includes("preliminary scalar"));
check("historical-pending-comment-retained",s.includes("The predecessor lower bound is under current duplicate/ownership review.")&&I.qualification.old_pending_comment.selected_source_edits===0);
check("manual-topic-count-and-status",I.manual_review.topics.length===14&&I.manual_review.topics.every(x=>x.status==="PASS_MANUAL_SOURCE_INTAKE"&&typeof x.finding==="string"));
check("private-declaration-manual-count",I.manual_review.private_declarations.length===11);
check("no-prior-new-comparison",I.actions.new_independent_comparison_entries_before_freeze===0);
check("no-prohibited-replay-or-execution",["author_gate_replays","ancestor_gate_replays","lean","native","finite_search","original_payload_requests","decoder_calls","git_ref_mutations"].every(k=>I.actions[k]===0));
const failed=checks.filter(x=>!x.pass);
return{
 schema:"p196-root179-437-k3-fourteen-independent-source-checks-v1",
 status:failed.length?"FAIL_SOURCE_COMPARISON":"PASS_INDEPENDENT_SOURCE_ONLY_NATIVE_PENDING",
 source:role("selected_source").record,audit:role("selected_audit").record,
 checks,failed,manual_topics:I.manual_review.topics.length,
 manual_private_declarations:I.manual_review.private_declarations.length,
 qualification:"Static identity/interface/inverse observations and separately recorded complete manual source review; no Lean/native or ancestor/author gate invocation. Transitive unheld import remains qualified.",
 check_count:checks.length
};
}
