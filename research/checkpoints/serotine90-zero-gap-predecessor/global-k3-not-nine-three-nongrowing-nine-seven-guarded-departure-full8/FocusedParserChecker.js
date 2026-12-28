function checkG1NineSevenLetResultCorrection437(F,U) {
  "use strict";
  const checks=[],c=(name,pass)=>checks.push({name,pass:pass===true});
  const identity=b=>U.rawIdentity(U.utf8Encode(b,33554432));
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const norm=s=>s.replace(/\s+/g,"");
  const start=Date.now();let error=null;
  try {
    c("exact original complete input",equal(identity(F.original_input.body),F.original_input.record));
    c("exact complete correction body",equal(identity(F.correction.body),F.correction.record));
    const C=JSON.parse(F.correction.body),I=JSON.parse(F.original_input.body);
    const get=role=>I.pool[I.roles[role]];
    const S=get("source"),A=get("audit"),M=JSON.parse(get("operand_map").body),L=JSON.parse(get("manual_ledger").body);
    c("selected source and audit unchanged",equal(S.record,C.unchanged_source)&&equal(A.record,C.unchanged_audit));
    c("original126 result preserved",C.first_counts.total===126&&C.first_counts.pass===115&&C.first_counts.fail===11&&C.first_result.record.computed_git_blob==="6bb798fe80021f23b11ee55e104ad33d8497be40");
    c("complete old and new parsers authentic",equal(identity(C.complete_old_parser.body),C.complete_old_parser.record)&&equal(identity(C.complete_new_parser.body),C.complete_new_parser.record));
    const sp=C.parser_span;
    c("one exact parser delimiter span",C.complete_old_parser.body.slice(sp.at,sp.at+sp.before.length)===sp.before&&C.complete_old_parser.body.slice(0,sp.at)+sp.after+C.complete_old_parser.body.slice(sp.at+sp.before.length)===C.complete_new_parser.body);
    const cp=C.checker_span;
    c("one exact uninvoked main parser line",C.complete_original_checker.body.slice(cp.at,cp.at+cp.before.length)===cp.before&&C.complete_original_checker.body.slice(0,cp.at)+cp.after+C.complete_original_checker.body.slice(cp.at+cp.before.length)===C.complete_corrected_main_uninvoked.body);
    c("corrected whole main remains uninvoked",C.corrected_main_invocation_count===0&&C.whole_rerun_authorized===false);
    const oldP=Function(C.complete_old_parser.body+";return parseDH16Declaration;")();
    const P=Function(C.complete_new_parser.body+";return parseDH16Declaration;")();
    const pub=P(S.body,I.endpoint),parent=P(get("original_parent").body,"global_not_nine_earlier_history");
    const oldPub=oldP(S.body,I.endpoint);
    const priv=[...S.body.matchAll(/^private theorem\s+(\w+)/gm)].map(m=>m[1]);
    c("all36 private parse records unchanged",priv.length===36&&priv.every(n=>equal(P(S.body,n),oldP(S.body,n))));
    c("parent parse record unchanged",equal(parent,oldP(get("original_parent").body,"global_not_nine_earlier_history")));
    c("public whole declaration and header unchanged",pub.declaration===oldPub.declaration&&pub.header===oldPub.header);
    c("public proof starts at actual by",pub.proof.startsWith("by\n  have hOld := global_not_nine_earlier_history"));
    c("full returned let type retained",pub.result.includes("let u := columnSum p L")&&pub.result.includes("let V := nextColumns E ell"));
    const args=["t","ell","W","d","e","g","hCommon","hK3"],newNames=L.new_helper_assessments.map(x=>x.name);
    let ai=0;const named=A.body.replace(/^example\b/gm,()=>"theorem audit_"+ai++);
    const a0=P(named,"audit_0"),a1=P(named,"audit_1");
    c("both audit declarations preserved",a0.declaration===oldP(named,"audit_0").declaration&&a1.declaration===oldP(named,"audit_1").declaration);
    c("literal original8 caller",equal(pub.args,args)&&pub.header===parent.header);
    c("whole original parent first conjunct",norm(pub.result).startsWith(norm("("+parent.result+") ∧")));
    c("one original parent application",(pub.proof.match(/\bglobal_not_nine_earlier_history\b/g)||[]).length===1&&pub.proof.includes("global_not_nine_earlier_history t ell W d e g hCommon hK3"));
    c("exact two complete imported audits",ai===2);
    c("full8 audit header",equal(a0.args,args)&&a0.header===parent.header);
    c("full8 audit result",norm(a0.result)===norm(pub.result));
    c("full8 imported application",norm(a0.proof)===norm("by exact "+I.namespace+"."+I.endpoint+" t ell W d e g hCommon hK3"));
    c("full17 audit binders",equal(a1.args,args.concat(["p","L","hHistory","hEleven","hcU","hcT","hcR","hGNine","hUSeven"])));
    c("full17 complete payload",norm(a1.result)===norm(M.complete_payload));
    c("full17 complete application",norm(a1.proof)===norm("by exact ("+I.namespace+"."+I.endpoint+" t ell W d e g hCommon hK3).2 p L hHistory hEleven hcU hcT hcR hGNine hUSeven"));
    c("j2 exact actual application",pub.proof.includes("first_guarded_departure G E V W 2 hG hE hV hGG hENG hGE hEV"));
    c("existing higher-E witness retained",pub.proof.includes("hp.earlier_high 0 (by decide)"));
    c("new bodies introduce no induction",newNames.every(n=>!/\binduction\b/.test(P(S.body,n).proof))&&!/\binduction\b/.test(pub.proof));
    c("no unchecked proof placeholders",[pub,...[...S.body.matchAll(/^private theorem\s+(\w+)/gm)].map(m=>P(S.body,m[1]))].every(d=>!/\b(sorry|admit|axiom|unsafe)\b/.test(d.proof)));
    c("exact t-7 canonical predecessor",pub.proof.includes("numeric196_width_bounds (t-7)")&&pub.proof.includes("show t-7+1=t-6 by omega")&&pub.result.includes("Canonical (orbit 196 (t-7)) a N"));
    c("correct actual width orientation",pub.proof.includes("have hWidthGrow : L=N+1")&&pub.proof.includes("using hNL.symm"));
    c("SAME active-range input map",pub.proof.includes("hRep k (by omega)).symm.trans (hSame k (by omega)")&&pub.result.includes("k<L → nextColumns (columnSum a N) N k=u k"));
    c("ordinary column2 tuple",equal(M.support.ordinary_at2,[0,1,0])&&pub.result.includes("carry u 2=0 ∧ carry (T u L) 2=1 ∧ carry (R u L) 2=0"));
    c("reflected column2 tuple",equal(M.support.reflected_at2,[0,1,1])&&pub.result.includes("carry u (L-2)=0 ∧ carry (T u L) (L-2)=1"));
    c("physical third-column supplier",pub.proof.includes("third_column_data u L hu (by omega) hcU hcT hcR hQEleven"));
    c("current T ordinary inlet1 retained",pub.proof.includes("(T u L 2+1)%10+")&&P(S.body,"scalar_middle_lower").header.includes("r=(y+1)%10+(y+k)%10"));
    c("U2 values explicit",equal(M.third.u_values,[7,8,9])&&pub.result.includes("(u 2=7 ∨ u 2=8 ∨ u 2=9)"));
    c("immediate branch separate from q>=3",pub.proof.includes("by_cases hGTwo : G 2=9")&&pub.proof.includes("refine Or.inl ⟨hGTwo,?_⟩"));
    c("original E nongrowth and width",pub.proof.includes("run.literal_carries t ell 3 d e")&&pub.proof.includes("have hWidthE := hFull.previous.original.entry.incoming_width"));
    c("guard exact next reflected index",pub.proof.includes("ell-1-k=ell-(k+1)")&&pub.proof.includes("backCarry E (W+1) (k+1)"));
    c("all-column source profile only",pub.proof.includes("hp.three (by rfl)")&&!pub.header.includes("Guard")&&!pub.header.includes("Room"));
    c("uniform half-width result",pub.result.includes("2<q ∧ 2*q+1≤L ∧ G q≠9"));
    c("later reflected-one G18 retained",pub.result.includes("G q=15 ∨ G q=16 ∨ G q=18"));
    c("canonical A both matched phases retained",pub.result.includes("columnSum a N 1=6+9*backCarry")&&pub.result.includes("columnSum a N 2=(u 2-6)+9*backCarry"));
    const names=checks.map(x=>x.name);
    c("all eleven original false negatives covered",C.failed_observations.length===11&&C.failed_observations.every(x=>names.includes(x.name)));
    c("native and source counts unchanged",C.native_count===0&&I.actions.native===0&&I.actions.ancestor_replay===0);
  } catch(e) {error=String(e&&e.stack||e);}
  return {schema:"P196_G1_NINE_SEVEN_FOCUSED_PARSER_COMPARISON_437_V1",
    status:error?"ERROR":checks.some(x=>!x.pass)?"FAIL_SOURCE_COMPARISON":"PASS_FOCUSED_SOURCE_ONLY",
    error,checks,check_count:checks.length,failed_count:checks.filter(x=>!x.pass).length,
    local_clock:{start_ms:start,end_ms:Date.now(),qualification:"JavaScript source-data correction only"},
    corrected_whole_invocations:0,native_invocations:0};
}
