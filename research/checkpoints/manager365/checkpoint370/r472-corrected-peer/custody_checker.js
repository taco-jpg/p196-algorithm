return function(inputs){
  const H=Function(inputs.HASH)(), id=H.ident, J=JSON.parse;
  const manifest=J(inputs.INPUTS), checks=[];
  function check(name,pass,detail){checks.push({id:name,pass:pass===true,...(detail===undefined?{}:{detail})});}
  function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function compact(s){return s.replace(/\s+/g," ").trim();}
  function once(s,x){return s.split(x).length-1;}
  for(const row of manifest.inputs){
    check("input."+row.role+".whole_identity",eq(id(inputs[row.role]),row.identity));
  }
  const C=J(inputs.AUTHOR_COMPLETE),R=J(inputs.AUTHOR_RECEIPT);
  const M=Object.fromEntries(C.members.map(m=>[m.role,m]));
  check("author.complete_receipt",eq(id(inputs.AUTHOR_COMPLETE),R.complete));
  check("author.member_count",C.member_count===17&&C.members.length===17&&R.members.length===17);
  check("author.unique_roles",Object.keys(M).length===17);
  for(const m of C.members){
    check("author.member."+m.role+".whole_identity",eq(id(m.body),m.identity));
    const receipt=R.members.find(r=>r.role===m.role);
    check("author.member."+m.role+".receipt_join",!!receipt&&eq(receipt.identity,m.identity)&&receipt.path===m.path);
  }
  const A=J(M.API.body),S=J(M.SUPPLY.body),G=J(M.ARGUMENT.body),D=J(M.DEPENDENCIES.body);
  const AR=J(M.REPORT.body),AP=J(M.REPRODUCTION.body),DEC=J(M.DECISION.body),HIST=J(M.HISTORY.body);
  const CR=J(inputs.CORE_REPORT),CP=J(inputs.CORE_REPRO),REPLAY=J(inputs.AUTHOR_REPLAY),F=J(inputs.EXPECTED_FIELDS);
  const names=["source","public","full","API","inverse"],roles=["SOURCE","PUBLIC","FULL","API","INVERSE"];
  names.forEach((n,k)=>{
    check("selection."+n+".complete_receipt",eq(C.selection[n],M[roles[k]].identity)&&eq(R.selection[n],M[roles[k]].identity));
    check("selection."+n+".decision",eq(DEC.selection[n],M[roles[k]].identity));
  });
  check("core396.saved_report",eq(CP.report,id(inputs.CORE_REPORT))&&eq(CP.reproduced,id(inputs.CORE_REPORT))&&CP.byte_exact===true);
  check("core396.scope",CR.counts.checks===396&&CR.counts.passed===396&&CR.counts.failed===0&&CR.failures.length===0);
  check("core396.complete_inventory",CR.counts.fresh_declarations===9&&CR.counts.changed_declarations===2&&CR.counts.fresh_actual_interfaces===40&&CR.counts.inherited_full_contracts===392);
  check("core396.definition_branch_inventory",CR.counts.low_fields===27&&CR.counts.high_fields===40&&CR.counts.math_topics===18);
  check("core396.audit_inventory",eq(CR.counts.public,[4,72,2])&&eq(CR.counts.full,[639,7373,366]));
  check("author323.report",AR.counts.checks===323&&AR.counts.passed===323&&AR.counts.failed===0&&AR.failures.length===0);
  check("author323.saved_reproduction",eq(AP.report,M.REPORT.identity)&&eq(AP.reproduced,M.REPORT.identity)&&AP.report_bytes_equal===true);
  check("author323.independent_reproduction",eq(REPLAY.published_report,M.REPORT.identity)&&eq(REPLAY.reproduced,M.REPORT.identity)&&REPLAY.byte_exact===true);
  check("author323.independent_checker_inputs",eq(REPLAY.checker,M.CHECKER.identity)&&eq(REPLAY.inputs,M.INPUTS.identity));
  check("author323.counts",eq(REPLAY.counts,AR.counts)&&eq(R.counts,AR.counts));
  check("author323.complete_verification",eq(C.checker_verification.report,M.REPORT.identity)&&eq(C.checker_verification.checker,M.CHECKER.identity)&&eq(C.checker_verification.inputs,M.INPUTS.identity));
  const decl=n=>A.declarations.find(d=>d.name===n);
  const leaf=decl("EighteenPriorEightOneTauZeroQOneAt"),point=decl("actual_prior_eight_one_tau_zero_q_one"),
        data=decl("SeventeenHighEighteenPriorEightOneTauZeroQOneData"),endpoint=decl("seventeen_high_eighteen_prior_eight_one_tau_zero_q_one");
  check("metadata.source_identities",eq(S.source,M.SOURCE.identity)&&eq(G.source,M.SOURCE.identity)&&eq(A.source,M.SOURCE.identity));
  for(const k of ["header","binders","type","body"]){
    check("supply.original17."+k,eq(S.original17[k],endpoint[k]));
  }
  check("supply.original17.arity",S.original17.arity===17&&endpoint.arity===17&&S.original17.unchanged_complete_declaration===true);
  check("supply.leaf.complete_body",S.predicate.header===leaf.header&&S.predicate.body===leaf.body);
  check("supply.quantified.complete_body",S.quantified_endpoint.header===data.header&&S.quantified_endpoint.body===data.body);
  check("supply.pointwise.complete_type",S.pointwise.header===point.header&&eq(S.pointwise.binders,point.binders)&&S.pointwise.type===point.type&&S.pointwise.old_result_first===true);
  check("supply.low27.exact_fields",S.normal_branch.outer_conjuncts===27&&compact(S.normal_branch.fields)===compact(F.low_fields.join(" ∧ ")));
  check("supply.high40.exact_fields",S.exceptional_branch.outer_conjuncts===40&&compact(S.exceptional_branch.fields)===compact(F.high_fields.join(" ∧ ")));
  check("argument.low_fields",G.normal_fields===S.normal_branch.fields);
  check("argument.high_fields",G.exceptional_fields===S.exceptional_branch.fields);
  const exceptionalStart=point.body.indexOf("  · rcases exceptional with");
  check("argument.exceptional_proof",exceptionalStart>=0&&G.exceptional_proof===point.body.slice(exceptionalStart));
  check("metadata.retains_two_branch_scope",S.scope.substantive_specification_correction===true&&S.scope.new_original17_caller_premise===false&&S.scope.new_transport===false&&S.scope.no_phase_cast===true);
  check("metadata.old_rejection_not_cleared",G.remaining.includes("No original A3-only claim is closed")&&S.scope.old_unconditional_A3_claim==="SUPERSEDED_WITH_REVIEW_OBJECTION_RETAINED");
  check("metadata.original_history_preserved",S.scope.whole_R471_first===true&&S.scope.original17_binders_literal===true&&S.scope.original_rows_count_exit_guards_unchanged===true);
  const FIX=J(M.CHECKER_CORRECTION.body),FIRST=J(M.FIRST_REPORT.body);
  check("observer.original322_failure",FIRST.counts.checks===323&&FIRST.counts.passed===322&&FIRST.failures.length===1&&FIRST.failures[0].id==="argument.exceptional_proof");
  check("observer.checker_identities",eq(FIX.original_checker,M.ORIGINAL_CHECKER.identity)&&eq(FIX.selected_checker,M.CHECKER.identity)&&eq(FIX.original_report,M.FIRST_REPORT.identity));
  check("observer.unique_forward",once(M.ORIGINAL_CHECKER.body,FIX.operation.before)===1&&M.ORIGINAL_CHECKER.body.replace(FIX.operation.before,FIX.operation.after)===M.CHECKER.body);
  check("observer.unique_inverse",once(M.CHECKER.body,FIX.inverse.before)===1&&M.CHECKER.body.replace(FIX.inverse.before,FIX.inverse.after)===M.ORIGINAL_CHECKER.body);
  check("observer.no_candidate_change",FIX.classification==="CHECKER_ONLY_FORMATTING_CORRECTION"&&Array.isArray(FIX.candidate_source_changes)&&FIX.candidate_source_changes.length===0&&Array.isArray(FIX.candidate_audit_changes)&&FIX.candidate_audit_changes.length===0);
  const PD=J(inputs.PARENT_DECISION),PR=J(inputs.PARENT_RECEIPT),RD=J(inputs.REJECT_DECISION),RR=J(inputs.REJECT_RECEIPT);
  check("parent.exact_additive_decision",eq(id(inputs.PARENT_DECISION),D.later_R471_peer.decision));
  check("parent.exact_additive_receipt",eq(id(inputs.PARENT_RECEIPT),D.later_R471_peer.receipt)&&eq(PR.complete,D.later_R471_peer.complete));
  check("parent.literal_scope",typeof D.later_R471_peer.scope==="string"&&typeof PR.scope==="string"&&D.later_R471_peer.scope===PR.scope);
  check("parent.construction_pending_preserved",D.later_R471_peer.disposition.includes("construction-time pending"));
  check("rejection.exact_decision",eq(id(inputs.REJECT_DECISION),C.external_immutable_evidence.changes_requested_peer.decision)&&eq(id(inputs.REJECT_DECISION),D.original_changes_requested_peer.decision));
  check("rejection.exact_receipt",eq(id(inputs.REJECT_RECEIPT),C.external_immutable_evidence.changes_requested_peer.receipt)&&eq(RR.complete,C.external_immutable_evidence.changes_requested_peer.complete));
  check("rejection.finding_retained",C.external_immutable_evidence.finding.git_blob==="96ecdaa565d46910629130c0d388d006e91d99e1"&&D.finding.git_blob==="96ecdaa565d46910629130c0d388d006e91d99e1");
  check("history.original_rejected_source",JSON.stringify(HIST.original_R472).includes("a3f0130e00e3d0aeffdbcf3ad8490f9722b398ec")&&JSON.stringify(HIST.changes_requested_peer).includes("38f6c84c3a94d732fda815d7be5460bc7de90349"));
  check("history.dependent_R473_separate",JSON.stringify(HIST.original_R473).includes("479b952b41d6e46c1c63f1c2b43105fb5450f1bd")&&JSON.stringify(HIST.adapted_R473).includes("0cecf99a2673ce4ade5fc01fc4004e7478c2cf64"));
  const noExec=o=>["lean","native","host","provider","ref"].every(k=>Object.prototype.hasOwnProperty.call(o.execution,k)&&o.execution[k]===0);
  check("execution.explicit_zero",noExec(C)&&noExec(R)&&noExec(CR)&&noExec(REPLAY)&&noExec(AR));
  const failures=checks.filter(x=>!x.pass);
  return {schema:"R472_CORRECTED_FINAL_CUSTODY_REPORT_V1",
    status:failures.length?"FINDINGS_OPEN":"PASS_CORRECTED_CUSTODY_SOURCE_API_ONLY_UNCOMPILED",
    counts:{checks:checks.length,passed:checks.length-failures.length,failed:failures.length,author_members:C.members.length,inputs:manifest.inputs.length,source_api_comparisons:396,author_report:323,math_topics:18},
    checks,failures,
    scope:"This final custody overlay binds the completed corrected396 source/API review and independently reproduced323 focused author report. It does not reprove inherited ancestry. The old A3-only source stays rejected; only the selected two-branch definition is reviewed.",
    execution:{lean:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
};