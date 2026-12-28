function verifyFullPhaseAttachment(files,H) {
  const records=[];const check=(name,pass)=>records.push({name,pass:!!pass});
  const parse=n=>JSON.parse(files[n]);
  const I=parse("PUBLIC_INTERFACES.json"),P=parse("PARENT_CONCLUSION_PRESERVATION.json"),W=parse("SAME_WITNESS_APPLICATIONS.json"),S=parse("SOURCE_SCOPE.json"),D=parse("CURRENT_DEPENDENCY_RESOLUTION.json");
  function declaration(s,name){
    const start=s.indexOf("theorem "+name+"\n");if(start<0)return null;
    const stop=s.indexOf(" := by",start);if(stop<0)return null;
    let depth=0,colon=-1;for(let i=start;i<stop;i++){const c=s[i];if(c==="("||c==="{"||c==="[")depth++;else if(c===")"||c==="}"||c==="]")depth--;else if(c===":"&&depth===0){colon=i;break;}}
    if(colon<0)return null;const end=s.indexOf("\n#print axioms",stop);
    return {header:s.slice(start,colon+1),type:s.slice(colon+1,stop),statement:s.slice(start,stop),body:s.slice(stop,end<0?s.length:end)};
  }
  const names={generic:["OneTenEightSeventeenFullPhase.lean","same_complete_two_phase_first_exit"],generic_audit:["OneTenEightSeventeenFullPhaseAudit.lean","literal_same_complete_two_phase_first_exit"],actual:["SeventeenOneU26OneVariablePhaseExit.lean","same_u26_one_variable_phase_first_exit"],actual_audit:["SeventeenOneU26OneVariablePhaseExitAudit.lean","literal_same_u26_one_variable_phase_first_exit"]};
  const decl={};for(const[k,[file,name]]of Object.entries(names)){decl[k]=declaration(files[file],name);check("declaration:"+k,decl[k]!==null);check("one public theorem:"+k,(files[file].match(/^theorem /gm)||[]).length===1);check("no forbidden proof term:"+k,!/\b(?:sorry|admit|axiom|unsafe)\b/.test(files[file]));check("audit/print query:"+k,files[file].includes("#print axioms "+name));}
  for(const[k,meta]of [["generic",I.generic],["actual",I.actual]]){
    check(k+" complete source header",decl[k].header===meta.complete_header);
    check(k+" complete source type",decl[k].type===meta.complete_source_type);
    check(k+" complete source statement",decl[k].statement===meta.complete_source_statement);
    check(k+" complete literal header",decl[k+"_audit"].header===meta.complete_literal_header);
    check(k+" complete literal type",decl[k+"_audit"].type===meta.complete_literal_type);
    check(k+" complete literal statement",decl[k+"_audit"].statement===meta.complete_literal_statement);
    check(k+" literal predicates expanded",!/\b(?:NineBoundary|AncestorPhase|FutureBoundary|TripleNine|PhaseSwap|Matched|LowerMismatch|UpperMismatch)\b/.test(decl[k+"_audit"].statement));
    check(k+" literal direct full application",decl[k+"_audit"].body.includes(meta.argument_names.join(" ")));
  }
  check("generic31",I.generic.argument_names.length===31&&I.generic.argument_count===31);
  check("actual50",I.actual.argument_names.length===50&&I.actual.argument_count===50);
  const parent=declaration(files["reference/NextPorts/SeventeenOneU26OneReturn40NextPorts51.lean"],"same_u26_one_return40_next_ports51");
  const parentAudit=declaration(files["reference/NextPorts/SeventeenOneU26OneReturn40NextPorts51Audit.lean"],"literal_same_u26_one_return40_next_ports51");
  check("actual complete unchanged parent telescope",decl.actual.header.replace("same_u26_one_variable_phase_first_exit","same_u26_one_return40_next_ports51")===parent.header);
  check("actual literal unchanged parent telescope",decl.actual_audit.header.replace("literal_same_u26_one_variable_phase_first_exit","literal_same_u26_one_return40_next_ports51")===parentAudit.header);
  check("whole parent source type exact",P.parent_complete_type===parent.type);
  check("whole parent literal type exact",P.parent_complete_literal_type===parentAudit.type);
  check("parent source guard/payload join",P.outer_guards+P.parent_source_payload===parent.type);
  check("parent literal guard/payload join",P.outer_guards+P.parent_literal_payload===parentAudit.type);
  const late="    (Q U L 42=15 → Q U L 44=15 → U 46=4 → Q U L 48=3 → Q U L 49=10 →";
  const appendix=late+decl.generic.type.replace(/\bi\b/g,"50")+"\n    )";
  const literalAppendix=late+decl.generic_audit.type.replace(/\bi\b/g,"50")+"\n    )";
  check("exact variable generic specialization at50",appendix===P.new_appendix);
  check("complete parent source first conjunct",decl.actual.type===P.outer_guards+"\n    ("+P.parent_source_payload+"\n    ) ∧\n"+appendix);
  check("complete parent literal first conjunct",decl.actual_audit.type===P.outer_guards+"\n    ("+P.parent_literal_payload+"\n    ) ∧\n"+literalAppendix);
  check("exact 12 unchanged outer guards",P.outer_guards.split("→").length-1===12);
  check("exact 5 retained late guards",late.split("→").length-1===5);
  check("actual caller additions zero",I.actual.additional_public_premises===0&&P.additional_caller_premises===0&&S.new_actual_caller_premises===0);
  check("actual proof full preservation",decl.actual.body===W.actual_new_complete_proof);
  check("generic proof full preservation",decl.generic.body===W.generic_new_complete_proof);
  const prefix=I.actual.argument_names.join(" ")+" "+W.outer_guard_arguments.join(" ");
  check("exact parent50+12 call",decl.actual.body.includes("same_u26_one_return40_next_ports51\n    "+prefix));
  check("exact future50+12 call",decl.actual.body.includes("same_u26_one_return40_future_ports51\n    "+prefix));
  check("generic application31",W.generic_application.arguments.length===31);
  check("all31 application terms present",decl.actual.body.replace(/\s+/g," ").includes(W.generic_application.arguments.join(" ")));
  check("SAME witnesses throughout",H.canon(P.same_witness_names)===H.canon(["A","P","U","V","W","L"])&&W.other_ancestor_or_existential_identification===false);
  for(const n of ["have current := previous.1.2 q4215 q4415 u4 q483 q4910","have entry := (future.2 q4215 q4415 u4 q483 q4910).1","folded_emission_overflow A V 0 hA.1 hGrowA","rw [hAP 0 (Nat.zero_lt_succ V)] at head","have hP0 : P 0=10 := by","have seed : AncestorPhase A V 24","Or.inl ⟨1,by decide,⟨hA24,hAl25⟩⟩","have boundary50 : NineBoundary P U W L 50","have future50 : FutureBoundary (Q U L) L 50"]){check("actual derivation:"+n,decl.actual.body.includes(n));}
  for(const n of ["same_one_ten_eight_seventeen_first_exit P U W L i","same_ancestor_phase_propagates A P V i","have ancestorRoom : j+1<V","have futureRun : ∀ n, i+n≤j","induction n with","have futureAt : ∀ k, i≤k → k≤j","future_nine_zero_next_low_support","exact bounded_non_nine"]){check("generic composition:"+n,decl.generic.body.includes(n));}
  check("no new row enumeration",!/\binterval_cases\b|by_cases\s+\w+\s*:\s*\w+\s*=\s*\d+/.test(files["OneTenEightSeventeenFullPhase.lean"]));
  check("two new private proofs",(files["OneTenEightSeventeenFullPhase.lean"].match(/^private theorem /gm)||[]).length===2);
  check("one new boundary definition",(files["OneTenEightSeventeenFullPhase.lean"].match(/^def /gm)||[]).length===1);
  const change=parse("LOCAL_SOURCE_DELTA.json");let restored=files["OneTenEightSeventeenFullPhase.lean"];
  for(const op of change.operations.slice().reverse()){check("unique local inverse:"+op.name,restored.split(op.after).length===2);restored=restored.replace(op.after,op.before);}
  check("whole initial local draft inverse",restored===files["history/INITIAL_GENERIC_DRAFT.lean.txt"]);
  check("both public statements unchanged by local context isolation",declaration(restored,names.generic[1]).statement===decl.generic.statement);
  for(const row of parse("REFERENCE_BINDINGS.json").rows){check("complete reference:"+row.path,H.canon(H.fingerprint(files[row.path]))===H.canon(Object.fromEntries(["bytes","sha256","git_blob_sha1","mode"].map(k=>[k,row[k]]))));}
  const core=parse("reference/Core/LEAN_VERIFICATION.json"),coreClosed=parse("reference/Core/CLOSED_SESSION.json");
  check("core three recorded stages pass",core.status==="PASS"||core.status==="PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT");
  check("core exactly3 recorded stages",core.stages.length===3&&core.stages.every(x=>x.returncode===0||x.exit_code===0));
  check("core original session47683 closed",coreClosed.exec_session_id===47683&&coreClosed.status==="CLOSED_THREE_PASS");
  check("current cumulative902 exact",D.current_column_seconds==="902.0285251309926"&&core.all_column50_seconds===D.current_column_seconds);
  check("future remains uncompiled",D.pending_future.status==="SOURCE_REVIEWED_UNCOMPILED"&&D.pending_future.native_authority===null);
  check("ancestor unknown sidecar explicit",D.checked_ancestor.readback===null&&D.checked_ancestor.readback_qualification.length>0);
  check("no invented measured ancestor resources",D.checked_ancestor.qualification.includes("no separate measured resource file"));
  check("new source-only status",S.status==="SOURCE_ONLY_VARIABLE_INDEX_COMPLETE_STATE_ATTACHMENT"&&S.native_processes===0&&S.full_original196_endpoint_compiled===false&&S.whole_branch_exclusion===false);
  check("strict width retained",decl.generic.type.includes("j+1<V ∧ j+2<W"));
  check("finite first exit retained",decl.generic.type.includes("U (j+1)≠9"));
  check("four future exclusions",["≠3","≠8","≠12","≠17"].every(x=>decl.generic.type.includes(x)));
  check("phaseA exit10or11",decl.generic.type.includes("((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11)"));
  return {schema:1,status:records.every(x=>x.pass)?"PASS_CURRENT_SOURCE_STRUCTURE":"FAIL_CURRENT_SOURCE_STRUCTURE",checks:records,passed:records.filter(x=>x.pass).length,failed:records.filter(x=>!x.pass).length,native_executions:0,historical_suites_rerun:0,mathematical_proof_status:"SOURCE_ONLY_UNCOMPILED"};
}
