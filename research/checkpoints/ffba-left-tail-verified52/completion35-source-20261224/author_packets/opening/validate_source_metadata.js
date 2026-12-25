function validatePhaseZeroPacket(x,H) {
  const rows=[];
  function ck(name,ok){rows.push({name,pass:!!ok});if(!ok)throw new Error(name);}
  const s=x.source,p=H.inspectLeanSource(s),m=x.manifest;
  ck("frozen source digest",H.sha256(s)===m.source_sha256);
  ck("frozen source bytes",H.utf8(s).length===m.source_utf8_bytes);
  ck("one module four endpoints",m.module_count===1&&m.endpoint_audit_count===4&&p.audits.length===4);
  ck("exact direct imports",JSON.stringify(p.imports)===JSON.stringify(m.imports));
  ck("endpoint order",JSON.stringify(p.audits)===JSON.stringify(m.endpoints));
  ck("unique endpoint names",new Set(p.audits).size===4);
  ck("registry modules",JSON.stringify(x.registry.PhaseZeroOneTwoComplete.modules)===JSON.stringify([m.module]));
  ck("registry endpoints",JSON.stringify(x.registry.PhaseZeroOneTwoComplete.endpoints)===JSON.stringify(m.endpoints));
  ck("registry endpoint owners",m.endpoints.every(e=>x.registry.PhaseZeroOneTwoComplete.endpoint_modules[e]===m.module));
  ck("no proof placeholder",!/\b(sorry|admit)\b/.test(s));
  ck("no new finite census",!s.includes("List.range")&&!s.includes("decide +kernel")&&!s.includes("Fin 19"));
  ck("all prior fields literal prefix",x.physical_header.startsWith(x.prior_header.replace("returning_phase2_three_four_five_six_seven_complete_cut","returning_phase0_one_two_three_four_five_six_seven_complete_cut").replace("∃ U a A b B v C u D x E,","∃ U a A b B v C u D x E q G y F,")+" ∧\n"));
  for(const e of x.statements)ck("full statement "+e.name,p.declarations[e.name]?.header===e.statement);
  for(const row of x.supports){
    ck("support digest "+row.module,H.sha256(row.text)===row.source_sha256);
    ck("support imports "+row.module,JSON.stringify(H.inspectLeanSource(row.text).imports)===JSON.stringify(row.imports));
    if(row.status==="ACCEPTED486"){
      const a=x.core.pairs.find(r=>r.module===row.module);
      ck("accepted tuple "+row.module,!!a&&JSON.stringify(a)===JSON.stringify(row.accepted_pair)&&a.source_sha256===row.source_sha256);
    }else ck("only reviewed pending import",row.module==="P196.UniformCapLeftTailDynamics.RootEightPhaseTwoThreeComplete"&&row.accepted_pair===null);
  }
  ck("phase2 review exact",H.sha256(x.prior_review)==="5d924230e8502a5f20d9a41f2c6d08e8317f64c21198111205233b431d0fb0f6");
  const opening=x.supports.find(r=>r.module.endsWith(".OpeningHeads")).text;
  ck("actual arbitrary rotation root head API",opening.includes("theorem returning_left_root_head (r : Nat) (Q : Nat → List Nat)")&&opening.includes("a=8 ∨ a=17 ∨ a=18"));
  ck("root domain applied to same Q",s.includes("UniformCapOpeningHeads.returning_left_root_head 0 Q h ⟨0,by decide⟩"));
  ck("no fixed root head premise",!s.includes("(hroot : Q 0=8")&&!s.includes("(hroot : Q 0 = 8"));
  ck("phase0 synthetic frame exact",s.includes("Accept (leftFrame (tableFrame 0) 0 2 4)"));
  ck("phase1 synthetic frame exact",s.includes("Accept (leftFrame (tableFrame 1) 0 4 8)"));
  ck("phase0 complete source and terminal",s.includes("(L++[2,2]) (Z++[4,4])")&&s.includes("phase0Prefix L=Z++[4]"));
  ck("phase1 complete source and terminal",s.includes("(L++[4,4]) (Z++[8,8])")&&s.includes("window (L++[4,4]) 1 0 [4] [] [4]=Z++[8,8,8]"));
  ck("phase0 genuine reverse carry pad",s.includes("[3+exitCarry L.reverse 0]"));
  ck("phase1 actual two ports",s.includes("exitCarry L 1=0 ∧ exitCarry L.reverse 0=1"));
  ck("empty Q0 terminal contradiction",s.includes("change 6=(Q 1++[4]).getLastD 0 at he"));
  ck("empty Q1 explicit branch",s.includes("cases L with\n  | nil =>")&&s.includes("rcases hq with rfl|rfl|rfl <;> omega"));
  ck("same actual tail c",s.includes("let c := exitCarry G.reverse 0")&&s.includes("List.zipWith_cons_cons,phase0Residual,c]"));
  ck("same actual tail d",s.includes("let d := exitCarry F.reverse 0")&&s.includes("[aligned_cons,List.headD_cons,d]"));
  ck("full phase0 residual",s.includes("phase0Residual G q=F++[4]"));
  ck("same full aligned tail",s.includes("E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0"));
  ck("F nonempty from actual E",s.includes("exact hEne hEnil"));
  ck("G nonempty from full terminal",s.includes("congrArg List.length hfull")&&s.includes("exact hFne (List.length_eq_zero_iff.mp (by omega))"));
  ck("Q2 actual reverse zero",s.includes("have h2r0 : exitCarry (Q 2).reverse 0=0"));
  ck("Q2 actual forward inlet zero",s.includes("have h2f0 : exitCarry (Q 2) 0=exitCarry E 0"));
  ck("same original prior producer once",(s.match(/:=\n    returning_phase2_three_four_five_six_seven_complete_cut Q h/g)||[]).length===1);
  ck("outside Completion34",m.selected_in_completion34===false);
  ck("no native or ref action",m.proof_calls===0&&m.numerical_queries===0&&m.native_executions===0&&m.ref_mutations===0);
  return {schema:"p196-author-text-validation/v1",status:"PASS_SOURCE_TEXT_AND_PROVENANCE_ONLY",checks:rows.length,all_pass:rows.every(r=>r.pass),rows,proof_calls:0,numerical_queries:0,native_executions:0,ref_mutations:0};
}
