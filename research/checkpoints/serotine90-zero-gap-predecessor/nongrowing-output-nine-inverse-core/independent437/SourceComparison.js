function checkNongrowingOutputNineInverse437(I,U,P,AP){
  const rows=[];
  const norm=s=>s.replace(/\s+/g,"");
  const eq=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
  const valid=w=>eq(U.rawIdentity(U.utf8Encode(w.body,33554432)),w.record);
  const test=(id,topic,f)=>{try{rows.push({id,topic,status:f()?"PASS":"FAIL"});}catch(e){rows.push({id,topic,status:"ERROR",error:String(e)});}};
  const S=JSON.parse(I.subject.body),get=r=>S.pool[S.roles[r]],E=I.expected;
  const s=get("source").body,a=get("audit").body,foundation=get("foundation").body;
  const d=P(s,E.endpoint),audits=AP(a),proof=norm(d.proof),has=t=>proof.includes(norm(t));
  const first=JSON.parse(get("first").body),inverse=JSON.parse(get("inverse").body),manual=JSON.parse(I.manual.body);
  test("01","Whole independent direct wrappers",()=>{
    return ["subject","source","audit","author_index","author_review","author_checks","manual","parser","audit_parser","utility"].every(k=>valid(I[k]));
  });
  test("02","All six complete author bodies and role references",()=>{
    return Object.keys(S.pool).length===6&&Object.entries(S.pool).every(([k,w])=>valid(w)&&k===w.record.computed_git_blob)&&Object.values(S.roles).every(k=>!!S.pool[k]);
  });
  test("03","Exact selected source/audit identities",()=>{
    return get("source").record.computed_git_blob===E.source&&get("audit").record.computed_git_blob===E.audit&&s===I.source.body&&a===I.audit.body;
  });
  test("04","Whole first-frozen source and audit retained",()=>{
    return first.source_body===s&&first.audit_body===a&&eq(first.source,I.source.record)&&eq(first.audit,I.audit.record)&&first.comparison_invocations_before_freeze===0;
  });
  test("05","Canonical provider module and source",()=>{
    return s.startsWith("import "+E.provider_module+"\n")&&get("foundation").record.computed_git_blob===E.provider&&foundation.startsWith("import Std\n");
  });
  test("06","Exact full7 public type and argument order",()=>{
    return norm(d.type)===norm(E.type)&&JSON.stringify(d.args)===JSON.stringify(E.args);
  });
  test("07","Whole imported full7 type and three-phase result",()=>{
    return audits.length===1&&norm(audits[0].header)===norm(d.header)&&norm(audits[0].result)===norm(d.result)&&JSON.stringify(audits[0].args)===JSON.stringify(E.args);
  });
  test("08","Correct audit namespace, complete application and query",()=>{
    const call="by exact Direct196Nongrowth.NongrowingOutputNineInverse."+E.endpoint+" "+E.args.join(" ");
    return norm(audits[0].proof)===norm(call)&&a.startsWith("import "+E.module+"\n")&&a.includes("open P196 DecimalDigits FoldedDecimal DecimalZeroGap")&&a.includes("#print axioms "+E.module+"."+E.endpoint);
  });
  test("09","Exactly two private helpers and one public theorem",()=>{
    return JSON.stringify([...s.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]))===JSON.stringify(E.helpers.map(x=>x.name))&&JSON.stringify([...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]))===JSON.stringify([E.endpoint]);
  });
  for(const h of E.helpers)test("helper-"+h.name,"Complete manually assessed helper type and isolated omega proof",()=>{
    const z=P(s,h.name);return norm(z.type)===norm(h.type)&&norm(z.proof)==="byomega";
  });
  test("10","No public solver, proof hole or added axiom",()=>{
    return !/\b(?:omega|sorry|admit|native_decide)\b/.test(d.proof)&&!/^axiom\b/m.test(s)&&s.includes("set_option autoImplicit false");
  });
  test("11","SAME folded transition and explicit reflected identity",()=>{
    return has("have hMirror := reflected_index L i")&&has("folded_carry_transition q L i hi hq.2.2.2.1");
  });
  test("12","Exact reflected quotient orientation",()=>{
    return has("have hBack : backCarry q L i=(q i+backCarry q L (i+1))/10 := by simpa only [backCarry,hMirror] using hTransition.2");
  });
  test("13","SAME nongrowing balance and target transport",()=>{
    return has("next_column_no_overflow q L i hi hq.2.2.2.1 hZero")&&has("9+10*(carry q (i+1)+backCarry q L i)= 2*q i+carry q i+backCarry q L (i+1)")&&has("simpa only [hTarget,backCarry,hMirror] using hEmission");
  });
  test("14","Exact coefficient and incoming-bit bounds",()=>{
    return has("(hq.2.2.1 i hi)")&&has("(carry_bounded q L hq.2.2.1 i (Nat.le_of_lt hi))")&&has("(backCarry_bounded q L (i+1) hq.2.2.1)");
  });
  test("15","All five scalar values and six premises in order",()=>{
    return has("exact nine_inverse_scalar (q i) (carry q i) (backCarry q L (i+1)) (carry q (i+1)) (backCarry q L i) (hq.2.2.1 i hi) (carry_bounded q L hq.2.2.1 i (Nat.le_of_lt hi)) (backCarry_bounded q L (i+1) hq.2.2.1) hTransition.1 hBack hEquation");
  });
  test("16","Exact canonical theorem interfaces and backCarry definition",()=>{
    const signatures={next_column_no_overflow:["q","L","i","hi","hs","hc"],folded_carry_transition:["q","L","i","hi","hs"],carry_bounded:["q","L","hq"],backCarry_bounded:["q","L","i","hq"]};
    return Object.entries(signatures).every(([name,args])=>JSON.stringify(P(foundation,name).args)===JSON.stringify(args))&&foundation.includes("def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)");
  });
  test("17","Earlier theorem has the opposite implication",()=>{
    const old=P(get("older_opposite_direction").body,"nongrowing_nine_column_outputs");
    return norm(old.header).includes("(hNine:qi=9)")&&norm(old.result)==="nextColumnsqLi=0∨nextColumnsqLi=9∨nextColumnsqLi=18"&&norm(d.header).includes("(hTarget:nextColumnsqLi=9)");
  });
  test("18","Complete two-file creation inverse identities",()=>{
    return inverse.pairs===2&&inverse.positions===2&&inverse.stages.length===2&&Object.keys(inverse.bodies).length===3&&Object.entries(inverse.bodies).every(([k,w])=>valid(w)&&k===w.record.computed_git_blob)&&inverse.source_corrections===0;
  });
  test("19","Exact forward/reverse whole-body creations",()=>{
    return inverse.stages.every((z,k)=>{
      const before=inverse.bodies[z.before].body,after=inverse.bodies[z.after].body;
      return before===""&&after===[s,a][k]&&z.span.start===0&&z.span.from===""&&z.span.to===after&&before+z.span.to===after&&after.slice(z.span.to.length)==="";
    });
  });
  test("20","Author18 first receipt preserved without invocation",()=>{
    const r=JSON.parse(I.author_checks.body),v=JSON.parse(I.author_review.body);
    return r.invocations===1&&r.total===18&&r.passed===18&&r.failed===0&&v.observations.invocations===1&&v.observations.total===18&&v.observations.failed===0;
  });
  test("21","Complete helper and boundary assessments with provenance",()=>{
    return manual.helper_assessments.length===2&&Math.max(...manual.helper_assessments.map(x=>x.nat_values))===5&&manual.topics.length===14&&manual.necessary_transitions.length===6&&manual.disclosure.includes("Did not author")&&manual.preparation_history.every(x=>x.outcome==="ABORTED_BEFORE_DISPATCH");
  });
  test("22","Necessary-inverse source boundary and zero replay",()=>{
    return S.semantic_contract.actual_scope.includes("Necessary inverse")&&I.operations.author_or_ancestor_replay===0&&I.operations.native===0&&I.operations.model_enumeration===0&&I.operations.original_intake===0&&I.operations.ref_mutation===0;
  });
  const failures=rows.filter(x=>x.status!=="PASS");
  return {schema:"p196.nongrowing-output-nine-inverse.independent437-checks.v1",status:failures.length?"FAIL_SOURCE_API_REVIEW":"PASS_SOURCE_API_REVIEW",total:rows.length,passed:rows.length-failures.length,failed:failures.length,failures,observations:rows,selected:{source:E.source,audit:E.audit},scope:I.scope,qualification:"Independent static source/API comparison following complete manual proof review; no Lean/native or model execution."};
}
