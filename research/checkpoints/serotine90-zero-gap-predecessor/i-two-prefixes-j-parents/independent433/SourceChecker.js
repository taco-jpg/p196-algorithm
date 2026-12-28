function reviewITwoJAndSeedDeltas(input, U) {
  const results = [];
  const get = role => {
    const entry = input.pool[input.roles[role]];
    if (!entry || typeof entry.body !== "string") throw new Error("Missing whole body for role " + role);
    return entry.body;
  };
  const json = role => JSON.parse(get(role));
  const norm = s => s.replace(/\s+/g, "");
  const must = (ok, text) => { if (!ok) throw new Error(text); };
  const count = (s, needle) => s.split(needle).length - 1;
  function declaration(source, name) {
    const m = new RegExp("^(?:private )?theorem " + name + "\\b", "m").exec(source);
    if (!m) throw new Error("Missing theorem " + name);
    const tail = source.slice(m.index + m[0].length);
    const end = /\n(?:private )?theorem |\n\/--|\n\/-!|\n#print axioms |\nend P196\./.exec(tail);
    return source.slice(m.index, m.index + m[0].length + (end ? end.index : tail.length)).trim();
  }
  function publicParts(source, anchor) {
    const at = source.indexOf(anchor);
    must(at >= 0, "Missing public anchor " + anchor);
    const start = at + anchor.length;
    const separator = source.indexOf(" :\n", start);
    const proof = source.indexOf(" := by\n", start);
    must(separator > start && proof > separator, "Malformed complete public type " + anchor);
    const proofStart = proof + " := by\n".length;
    const end = source.indexOf("\n#print axioms", proofStart);
    return {
      header: source.slice(start, separator).trim(),
      result: source.slice(separator + 3, proof).trim(),
      proof: source.slice(proofStart, end < 0 ? source.length : end).trim(),
      proofStart
    };
  }
  const observe = (name, fn) => {
    try { results.push({name, status:"PASS", evidence:fn()}); }
    catch (error) { results.push({name, status:"FAIL", error:String(error && error.message || error)}); }
  };
  const source = get("source"), original = get("original_source"), audit = get("audit");
  const endpoint = input.expected.endpoint;
  const current = publicParts(source, "theorem " + endpoint);
  const prior = publicParts(original, "theorem " + endpoint);
  const imported = publicParts(audit, "example");
  const sourceNorm = norm(source);
  const manual = json("peer_manual");
  const map = json("map");

  observe("Whole direct custody, original author result, and selected successor", () => {
    const entries = Object.entries(input.pool);
    for (const [sha, entry] of entries) {
      const actual = U.rawIdentity(U.utf8Encode(entry.body, 33554432));
      U.assertIdentity(actual, entry.record, "peer pool " + sha);
      must(actual.computed_git_blob === sha, "Pool key differs from exact body");
    }
    const first = json("first"), checks = json("author_checks");
    must(entries.length === input.whole_body_count, "Whole-body count differs");
    must(first.source_body === original && first.audit_body === audit, "Original FirstComplete pair differs");
    must(checks.total === 26 && checks.passed === 26 && checks.failed === 0 && checks.errors === 0 && checks.invocations === 1, "Original 26/26 history differs");
    must(input.roles.source === "31cc77dc9b6d5a076394d753fb7a753bec780ccb" && input.roles.original_source === "0e991bc52fe749bedf9a49d974e44202e4b2436b", "Wrong I selection");
    return {whole_bodies:entries.length, original_author:"26/26 first invocation", selected_source:input.roles.source};
  });

  observe("Literal full12 statement, unchanged audit, and ordered imported application", () => {
    must(current.header === prior.header && current.result === prior.result, "Public type changed by positivity repair");
    must(current.header === input.expected.header && current.result === input.expected.result, "Selected complete public type differs from frozen interface");
    must(norm(imported.header) === norm(current.header) && norm(imported.result) === norm(current.result), "Imported audit does not retain the complete type");
    must(norm(imported.proof) === "exact" + endpoint + "nthnhtjiJKhjhihKhWord", "Audit ordered full12 application differs");
    must(count(audit, "#print axioms " + endpoint) === 1 && count(source, "#print axioms " + endpoint) === 1, "Missing literal axiom query");
    must(!/\bomega\b|\bby_contra\b/.test(current.proof), "Unexpected public solver/tactic");
    return {arguments:input.expected.arguments, complete_result_characters:current.result.length, audit:input.roles.audit};
  });

  observe("Eight literal adapters and exact direct provider boundary", () => {
    const copies = json("author_review").copied_declarations;
    must(copies.length === 8, "Copy ledger count differs");
    for (const item of copies) {
      const sha = item.donor.computed_git_blob;
      must(declaration(source, item.name) === declaration(input.pool[sha].body, item.name), "Copied declaration differs: " + item.name);
    }
    const imports = source.match(/^import .+$/gm) || [];
    must(JSON.stringify(imports) === JSON.stringify(["import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]), "Unexpected Lean import boundary");
    const transport = norm(declaration(source, "canonical_next_map"));
    must(transport.includes("representation_next") && transport.includes("canonical_columns_agree"), "SAME canonical transport not retained");
    must(get("prefix_provider").includes("theorem canonical_columns_agree") && get("foundation").includes("theorem representation_next"), "Literal direct API provider absent");
    const balance = norm(declaration(source, "growing_balance"));
    must(balance.includes("qi+q(i-1)+carryqi+backCarryqLi"), "Growing RHS does not retain current carry");
    must(source.includes("open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization"), "Required reflected-carry namespace absent");
    return {literal_copies:copies.map(x=>x.name), lean_imports:imports, donor_bodies_are_provenance_only:true};
  });

  observe("Universal scalar interfaces and every required bit/coefficient inlet", () => {
    const specifications = [
      ["scalar_bit_cases",1,["(hb:b≤1)","b=0∨b=1"]],
      ["scalar_seven_nongrowing_outer",3,["(hb:b≤1)","(hc:c=x/10)","(hr:0=(x+b)/10)","(he:7+10*c=2*x+b)"]],
      ["scalar_fifteen_after_three",3,["(hcBit:c≤1)","(hb:b≤1)","(hc:c=x/10)","(hr:1=(x+b)/10)","(he:15+10*(c+1)=2*x+b)"]],
      ["scalar_fourteen_after_seventeen",3,["(hcBit:c≤1)","(hb:b≤1)","(hc:c=(x+1)/10)","(hr:1=(x+b)/10)","(he:14+10*(c+1)=2*x+1+b)"]],
      ["scalar_six_after_sixteen",3,["(hcBit:c≤1)","(hb:b≤1)","(hc:c=(x+1)/10)","(hr:1=(x+b)/10)","(he:6+10*(c+1)=2*x+1+b)"]],
      ["scalar_nongrowing_two_or_seven_tail",4,["(hu:u=2∨u=7)","(hcBit:c≤1)","(hb:b≤1)","(hc:c=(x+1)/10)","(hr:1=(x+b)/10)","(he:u+10*(c+1)=2*x+1+b)"]],
      ["scalar_growing_seven_outer",3,["(hc:c≤1)","(hb:b≤1)","(hr:1=(x+b)/10)","(he:7+10*c=x+1)"]],
      ["scalar_fifteen_after_sixteen",4,["(hx:x≤18)","(hcBit:c≤1)","(hb:b≤1)","(hz:z≤1)","(hc:c=(x+1)/10)","(hr:b=(x+z)/10)","(he:15+10*(c+1)=x+16+1+b)"]],
      ["scalar_fourteen_after_eight_phase",5,["(hx:x≤18)","(hcBit:c≤1)","(hp:p≤1)","(hb:b≤1)","(hz:z≤1)","(hc:c=(x+p)/10)","(hr:b=(x+z)/10)","(he:14+10*(c+p)=x+(8+9*p)+p+b)"]],
      ["scalar_six_after_six_phase",5,["(hx:x≤18)","(hcBit:c≤1)","(hp:p≤1)","(hb:b≤1)","(hz:z≤1)","(hc:c=(x+p)/10)","(hr:b=(x+z)/10)","(he:6+10*(c+p)=x+(6+9*p)+p+b)"]],
      ["cancel_ten_phase",5,["(he:u+10*(c+p)=x+9*p+p+b)","u+10*c=x+b"]],
      ["scalar_growing_two_or_seven_tail",5,["(hu:u=2∨u=7)","(hcBit:c≤1)","(hb:b≤1)","(hz:z≤1)","(hr:b=(x+z)/10)","(he:u+10*c=x+b)"]]
    ];
    for (const [name, expectedNats, inlets] of specifications) {
      const d = declaration(source, name);
      const type = d.slice(0,d.indexOf(" := by"));
      const nats = Array.from(type.matchAll(/\(([A-Za-z_][A-Za-z0-9_ ]*)\s*:\s*Nat\)/g))
        .reduce((n,m)=>n+m[1].trim().split(/\s+/).length,0);
      must(nats === expectedNats, "Scalar Nat signature differs: " + name);
      for (const inlet of inlets) must(norm(type).includes(inlet), "Missing scalar inlet in " + name + ": " + inlet);
    }
    must((source.match(/^private theorem /gm) || []).length === 24, "Private declaration count differs");
    must(manual.scalar_assessment_count === 12 && manual.max_scalar_nat_values === 5, "Manual scalar coverage differs");
    return {independent_scalar_assessments:12,max_Nat_values:5,private_declarations:24,execution_of_scalar_solver:0};
  });

  observe("All index, ordinary/reflected bit, and current-carry assembly joins", () => {
    const ng = norm(declaration(source,"nongrowing_i_prefix_ports"));
    const gr = norm(declaration(source,"growing_i_prefix_ports"));
    const low = "havehLowBit(k:Nat)(hk:k≤5):carryqk≤1:=carry_boundedqNhq.2.2.1k(Nat.le_transhkhN)";
    const back = "havehBit(k:Nat):backCarryqNk≤1:=carry_boundedqNhq.2.2.1(N-k)(Nat.sub_leNk)";
    for (const body of [ng,gr]) {
      must(body.includes("(hN:5≤N)") && body.includes(low) && body.includes(back), "Missing finite-map/bit domain");
      must(body.includes("havehIndex(k:Nat)(hk:k<5):k<N:=Nat.lt_of_lt_of_lehkhN"), "Index transport differs");
    }
    const ngCalls=["scalar_seven_nongrowing_outer","scalar_fifteen_after_three","scalar_fourteen_after_seventeen","scalar_six_after_sixteen","scalar_nongrowing_two_or_seven_tail"];
    const grCalls=["scalar_growing_seven_outer","scalar_fifteen_after_sixteen","scalar_fourteen_after_eight_phase","scalar_six_after_six_phase","cancel_ten_phase","scalar_growing_two_or_seven_tail"];
    for(const name of ngCalls) must(count(ng,name)===1,"Nongrowing scalar call count: "+name);
    for(const name of grCalls) must(count(gr,name)===1,"Growing scalar call count: "+name);
    must(gr.includes("nextColumnsqN4+10*(carryq5+backCarryqN3)=q4+q3+carryq4+backCarryqN4"), "Growing column4 current inlet differs");
    must(gr.includes("(nextColumnsqN4)(q4)(carryq5)(backCarryqN4)(backCarryqN5)h4(hLowBit5(bydecide))(hBit4)(hBit5)hStep4hEq4'"),"Tail five-argument/bit join differs");
    must(ng.includes("h4(hLowBit5(bydecide))(hBit5)hDiv4hStep4hEq4'"),"Nongrowing tail bit join differs");
    return {scalar_calls:{nongrowing:5,growing:6},domains:"columns 0..4 < N; ordinary carries through 5 <= N",current_carry_RHS:true};
  });

  observe("Widths 5/6/7/8, t=1 clock, and SAME supplied canonical witnesses", () => {
    const width = norm(declaration(source,"i_width_nine"));
    for(const expected of ["hq.2.2.2.11(bydecide:1<5)","hq.2.2.2.11(bydecide:1<6)","hq.2.2.2.12(bydecide:2<7)","hq.2.2.2.13(bydecide:3<8)"])
      must(width.includes(expected),"Missing exact symmetry index "+expected);
    const pub = norm(current.proof);
    must(pub.includes("rw[one_step_clocktht]") && pub.includes("canonical_next_mapn(t-1)jiJKhjhiNext"),"Wrong actual predecessor clock/map");
    must(pub.includes("previous_width_lower(columnSumjJ)JK8hKNinehWidth"),"Missing derived parent width8");
    for(let k=0;k<4;k++) must(pub.includes("(hMap"+k+"(Nat.lt_of_lt_of_le(bydecide:"+k+"<5)hK)).transhI"+k),"SAME map field missing: "+k);
    must(count(pub,"rw[hMap4(Nat.lt_of_lt_of_le(bydecide:4<5)hK)]athPorts")===2,"Tail not rewritten in both terminal phases");
    must(pub.includes("bit_one(carry(columnSumjJ)J)(carry_bounded(columnSumjJ)JhjA.2.2.1J(Nat.le_reflJ))hZero"),"Missing terminal carry bound");
    return {derived_widths:{child:9,parent:8},boundary_age:1,supplied_witnesses:["j,J,hj","i,K,hi"],reselected_witnesses:0};
  });

  observe("Complete 2+20 result, high-phase linkage, and free growing back5", () => {
    must(map.case_count.nongrowing===2 && map.case_count.growing===20 && map.case_count.total===22,"Case metadata differs");
    must(map.result===current.result && map.header===current.header,"Full map/result custody differs");
    const r=norm(current.result);
    const growingAt=r.indexOf("(carry(columnSumjJ)J=1");
    must(growingAt>=0,"Growing result missing");
    const growingResult=r.slice(growingAt);
    must(!growingResult.includes("backCarry(columnSumjJ)J5="),"Growing back5 was silently fixed");
    must(r.includes("backCarry(columnSumjJ)J5≤1"),"Common back5 bound absent");
    const gr=norm(declaration(source,"growing_i_prefix_ports"));
    must(gr.includes("hPhaseThreewith⟨hQ3,hLow4,hBack3⟩|⟨hLow3,hQ3,hLow4,hBack3,hBack4⟩"),"High-phase reflected inlet differs");
    must(count(gr,"(hb.symm.transhBack4)")===2 && gr.includes("hHighTail.1,hHighTail.2"),"Tail linkage does not preserve both child tails");
    return {nongrowing:2,growing_zero_fourth:16,growing_nine_fourth:4,growing_back5:"free with <=1",finite_rows_evaluated:0};
  });

  observe("Three exact positivity-reference additions and separate native donor evidence", () => {
    const repair=json("positive_seed_repair");
    const inserted="  have _positiveSeed : 0 < n := hn\n";
    const selected=[
      "e6c6d6945995ee7a935a68174e7dfbefb5c03e38",
      "fbf31485e8ca2103b0977155bf710ae022ef96a7",
      "31cc77dc9b6d5a076394d753fb7a753bec780ccb"
    ];
    must(repair.changes.length===3 && repair.native_execution===0 && repair.new_math_or_interface_change===false,"Repair scope differs");
    const evidence=[];
    repair.changes.forEach((change,k)=>{
      const before=change.before_body, after=change.after_body;
      const old=publicParts(before,"theorem "+change.endpoint);
      const next=publicParts(after,"theorem "+change.endpoint);
      must(change.old==="" && change.new===inserted && change.offset===old.proofStart,"Delta is not the single public-proof insertion");
      must(before.slice(0,change.offset)+inserted+before.slice(change.offset)===after,"Whole forward delta differs");
      must(after.slice(0,change.offset)+after.slice(change.offset+inserted.length)===before,"Whole inverse delta differs");
      must(old.header===next.header && old.result===next.result,"Public type changed");
      must(!/\bhn\b/.test(old.proof) && next.proof.startsWith(inserted.trim()),"Original unused premise/new reference differ");
      const identity=U.rawIdentity(U.utf8Encode(after,33554432));
      must(identity.computed_git_blob===selected[k] && identity.computed_git_blob===change.selected.computed_git_blob,"Wrong repaired source");
      U.assertIdentity(U.rawIdentity(U.utf8Encode(change.audit_body,33554432)),change.audit,"unchanged audit "+change.key);
      must(get("delta_"+change.key+"_before")===before && get("delta_"+change.key+"_after")===after && get("delta_"+change.key+"_audit")===change.audit_body,"Complete delta role mismatch");
      evidence.push({key:change.key,source:selected[k],inserted_characters:inserted.length,public_and_audit_unchanged:true});
    });
    const donor=json("donor_seed_repair"),failure=json("donor_native_failure"),pass=json("donor_native_pass");
    must(donor.edits.some(x=>x.declaration==="f_prefix_forces_nongrowing_predecessor" && x.from===" := by\n" && x.to===" := by\n"+inserted),"Exact native donor edit missing");
    must(failure.status==="FAILED_COMPILE" && pass.status==="THREEPASS_EXACT_SELECTED_TARGET","Native donor receipt states differ");
    must(failure.selected.source.git_blob===donor.old_source.git_blob && pass.selected.source.git_blob===donor.selected_source.git_blob,"Native donor selections differ");
    const tick=String.fromCharCode(96);
    must(get("donor_native_stdout").includes("unused variable "+tick+"hn"+tick),"Concrete donor unused-hn diagnosis missing");
    return {deltas:evidence,native_receipts_apply_only_to:"FPrefixForcedNongrowing",new_G_H_I_native_runs:0};
  });

  observe("Exact original construction inverse and preserved source/operation history", () => {
    const inverse=json("inverse");
    must(inverse.counts.pairs===2 && inverse.counts.stages===2 && inverse.counts.positions===2 && inverse.counts.bodies===3,"Original creation counts differ");
    for(const stage of inverse.stages){
      const before=inverse.bodies[stage.before].body,after=inverse.bodies[stage.after].body;
      const position=stage.position,inserted=inverse.bodies[position.inserted_body].body;
      must(before.slice(0,position.start)+inserted+before.slice(position.start+position.removed_length)===after,"Original forward construction differs");
      const deleted=before.slice(position.start,position.start+position.removed_length);
      must(after.slice(0,position.start)+deleted+after.slice(position.start+inserted.length)===before,"Original inverse construction differs");
    }
    must(inverse.source_corrections===0 && input.reviewer_history.comparison_invocations_before_intent===0,"Original or pre-intent history differs");
    must(input.reviewer_history.preparation.some(x=>x.outcome==="ABORTED_BEFORE_DISPATCH" && x.comparison_invocations===0 && x.external_operations===0),"Initial preparation event missing");
    for(const key of ["native","lean","inverse","rank","row_evaluation","finite_model","author_or_ancestor_replay"])
      must(input.operations[key]===0,"Forbidden replay operation "+key);
    return {original_inverse:inverse.counts,root_additive_repair_spans:3,author_history_preserved:true,replayed_operations:0};
  });

  const failed=results.filter(x=>x.status!=="PASS");
  return {
    schema:"p196-independent433-i-two-j-and-three-positive-seed-deltas-checks-v1",
    selected:input.selected,
    original_author_selection:input.original_author_selection,
    results,total:results.length,passed:results.length-failed.length,failed:failed.length,
    invocation_count:1,
    classification:"SOURCE_ONLY_STATIC_COMPARISON",
    manual_scalar_assessments:manual.scalar_assessment_count,
    manual_topics:manual.topics.length,
    operations:{native:0,lean:0,inverse_evaluation:0,rank:0,row_evaluation:0,finite_model:0,author_or_ancestor_replay:0},
    qualification:"This comparison checks exact source/API custody, interfaces, joins, and three minimal deltas. The independent manual mathematical review is retained separately. No theorem is compiled or admitted here."
  };
}
