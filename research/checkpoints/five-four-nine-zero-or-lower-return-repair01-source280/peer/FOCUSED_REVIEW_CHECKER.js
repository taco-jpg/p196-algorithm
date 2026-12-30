function review280Repair01(I,H,R){
  const out=[], check=(id,ok,detail)=>out.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const fp=v=>H.fingerprint(v.raw);
  for(const key of ["source","previous","audit","delta","failure_log","prior_review","prior_scalar"]){
    check("whole_identity."+key,eq(fp(I[key]),I[key].pin),I[key].pin);
  }
  const s=I.source.raw,p=I.previous.raw,a=I.audit.raw,d=I.delta.doc;
  check("delta.one_group",d.edits.length===1&&d.edits[0].occurrences===1);
  check("delta.previous",eq(d.previous,I.previous.pin));
  check("delta.current",eq(d.current,I.source.pin));
  check("delta.unchanged_audit",eq(d.unchanged_audit,I.audit.pin));
  const e=d.edits[0], occurrences=(text,part)=>text.split(part).length-1;
  check("delta.unique_before_in_named_declaration",occurrences(p.slice(p.indexOf("private theorem high111_low100_fourteen"),p.indexOf("\nprivate theorem ",p.indexOf("private theorem high111_low100_fourteen")+1)),e.before)===1);
  check("delta.unique_after",occurrences(s,e.after)===1);
  check("delta.forward_whole",p.replace(e.before,e.after)===s);
  check("delta.inverse_whole",s.replace(e.after,e.before)===p);
  check("delta.byte_difference",I.source.pin.bytes-I.previous.pin.bytes===166);
  const decls=text=>[...text.matchAll(/^(?:private\s+)?(?:theorem|def)\s+(\w+)/gm)].map(m=>({name:m[1],at:m.index}));
  const oldDs=decls(p),newDs=decls(s);
  check("declarations.exact_names",eq(oldDs.map(x=>x.name),newDs.map(x=>x.name))&&oldDs.length===24);
  for(let i=0;i<oldDs.length;i++){
    const x=oldDs[i],y=newDs[i];
    check("header."+x.name,R.declaration(p,x.name).header===R.declaration(s,x.name).header);
    if(x.name!=="high111_low100_fourteen"){
      const oldText=p.slice(x.at,oldDs[i+1]?.at??p.length);
      const newText=s.slice(y.at,newDs[i+1]?.at??s.length);
      check("whole_other_declaration."+x.name,oldText===newText);
    }
  }
  const helper=R.declaration(s,"high111_low100_fourteen");
  check("helper.exact_old_statement",helper.header===R.declaration(p,helper.name).header);
  check("helper.nat_only",helper.groups.slice(0,7).every(g=>g.type==="Nat"));
  check("helper.existing_upper_bound",helper.header.includes("(_uBound : u≤15)"));
  check("helper.existing_bit_bound",helper.header.includes("(aBit : a≤1)"));
  check("helper.existing_high_carry",helper.header.includes("(_uHigh : (u+a)/10=1)"));
  check("helper.range_exact",helper.body.includes("have uCases : u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=13 ∨ u=14 ∨ u=15 := by omega"));
  check("helper.range_elimination_exact",helper.body.includes("rcases uCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>"));
  for(const bit of ["a","b","c"])check("helper.exact_bit_substitution."+bit,helper.body.includes("rcases bit_cases "+bit+" "+bit+"Bit with rfl | rfl <;>"));
  check("helper.closed_simplification",helper.body.trim().endsWith("simp_all")&&(helper.body.match(/\bomega\b/g)||[]).length===1);
  check("helper.no_symbolic_old_tail",!helper.body.includes("with ha | ha")&&!helper.body.includes("<;> omega"));
  check("prefix.imports_namespace_options_exact",s.slice(0,newDs[0].at)===p.slice(0,oldDs[0].at));
  const pub="same_selected_five_four_nine_returns_zero_or_lower";
  const pd=R.declaration(s,pub),ad=R.declaration(a,"literal_"+pub);
  check("public.original22",pd.groups.length===22);
  check("audit.full22",ad.groups.length===22);
  check("public.original_complete_body_exact",pd.body===R.declaration(p,pub).body);
  const queries=t=>t.split("\n").filter(l=>/^#(?:check|print axioms) /.test(l));
  check("queries.source_exact_two",eq(queries(s),queries(p))&&queries(s).length===2);
  check("queries.audit_exact_two",queries(a).length===2);
  check("source.no_trust_shortcut",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(R.strip(s)));
  check("audit.no_trust_shortcut",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(R.strip(a)));
  const errors=I.failure_log.raw.split("\n").filter(l=>l.includes(": error:"));
  check("failure.log_exact",eq(d.actual_failure.log,I.failure_log.pin)&&I.failure_log.pin.bytes===6943);
  check("failure.fixed_tuple",d.actual_failure.head==="99f517ce2777b31e3c717879770dacbc1e0a7c8f"&&d.actual_failure.run===52767788995&&d.actual_failure.job===163324501821);
  check("failure.exact_eight_headers",errors.length===8&&errors.every(l=>l==="OneEightLow111FiveFourNineZeroOrLowerReturnCore.lean:108:45: error: omega could not prove the goal:"));
  check("failure.original_omega_at_line108",p.split("\n")[107].includes("<;> omega"));
  check("failure.rejected_sorryAx_retained",I.failure_log.raw.includes("sorryAx"));
  check("retained.prior_current_source",eq(I.prior_review.doc.source,I.previous.pin)&&eq(I.prior_review.doc.full_literal_audit,I.audit.pin));
  check("retained.prior_counts",I.prior_review.doc.counts.comparisons===175&&I.prior_review.doc.counts.independent_scalar_cases===92&&I.prior_review.doc.counts.assessments===16);
  const group=I.prior_scalar.doc.groups.find(g=>g.helper==="high111_low100_fourteen");
  check("retained.original56_case_record",!!group&&group.cases===56&&group.applicable===1&&group.passed===56);
  check("retained.original56_statement_binding",eq(group.header,H.fingerprint(helper.header)));
  return{schema:"p196-source280repair01-focused-independent-comparisons-v1",source:I.source.pin,previous:I.previous.pin,full_literal_audit:I.audit.pin,delta:I.delta.pin,actual_raw_log:I.failure_log.pin,comparisons:out.length,passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass).length,records:out,retained:{prior_source_review:I.prior_review.pin,prior_scalar_evidence:I.prior_scalar.pin,old_suite_reruns:0,new_scalar_runs:0},executions:{current_focused_comparison:1,lean:0,native:0,provider:0,ref:0}};
}