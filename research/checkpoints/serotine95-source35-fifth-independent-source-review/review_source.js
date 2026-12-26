function reviewSource35Fifth(I,U){
  const checks=[], add=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
  const pin=(text,git,commit,path)=>({commit,path,bytes:U.utf8encode(text).length,sha256:U.sha256(U.utf8encode(text)),git_blob:git,git_blob_sha1:git});
  const s=I.source.content,a=I.audit.content,donor=I.donor.content,foundation=I.foundation.content;
  for(const [name,f,e] of [["source",I.source,I.expected.source],["audit",I.audit,I.expected.audit],["donor",I.donor,I.expected.donor],["foundation",I.foundation,I.expected.foundation]]){
    add(name+"_byte_length",U.utf8encode(f.content).length===e.bytes);
    add(name+"_sha256",U.sha256(U.utf8encode(f.content))===e.sha256);
    add(name+"_git_identity",f.sha===e.git_blob);
  }
  function privateDecl(text,name){
    const st=text.indexOf("private theorem "+name+"\n");if(st<0)return null;
    let en=text.slice(st+1).search(/\n(?:private\s+)?(?:theorem|def|structure|inductive)\s/);
    en=en<0?text.length:st+1+en+1;
    let block=text.slice(st,en),ci=block.indexOf("\n/--");if(ci>=0)block=block.slice(0,ci);
    return block.trim();
  }
  add("verbatim_folded_step_reuse",privateDecl(s,"folded_step")===privateDecl(donor,"folded_step"));
  add("source_only_foundation_import",JSON.stringify([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(["P196.Foundations.LychrelDigitSums"]));
  add("audit_import_exact_module",JSON.stringify([...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify([I.module]));
  for(const [label,text]of [["source",s],["audit",a]]){
    add(label+"_no_holes_or_axiom_declarations",!/(?:^|\n)\s*(?:axiom|opaque)\s|\b(?:sorry|admit|native_decide|run_tac)\b/.test(text));
    add(label+"_autoImplicit_false",text.includes("set_option autoImplicit false"));
    add(label+"_Elab_async_false",text.includes("set_option Elab.async false"));
    add(label+"_no_budget_or_linter_override",!/^set_option (?:maxHeartbeats|maxRecDepth|linter\.)/m.test(text));
    add(label+"_no_external_or_generated_proof_command",!/#eval|#reduce|unsafe\s|implemented_by|extern\s/.test(text));
  }
  add("exact_two_public_endpoints",JSON.stringify([...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]))===JSON.stringify(I.names));
  const examples=a.split(/^example /m).slice(1).map(x=>x.split("\n#print axioms")[0].trim());
  add("exact_two_full_audit_examples",examples.length===2);
  function binderOrder(type){
    const out=[];let p=0;
    while(p<type.length){
      while(/\s/.test(type[p]||"")&&p<type.length)p++;
      if(type[p]!== "(")break;
      let q=p+1,depth=1;
      while(q<type.length&&depth){if(type[q]==="(")depth++;if(type[q]===")")depth--;q++;}
      if(depth)throw Error("unbalanced caller binder");
      const body=type.slice(p+1,q-1),colon=body.indexOf(":");
      if(colon<0)throw Error("missing caller binder colon");
      out.push(...body.slice(0,colon).trim().split(/\s+/));p=q;
    } return out;
  }
  const types={},raws={},auditTypes={},rawAudits={},orders={},apps={},counts={},typePins={};
  for(let i=0;i<I.names.length;i++){
    const name=I.names[i],fq=I.module+"."+name;
    const m=s.match(new RegExp("^theorem "+name+"([\\s\\S]*?) := by","m"));
    add(name+"_complete_source_type_present",!!m);
    if(!m)continue;
    const raw=m[1],ty=raw.trim(),part=examples[i],at=part.indexOf(":=");
    const aty=part.slice(0,at).trim(),app=part.slice(at+2).trim().split(/\s+/);
    types[fq]=ty;raws[fq]=raw;auditTypes[fq]=aty;rawAudits[fq]=part.slice(0,at);
    orders[fq]=binderOrder(ty);apps[fq]=app.slice(1);counts[fq]=orders[fq].length;
    typePins[fq]={bytes:U.utf8encode(ty).length,sha256:U.sha256(U.utf8encode(ty))};
    add(name+"_complete_audit_type_equal",ty===aty);
    add(name+"_all_caller_arguments_explicit",JSON.stringify(orders[fq])===JSON.stringify(I.argument_order[i]));
    add(name+"_exact_audit_call",app[0]===fq&&JSON.stringify(app.slice(1))===JSON.stringify(orders[fq]));
    add(name+"_caller_count",counts[fq]===I.expected_counts[i]);
    add(name+"_source_axiom_command",s.split("#print axioms "+fq).length===2);
    add(name+"_audit_axiom_command",a.split("#print axioms "+fq).length===2);
    add(name+"_source_print_before_namespace_end",s.indexOf("#print axioms "+fq)<s.indexOf("\nend "+I.module));
    add(name+"_conditional_type_without_occurrence_claim",!ty.includes("orbit 196")&&!ty.includes("False"));
  }
  const ty0=types[I.module+"."+I.names[0]]||"",ty1=types[I.module+"."+I.names[1]]||"";
  for(const [n,t,fragments]of [
    ["nongrowing",ty0,["(hW : 5 ≤ W)","(hx : Admissible W x)","(hy : Admissible W y)","(hz : Admissible W z)","(hxng : carry x W=0)","(hyng : carry y W=0)","(hzng : carry z W=0)","(hxl : carry x 4=0)","(hxh : carry x (W-4)=0)","(hyl : carry y 4=1)","(hyh : carry y (W-4)=0)","(hzl : carry z 4=0)","(hzh : carry z (W-4)=0)","(hxy : nextColumns x W 4=y 4)","(hyz : nextColumns y W 4=z 4)","(hzq : nextColumns z W 4=2+9*e)","(he : e ≤ 1)","x 4=e ∧ y 4=2*e ∧ z 4=4*e+1","carry x (W-5)=0 ∧ carry y (W-5)=0","carry z (W-5)=e ∧ carry y 5=0"]],
    ["growing",ty1,["(hL : 5 ≤ L)","(ha : Admissible L a)","(hg : carry a L=1)","(ha3 : a 3=9*w)","(hal : carry a 4=w)","(hah : carry a (L-4)=H)","(hnext : nextColumns a L 4=e)","(he : e ≤ 1)","(hw : w ≤ 1)","(hH : H ≤ 1)","(hwh : w=1 → H=1)","a 4=e+9*H ∧ w≤H ∧ H≤e+w","(e=0 ∧ w=1 → carry a (L-5)=1)"]]
  ])fragments.forEach((f,i)=>add(n+"_same_row_contract_"+i,t.includes(f)));
  const expectedFoundation={
    folded_carry_transition:"carry q (L - i) = (q i + carry q (L - 1 - i)) / 10",
    folded_delay_update:"extended q L (L - (i + 1)) =",
    folded_emission_overflow:"(q i + carry q i) % 10 + extended q L (L - i)",
    next_column_no_overflow:"2 * q i + carry q i + carry q (L - 1 - i)",
    carry_bounded:"∀ i, i ≤ L → carry q i ≤ 1"
  };
  for(const [name,fragment]of Object.entries(expectedFoundation)){
    const st=foundation.indexOf("theorem "+name+" "),en=foundation.indexOf(":= by",st);
    add("foundation_exact_supplier_"+name,st>=0&&en>st&&foundation.slice(st,en).includes(fragment));
  }
  add("three_same_index_folded_step_calls",s.includes("folded_step x W 4 0 0 (y 4)")&&s.includes("folded_step y W 4 1 0 (z 4)")&&s.includes("folded_step z W 4 0 0 (2+9*e)"));
  add("growing_actual_carry_and_delay_suppliers",s.includes("folded_carry_transition a L 4 hi")&&s.includes("folded_delay_update a L 3 hj")&&s.includes("folded_emission_overflow a L 4 hi hg"));
  add("actual_reflected_carry_not_fresh_bit",s.includes("growing_fifth_scalar (a 4) (carry a (L-5)) e w H"));
  const ng=[],ngBad=[];let ngCount=0;
  for(let X=0;X<=9;X++)for(let Y=0;Y<=9;Y++)for(let Z=0;Z<=9;Z++)
  for(let r=0;r<=1;r++)for(let t=0;t<=1;t++)for(let q=0;q<=1;q++)for(let c=0;c<=1;c++)for(let e=0;e<=1;e++){
    ngCount++;
    if(!(X+r<=9&&Y+q<=9&&Z+t<=9&&Y===2*X+r&&Z+10*c===2*Y+1+q&&c===Math.floor((Y+1)/10)&&2*Z+t===2+9*e))continue;
    const row={X,Y,Z,r,s:q,t,c,e};ng.push(row);
    if(!(X===e&&Y===2*e&&Z===4*e+1&&r===0&&q===0&&t===e&&c===0))ngBad.push(row);
  }
  const growth=[],gBad=[];let gCount=0;
  for(let A=0;A<=18;A++)for(let J=0;J<=1;J++)for(let e=0;e<=1;e++)for(let w=0;w<=1;w++)for(let H=0;H<=1;H++){
    gCount++;
    if(!(H===Math.floor((A+J)/10)&&(A+w)%10+(9*w+H)%10===e&&(w!==1||H===1)))continue;
    const row={A,J,e,w,H};growth.push(row);
    if(!(A===e+9*H&&w<=H&&H<=e+w&&(!(e===0&&w===1)||J===1)))gBad.push(row);
  }
  const projected=[...new Set(growth.map(x=>[x.e,x.w,x.H,x.A].join(",")))].sort();
  add("nongrowing_bounded_sanity_no_counterexample",ngBad.length===0&&ng.length===2,{assignments:ngCount,satisfying:ng.length});
  add("growth_bounded_sanity_no_counterexample",gBad.length===0,{assignments:gCount,satisfying:growth.length});
  add("five_correlated_growth_projections",JSON.stringify(projected)===JSON.stringify(["0,0,0,0","0,1,1,9","1,0,0,1","1,0,1,10","1,1,1,10"]));
  const blockers=checks.filter(x=>!x.pass).map(x=>x.name);
  return {
    schema:"p196-independent-source-api-review-v1",status:blockers.length?"SOURCE_API_BLOCKED":"SOURCE_API_PASS_NATIVE_PENDING",
    reviewer:"Root95",reviewer_agent:"/root",source_author:"Incoming / incoming_repair_gate",independent_of_source_author:true,
    reviewed_commit:I.commit,source_documentary_snapshot:I.commit,module:I.module,endpoints:I.names.map(n=>I.module+"."+n),
    source:pin(s,I.source.sha,I.commit,I.sourcePath),audit:pin(a,I.audit.sha,I.commit,I.auditPath),
    imports:["P196.Foundations.LychrelDigitSums"],full_public_types:types,full_expanded_types:auditTypes,
    raw_public_types:raws,raw_expanded_types:rawAudits,
    full_expanded_audit_matches_public_type_byte_for_byte:Object.keys(types).every(k=>types[k]===auditTypes[k]),
    raw_source_audit_types_equal:false,type_rendering:"Complete raw theorem/example types preserved; trimming only declaration-leading/trailing whitespace produces byte-identical full types. No abbreviation expansion is needed.",
    type_pins:typePins,explicit_argument_counts:counts,public_argument_counts:counts,argument_order:orders,audit_applications:apps,
    source_axiom_commands:I.names.map(n=>"#print axioms "+I.module+"."+n),audit_axiom_commands:I.names.map(n=>"#print axioms "+I.module+"."+n),
    source_axiom_commands_inside_namespace:true,required_future_native_axiom_allowlist:["propext","Quot.sound","Classical.choice"],
    native_axiom_output_status:"NOT_YET_EXECUTED",checks_passed:checks.filter(x=>x.pass).length,checks_failed:blockers.length,blockers,
    findings:I.findings,reused_helpers:[{name:"folded_step",byte_identical:privateDecl(s,"folded_step")===privateDecl(donor,"folded_step"),source_git_blob:I.donor.sha,source_bytes:I.expected.donor.bytes,source_sha256:I.expected.donor.sha256}],
    original_caller_attachment:"OUTSTANDING: Source35/Original81 existential projection and width transfer are not in either public theorem.",
    scalar_case_accounting:{status:"BOUNDED_SANITY_ONLY_NOT_LEAN_ACCEPTANCE",nongrowing:{predicate:"Exact fifth_scalar premises",bounds:"X,Y,Z=0..9; r,s,t,c,e=0..1",assignments:ngCount,satisfying_rows:ng,counterexamples:ngBad},growing:{predicate:"Exact growing_fifth_scalar premises",bounds:"A=0..18; J,e,w,H=0..1",assignments:gCount,satisfying_rows:growth,projected_e_w_H_A:projected,counterexamples:gBad}},
    source_correction_required:false,source_or_audit_edits_by_reviewer:false,native_acceptance:false,native_executions:0,
    occurrence_claim:false,whole_arm_exclusion_claim:false,original196_status:"UNDECIDED",
    operations:{saved_source_reads:true,original_endpoint_requests:0,accepted_proof_recompiles:0,accepted_proof_replays:0,ref_mutations:0},
    verification_files:{checks:I.reviewPrefix+"/CHECKS.json",verifier:I.reviewPrefix+"/review_source.js",inputs:I.reviewPrefix+"/REVIEW_INPUTS.json"},
    limitations:["No Lean elaboration or kernel replay has occurred for this candidate.","The complete Source35 donor was read only to authenticate the reused local helper; its overall original-orbit attachment is not accepted here.","The full Original81 body was not independently read in this review; the new conditional theorems import only the accepted Foundation and do not depend on that attachment.","Growing-parent width L>=5 remains explicit; width W>=5 for the three nongrowing rows alone does not discharge it.","The five correlated bit projections are necessary local conditions, not actual orbit occurrences."],
    checks
  };
}
