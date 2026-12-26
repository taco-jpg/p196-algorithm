function verifyRefinement(input) {
  const H=new Function(input.hash_source+"return {git,bytes};")();
  const header=new Function("return ("+input.header_extractor_source+")")();
  const argNames=new Function("return ("+input.argument_parser_source+")")();
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),count=(s,t)=>s.split(t).length-1;
  const checks=[];
  function check(name,ok,detail=null){if(!ok)throw Error("FAIL: "+name);checks.push({name,pass:true,...(detail===null?{}:{detail})});}
  const g=input.files.generic.text,n=input.files.numeric.text,api=JSON.parse(input.files.api.text),inv=input.inverse;
  check("source-only task execution",Object.values(input.execution).every(x=>x===0));
  for(const [name,x]of Object.entries(input.files))check("exact "+name+" identity",H.git(x.text)===x.git_blob,{bytes:H.bytes(x.text).length});
  check("exact original10599 source",H.git(input.parent_generic)==="37ea4aad1ae90e2a65699c4c32abfac387da3ad4");
  check("exact new2/11/4 source",H.git(input.parent_fourth)==="3d66c0a81043ccf8b7ace5e75cc9f54ab3d4a463");
  check("exact four-row canonical template",H.git(input.numeric_baseline)==="e0f8a44d2559c5ec7a098029d51fbc0a0924bf3c");
  const imports=s=>[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
  check("generic has exactly two direct public imports",same(imports(g),api.ordered_sources[0].direct_imports)&&imports(g).length===2);
  check("numeric imports only new generic",same(imports(n),[api.ordered_sources[0].module]));
  check("no frozen9 numeric template import",!imports(n).some(x=>x.includes("ZeroNineIncomingReturn")));
  check("no unsafe proof or adapter commands",![g,n].some(s=>/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|elab|run_tac)\b/.test(s)));
  check("ordinary proof options preserved",[g,n].every(s=>s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")&&s.includes("set_option maxRecDepth 100000")&&s.includes("set_option maxHeartbeats 2000000")));
  const endpoints=api.public_endpoints;
  check("exact23/10/10 interfaces",same(endpoints.map(x=>x.arity),[23,10,10])&&api.total_explicit_arguments===43);
  for(let i=0;i<endpoints.length;i++){
    const e=endpoints[i],s=i===0?g:n,audit=i===0?input.files.genericAudit.text:input.files.numericAudit.text;
    check("full public header "+e.endpoint,header(s,e.endpoint)===e.header&&count(s,e.header+" := by")===1);
    check("explicit argument order "+e.endpoint,same(argNames(e.header),e.explicit_arguments)&&e.explicit_arguments.length===e.arity);
    check("complete imported example "+e.endpoint,count(audit,e.header.replace("theorem "+e.endpoint,"example")+" := by")===1&&audit.includes("exact "+e.endpoint+" "+e.explicit_arguments.join(" ")));
    check("qualified axiom audit "+e.endpoint,count(audit,"#print axioms "+e.qualified_endpoint)===1);
  }
  check("source print and selected audit counts1/2",same(api.source_print_counts,[1,2])&&same(api.selected_full_audit_counts,[1,2])&&count(g,"#print axioms ")===1&&count(n,"#print axioms ")===2);
  const defs=api.support_definitions;
  check("all four new support definitions are named and nonempty",Object.keys(defs).length===4&&Object.entries(defs).every(([name,text])=>text.startsWith("def "+name+" ")&&text.length>100));
  for(const [name,text]of Object.entries(defs))check("exact support definition "+name,count(name==="CanonicalFourIncoming"?n:g,text)===1);
  const oldTail=input.parent_definitions.SecondTail;
  const oldClauses=oldTail.slice(oldTail.indexOf(" :=\n")+4).split(" ∨\n");
  const newClauses=defs.RefinedSecondTail.slice(defs.RefinedSecondTail.indexOf(" :=\n")+4).split(" ∨\n");
  check("six original to four retained clauses",oldClauses.length===6&&newClauses.length===4);
  check("retained original clauses2/3/5/6 byte-exact",same(newClauses,[1,2,4,5].map(i=>oldClauses[i]))&&same(api.retained_tail_clauses.map(x=>x.original_ordinal),[2,3,5,6]));
  check("removed only original clauses1/4",same(api.removed_tail_clauses.map(x=>x.clause),[oldClauses[0],oldClauses[3]]));
  check("retained eight conjuncts per correlated tail",newClauses.every(x=>count(x,"∧")===7));
  const parsed=newClauses.map(x=>[...x.matchAll(/(?:\(|∧)\s*[ab] [23] = (\d+)/g)].map(m=>Number(m[1])));
  check("four coefficient profiles remain correlated",same(parsed,[[9,9,9,4],[9,9,9,9],[9,14,9,6],[14,14,6,17]]));
  check("nearest third14 branch retained",newClauses[3].includes("a 2 = 14 ∧ a 3 = 14 ∧ b 2 = 6 ∧ b 3 = 17")&&newClauses[3].includes("carry b (B-3) = 1 ∧ carry b (B-4) = 0"));
  check("every common SecondProfile field preserved",defs.RefinedSecondProfile===input.parent_definitions.SecondProfile.replace("def SecondProfile","def RefinedSecondProfile").replace("SecondTail b a B","RefinedSecondTail b a B"));
  check("nearest-growing and other outer result fields unchanged",defs.FourIncomingRefinement===input.parent_definitions.TwoIncomingCases.replace("def TwoIncomingCases","def FourIncomingRefinement").replace("SecondProfile b a B","RefinedSecondProfile b a B"));
  check("generic retains all four admissibilities",["(hv : Admissible V v)","(hc : Admissible C c)","(hb : Admissible B b)","(ha : Admissible A a)"].every(x=>endpoints[0].header.includes(x)));
  check("all three explicit internal widths and joins retained",["(hVC : nextWidth v V = C)","(hvc : ∀ i, i < C → nextColumns v V i = c i)","(hCB : nextWidth c C = B)","(hcb : ∀ i, i < B → nextColumns c C i = b i)","(hBA : nextWidth b B = A)","(hba : ∀ i, i < A → nextColumns b B i = a i)"].every(x=>endpoints[0].header.includes(x)));
  check("target width4 and10/5/9/9 unchanged",endpoints[0].header.includes("(hW : 4 ≤ nextWidth a A)")&&[10,5,9,9].every((v,i)=>endpoints[0].header.includes("(h"+i+" : nextColumns a A "+i+" = "+v+")")));
  check("old public two-incoming theorem applied once",count(g,"have hold := two_incoming_ten_five_nine_nine_cases")===1&&g.includes("b a B A hb ha hBA hba hW h0 h1 h2 h3"));
  check("new full12 theorem applied on SAME v/c/b chain",count(g,"have hfourth := two_incoming_two_eleven_four_fourth_cases")===1&&g.includes("v c V C hv hc hVC hvc")&&g.includes("(by simpa only [hCB] using hB)")&&g.includes("((hcb 2 (by omega)).trans hb2)")&&g.includes("have hsame : nextColumns c C 3 = b 3 := hcb 3 (by omega)"));
  check("only4/7 fourth alternatives are pruned",g.includes("have hprune : b 2 = 4 → b 3 ≠ 4 ∧ b 3 ≠ 7")&&g.includes("exact False.elim ((hprune hb2).1 hb3)")&&g.includes("exact False.elim ((hprune hb2).2 hb3)"));
  check("exclusion uses already-proved five-value set only",[4,7].every(v=>![9,15,16,17,18].includes(v))&&input.parent_fourth.includes("nextColumns q Q 3 = 18 := by"));
  check("all surviving tail proof terms directly retained",["exact Or.inl h2","exact Or.inr (Or.inl h3)","exact Or.inr (Or.inr (Or.inl h5))","exact Or.inr (Or.inr (Or.inr h6))"].every(x=>g.includes(x)));
  check("nearest-growing proof branch unchanged",g.includes("· exact Or.inl hG"));
  const ch=inv.copied_helper;
  check("canonical transport helper byte-exact",H.git(ch.declaration)===ch.git_blob&&input.numeric_baseline.includes(ch.declaration)&&count(n,ch.declaration)===1);
  const ctor="exact ⟨a, A, b, B, c, C, v, V, ha, hb, hc, hv,\n    haAdm, hbAdm, hcAdm, hvAdm, hAL, hda, hBA, hba, hCB, hcb, hVC, hvc, hreturn⟩";
  check("complete25-slot canonical constructor unchanged",input.numeric_baseline.includes(ctor)&&n.includes(ctor));
  check("eight same canonical witnesses retained",defs.CanonicalFourIncoming.includes("∃ a A b B c C v V,"));
  check("all four canonical times retained",["Canonical (orbit n 3) a A","Canonical (orbit n 2) b B","Canonical (orbit n 1) c C","Canonical n v V"].every(x=>defs.CanonicalFourIncoming.includes(x)));
  check("all sixteen canonical and physical facts retained",count(defs.CanonicalFourIncoming,"Admissible ")===4&&count(defs.CanonicalFourIncoming,"nextWidth ")===4&&count(defs.CanonicalFourIncoming,"∀ i, i < ")===4&&count(defs.CanonicalFourIncoming,"∧")===16);
  const construction=s=>s.slice(s.indexOf("  obtain ⟨a, A, ha, haAdm"),s.indexOf("  have hreturn :="));
  check("complete four-call construction and orientation conversions exact",construction(input.numeric_baseline)===construction(n)&&count(construction(n),"canonical_step_pair_predecessor ")===4);
  check("four-row generic call order exact",n.includes("(columnSum v V) (columnSum c C) (columnSum b B) (columnSum a A)\n    V C B A hvAdm hcAdm hbAdm haAdm hVC hvc hCB hcb hBA hba"));
  check("numeric supplied target and width4 preserved",endpoints[1].header.includes("(hd : Canonical (orbit n 4) d L)")&&endpoints[1].header.includes("(hL : 4 ≤ L)"));
  check("actual supplied target and age4 only",endpoints[2].header.includes("(hk : 4 ≤ k)")&&endpoints[2].header.includes("(hd : Canonical (orbit 196 k) d L)")&&endpoints[2].header.includes("(hL : 4 ≤ L)"));
  const age=s=>s.slice(s.indexOf("  have hage : k-4+4"),s.indexOf("  exact four_reverse_add_",s.indexOf("  have hage : k-4+4")));
  check("orbit_add age proof byte-exact",age(input.numeric_baseline)===age(n)&&age(n).includes("(LychrelCertificates.orbit_add 196 (k-4) 4).symm"));
  function pair(r){let s=r.before;if(H.git(s)!==r.before_git_blob)throw Error("before");
    for(const t of r.stages){if(H.git(s)!==t.before_git_blob||t.positions.length!==t.occurrences)throw Error("stage before");
      for(let i=t.positions.length-1;i>=0;i--){const p=t.positions[i];if(s.slice(p,p+t.old.length)!==t.old)throw Error("position");s=s.slice(0,p)+t.new+s.slice(p+t.old.length);}
      if(H.git(s)!==t.after_git_blob)throw Error("stage after");}
    if(s!==r.after||H.git(s)!==r.after_git_blob)throw Error("forward");
    for(let k=r.stages.length-1;k>=0;k--){const t=r.stages[k],p=t.positions.map((x,i)=>x+i*(t.new.length-t.old.length));if(H.git(s)!==t.after_git_blob)throw Error("reverse before");
      for(let i=p.length-1;i>=0;i--){if(s.slice(p[i],p[i]+t.new.length)!==t.new)throw Error("reverse position");s=s.slice(0,p[i])+t.old+s.slice(p[i]+t.new.length);}
      if(H.git(s)!==t.before_git_blob)throw Error("reverse after");}
    if(s!==r.before)throw Error("inverse");return true;}
  for(const r of inv.full_file_creations)check("complete creation/inverse "+r.name,pair(r)&&r.after===input.files[r.name].text);
  check("whole numeric eight-stage inverse",pair(inv.whole_numeric_derivation)&&inv.whole_numeric_derivation.stages.length===8&&inv.whole_numeric_derivation.before===input.numeric_baseline&&inv.whole_numeric_derivation.after===n);
  for(const [key,r]of Object.entries(inv.component_derivations))check("exact definition inverse "+key,pair(r));
  check("complete22 source stages",inv.full_file_creations.reduce((z,r)=>z+r.stages.length,0)+inv.whole_numeric_derivation.stages.length+Object.values(inv.component_derivations).reduce((z,r)=>z+r.stages.length,0)===22);
  check("no new scalar census or native claim",api.new_scalar_census===false&&api.scalar_reproof===false&&api.native_execution===false&&api.frozen_nine_source_gate_unchanged===true);
  return {schema:"p196-ten-five-nine-nine-four-incoming-refinement-author-checks-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",check_count:checks.length,checks,full_public_arities:[23,10,10],total_explicit_arguments:43,source_stages:22,full_creation_pairs:6,selected_original_tail_ordinals:[2,3,5,6],removed_original_tail_ordinals:[1,4],new_scalar_queries:0,native_executed:false,lean_elaboration_tested:false};
}
