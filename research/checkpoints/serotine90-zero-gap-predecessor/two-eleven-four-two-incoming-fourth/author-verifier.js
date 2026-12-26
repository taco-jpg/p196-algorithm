function verify(input) {
  const H = new Function(input.hash_source+"return {git,bytes};")();
  const checks=[];
  function check(name,condition,detail=null){if(!condition)throw Error("FAIL: "+name);checks.push({name,pass:true,...(detail===null?{}:{detail})});}
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const count=(s,t)=>s.split(t).length-1;
  const header=new Function("return ("+input.header_extractor_source+");")();
  const argNames=new Function("return ("+input.argument_parser_source+");")();
  const g=input.files.generic.text,n=input.files.numeric.text;
  const api=JSON.parse(input.files.api.text),inv=input.inverse;
  check("explicit source-only execution status",input.execution.native===0 && input.execution.provider===0 && input.execution.payload===0 && input.execution.refs===0 && input.execution.graph_census===0);
  for(const [key,file]of Object.entries(input.files))
    check("exact "+key+" Git identity",H.git(file.text)===file.git_blob,{bytes:H.bytes(file.text).length});
  check("exact generic source baseline",H.git(input.baselines.generic)==="92095f367f64ef593bdc4be36d8953e15aaa6f56");
  check("exact numeric source baseline",H.git(input.baselines.numeric)==="a721abf6a487bf1b5b31e2ccbb5b186e5252f22d");
  const imports=s=>[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
  check("Foundation-only generic import",same(imports(g),["P196.Foundations.LychrelDigitSums"]));
  check("numeric imports only new generic",same(imports(n),[api.ordered_sources[0].module]));
  check("no forbidden proof commands",![g,n].some(s=>/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|elab|run_tac)\b/.test(s)));
  check("ordinary proof options retained",[g,n].every(s=>s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")&&s.includes("set_option maxRecDepth 100000")&&s.includes("set_option maxHeartbeats 2000000")));
  check("one nonempty nine-field public support definition",Object.keys(api.support_definitions).length===1&&api.support_definitions.TwoElevenFourNongrowthProfile.startsWith("def TwoElevenFourNongrowthProfile ")&&count(api.support_definitions.TwoElevenFourNongrowthProfile,"∧")===8&&g.includes(api.support_definitions.TwoElevenFourNongrowthProfile));
  check("exact public endpoint order",same(api.public_endpoints.map(x=>x.endpoint),["two_incoming_two_eleven_four_fourth_cases","two_reverse_add_two_eleven_four_fourth_cases","actual196_two_eleven_four_fourth_cases"]));
  check("full arities 12/9/9 and total30",same(api.public_endpoints.map(x=>x.arity),[12,9,9])&&api.total_explicit_arguments===30);
  for(let i=0;i<api.public_endpoints.length;i++){
    const e=api.public_endpoints[i],s=i===0?g:n,audit=i===0?input.files.genericAudit.text:input.files.numericAudit.text;
    check("full exact header and proof boundary "+e.endpoint,header(s,e.endpoint)===e.header&&count(s,e.header+" := by")===1);
    check("all explicit arguments "+e.endpoint,same(argNames(e.header),e.explicit_arguments)&&e.explicit_arguments.length===e.arity);
    check("full imported example "+e.endpoint,count(audit,e.header.replace("theorem "+e.endpoint,"example")+" := by")===1&&audit.includes("exact "+e.endpoint+" "+e.explicit_arguments.join(" "))&&count(audit,"#print axioms "+e.qualified_endpoint)===1);
    check("exact five-value result "+e.endpoint,same([...e.result_type.matchAll(/= (\d+)/g)].map(x=>Number(x[1])),[9,15,16,17,18]));
  }
  check("source prints1/2 separate from full audits",count(g,"#print axioms ")===1&&count(n,"#print axioms ")===2&&same(api.source_print_counts,[1,2])&&same(api.selected_full_audit_counts,[1,2]));
  check("generic SAME full join and width-four target",api.public_endpoints[0].header.includes("(hVQ : nextWidth v V = Q)")&&api.public_endpoints[0].header.includes("(hvq : ∀ i, i < Q → nextColumns v V i = q i)")&&api.public_endpoints[0].header.includes("(hW : 4 ≤ nextWidth q Q)"));
  check("numeric and actual width4 without fourth premise",api.public_endpoints.slice(1).every(e=>e.header.includes("(hL : 4 ≤ L)")&&!e.explicit_arguments.includes("h3")));
  check("actual age2 and supplied canonical representative",api.public_endpoints[2].header.includes("(hk : 2 ≤ k)")&&api.public_endpoints[2].header.includes("(hd : Canonical (orbit 196 k) d L)"));
  for(const h of input.copied.copied_exact_declarations){
    const old=h.source_blob.startsWith("92095")?input.baselines.generic:input.baselines.numeric;
    const current=h.source_blob.startsWith("92095")?g:n;
    check("exact copied helper "+h.name,!!h.source_declaration&&H.git(h.source_declaration)===h.declaration_git_blob&&count(old,h.source_declaration)===1&&count(current,h.source_declaration)===1);
  }
  function verifyPair(r){
    let s=r.before;
    if(H.git(s)!==r.before_git_blob)throw Error("inverse initial identity");
    for(const st of r.stages){
      if(H.git(s)!==st.before_git_blob||st.positions.length!==st.occurrences)throw Error("stage before");
      for(let i=st.positions.length-1;i>=0;i--){const p=st.positions[i];if(s.slice(p,p+st.old.length)!==st.old)throw Error("old position");s=s.slice(0,p)+st.new+s.slice(p+st.old.length);}
      if(H.git(s)!==st.after_git_blob)throw Error("stage after");
    }
    if(s!==r.after||H.git(s)!==r.after_git_blob)throw Error("forward pair");
    for(let k=r.stages.length-1;k>=0;k--){
      const st=r.stages[k];
      if(H.git(s)!==st.after_git_blob)throw Error("reverse identity");
      const positions=st.positions.map((p,i)=>p+i*(st.new.length-st.old.length));
      for(let i=positions.length-1;i>=0;i--){const p=positions[i];if(s.slice(p,p+st.new.length)!==st.new)throw Error("new position");s=s.slice(0,p)+st.old+s.slice(p+st.new.length);}
      if(H.git(s)!==st.before_git_blob)throw Error("reverse after");
    }
    if(s!==r.before)throw Error("reverse pair");
    return true;
  }
  for(const f of inv.full_file_creations)check("full creation/inverse "+f.name,verifyPair(f)&&f.after===input.files[f.name].text);
  check("whole numeric source11-stage inverse",verifyPair(inv.whole_numeric_derivation)&&inv.whole_numeric_derivation.stages.length===11&&inv.whole_numeric_derivation.before===input.baselines.numeric&&inv.whole_numeric_derivation.after===n);
  for(const [key,r]of Object.entries(inv.component_derivations))
    check("exact component inverse "+key,verifyPair(r)&&input.baselines.generic.includes(r.before)&&g.includes(r.after));
  check("complete34 source derivation stages",inv.full_file_creations.reduce((z,x)=>z+x.stages.length,0)+inv.whole_numeric_derivation.stages.length+Object.values(inv.component_derivations).reduce((z,x)=>z+x.stages.length,0)===34);
  check("short source width3 excluded by inner mirror",g.includes("have hindex : L+1-1-1 = 2 := by omega")&&g.includes("columnSum_symmetric (extended q L) (L+1) 1 (by omega)")&&g.includes("rw [hv1, hv2] at hm"));
  check("internal width4 derived before arbitrary fourth emission",g.includes("have hV3 : V = 3 := by omega")&&g.includes("growing_one_five_twelve_fourth_lower v V hv hV hvG hv0 hv1 hv2"));
  check("nearest reflected cut3 bound and low3 actually used",g.includes("rw [qh3] at ht3")&&g.includes("rw [ql3] at he3")&&g.includes("terminal_fourth_cases (q 3) (carry q (Q-4))"));
  check("growing delayed term preserved",g.includes("(q i + carry q (L-(i+1))) % 10")&&g.includes("(q 2 + carry q (L-3)) % 10 at ge3"));
  check("two actual canonical predecessor calls preserved",count(n,"canonical_step_pair_predecessor (orbit n 1) d L")===1&&count(n,"canonical_step_pair_predecessor n a A hn ha")===1&&n.includes("fun i hi => (hab i hi).symm"));
  check("numeric fourth transported through complete join",n.includes("hda 3 (by omega)")&&n.includes("simpa only [← hfourth] using hcases"));
  check("actual orbit_add and positive earlier seed preserved",n.includes("(LychrelCertificates.orbit_add 196 (k-2) 2).symm")&&n.includes("DecimalDigits.orbit_positive 196 (by decide) (k-2)")&&n.includes("have hage : k-2+2 = k := by omega"));
  const scalar=new Function(input.scalar_verifier_source+"return scalarEvidence();")();
  check("complete local scalar evidence reproduces",same(scalar,input.scalar_evidence));
  check("bounded754 positions, no graph/census",scalar.positions===754&&scalar.queries.length===9&&same(scalar.accepted_counts,[1,1,1,0,2,4,8,152,5]));
  check("nearest profile1/5/12 and actual ports",same(scalar.queries.slice(0,3).map(q=>q.rows[0]),[
    {x:1,low:0,high:0,right:0,low_next:0,output:2},
    {x:5,low:0,high:0,right:1,low_next:0,output:11},
    {x:12,low:0,high:1,right:0,low_next:1,output:4}]));
  check("positive NG incoming outer1 rejected",scalar.queries[3].rows.length===0);
  check("earlier growing first two coefficient alternatives",same([...new Set(scalar.queries[5].rows.map(x=>x.x))],[4,13])&&scalar.queries[4].rows.every(x=>x.x===10&&x.low_next===1));
  check("earlier third8/17 and delayed fourth lower7",same([...new Set(scalar.queries[6].rows.map(x=>x.x))].sort((a,b)=>a-b),[8,17])&&scalar.delayed_lower===7&&scalar.queries[7].rows.every(x=>x.output>=7));
  check("terminal five alternatives and rejected9/right1",same(scalar.terminal_values,[9,15,16,17,18])&&same(scalar.queries[8].rows.map(x=>[x.x,x.right,x.output]),[[7,0,15],[7,1,16],[8,0,17],[8,1,18],[9,0,9]]));
  check("novelty exact saved input",H.git(input.novelty_text)==="67aaa9a72ff17c5effbbf84e7b2be781b5010b81");
  return {schema:"p196-two-eleven-four-author-checks-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",check_count:checks.length,checks,scalar_positions:scalar.positions,stage_count:34,full_creation_pairs:6,exact_copied_helpers:5,public_arities:[12,9,9],total_explicit_arguments:30,native_executed:false,proof_elaboration_tested:false,source_pins:[input.files.generic.git_blob,input.files.numeric.git_blob]};
}
