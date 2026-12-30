function verifyMatchedFollowing408ScalarRepairSource(input,U) {
  const checks=[];
  const check=(id,condition,detail)=>{checks.push({id,pass:condition===true,detail:detail===undefined?null:detail});};
  const ident=w=>U.rawIdentity(U.utf8Encode(w.body,U.LIMITS.logical_record_bytes));
  const same=(a,b)=>U.equalLosslessValues(a,b);
  const norm=s=>s.replace(/\s+/g,"");
  const pins={
    original_source:"a15b98453f9303d33bbea5c3b0eab16cf9592e22",
    candidate_source:"2fb40a23f1812868accfac2f7af4dd9a6e1742ce",
    audit:"aa36c6d1a93c65f3f84f19eaa4a8fda9b88ff1a2",
    foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",
    inverse:"0d65544826df383e11b25cfe41bfe71236c549dc",
    original_attempt:"6b9173ee601c86feb12d1c1a520209d6ea3805ed",
    original_stage:"460e0ec27ba67e93c7cef1e1a9c517b07619321a",
    original_process:"4109d9c80a4ca76e017d8494fb5d6a461718fd14"
  };
  check("input_schema",input.schema==="p196-actual408-matched-following-source-review-input-v1");
  for(const [role,pin]of Object.entries(pins)){
    const w=input.artifacts[role],r=ident(w);
    check("whole_identity_"+role,same(r,w.record)&&r.computed_git_blob===pin,r);
  }
  for(const [role,w]of Object.entries(input.artifacts))if(!(role in pins))
    check("support_identity_"+role,same(ident(w),w.record),w.record);
  const original=input.artifacts.original_source.body,source=input.artifacts.candidate_source.body,audit=input.artifacts.audit.body;
  const names=["high_seventeen_double_zero_matched_two_column","high_seventeen_double_zero_matched_third_column"];
  const namespace="P196.Direct196Nongrowth.HighSeventeenDoubleZeroMatchedFollowing";
  function header(s,name){const a=s.indexOf("theorem "+name+"\n");const b=s.indexOf(" := by",a);if(a<0||b<0)throw Error("Missing theorem "+name);return s.slice(a,b);}
  function binders(h){
    let i=h.indexOf("\n")+1;const out=[];
    while(/\s/.test(h[i]||""))i++;
    while(h[i]==="("){
      const a=++i;let depth=1;
      while(i<h.length&&depth){if(h[i]==="(")depth++;else if(h[i]===")")depth--;if(depth)i++;}
      const g=h.slice(a,i);let c=-1,d=0;
      for(let j=0;j<g.length;j++){if(g[j]==="(")d++;else if(g[j]===")")d--;else if(g[j]===":"&&d===0){c=j;break;}}
      if(c<0)throw Error("Malformed binder");
      const type=g.slice(c+1).trim();for(const name of g.slice(0,c).trim().split(/\s+/))out.push({name,type});
      i++;while(/\s/.test(h[i]||""))i++;
    }
    if(h[i]!==":")throw Error("Missing result delimiter");
    return {arguments:out,result:h.slice(i+1).trim()};
  }
  const auditBlocks=[...audit.matchAll(/^example\b/gm)].map((m,i,a)=>{
    const end=i+1<a.length?a[i+1].index:audit.length;return audit.slice(m.index,end);
  });
  const publicStatements=[];
  for(let i=0;i<2;i++){
    const old=header(original,names[i]),now=header(source,names[i]),parsed=binders(now);
    check("literal_public_header_"+(i+1),now===old);
    check("full_argument_count_"+(i+1),parsed.arguments.length===[30,31][i],parsed.arguments.map(x=>x.name));
    const ab=auditBlocks[i],ah=ab.slice(0,ab.indexOf(" := by"));
    check("literal_full_audit_header_"+(i+1),norm(now.replace("theorem "+names[i],"example"))===norm(ah));
    const call=ab.match(/^\s*exact (.+)$/m)?.[1];
    check("audit_complete_caller_"+(i+1),call===namespace+"."+names[i]+" "+parsed.arguments.map(x=>x.name).join(" "));
    check("audit_genuine_query_"+(i+1),ab.includes("#print axioms "+namespace+"."+names[i]));
    publicStatements.push({name:names[i],public_header:now,...parsed});
  }
  check("exact_public_declaration_set",same([...source.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),names));
  check("exact_source_query_set",same([...source.matchAll(/^#print axioms (\w+)/gm)].map(x=>x[1]),names));
  check("foundation_only_import",same(source.match(/^import .+$/gm),original.match(/^import .+$/gm))&&source.match(/^import .+$/gm).length===1);
  check("all_options_literal",same(source.match(/^set_option .+$/gm),original.match(/^set_option .+$/gm)));
  check("namespace_literal",source.includes("namespace "+namespace+"\n")&&source.endsWith("end "+namespace+"\n"));
  check("no_proof_bypass",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(source.replace(/^#print axioms .+$/gm,"")));
  check("no_higher_caps",source.includes("set_option maxHeartbeats 4000000")&&source.includes("set_option maxRecDepth 100000"));
  const declarations=[...source.matchAll(/^(?:private )?(?:theorem|def) (\w+)/gm)].map((m,i,a)=>({name:m[1],text:source.slice(m.index,i+1<a.length?a[i+1].index:source.length)}));
  const solverDeclarations=declarations.filter(x=>/\bomega\b/.test(x.text));
  for(const d of solverDeclarations){
    check("scalar_only_solver_"+d.name,!/(?:Nat\s*→\s*Nat|\bcarry\b|\bbackCarry\b|\bnextColumns\b|\bAdmissible\b)/.test(d.text));
    check("private_solver_"+d.name,d.text.startsWith("private theorem "));
  }
  for(const n of names)check("no_public_solver_"+n,!/\bomega\b/.test(declarations.find(x=>x.name===n).text));
  check("no_solver_in_function_wrappers",["back_bit","growing_balance","nongrowing_balance","column_constraints","scalar_step_at"].every(n=>!/\bomega\b/.test(declarations.find(x=>x.name===n).text)));
  check("scalar_column_definition",source.includes("x ≤ 18 ∧ l ≤ 1 ∧ u ≤ 1 ∧ r ≤ 1 ∧ s ≤ 1 ∧\n  10 * u ≤ x + l ∧ x + l ≤ 10 * u + 9 ∧\n  10 * r ≤ x + s ∧ x + s ≤ 10 * r + 9"));
  check("scalar_step_definition",source.includes("ScalarColumn x l u r s ∧ y + 10 * (u + r) = 2 * x + l + s"));
  check("foundation_column_bridge",source.includes("(column_equation q i) (back_column_equation q L i ha.2.2.2.1 hi)")&&source.includes("⟨column_constraints q L i ha hi, nongrowing_balance q L i ha hi hGrow⟩"));
  const columns=[];
  for(let x=0;x<=18;x++)for(let l=0;l<=1;l++)for(let s=0;s<=1;s++){
    const u=Math.floor((x+l)/10),r=Math.floor((x+s)/10);
    if(u<=1&&r<=1)columns.push({x,l,u,r,s});
  }
  check("complete_scalar_column_domain",columns.length===76);
  const inverseDeclarations=declarations.filter(x=>x.name.startsWith("step_inverse_"));
  check("inverse_count",inverseDeclarations.length===28);
  for(const d of inverseDeclarations){
    const h=d.text.slice(0,d.text.indexOf(" := by"));
    const m=h.match(/\(h : ScalarStep x (\d+) u (\d+) s (\d+)\)/);
    if(!m)throw Error("Bad inverse header "+d.name);
    const [l,r,y]=m.slice(1).map(Number);
    const claimed=[...h.matchAll(/\(x = (\d+) ∧ u = (\d+) ∧ s = (\d+)\)/g)].map(x=>x.slice(1).map(Number).join(",")).sort();
    const actual=columns.filter(c=>c.l===l&&c.r===r&&y+10*(c.u+r)===2*c.x+l+c.s).map(c=>[c.x,c.u,c.s].join(",")).sort();
    check("exhaustive_inverse_"+d.name,same(actual,claimed)&&(!actual.length?h.endsWith("False"):true),{valid_scalar_rows:actual.length});
    check("bounded_four_port_branches_"+d.name,d.text.includes("rcases huc with hu0 | hu1 <;> rcases hsc with hs0 | hs1 <;> omega"));
  }
  function forwardChain(low,back,outputs,cap){
    let states=[{rows:[],next:null}];
    for(let i=0;i<4;i++){
      const n=[];
      for(const st of states)for(const c of columns){
        if(c.l!==low[i]||c.r!==back[i]||(i&&c.x!==st.next))continue;
        const y=2*c.x+c.l+c.s-10*(c.u+c.r);
        if(y<0)continue;
        n.push({rows:[...st.rows,c],next:y});
      }
      states=n;
    }
    return states.filter(x=>outputs.includes(x.next)&&(cap===null||x.rows[0].x<=cap)).map(x=>({f:x.next,rows:x.rows}));
  }
  const configNames=["chain_first","chain_next_12","chain_next_9","chain_next_14","chain_next_13","chain_third_13","chain_third_14"];
  const derived={};
  for(const name of configNames){
    const d=declarations.find(x=>x.name===name),h=d.text.slice(0,d.text.indexOf(" := by"));
    const rowMatches=[...h.matchAll(/\(h([KJCB]) : ScalarStep ([kjcb]) (\d+) u[kjcb] (\d+) s[kjcb] ([kjcby])\)/g)];
    check("four_step_header_"+name,rowMatches.length===4&&rowMatches.map(x=>x[1]).join("")==="KJCB");
    const low=rowMatches.map(x=>Number(x[3])),back=rowMatches.map(x=>Number(x[4]));
    const hy=h.match(/\(hy : ([^)]+)\)/)?.[1],outputs=[...hy.matchAll(/y = (\d+)/g)].map(x=>Number(x[1]));
    const cm=h.match(/\(hmax : k ≤ (\d+)\)/),cap=cm?Number(cm[1]):null;
    const actual=forwardChain(low,back,outputs,cap),tuple=x=>[x.f,...x.rows.map(r=>r.x),...x.rows.map(r=>r.u),...x.rows.map(r=>r.s)].join(",");
    const re=/\(y = (\d+) ∧ k = (\d+) ∧ j = (\d+) ∧ c = (\d+) ∧ b = (\d+) ∧ uk = (\d+) ∧ uj = (\d+) ∧ uc = (\d+) ∧ ub = (\d+) ∧ sk = (\d+) ∧ sj = (\d+) ∧ sc = (\d+) ∧ sb = (\d+)\)/g;
    const claims=[...h.matchAll(re)].map(x=>x.slice(1).map(Number).join(",")).sort(),computed=actual.map(tuple).sort();
    check("forward_chain_complete_"+name,same(computed,claims),{branches:actual.length,outputs,cap});
    check("composition_no_omega_"+name,!/\bomega\b/.test(d.text)&&/step_inverse_/.test(d.text));
    derived[name]=actual;
  }
  let pairCases=0,pairOK=true;
  for(let a=1;a<=8;a++)for(const p of columns)if(p.x===a||p.x===a+9){pairCases++;if(p.x+p.u!==a+10*p.r)pairOK=false;}
  check("paired_predecessor_identity_complete",pairOK,{cases:pairCases,identity:"p + low_next = a + 10 * back_current"});
  const boundOK=columns.every(c=>{const delta=c.x+c.r-10*c.u;return -1<=delta&&delta<=10;});
  check("growth_range_translation_complete",boundOK,{formula:"-1 <= k-a = x+r-10u <= 10",cases:columns.length});
  let growthCases=0,growthOK=true;
  for(let d=1;d<=8;d++)for(const c of columns)if(d+10*c.u===c.x+c.r){growthCases++;if(c.x!==d&&c.x!==d+9)growthOK=false;}
  check("growth_pair_value_complete",growthOK,{cases:growthCases,range:"1 <= d <= 8"});
  check("low_small_complete",columns.filter(c=>c.x<=8).every(c=>c.u===0));
  check("low_large_complete",columns.filter(c=>c.x>=10).every(c=>c.u===1));
  const twoCases=[];
  for(const first of derived.chain_first){
    const k=first.rows[0].x,next=derived["chain_next_"+k];
    check("unique_following_branch_"+k,next.length===1&&next[0].f===9&&next[0].rows[3].x===14&&next[0].rows[3].s===0);
    const kn=next[0].rows[0].x,models=[];
    for(const p of columns.filter(x=>x.x===6||x.x===15))
      for(const x of columns.filter(x=>x.l===p.u&&x.r===p.s))
        if(k+10*(x.u+p.r)===x.x+p.x+x.l+x.r)
          for(const z of columns.filter(z=>z.l===x.u&&z.r===x.s))
            if(kn+10*(z.u+x.r)===z.x+x.x+z.l+z.r)models.push({p,x,z});
    const a=[...new Set(models.map(x=>x.x.x))].sort((a,b)=>a-b),b=[...new Set(models.map(x=>x.z.x))].sort((a,b)=>a-b);
    const expected=k===13?[[7,16],[1,10]]:k===14?[[8,17],[5,14]]:[[],[]];
    check("two_column_growth_join_"+k,same([a,b],expected),{models:models.length,current_values:a,following_values:b});
    twoCases.push({k,following_k:kn,models:models.length,current_values:a,following_values:b});
  }
  const thirdCases=[];
  for(const k of[13,14]){
    const a=k===13?1:5;
    const beforeCap=forwardChain(k===13?[0,1,1,1]:[1,0,1,1],k===13?[1,0,1,0]:[1,0,0,0],[0,1,9],null);
    for(const row of beforeCap){
      const models=[];
      for(const p of columns.filter(x=>x.x===a||x.x===a+9))
        for(const x of columns.filter(x=>x.l===p.u&&x.r===p.s))
          if(row.rows[0].x+10*(x.u+p.r)===x.x+p.x+x.l+x.r)models.push({p,x});
      const m=[...new Set(models.map(x=>x.x.x))].sort((a,b)=>a-b);
      const expected=k===13?(row.f===1&&row.rows[0].x===9?[8,17]:[]):[row.rows[0].x-5,row.rows[0].x+4];
      check("third_column_growth_join_"+k+"_"+row.f+"_"+row.rows[0].x,same(m,expected),{models:models.length,values:m});
      thirdCases.push({branch:k,f:row.f,k:row.rows[0].x,models:models.length,values:m});
    }
  }
  const inverse=JSON.parse(input.artifacts.inverse.body);
  check("two_complete_pairs",inverse.pairs.length===2&&inverse.pairs[0].role==="source"&&inverse.pairs[1].role==="audit");
  let totalPositions=0;
  for(const p of inverse.pairs){
    check("pair_before_identity_"+p.role,same(ident(p.before),p.before.record));
    check("pair_after_identity_"+p.role,same(ident(p.after),p.after.record));
    let forward=p.before.body,shift=0;
    for(const e of p.edits){
      check("span_original_"+p.role+"_"+e.ordinal,p.before.body.slice(e.original_start,e.original_end)===e.original_text);
      check("span_position_"+p.role+"_"+e.ordinal,e.stage_start===e.original_start+shift&&e.stage_end===e.stage_start+e.original_text.length);
      check("span_stage_operand_"+p.role+"_"+e.ordinal,forward.slice(e.stage_start,e.stage_end)===e.original_text);
      forward=forward.slice(0,e.stage_start)+e.replacement_text+forward.slice(e.stage_end);
      shift+=e.replacement_text.length-e.original_text.length;totalPositions++;
    }
    check("whole_forward_"+p.role,forward===p.after.body);
    for(const e of [...p.edits].reverse()){
      check("inverse_operand_"+p.role+"_"+e.ordinal,forward.slice(e.stage_start,e.stage_start+e.replacement_text.length)===e.replacement_text);
      forward=forward.slice(0,e.stage_start)+e.original_text+forward.slice(e.stage_start+e.replacement_text.length);
    }
    check("whole_inverse_"+p.role,forward===p.before.body);
  }
  check("three_positioned_spans",totalPositions===3);
  check("source_pair_selected",inverse.pairs[0].before.body===original&&inverse.pairs[0].after.body===source);
  check("audit_literal_copy",inverse.pairs[1].before.body===audit&&inverse.pairs[1].after.body===audit&&inverse.pairs[1].edits.length===0);
  const attemptParsed=U.parseLosslessJSON(input.artifacts.original_attempt.body),stageParsed=U.parseLosslessJSON(input.artifacts.original_stage.body),processParsed=U.parseLosslessJSON(input.artifacts.original_process.body);
  const a=attemptParsed.value,s=stageParsed.value,p=processParsed.value;
  const decimal=x=>typeof x==="number"?String(x):x.source;
  check("observed_failed_module",s.module===namespace&&s.kind==="compile"&&s.status==="FAILED"&&p.name==="10-compile");
  check("observed_timeout",p.timed_out===true&&p.returncode===-9&&p.status==="FAILED");
  check("exact_elapsed_token",decimal(p.elapsed_seconds)==="1163.761142829",p.elapsed_seconds);
  check("exact_process_aggregate_token",decimal(p.aggregate_wall_seconds)==="1200.008947032",p.aggregate_wall_seconds);
  check("exact_attempt_wall_token",decimal(a.native_costs.current_wall_seconds)==="1200.017829201",a.native_costs.current_wall_seconds);
  check("exact_attempt_cpu_token",decimal(a.native_costs.current_measured_child_cpu_seconds)==="1172.3779299999999",a.native_costs.current_measured_child_cpu_seconds);
  check("partial_empty_streams",p.stdout.bytes===0&&p.stderr.bytes===0&&p.raw_streams_complete===false&&p.stream_limit_exceeded===false);
  check("no_failed_native_admission",s.context_after===null&&s.process===null&&s.observed_axioms===null&&s.mathematical_endpoint_credit===null&&s.canonical_replay_key===null);
  check("source_original_in_failed_context",s.context_before["P196/Direct196Nongrowth/HighSeventeenDoubleZeroMatchedFollowing.lean"].git_blob===pins.original_source);
  check("audit_original_in_failed_context",s.context_before["ImportedAudits/Foundation177_04.lean"].git_blob===pins.audit);
  check("failed_object_absent",!Object.prototype.hasOwnProperty.call(s.context_before,"P196/Direct196Nongrowth/HighSeventeenDoubleZeroMatchedFollowing.olean")&&!Object.prototype.hasOwnProperty.call(a.present_fresh_objects,namespace)&&!Object.prototype.hasOwnProperty.call(a.accepted_fresh_modules,namespace));
  check("stage_process_command_join",same(s.command,p.command)&&p.command.at(-1)==="P196/Direct196Nongrowth/HighSeventeenDoubleZeroMatchedFollowing.lean");
  const last=a.completed_stage_records.at(-1),sr=input.artifacts.original_stage.record;
  check("attempt_stage_original_join",last.name==="10-compile"&&last.status==="FAILED"&&last.record.bytes===sr.bytes&&last.record.git_blob===sr.computed_git_blob&&last.record.sha256===sr.sha256);
  check("original_cost_caps_preserved",a.native_group_caps.wall_seconds===1200&&a.native_group_caps.cpu_seconds===1200&&a.native_costs.wall_cap_seconds===1200&&a.native_costs.cpu_cap_seconds===1200);
  check("original_prior_zero_preserved",same(a.prior_native_costs,{attempts:0,cpu_seconds:0,wall_seconds:0}));
  check("original_execution_join",a.source_commit===p.source_commit&&a.source_commit==="5c08bf8f919dd12bba65891002bbec311220dff7"&&a.run_id===52176035254&&a.job_id===161342168130&&a.attempt===1);
  check("no_tactic_location_claim",input.observation_policy.tactic_location_observed===false&&input.observation_policy.diagnosis==="SOURCE_STRUCTURE_NOT_MEASURED_TACTIC_TRACE");
  check("no_remaining_original_wall_budget_claim",input.observation_policy.original_group_wall_budget_exhausted===true&&input.observation_policy.repair_scope_authorization===null);
  check("source_only_current_fields",input.current.native_execution===null&&input.current.object===null&&input.current.native_acceptance===null&&input.current.scope===null);
  check("forbidden_invocation_counts_zero",Object.values(input.invocations).every(x=>x===0));
  const failed=checks.filter(x=>!x.pass);
  return {
    schema:"p196-actual408-matched-following-source-consistency-checks-v1",
    status:failed.length?"FAIL_SOURCE_CONSISTENCY":"PASS_SOURCE_CONSISTENCY_SCALAR_ARITHMETIC_NATIVE_UNRUN",
    check_count:checks.length,failed_checks:failed,checks,
    selected:{source:input.artifacts.candidate_source.record,audit:input.artifacts.audit.record},
    full_public_statements:publicStatements,
    arithmetic:{complete_column_states:columns.length,inverse_lemmas:inverseDeclarations.length,explicit_inverse_port_branches:4*inverseDeclarations.length,scalar_solver_declarations:solverDeclarations.length,two_column:twoCases,third_column:thirdCases},
    source_structure:{public_omega_calls:0,original_public_omega_calls:(original.slice(original.indexOf("\ntheorem "+names[0])).match(/\bomega\b/g)||[]).length,public_headers_byte_identical:true,source_and_audit_queries:2,resource_options_unchanged:true},
    failure_original_records:{attempt:input.artifacts.original_attempt.record,stage:input.artifacts.original_stage.record,process:input.artifacts.original_process.record},
    diagnostic_qualification:"The native timeout has no tactic location or completed failed-module object. Finite arithmetic and source composition are checked here; Lean elaboration, kernel acceptance and improved runtime remain unobserved.",
    native_execution:null,current_acceptance:null
  };
}
