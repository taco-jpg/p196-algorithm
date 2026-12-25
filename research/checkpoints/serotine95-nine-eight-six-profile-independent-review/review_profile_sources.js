function reviewNineEightSixSources(input,H) {
  const checks=[];
  function check(id,ok,details={}){checks.push({id,status:ok?"PASS":"FAIL",details});}
  function pin(s){const b=H.utf8encode(s);return {bytes:b.length,sha256:H.sha256(b)};}
  function groups(t){
    let i=0;const out=[];
    while(i<t.length){while(i<t.length&&/\s/.test(t[i]))i++;if(t[i]!=="(")break;
      const start=i;let depth=0;do {if(t[i]==="(")depth++;if(t[i]===")")depth--;i++;}while(i<t.length&&depth>0);
      const full=t.slice(start,i),inside=full.slice(1,-1),colon=inside.indexOf(":");
      out.push({full,names:inside.slice(0,colon).trim().split(/\s+/),type:inside.slice(colon+1).trim(),end:i});
    }return out;
  }
  function terms(s){
    const out=[];let depth=0,start=null;
    for(let i=0;i<s.length;i++){
      const c=s[i];if(start===null&&!/\s/.test(c))start=i;
      if("([{".includes(c))depth++;if(")]}".includes(c))depth--;
      if(/\s/.test(c)&&depth===0&&start!==null){out.push(s.slice(start,i));start=null;}
    }if(start!==null)out.push(s.slice(start));return out;
  }
  function typeFromSource(s,name){const token="theorem "+name+"\n",start=s.indexOf(token)+token.length,end=s.indexOf(" := by",start);return s.slice(start,end);}
  function auditType(s){const start=s.indexOf("example\n")+8;return s.slice(start,s.indexOf(" :=\n",start));}
  function call(s,fqn){const end=s.indexOf("\n#print axioms"),prefix=s.slice(0,end),start=prefix.lastIndexOf(fqn);return terms(prefix.slice(start+fqn.length).trim());}
  const types={},binders={},privateCounts={raw:10,physical:13,actual:3},bytes={raw:951,physical:819,actual:1050};
  for(const role of ["raw","physical","actual"]){
    const a=input[role],api=a.api,short=api.endpoints[0].slice(api.module.length+1),t=typeFromSource(a.source,short),g=groups(t);
    types[role]=t;binders[role]=g;
    for(const kind of ["source","audit"]){
      const actual=pin(a[kind]),want=api[kind];
      check(role+"."+kind+".full_identity",actual.bytes===want.bytes&&actual.sha256===want.sha256,{...actual,commit:want.commit,path:want.path});
    }
    check(role+".paired_origin",api.source.commit===a.paired&&api.audit.commit===a.paired,{paired:a.paired});
    check(role+".namespace",a.source.includes("namespace "+api.module+"\n")&&a.source.includes("\nend "+api.module),{module:api.module});
    check(role+".one_public_endpoint",[...a.source.matchAll(/^theorem\s+/gm)].length===1,{endpoint:api.endpoints[0]});
    check(role+".private_declaration_count",[...a.source.matchAll(/^private (?:theorem|def)\s+/gm)].length===privateCounts[role],{count:privateCounts[role]});
    check(role+".complete_public_type",t===api.full_public_type&&pin(t).bytes===bytes[role],pin(t));
    check(role+".whole_audit_type_equal",t===auditType(a.audit),{bytes:pin(t).bytes});
    const argNames=g.flatMap(x=>x.names),actualArgs=call(a.audit,api.endpoints[0]);
    check(role+".audit_argument_order",JSON.stringify(argNames)===JSON.stringify(actualArgs),{args:actualArgs});
    check(role+".source_axiom_query",a.source.split("#print axioms "+api.endpoints[0]).length===2&&[...a.source.matchAll(/^#print axioms/gm)].length===1);
    check(role+".audit_axiom_query",a.audit.split("#print axioms "+api.endpoints[0]).length===2&&[...a.audit.matchAll(/^#print axioms/gm)].length===1);
    const options=["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"];
    check(role+".source_fixed_options",options.every(x=>a.source.includes(x)));
    check(role+".audit_fixed_options",options.every(x=>a.audit.includes(x)));
    check(role+".no_admission_or_native_computation",!/\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b/.test(a.source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
    const imports=[...a.source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]);
    check(role+".exact_imports",JSON.stringify(imports)===JSON.stringify(input.expected_imports[role]),{imports});
    check(role+".audit_import",a.audit.startsWith("import "+api.module+"\n"));
    check(role+".no_native_status_inferred",api.native_acceptance===false);
  }
  check("raw.19_nat_27_premises",binders.raw[0].names.length===19&&binders.raw[0].type==="Nat"&&binders.raw.length-1===27,{nat:19,premises:27,total:46});
  check("raw.audit_all_46",binders.raw.flatMap(x=>x.names).length===46);
  const raw=input.raw.source;
  const helperTypes=[...raw.matchAll(/^private theorem (\w+)([\s\S]*?) := by/gm)].map(x=>({name:x[1],nat:groups(x[2]).filter(g=>g.type==="Nat").reduce((n,g)=>n+g.names.length,0)}));
  check("raw.small_helper_contexts",helperTypes.length===10&&helperTypes.every(x=>x.nat<=5),{helpers:helperTypes});
  const rawPublic=raw.slice(raw.indexOf("theorem "+input.raw.api.endpoints[0].split(".").pop()+"\n"));
  check("raw.public_composition_no_omega",!/\bomega\b/.test(rawPublic));
  check("raw.six_correlated_cut_equations",[0,1,2,3,4,5].every(i=>types.raw.includes("(hC"+i+" : (z"+i+" + e"+i+") / 10 = c"+i+")")));
  check("raw.fifth_prefix_and_terminal_link",types.raw.includes("y5 = 7 + 4 * c0 + 2 * c2 + c4")&&types.raw.includes("(y5 + c5) / 10 = 1")&&types.raw.includes("6 = (y5 + 1) % 10 + (y5 + c5) % 10"));
  const expectedRawArgs=input.physical.api.raw_ordered_arguments;
  const actualRawArgs=call(input.physical.source,input.raw.api.endpoints[0]);
  check("physical.all_46_raw_arguments",actualRawArgs.length===46&&JSON.stringify(actualRawArgs)===JSON.stringify(expectedRawArgs.map(x=>x.actual)),{actual:actualRawArgs});
  check("physical.raw_formal_names",JSON.stringify(expectedRawArgs.map(x=>x.argument))===JSON.stringify(binders.raw.flatMap(x=>x.names)));
  const aliases=input.physical.api.same_row_aliases;
  check("physical.actual_aliases",Object.entries(aliases).every(([name,body])=>new RegExp("let "+name+"\\s*:[^\\n]*:= "+body.replace(/[.*+?^${}()|[\]\\]/g,"\\$&")).test(input.physical.source)),aliases);
  check("physical.B_from_Y_C",input.physical.source.includes("(Y k + C k) / 10 = B k"));
  check("physical.C_from_Z_E",input.physical.source.includes("(Z k + E k) / 10 = C k"));
  check("physical.growth_fifth_B",input.physical.source.includes("(X k + B k) % 10")&&!input.physical.source.includes("(X k + C k) % 10"));
  check("physical.actual_sixth_cut_carry_bound",input.physical.source.includes("carry_bounded (R k) (W k) (hr k).2.2.1 (W k - 6) (Nat.sub_le (W k) 6)"));
  check("physical.width_six_column_five",input.physical.source.includes("(hr 0).2.2.1 5 (Nat.lt_of_lt_of_le (by decide : 5 < 6) (hf 0).1)")&&input.physical.source.includes("sixth_row_equations (R k) (W k) (hr k) (hf k).1"));
  check("physical.original_eight_binder_types",binders.physical.slice(0,8).map(x=>x.full).join("\n")===input.prior_physical_eight_groups.map(x=>x.full).join("\n"));
  check("physical.only_four_selection_binders",JSON.stringify(binders.physical.slice(8).map(x=>x.names[0]))===JSON.stringify(["hs3","hs4","hq3","hq4"]));
  check("physical.terminal_unused_explicit",binders.physical[7].names[0]==="_hterminal");
  check("actual.exact_original_622_argument_block",types.actual.slice(0,binders.actual[7].end)===input.actual.api.original_eight_argument_block&&pin(types.actual.slice(0,binders.actual[7].end)).bytes===622&&input.prior_actual_source.includes(input.actual.api.original_eight_argument_block));
  check("actual.only_original_eight_binders",binders.actual.flatMap(x=>x.names).length===8);
  check("actual.12_physical_arguments",JSON.stringify(call(input.actual.source,input.physical.api.endpoints[0]))===JSON.stringify(input.actual.api.physical_ordered_arguments),{actual:call(input.actual.source,input.physical.api.endpoints[0])});
  check("actual.tuple_only_implication",types.actual.slice(binders.actual[7].end).includes("4 = 6) →"));
  check("actual.same_initial_function",input.actual.source.includes("let s : Nat → Nat := columnSum (D 0) (W 0)"));
  check("actual.orbit_alignment",input.actual.source.includes("rw [← LychrelCertificates.orbit_add 196 (T - 9) k.val]"));
  check("actual.full_history_agreement",input.actual.source.includes("have hagree (k : Fin 10)")&&input.actual.source.includes("canonical_iter_agreement (orbit 196 (T - 9)) (D 0) (D k.val)"));
  check("actual.same_row6_two_coordinates",input.actual.source.includes("(hagree ⟨6, by decide⟩).2.1 3")&&input.actual.source.includes("(hagree ⟨6, by decide⟩).2.1 4")&&input.actual.source.includes(".trans htuple.2.2.1")&&input.actual.source.includes(".trans htuple.2.2.2"));
  check("actual.terminal_row9",input.actual.source.includes("(hagree ⟨9, by decide⟩).2.1 i hi'")&&input.actual.source.includes("_ ≤ 9 := hterminal i hi'"));
  check("actual.shared_initial_cut_in_all_alternatives",types.actual.split("carry (columnSum (D 0) (W 0)) (W 0 - 6)").length===4);
  check("actual.no_finite_cover_import",input.expected_imports.actual.every(x=>!/(Tuple(?:Sets|Survivor|Complete)|JointRefinement)/.test(x)));
  for(const x of [...input.reuse.physical_unchanged_helpers,...input.reuse.physical_unchanged_blocks]){
    check("reuse.physical."+x.name,input.prior_physical_source.includes(x.text)&&input.physical.source.includes(x.text)&&pin(x.text).bytes===x.bytes&&pin(x.text).sha256===x.sha256,{bytes:x.bytes,sha256:x.sha256});
  }
  for(const x of input.reuse.actual_unchanged_helpers){
    check("reuse.actual."+x.name,input.prior_actual_source.includes(x.text)&&input.actual.source.includes(x.text)&&pin(x.text).bytes===x.bytes&&pin(x.text).sha256===x.sha256,{bytes:x.bytes,sha256:x.sha256});
  }
  check("reuse.prior_physical_authentic_review",input.prior_physical_review.reviewed_commit===input.reuse.physical_prior_source.commit&&input.prior_physical_review.checks_failed===0&&input.prior_physical_review.blockers.length===0);
  check("reuse.prior_actual_authentic_review",input.prior_actual_review.reviewed_commit===input.reuse.actual_prior_source.commit&&input.prior_actual_review.checks_failed===0&&input.prior_actual_review.blockers.length===0);
  return {schema:"p196-nine-eight-six-independent-static-checks-v1",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,checks,full_types:types};
}
