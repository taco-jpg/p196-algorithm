function check243Repair(I, fingerprint) {
  const rows=[];
  const add=(id,ok,detail)=>{rows.push({id,pass:!!ok,detail});};
  const canon=x=>JSON.stringify(x);
  const bindings=[
    ["baseline",I.baseline,"5f6a031a428e63b65795115aed5285996ec6aed6",22080],
    ["current",I.current,"79f3af0a197372de5db40faf461cf2919b7d9fbf",22547],
    ["full_audit",I.audit,"f19c1bbc0c19cc8933e93e03f13e608be8b450fa",34812],
    ["rendered_failure",I.failure,"f4e352e004b1b466711972aa12ee0f27c80e3318",14324],
    ["accepted_phase_source",I.phase,"fdceba699779055a93892e2d2d2a0c128eace654",10519]
  ];
  for(const [name,body,sha,bytes] of bindings) {
    const b=fingerprint(body);
    add(name+"_exact_git",b.git_blob_sha1===sha,{expected:sha,actual:b.git_blob_sha1});
    add(name+"_exact_size",b.bytes===bytes,{expected:bytes,actual:b.bytes});
  }
  let forward=I.baseline;
  for(const g of I.delta.groups){
    add("unique_before_"+g.id,forward.split(g.before).length===2,{declaration:g.declaration});
    forward=forward.replace(g.before,g.after);
  }
  add("complete_forward",forward===I.current,"All ten exact groups reproduce the current whole source.");
  let inverse=I.current;
  for(const g of [...I.delta.groups].reverse()){
    add("unique_after_"+g.id,inverse.split(g.after).length===2,{declaration:g.declaration});
    inverse=inverse.replace(g.after,g.before);
  }
  add("complete_inverse",inverse===I.baseline,"The complete source inverts byte-for-byte to the failed source.");
  function declarations(s) {
    const starts=[...s.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z0-9_]+)\b/gm)];
    return starts.map((x,i)=>{
      const end=i+1<starts.length?starts[i+1].index:s.indexOf("\n#check",x.index);
      const whole=s.slice(x.index,end<0?s.length:end);
      const cut=whole.indexOf(":=");
      if(cut<0)throw Error("Missing declaration assignment: "+x[1]);
      return {name:x[1],header:whole.slice(0,cut),whole,body:whole.slice(cut)};
    });
  }
  const old=declarations(I.baseline),cur=declarations(I.current);
  const changed=["reflected_rows_from_ports","upper_four_raw_step","same_upper_four_low110_has_finite_matched_exit","same_four_lower_base_four_next_support"];
  add("same_24_declaration_names",old.length===24&&canon(old.map(x=>x.name))===canon(cur.map(x=>x.name)),{count:old.length});
  for(let i=0;i<old.length;i++){
    const x=old[i],y=cur[i];
    add("unchanged_header_"+x.name,x.header===y.header,"No binder, hypothesis, proposition, visibility, or definition signature changed.");
    add((changed.includes(x.name)?"only_designated_body_changed_":"whole_declaration_unchanged_")+x.name,
      changed.includes(x.name)?x.body!==y.body:x.whole===y.whole,
      {designated_proof_change:changed.includes(x.name)});
  }
  add("exact_four_changed_declarations",canon(old.filter((x,i)=>x.body!==cur[i].body).map(x=>x.name))===canon(changed),changed);
  add("exact_ten_groups",I.delta.groups.length===10,{groups:I.delta.groups.length});
  const commands=s=>s.split("\n").filter(x=>/^(import |namespace |open |set_option |#check |#print axioms |end )/.test(x));
  add("import_namespace_options_queries_exact",canon(commands(I.baseline))===canon(commands(I.current)),commands(I.current));
  const sq=I.current.split("\n").filter(x=>/^#(?:check |print axioms )/.test(x));
  const aq=I.audit.split("\n").filter(x=>/^#(?:check |print axioms )/.test(x));
  add("six_source_commands",sq.length===6,sq);
  add("six_full_audit_commands",aq.length===6,aq);
  add("three_full_literal_declarations",(I.audit.match(/^theorem literal_/gm)||[]).length===3,"Whole full audit is hash-identical.");
  add("no_new_axiom_or_placeholder",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(I.current),"Failure output sorryAx is not source or admission.");
  add("same_omega_inventory",(I.baseline.match(/\bomega\b/g)||[]).length===(I.current.match(/\bomega\b/g)||[]).length,"No tactic sweep or scalar proof replacement.");
  add("same_decide_inventory",(I.baseline.match(/\bdecide\b/g)||[]).length===(I.current.match(/\bdecide\b/g)||[]).length,"No finite-case suite change.");
  add("sixteen_explicit_change_steps",(I.current.match(/\bchange [^\n]+ at \w+/g)||[]).length===16,"Only definitionally equal existing hypotheses are normalized.");
  add("nat_reflexivity_qualified",I.current.includes("⟨start,Nat.le_refl start,exit.1,?_,?_,exit⟩")&&!I.current.includes("le_rfl"),"The finite witness remains the same start.");
  for(const [id,needle,count] of [
    ["T_current_alias","change T i=9 at tNine",2],
    ["R_current_alias","change R i=9 at rNine",2],
    ["T_low_alias","change carry T i=1 at tl",2],
    ["R_low_alias","change carry R i=0 at rl",2],
    ["row_ng_T_alias","change carry T j=1 at tl",1],
    ["row_ng_R_alias","change carry R j=0 at rl",1],
    ["upper_R_division","change (R j+c)/10=0 at highR",1],
    ["upper_matched_sum","change U j+1=base at emission",1],
    ["upper_repeat_value","change U j=9 at uNine",1],
    ["matched_sum","change U j=4+base at emission",1],
    ["lower_sum","change U j+1=4 at lowerEmission",1],
    ["upper_sum","change U j=4+10 at upperEmission",1]
  ])add(id+"_exact_occurrence",I.current.split(needle).length-1===count,{needle,count});
  const f=JSON.parse(I.failure);
  const errors=[...f.log_excerpt.matchAll(/\.lean:(\d+):(\d+): error: ([^\n]*)/g)].map(x=>({line:+x[1],column:+x[2],message:x[3]}));
  const expected=[213,214,245,247,257,266,277,283,289,301,308,362,394,396,408,420,422,426,428,430,434,436];
  add("complete_rendered_error_position_set",canon(errors.map(x=>x.line))===canon(expected),errors);
  add("actual_failed_compile_identity",f.label==="01_OneEightLow111FourLowerBaseFourReturn_compile"&&f.returncode===1&&f.status==="FAILED_ACTUAL_STAGE",{label:f.label,returncode:f.returncode,status:f.status});
  add("rendered_visibility_not_truncated",f.excerpt_truncated===false&&f.source_log_bytes_read===13551&&f.source_log_bytes_total===13551,{raw_bytes_reported:13551,rendered_excerpt_bytes:fingerprint(f.log_excerpt).bytes});
  add("leaf_time_not_whole_cost",f.stage_elapsed_ns===15886787065&&f.stage_elapsed_seconds==="15.886787065","Whole wrapper cost remains outside this rendered observation.");
  add("failed_axiom_output_retained",f.log_excerpt.includes("sorryAx"),"Compiler-generated failed proof output is preserved and rejected.");
  add("upper_phase_same_accepted_contract",I.phase.includes("P (i + 1) + 1 = nextBase")&&I.phase.includes("(UpperMismatch A V (i + 1) ∧ P (i + 1) = 9"),"No replacement of the accepted phase provider.");
  add("matched_phase_same_accepted_contract",I.phase.includes("P (i + 1) = base + nextBase")&&I.phase.includes("P (i + 1) + 1 = base")&&I.phase.includes("P (i + 1) = base + 10"),"The normalized statements are the existing branch equations at j := i+1.");
  return {schema:"p196-source243-repair01-focused-data-comparisons-v1",status:rows.every(x=>x.pass)?"PASS":"FAIL",count:rows.length,pass:rows.filter(x=>x.pass).length,fail:rows.filter(x=>!x.pass).length,rows,
    scope:"Current source/data preservation only; no Lean/native compilation or prior source/scalar suite.",
    changed_declarations:changed,unchanged_declarations:old.length-changed.length,diagnostic_count:errors.length};
}
