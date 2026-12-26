(function reviewWidthSubstitutionRepair(I,H){
  const checks=[];
  const C=(name,ok,details=null)=>checks.push({name,pass:!!ok,details});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pin=(text,p,name)=>{const got=H.pin(text);for(const k of ["bytes","sha256","git_blob_sha1"])C(name+"."+k,got[k]===p[k],{expected:p[k],actual:got[k]});return got;};
  const parse=new Function("return ("+I.parser+")")();
  pin(I.source_before,I.baseline_api.source,"baseline.source");
  pin(I.audit_before,I.baseline_api.audit,"baseline.audit");
  pin(I.source_after,I.current_api.source,"current.source");
  pin(I.audit_after,I.current_api.audit,"current.audit");
  C("source.net_byte_delta",H.pin(I.source_after).bytes-H.pin(I.source_before).bytes===20);
  C("audit.entire_bytes_unchanged",I.audit_before===I.audit_after);
  C("repair.exactly_four_frames",I.delta.frames.length===4);
  let forward=I.source_before;
  for(const [i,f] of I.delta.frames.entries()){
    C("frame."+i+".before_unique",forward.split(f.before).length===2);
    C("frame."+i+".inverse_complete",f.inverse.before===f.after&&f.inverse.after===f.before);
    C("frame."+i+".retains_public_width",f.after.includes("have "+f.proof+" : W = "+f.local_width+" := by"));
    C("frame."+i+".uses_symmetric_width_equality",/using \w+width\.symm\n/.test(f.after));
    C("frame."+i+".selects_named_equality",f.after.endsWith("subst "+f.proof));
    C("frame."+i+".byte_delta",H.pin(f.after).bytes-H.pin(f.before).bytes===5);
    forward=forward.replace(f.before,f.after);
  }
  C("whole_source.forward_exact",forward===I.source_after);
  let inverse=I.source_after;
  for(const f of [...I.delta.frames].reverse()){
    C("inverse."+f.proof+".after_unique",inverse.split(f.after).length===2);
    inverse=inverse.replace(f.after,f.before);
  }
  C("whole_source.inverse_exact",inverse===I.source_before);
  const bd=parse(I.source_before),cd=parse(I.source_after);
  C("declarations.baseline_count",bd.length===26);
  C("declarations.current_count",cd.length===26);
  C("declarations.ordered_names",eq(bd.map(x=>x.name),cd.map(x=>x.name)));
  C("declarations.private_count",cd.filter(x=>x.private).length===25);
  for(let i=0;i<Math.min(bd.length,cd.length);i++){
    C("declaration."+bd[i].name+".header_unchanged",bd[i].header===cd[i].header);
    C("declaration."+bd[i].name+".privacy_unchanged",bd[i].private===cd[i].private);
    if(bd[i].private)C("declaration."+bd[i].name+".whole_unchanged",bd[i].raw===cd[i].raw);
  }
  const name="actual196_sixteen_nine_small_five_predecessor_profile";
  const bp=bd.find(x=>x.name===name),cp=cd.find(x=>x.name===name);
  C("public.exactly_one",cd.filter(x=>!x.private).length===1);
  let body=bp.body;for(const f of I.delta.frames)body=body.replace(f.before,f.after);
  C("public.proof_only_four_frames",body===cp.body);
  const raw=cp.header.slice(("theorem "+name).length);
  const ex=[...I.audit_after.matchAll(/^example\b/gm)];
  C("audit.exactly_one_example",ex.length===1);
  const expanded=I.audit_after.slice(ex[0].index+7,I.audit_after.indexOf(":=",ex[0].index));
  const fqn=I.current_api.module+"."+name;
  C("public.raw_type_exact_to_baseline",raw===bp.header.slice(("theorem "+name).length));
  C("public.raw_type_equals_audit",raw===expanded);
  C("public.raw_type_bytes",H.pin(raw).bytes===3408);
  C("public.trim_type_bytes",H.pin(raw.trim()).bytes===3402);
  for(const [field,value] of [["raw_public_types",raw],["raw_expanded_types",expanded],["full_public_types",raw.trim()],["full_expanded_types",expanded.trim()]]){
    C("api."+field+".exact",I.current_api[field][fqn]===value);
    C("api."+field+".unchanged",eq(I.current_api[field],I.baseline_api[field]));
  }
  C("api.explicit_11_arguments",I.current_api.explicit_argument_counts[fqn]===11);
  C("api.argument_order",eq(I.current_api.argument_order[fqn],["k","W","u","d","hk","hcanon","hW","hu","h0","h1","h2"]));
  C("audit.complete_endpoint_application",I.audit_after.includes("exact "+fqn+"\n    k W u d hk hcanon hW hu h0 h1 h2"));
  C("api.both_origins_current_pair",I.current_api.source.commit===I.current_api.reviewed_commit&&I.current_api.audit.commit===I.current_api.reviewed_commit);
  C("api.current_pair",I.current_api.reviewed_commit==="b2a263211b7d0a933f9f6413f717ea5d516fd5b1");
  C("api.no_native_acceptance",I.current_api.native_acceptance===false);
  C("api.full_byte_flags",I.current_api.full_expanded_audit_matches_public_type_byte_for_byte===true&&I.current_api.raw_public_and_audit_byte_identical===true);
  const imports=s=>[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
  C("source.imports_unchanged",eq(imports(I.source_before),imports(I.source_after)));
  C("source.Foundation_only",eq(imports(I.source_after),["P196.Foundations.LychrelDigitSums"]));
  C("audit.import_current_module",eq(imports(I.audit_after),[I.current_api.module]));
  C("source.options_unchanged",eq(I.source_before.match(/^set_option .+$/gm),I.source_after.match(/^set_option .+$/gm)));
  C("source.all_prelude_bytes_unchanged",I.source_before.slice(0,I.source_before.indexOf("private def"))===I.source_after.slice(0,I.source_after.indexOf("private def")));
  C("source.axiom_command_unchanged",eq(I.source_before.match(/^#print axioms .+$/gm),I.source_after.match(/^#print axioms .+$/gm)));
  C("source.single_FQN_print",eq(I.source_after.match(/^#print axioms .+$/gm),["#print axioms "+fqn]));
  C("audit.single_FQN_print",eq(I.audit_after.match(/^#print axioms .+$/gm),["#print axioms "+fqn]));
  C("source.print_inside_namespace",I.source_after.indexOf("#print axioms "+fqn)<I.source_after.indexOf("\nend "+I.current_api.module));
  C("source.no_proof_escape",!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(I.source_after.replace(/^#print axioms .+$/gm,"")));
  C("audit.no_proof_escape",!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(I.audit_after.replace(/^#print axioms .+$/gm,"")));
  const fifth=I.delta.unchanged_fifth_substitution;
  C("fifth.before_unique",I.source_before.split(fifth).length===2);
  C("fifth.after_unique",I.source_after.split(fifth).length===2);
  C("fifth.RHS_is_compound_not_width_fvar",fifth.startsWith("  have hRW : R = W-1 := by omega\n"));
  C("all_five_named_substitutions_preserved",eq([...I.source_before.matchAll(/^\s*subst (h[ LNPQRW]+|hLW|hNW|hPW|hQW|hRW)$/gm)].map(x=>x[1]),[...I.source_after.matchAll(/^\s*subst (h[ LNPQRW]+|hLW|hNW|hPW|hQW|hRW)$/gm)].map(x=>x[1])));
  pin(I.saved_failure.content,I.saved_failure,"saved_original_terminal");
  C("failure.saved_Git_origin",I.saved_failure.commit==="aa6c5fb2907019d1f9afb07785a8583a2c13a4dd");
  C("failure.measured_unknown_W",I.saved_failure.content.includes("SixteenNineSmallFivePredecessorProfile.lean:442:29: error: unknown identifier 'W'"));
  C("failure.rejected_sorryAx_not_acceptance",I.saved_failure.content.includes("sorryAx")&&I.current_api.native_acceptance===false);
  const pr=JSON.parse(I.previous_independent_review.content);
  pin(I.previous_independent_review.content,{...I.previous_independent_review.pin,git_blob_sha1:I.previous_independent_review.pin.git_blob_sha1??I.previous_independent_review.pin.git_blob},"historical_peer");
  C("historical_peer.binds_old_not_repair",pr.reviewed_commit==="cc1e9b267fa4e0973108ddc0dd680830ce1bf8d9"&&pr.reviewed_commit!==I.current_api.reviewed_commit);
  C("repair.no_native_attempt",I.delta.current_native_attempts===0);
  for(const [k,v] of Object.entries(I.operations))C("operations."+k+".zero",v===0);
  return {schema:"p196-sixteen-nine-width-repair-author-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,limitations:["Text/API/delta verification only; no Lean elaboration or native acceptance is claimed.","The prior source peer is historical and is not current repair approval."]};
})
