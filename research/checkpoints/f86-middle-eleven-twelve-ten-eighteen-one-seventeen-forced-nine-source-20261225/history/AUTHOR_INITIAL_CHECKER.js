function verifyForcedNineConsumer(files,H) {
  const checks=[];
  const add=(name,ok,detail)=>{const r={check:name,passed:!!ok};if(detail!==undefined)r.detail=detail;checks.push(r);};
  const J=p=>JSON.parse(files[p]);
  const eq=(a,b)=>H.canon(a)===H.canon(b);
  const pin=(a,b)=>["bytes","sha256","git_blob_sha1"].every(k=>a[k]===b[k]);
  const decl=(s,n)=>{
    const m=new RegExp("^(?:private )?theorem "+n+"\\b","m").exec(s);
    if(!m)throw Error("Missing declaration "+n);
    const tail=s.slice(m.index),e=tail.slice(1).search(/\n(?:private theorem|theorem |#print|end )/);
    return e<0?tail:tail.slice(0,e+1);
  };
  const split=t=>{
    const marker="columnSum d L 9 = 17 →\n",i=t.indexOf(marker);
    if(i<0||t.indexOf(marker,i+1)>=0)throw Error("Original five-arrow boundary");
    return {prefix:t.slice(0,i+marker.length),conclusion:t.slice(i+marker.length)};
  };
  const current=c=>{
    let d=0,a=-1;
    for(let i=0;i<c.length;i++){if(c[i]==="(")d++;else if(c[i]===")")d--;else if(c[i]==="∧"&&d===0)a=i;if(d<0)throw Error("Parent balance");}
    if(d||a<0)throw Error("Parent wrapper");
    const clause=c.slice(a+1).trim();if(clause[0]!=="("||clause.at(-1)!==")")throw Error("Parent current clause");
    const inner=clause.slice(1,-1),ex="∃ (a p : Nat → Nat) (V W : Nat),",n=inner.lastIndexOf(ex);
    if(n<0)throw Error("SAME witnesses");
    return {guard:inner.slice(0,n),exists:ex,witness:inner.slice(n+ex.length)};
  };
  const publicType=(s,n)=>{const i=s.indexOf("theorem "+n);return s.slice(i+("theorem "+n).length,s.indexOf(" := by",i));};
  const auditType=s=>{const i=s.indexOf("\nexample")+"\nexample".length;return s.slice(i,s.indexOf(" := by",i));};
  const manifest=J("INPUT_FILE_BINDINGS.json");
  for(const r of manifest.files)add("whole:"+r.path,typeof files[r.path]==="string"&&pin(H.fingerprint(files[r.path]),r));
  const scope=J("SOURCE_SCOPE.json"),types=J("PUBLIC_TYPES.json"),composition=J("SOURCE_COMPOSITION.json");
  const src=files[scope.source.file],audit=files[scope.audit.file],parent=files["reference/PARENT_SOURCE.lean.txt"],parentAudit=files["reference/PARENT_AUDIT.lean.txt"];
  const parentName=/^theorem (\S+)/m.exec(parent)[1];
  const name=scope.endpoint.split(".").at(-1);
  const pType=publicType(parent,parentName),aType=auditType(parentAudit),p=split(pType),a=split(aType);
  p.current=current(p.conclusion);a.current=current(a.conclusion);
  const expected=x=>x.prefix+"    (\n"+x.conclusion+"\n    ) ∧\n    ("+x.current.guard+x.current.exists+"\n        ("+x.current.witness+"\n        ) ∧\n"+composition.new_guarded_consequence+")";
  add("type.exact_source_composition",publicType(src,name)===expected(p));
  add("type.exact_literal_composition",auditType(audit)===expected(a));
  add("type.whole_parent_source_conclusion",src.includes(p.conclusion));
  add("type.whole_parent_literal_conclusion",audit.includes(a.conclusion));
  add("type.exact_old_same_witness",p.current.witness===a.current.witness&&src.includes(p.current.witness)&&audit.includes(a.current.witness));
  add("type.source_full_aliases",types.complete_source_type===publicType(src,name)&&types.full_type===types.complete_source_type);
  add("type.literal_full_aliases",types.complete_literal_audit_type===auditType(audit)&&types.full_literal_type===types.complete_literal_audit_type);
  add("type.original_prefix_exact",p.prefix===a.prefix&&publicType(src,name).startsWith(p.prefix)&&auditType(audit).startsWith(a.prefix));
  add("type.17_original_binders",(types.public_telescope.match(/^    \([A-Za-z][A-Za-z0-9_]*\s*:/gm)||[]).length===17);
  add("type.14_original_premises",(types.public_telescope.match(/^    \((?:ht|hcan|hL|hcU|hcT|hcR|hQ|hg|h0|h1|h2|hpal|hQone|hUthree)\s*:/gm)||[]).length===14);
  add("type.original_five",scope.original_binders===17&&scope.original_premises===14&&scope.original_conclusion_implications===5&&types.original_conclusion_implications===5);
  add("type.no_extra_public_assumptions",scope.additional_public_premises===0&&scope.new_public_premises.length===0&&types.additional_public_premises===0&&types.new_public_premises.length===0);
  add("source.sole_parent_import",eq(src.split("\n").filter(x=>x.startsWith("import ")),["import "+/^namespace (.+)$/m.exec(parent)[1]]));
  add("source.sole_current_public_endpoint",(src.match(/^theorem /gm)||[]).length===1&&src.includes("theorem "+name));
  add("source.no_placeholders_or_unsafe_tactics",!/\b(sorry|admit|axiom|unsafe|native_decide|run_tac|by_contra)\b/.test(src));
  add("source.options_preserved",eq(src.split("\n").filter(x=>x.startsWith("set_option ")),parent.split("\n").filter(x=>x.startsWith("set_option "))));
  add("audit.exact_import",audit.startsWith("import "+scope.module+"\n"));
  add("audit.explicit_original_application",audit.includes("  exact "+scope.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree\n"));
  add("audit.original_literal_predicate_expansions_retained",!/\bNineteenSupport\b|\bNinePlateau\b|\bTwentiethMiddleRows\b/.test(types.complete_literal_audit_type));
  const copies=J("EXACT_PRIVATE_COPIES.json");
  for(const r of copies.parent_exact){
    add("copy.parent:"+r.name,decl(parent,r.name)===r.complete_body&&decl(src,r.name)===r.complete_body&&pin(H.fingerprint(r.complete_body),r));
  }
  const scalar=files["reference/CHECKED_SCALAR_SOURCE.lean"];
  const helper=copies.checked_private_helper;
  add("copy.checked_private_helper",decl(scalar,helper.name)===helper.complete_body&&decl(src,helper.name)===helper.complete_body&&pin(H.fingerprint(helper.complete_body),helper));
  let original=decl(scalar,copies.checked_scalar_adaptation.name),changed=original;
  for(const [i,op] of copies.checked_scalar_adaptation.operations.entries()){
    add("scalar.adapter_unique:"+i,changed.split(op.before).length===2);
    changed=changed.replace(op.before,op.after);
  }
  add("scalar.exact_adapted_whole_body",changed===copies.checked_scalar_adaptation.complete_current_body&&decl(src,copies.checked_scalar_adaptation.name)===changed);
  let inverse=changed;
  for(const op of [...copies.checked_scalar_adaptation.operations].reverse())inverse=inverse.replace(op.after,op.before);
  add("scalar.exact_inverse",inverse===original);
  const provider=files["reference/CHECKED_PROVIDER_SOURCE.lean"];
  add("scalar.provider_body_exact",decl(src,"same_ancestor24_bounds")==="private "+decl(provider,"same_ancestor24_bounds"));
  const nb=J("NEW_LEMMA_BINDINGS.json"),history=nb.new_private[0];
  add("history.exact_new_body",history.name==="same_one_seventeen_two_history"&&decl(src,history.name)===history.body&&pin(H.fingerprint(history.body),history));
  add("history.exact_scalar_application",history.body.includes("exact same_one_seventeen_two_forces_nine\n    (A 26)")&&history.body.endsWith("    eP26 hHigh hEmit hUHigh eT26 hTHigh eR26 hRHigh\n"));
  for(const text of ["hQ25eq : 2 = carry (R U L) 25 + carry (R U L) (L - 26)","Nat.mod_eq_of_lt hRl25lt, Nat.mod_eq_of_lt hRh26lt","hRh26 : carry (R U L) (L - 26) = 1","row_grow A V 25","hAP 26","row_high P W 26","row_high U L 26","row_high (T U L) L 26","row_high (R U L) L 26","row_ng U L 26","row_ng (T U L) L 26"]){
    add("history.port:"+text,history.body.includes(text));
  }
  for(const text of ["(carry A (V - 25))","(carry A (V - 26))","(carry P (W - 26))","(carry P (W - 27))","(carry U (L - 27))","(carry (T U L) (L - 27))","(carry (R U L) (L - 27))"]){
    add("history.exact_cut_argument:"+text,history.body.includes(text));
  }
  add("public.same_selected_witnesses",nb.public.body.includes("hPrevious.2 hUten hU14 hU15 hQ17seven hQ18seventeen")&&nb.public.body.includes("refine ⟨hU25lower, a, p, V, W, hOldWitness, ?_⟩")&&nb.public.body.includes("have hFrame := hOldWitness.1.1.1")&&nb.public.body.includes("hOldWitness.2.2 hQ24seventeen"));
  add("public.no_omega",!/\bomega\b/.test(nb.public.body));
  add("public.exact_body_and_pin",src.includes(nb.public.body)&&pin(H.fingerprint(nb.public.body),nb.public));
  const oldGraph=J("reference/PARENT_EXACT_SOURCE_CLOSURE.json"),graph=J("EXACT_SOURCE_CLOSURE.json");
  const expectedGraph={...oldGraph.graph,[scope.module]:[/^namespace (.+)$/m.exec(parent)[1]]};
  const edges=Object.values(graph.graph).flat();
  add("graph.only_one_source_import_extension",eq(graph.graph,expectedGraph));
  add("graph.73_110_5",Object.keys(graph.graph).length===73&&edges.filter(x=>x.startsWith("P196.")).length===110&&edges.filter(x=>x.startsWith("Std")).length===5);
  add("graph.historical_labels_preserved",graph.basis.accepted_inputs===61&&graph.basis.pending_suppliers===11&&graph.basis.target_modules===1&&graph.new_native_admission===false);
  const api=J("CURRENT_API_BINDINGS.json"),oldApi=J("reference/PARENT_API_BINDINGS.json");
  add("api.exact_inherited_headers",eq(api.core_primary_headers,oldApi.core_primary_headers)&&eq(api.project_primary_headers,oldApi.project_primary_headers));
  add("api.actual_parent_relative_resolution",api.resolved_primary_files.length===5&&api.resolved_primary_files.every(x=>x.actual_saved_path_verified===true&&x.commit===scope.parent.commit&&x.path.startsWith(scope.parent.root+"/")));
  for(const row of [...api.core_primary_headers,...api.project_primary_headers]){
    add("api.header_pin:"+row.name,pin(H.fingerprint(row.header),row.header_identity));
  }
  const ver=J("reference/CHECKED_SCALAR_VERIFICATION.json"),res=J("reference/CHECKED_SCALAR_CURRENT_RESULT.json"),rb=J("reference/CHECKED_SCALAR_READBACK.json");
  add("scalar.saved_actual_three_stage_success",ver.status==="PASS_NEW_ISOLATED_SCALAR_COMPILE_REPLAY_LITERAL_AUDIT"&&ver.stages.length===3&&ver.stages.every(x=>x.returncode===0));
  add("scalar.saved_accepted_isolated_scope",res.status==="CHECKED_ISOLATED_SCALAR_ONLY"&&res.original_boundary.full_original_endpoint_compiled===false&&res.no_current_project_admission===true);
  add("scalar.saved_whole_object_readback",rb.status==="PASS_COMPLETE_CHECKED_ISOLATED_SCALAR_READBACK"&&rb.complete_saved_binary_read.whole_base64_exact===true&&rb.complete_saved_binary_read.git_sha_exact===true&&pin(rb.complete_saved_binary_read,res.object));
  add("scalar.saved_costs_not_hidden",res.current_attempts.compile===2&&res.current_attempts.failed_compile===1&&res.current_attempts.successful_compile===1&&res.preceding_isolated_costs.compile_timeouts===2);
  add("scalar.actual_prior_report_only",J("reference/CHECKED_SCALAR_BINDING_REPORT.json").failed.length===0);
  const resolution=J("DEPENDENCY_RESOLUTION.json"),refs=J("REFERENCE_BINDINGS.json");
  add("dependency.parent_exact",resolution.current_parent.commit===scope.parent.commit&&resolution.current_parent.source.sha256===scope.parent.source.sha256&&resolution.current_parent.audit.sha256===scope.parent.audit.sha256);
  add("dependency.parent_uncompiled_honest",resolution.current_parent.compiled===false&&resolution.current_parent.independent_source_review===null);
  for(const row of refs.files)add("reference:"+row.path,pin(H.fingerprint(files[row.path]),row)&&typeof row.locator?.commit==="string"&&typeof row.locator?.path==="string");
  add("scope.source_only_zero_execution",scope.compiled===false&&scope.native_acceptance===false&&scope.new_object===null&&scope.current_scalar_executions===0&&scope.old_scalar_suites_repeated===0&&scope.current_project_native===0&&scope.current_provider_originals===0&&scope.ref_mutations===0);
  const failed=checks.filter(x=>!x.passed);
  return {schema:1,status:failed.length?"FAIL_SOURCE_ONLY_CURRENT_DATA":"PASS_SOURCE_ONLY_CURRENT_DATA_NOT_LEAN",checked:checks.length,failed,checks,compiled:false,native_acceptance:false,new_object:null,old_scalar_execution:0,new_scalar_execution:0,project_native:0,provider_originals:0};
}
