function runIncoming16Checks(I,H){
  const checks=[]; const ck=(name,pass,detail)=>{checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});};
  const src=I.source, audit=I.audit, old=I.oldSource, oldAudit=I.oldAudit, api=I.api, reuse=I.reuse, prior=I.priorReview;
  function pin(name,text,want){const got=H(text);ck(name+".bytes",got.bytes===want.bytes,{actual:got.bytes,expected:want.bytes});ck(name+".sha256",got.sha256===want.sha256);ck(name+".git_blob",got.git_blob===(want.git_blob_sha1||want.git_blob));return got;}
  const identities={source:pin("paired_source",src,api.source),audit:pin("paired_audit",audit,api.audit),baseline_source:pin("baseline_source",old,api.prior_source),baseline_audit:pin("baseline_audit",oldAudit,api.prior_audit),prior_review:pin("prior_review",I.priorReviewText,api.prior_independent_review)};
  function decls(t){const ms=[...t.matchAll(/^(private )?(theorem|def|structure|inductive) ([A-Za-z0-9_]+)/gm)],o={};for(let i=0;i<ms.length;i++){let b=t.slice(ms[i].index,i+1<ms.length?ms[i+1].index:t.length);const first=b.indexOf("\n")+1,stop=b.slice(first).search(/^(?:#|end |\/--|\/-!)/m);if(stop>=0)b=b.slice(0,first+stop);o[ms[i][3]]={text:b.trimEnd(),private:!!ms[i][1],kind:ms[i][2]};}return o;}
  const ds=decls(src),ods=decls(old);
  function patches(label,initial,ps,expected){let t=initial;for(let i=0;i<ps.length;i++){const p=ps[i],n=t.split(p.before).length-1;ck(label+".forward_site_"+i,n===1,{occurrences:n});if(n===1)t=t.replace(p.before,p.after);}ck(label+".whole_forward",t===expected);for(let i=ps.length-1;i>=0;i--){const p=ps[i],n=t.split(p.after).length-1;ck(label+".inverse_site_"+i,n===1,{occurrences:n});if(n===1)t=t.replace(p.after,p.before);}ck(label+".whole_inverse",t===initial);}
  patches("whole_source",old,reuse.whole_source_patches,src);
  patches("shared_core",ods.four_step_head749_nine_nine_ninth_bound.text,reuse.shared_core_exact_three_patches,ds.four_step_head749_nine_nine_sixteen_profile.text);
  patches("physical_endpoint",ods[reuse.new_physical_construction.prior_endpoint].text,reuse.new_physical_construction.patches,ds.six_step_head749_sixteen_tail_predecessor_eighth.text);
  patches("actual_endpoint",ods[reuse.new_actual_construction.prior_endpoint].text,reuse.new_actual_construction.patches,ds.actual196_head749_sixteen_tail_predecessor_eighth.text);
  ck("projection_adapter_exact",reuse.shared_old_core_projection_adapter.trim()===ds.four_step_head749_nine_nine_ninth_bound.text);
  ck("whole_audit_append_exact",audit===oldAudit+reuse.audit_suffix);
  ck("old_audit_prefix_bytes",H(oldAudit).bytes===reuse.audit_original_prefix_bytes);
  const privateNames=Object.keys(ods).filter(n=>ods[n].private&&n!=="four_step_head749_nine_nine_ninth_bound");
  const publicNames=Object.keys(ods).filter(n=>!ods[n].private);
  for(const n of privateNames)ck("unchanged_private."+n,ds[n]?.text===ods[n].text);
  for(const n of publicNames)ck("unchanged_public."+n,ds[n]?.text===ods[n].text);
  ck("all_old_public_count",publicNames.length===14);
  ck("all_old_private_body_count",privateNames.length===65,{actual:privateNames.length,author_summary:reuse.unchanged_private_declarations,scope:"All old private theorem bodies except the replaced core; the author summary undercounts by two."});
  ck("new_public_count",Object.values(ds).filter(d=>!d.private).length===16);
  ck("new_declaration_count",Object.keys(ds).filter(n=>!ods[n]).length===12);
  ck("prior_schema",prior.schema==="p196-independent-source-api-review-v1");
  ck("prior_origin",prior.reviewed_commit===api.prior_source.commit);
  ck("prior_source_identity",prior.source.sha256===api.prior_source.sha256);
  ck("prior_audit_identity",prior.audit.sha256===api.prior_audit.sha256);
  ck("prior_no_failures",prior.checks_failed===0&&prior.blockers.length===0);
  ck("prior_native_pending",prior.native_acceptance===false);
  ck("imports_unchanged",JSON.stringify(src.match(/^import .+$/gm))===JSON.stringify(old.match(/^import .+$/gm)));
  ck("options_unchanged",JSON.stringify(src.match(/^set_option .+$/gm))===JSON.stringify(old.match(/^set_option .+$/gm)));
  ck("no_new_axioms_or_bypass",!/\b(sorry|admit|native_decide|unsafe)\b|^\s*axiom\s/m.test(src));
  const typ=d=>{const start=d.text.indexOf("\n");const end=d.text.indexOf(" :=",start);if(start<0||end<0)throw Error("declaration type frame");return d.text.slice(start,end);};
  const pubTypes={},expanded={},rawPublic={},rawExpanded={},applications={};
  const examples=[...audit.matchAll(/^example\b/gm)].map((m,i,ms)=>audit.slice(m.index,i+1<ms.length?ms[i+1].index:audit.length));
  ck("complete_audit_example_count",examples.length===16);
  for(const ep of api.ordered_endpoints){
    const n=ep.split(".").pop(),d=ds[n];ck("endpoint_declared."+n,!!d&&!d.private);
    const raw=typ(d),type=raw.trim();pubTypes[ep]=type;rawPublic[ep]=raw;
    ck("api_public_type."+n,type===api.full_public_types[ep]);
    const matching=examples.filter(e=>{const b=e.slice(e.indexOf(":=")+2).split(/\n(?:#print|#check)/)[0];return new RegExp("(?:^|[^A-Za-z0-9_])"+n+"(?:\\s|$)").test(b);});
    ck("one_complete_audit_application."+n,matching.length===1);
    if(matching.length===1){const e=matching[0],j=e.indexOf(":="),ar=e.slice("example".length,j).trimEnd();expanded[ep]=ar.trim();rawExpanded[ep]=ar;applications[ep]=e.slice(j+2).split(/\n(?:#print|#check)/)[0].trim();
      ck("source_audit_full_type."+n,type===ar.trim());ck("api_expanded_type."+n,ar.trim()===api.full_expanded_types[ep]);}
    ck("source_axiom_query."+n,src.includes("#print axioms "+ep));
    ck("audit_axiom_query."+n,audit.includes("#print axioms "+ep));
    if(publicNames.includes(n))ck("prior_type_preserved."+n,type===prior.full_public_types[ep]);
  }
  for(const ep of api.new_endpoints){const n=ep.split(".").pop(),raw=rawPublic[ep],kind=n.startsWith("actual196")?"actual":"physical",caller=api.original_callers[kind];ck("new_raw_type."+n,raw===api.new_raw_types[n]);pin("new_type."+n,raw,api.new_full_type_identities[n]);ck("original_caller."+n,raw.startsWith(caller.text+" :"));pin("original_caller_pin."+kind,caller.text,caller);const args=(caller.text.match(/\([a-zA-Z][a-zA-Z0-9_]*\s*:/g)||[]).length;ck("original_argument_count."+n,args===(kind==="actual"?8:6));}
  const coreOld=typ(ods.four_step_head749_nine_nine_ninth_bound),coreAdapter=typ(ds.four_step_head749_nine_nine_ninth_bound);ck("old_private_interface_preserved",coreOld===coreAdapter);
  ck("generic_rows_no_iterpairs",!ds.incoming_sixteen_tail_profile_of_rows.text.includes("iterPairs"));
  ck("generic_rows_contains_actual_high_transition",ds.incoming_sixteen_tail_profile_of_rows.text.includes("(folded_carry_transition a W i hi ha.2.2.2.1).2.symm") && ds.incoming_sixteen_tail_profile_of_rows.text.includes("have hVhigh8 := upper v L 8 hv hi8") && ds.incoming_sixteen_tail_profile_of_rows.text.includes("hVhigh8 hVout8\u0027"));
  ck("actual_canonical_t_minus_four",ds.actual196_head749_sixteen_tail_predecessor_eighth.text.includes("Canonical (orbit 196 (t - 4))"));
  ck("actual_time_premise_three",rawPublic[api.new_endpoints[1]].includes("(ht : 3 ≤ t)"));
  ck("canonical_cut_transport_upto",ds.actual196_head749_sixteen_tail_predecessor_eighth.text.includes("(carry_congr_upto (columnSum eP (iterPairs s L 2).1) (iterPairs s L 2).2"));
  ck("source_pending_status",api.native_acceptance===false);
  return {schema:"p196-incoming16-independent-static-checks-v1",checks,checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,identities,private_bodies_unchanged:privateNames.length,public_bodies_unchanged:publicNames.length,full_public_types:pubTypes,full_expanded_types:expanded,raw_full_public_types:rawPublic,raw_full_expanded_types:rawExpanded,audit_applications:applications,new_declarations:Object.keys(ds).filter(n=>!ods[n]),native_calls:0,payload_reads:0};
}
