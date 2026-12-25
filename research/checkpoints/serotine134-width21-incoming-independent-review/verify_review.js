function runWidth21IndependentChecks(I,H) {
  const checks=[];
  const ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  const src=I.source,audit=I.audit,old=I.baselineSource,oldAudit=I.baselineAudit,api=I.api,reuse=I.reuse,prior=JSON.parse(I.priorReviewText);
  function pin(name,text,want){const got=H(text);ck(name+".bytes",got.bytes===want.bytes,{actual:got.bytes,expected:want.bytes});ck(name+".sha256",got.sha256===want.sha256);ck(name+".git_blob",got.git_blob===(want.git_blob_sha1||want.git_blob));return got;}
  const identities={
    source:pin("source",src,api.source),audit:pin("audit",audit,api.audit),
    baseline_source:pin("baseline_source",old,api.baseline_source),baseline_audit:pin("baseline_audit",oldAudit,api.baseline_audit),
    prior_review:pin("prior_review",I.priorReviewText,api.prior_independent_review),
    foundation:H(I.foundation)
  };
  ck("foundation.original_blob",identities.foundation.git_blob===api.foundation_binding.git_blob_sha1);
  ck("current.paired_origin",api.source.commit===I.pairedCommit&&api.audit.commit===I.pairedCommit);
  ck("prior.genuine_schema",prior.schema==="p196-independent-source-api-review-v1");
  ck("prior.genuine_source",prior.reviewed_commit===api.baseline_source.commit&&prior.source.sha256===identities.baseline_source.sha256);
  ck("prior.genuine_audit",prior.audit.sha256===identities.baseline_audit.sha256);
  ck("prior.source_only",prior.native_acceptance===false&&prior.checks_failed===0&&prior.blockers.length===0);
  ck("prior.declared_counts",prior.checks_passed===296&&prior.findings_passed===22);
  function applyExact(label,input,ps,expected){
    let t=input;
    for(let i=0;i<ps.length;i++){const p=ps[i],n=t.split(p.before).length-1;ck(label+".forward_site."+i,n===1,{occurrences:n});if(n!==1)continue;t=t.replace(p.before,p.after);}
    ck(label+".whole_forward",t===expected);
    for(let i=ps.length-1;i>=0;i--){const p=ps[i],n=t.split(p.after).length-1;ck(label+".inverse_site."+i,n===1,{occurrences:n});if(n!==1)continue;t=t.replace(p.after,p.before);}
    ck(label+".whole_inverse",t===input);
  }
  ck("source.exact_three_patches",reuse.source_patches.length===3);
  applyExact("source",old,reuse.source_patches,src);
  for(let i=0;i<reuse.source_patches.length;i++){const p=reuse.source_patches[i];pin("source.patch."+i+".before",p.before,p.before_identity);pin("source.patch."+i+".after",p.after,p.after_identity);}
  ck("audit.exact_one_append",reuse.audit_patches.length===1);
  const ap=reuse.audit_patches[0];
  ck("audit.append_offset",ap.before===""&&ap.insertion_offset===oldAudit.length);
  ck("audit.whole_forward",audit===oldAudit.slice(0,ap.insertion_offset)+ap.after+oldAudit.slice(ap.insertion_offset));
  ck("audit.whole_inverse",audit.slice(0,ap.insertion_offset)+audit.slice(ap.insertion_offset+ap.after.length)===oldAudit);
  ck("audit.prefix_bytes",audit.startsWith(oldAudit)&&H(oldAudit).bytes===10637);
  function decls(t){
    const ms=[...t.matchAll(/^(private )?(?:noncomputable )?(theorem|def|lemma|structure|inductive) ([A-Za-z0-9_]+)/gm)],o={};
    for(let i=0;i<ms.length;i++){let b=t.slice(ms[i].index,i+1<ms.length?ms[i+1].index:t.length);const first=b.indexOf("\n")+1,stop=b.slice(first).search(/^(?:#|end |\/--|\/-!)/m);if(stop>=0)b=b.slice(0,first+stop);o[ms[i][3]]={text:b.trimEnd(),private:!!ms[i][1],kind:ms[i][2]};}
    return o;
  }
  const ds=decls(src),ods=decls(old),oldPrivate=Object.keys(ods).filter(n=>ods[n].private),oldPublic=Object.keys(ods).filter(n=>!ods[n].private);
  const signature=d=>{let j=d.text.indexOf(" := by");if(j<0)j=d.text.indexOf(" :=");if(j<0)throw Error("Signature frame: "+d.text.slice(0,90));return d.text.slice(0,j);};
  const changedOld=["incoming_sixteen_tail_profile_of_rows","four_step_head749_nine_nine_sixteen_profile"];
  ck("baseline.private_count",oldPrivate.length===76,{actual:oldPrivate.length});
  ck("baseline.public_count",oldPublic.length===16,{actual:oldPublic.length});
  for(const n of oldPrivate){ck("old_private_header."+n,!!ds[n]&&signature(ds[n])===signature(ods[n]));if(!changedOld.includes(n))ck("old_private_body."+n,ds[n]?.text===ods[n].text);}
  for(const n of oldPublic)ck("old_public_body."+n,ds[n]?.text===ods[n].text);
  ck("old_private_changed_only_two",JSON.stringify(oldPrivate.filter(n=>ds[n]?.text!==ods[n].text).sort())===JSON.stringify([...changedOld].sort()));
  const newPrivate=Object.keys(ds).filter(n=>ds[n].private&&!ods[n]),newPublic=Object.keys(ds).filter(n=>!ds[n].private&&!ods[n]);
  ck("new_private_exact_twelve",newPrivate.length===12&&JSON.stringify([...newPrivate].sort())===JSON.stringify([...reuse.new_private_declarations].sort()));
  ck("new_public_exact_two",newPublic.length===2&&JSON.stringify(newPublic)===JSON.stringify(api.new_endpoints.map(e=>e.split(".").pop())));
  ck("imports.unchanged",JSON.stringify(src.match(/^import .+$/gm))===JSON.stringify(old.match(/^import .+$/gm)));
  ck("options.unchanged",JSON.stringify(src.match(/^set_option .+$/gm))===JSON.stringify(old.match(/^set_option .+$/gm)));
  ck("options.heartbeat_bound",src.includes("set_option maxHeartbeats 4000000"));
  ck("source.no_new_axioms_or_bypass",!/\b(sorry|admit|native_decide|unsafe)\b|^\s*axiom\s/m.test(src));
  const type=d=>{const j=d.text.indexOf(":= by");if(j<0)throw Error("Theorem body frame");return d.text.slice(d.text.indexOf("\n"),j);};
  const examples=[...audit.matchAll(/^example\b/gm)].map((m,i,ms)=>audit.slice(m.index,i+1<ms.length?ms[i+1].index:audit.length));
  ck("audit.complete_eighteen_examples",examples.length===18);
  const fullTypes={},expanded={},rawTypes={},rawExpanded={},applications={},typePins={};
  for(const ep of api.ordered_endpoints){
    const name=ep.split(".").pop(),d=ds[name];ck("endpoint.declared."+name,!!d&&!d.private);
    const raw=type(d),trim=raw.trim();fullTypes[ep]=trim;rawTypes[ep]=raw;typePins[ep]={raw:H(raw),trimmed:H(trim)};
    ck("public_type.api."+name,trim===api.full_public_types[ep]);
    const matches=examples.filter(e=>{const j=e.indexOf(":=");return j>=0&&new RegExp("(?:^|[^A-Za-z0-9_])"+name+"(?:\\s|$)").test(e.slice(j+2).split(/\n(?:#print|#check)/)[0]);});
    ck("audit.unique_application."+name,matches.length===1);
    if(matches.length===1){
      const e=matches[0],j=e.indexOf(":="),eraw=e.slice("example".length,j).trimEnd();expanded[ep]=eraw.trim();rawExpanded[ep]=eraw;
      applications[ep]=e.slice(j+2).split(/\n(?:#print|#check)/)[0].trim();
      ck("audit.full_type_equal."+name,trim===eraw.trim());
      ck("audit.api_type."+name,expanded[ep]===api.full_expanded_types[ep]);
    }
    ck("source.axiom_query."+name,src.includes("#print axioms "+ep));
    ck("audit.axiom_query."+name,audit.includes("#print axioms "+ep));
    if(oldPublic.includes(name))ck("prior.public_type_preserved."+name,trim===prior.full_public_types[ep]);
  }
  ck("endpoint.order",Object.keys(fullTypes).length===18&&Object.keys(prior.full_public_types).every(e=>e in fullTypes));
  for(const ep of api.new_endpoints){
    const name=ep.split(".").pop(),kind=name.startsWith("actual196")?"actual":"physical",caller=api.original_callers[kind],raw=rawTypes[ep];
    ck("new_type.raw."+name,raw===api.new_raw_types[ep]);
    pin("new_type.raw_identity."+name,raw,api.new_full_type_identities[ep].raw);
    pin("new_type.trimmed_identity."+name,raw.trim(),api.new_full_type_identities[ep].trimmed);
    ck("caller.exact_original."+name,raw.startsWith(caller.block+" :"));
    pin("caller.identity."+kind,caller.block,caller);
    const names=[...caller.block.matchAll(/\(([A-Za-z][A-Za-z0-9_]*)\s*:/g)].map(m=>m[1]);
    ck("caller.ordered_arguments."+name,JSON.stringify(names)===JSON.stringify(caller.names)&&names.length===caller.argument_count&&names.length===(kind==="actual"?8:6));
    ck("guards.conclusion_side."+name,raw.slice(caller.block.length).startsWith(" :")&&!caller.block.includes("21")&&!caller.block.includes("W - 6"));
  }
  const center=ds.width_twenty_center_upper_equal.text, bridge=ds.width_twenty_incoming_center_impossible.text, generic=ds.incoming_large_tenth_tail_profile_of_rows.text;
  ck("center.reflection_actual_indices",center.includes("(ha.2.2.2.1 9 (by decide)).symm")&&center.includes("carry q 11 = carry q 10"));
  ck("center.two_consecutive_carries",center.includes("(q 9 + (q 9 + carry q 9) / 10) / 10 = (q 9 + carry q 9) / 10"));
  ck("center.uses_genuine_bounds",center.includes("(ha.2.2.1 9 (by decide))")&&center.includes("(carry_bounded q 20 ha.2.2.1 9 (by decide))"));
  ck("center.carry_definition",I.foundation.includes("| i + 1 => (q i + carry q i) / 10"));
  ck("center.actual_same_rows",bridge.includes("(hPS : s = nextColumns p 20) (hSV : v = nextColumns s 20)")&&bridge.includes("(hVR : r = nextColumns v 20)"));
  ck("center.no_external_incoming_bits",bridge.includes("have hPcenter := width_twenty_center_upper_equal p hp")&&bridge.includes("have hScenter := width_twenty_center_upper_equal s hs")&&bridge.includes("have hVcenter := width_twenty_center_upper_equal v hv"));
  ck("center.R9_17_and_18_cases",bridge.includes("rcases hprofile with ⟨hr917, _hr11⟩ | ⟨hr918, hr11⟩"));
  ck("scalar.S8_four_retained",ds.center_sixteen_scalar_impossible.text.includes("rcases hS.1 with hs84 | hs89")&&ds.center_sixteen_scalar_impossible.text.includes("have hs94 : s9 = 4"));
  ck("center.overflows_actual_V",bridge.includes("have hRcenter := even_center_overflow v 10 hcV")&&bridge.includes("rw [← hVR, hV10, hVlow10] at hRcenter"));
  ck("center.R_upper10_same_low11",bridge.includes("change (r 10 + carry r 10) / 10 = 0 at hr11"));
  ck("generic.actual_rows_only",!generic.includes("iterPairs")&&generic.includes("(hRQ : q = nextColumns r (L + 1))"));
  ck("generic.both_Q_tenths",generic.includes("(hq9 : q 9 = 16 ∨ q 9 = 17)"));
  ck("generic.actual_V_high8_transition",generic.includes("have hVhigh8 := upper v L 8 hv hi8")&&generic.includes("hVhigh8 hVout8'"));
  ck("generic.retained_linear_relation",generic.includes("q 9 + 19 = 2 * r 9 + carry r ((L + 1) - 10)"));
  const core=ds.four_step_head749_nine_nine_width_twenty_one_profile.text;
  const oldCore=ods.four_step_head749_nine_nine_sixteen_profile.text,startMarker="  let S : Nat × (Nat → Nat) :=",oldEnd="    refine ⟨⟨hPW7, hP0, hP1, hP2, hP3, hP4, hP5, hP6⟩,",newEnd="    have hVL' : V.1 = L :=";
  ck("transport.33129_byte_common_core_exact",oldCore.slice(oldCore.indexOf(startMarker),oldCore.indexOf(oldEnd))===core.slice(core.indexOf(startMarker),core.indexOf(newEnd)));

  ck("transport.width20_from_same_Q",core.includes("have hL20 : L = 20 := Nat.succ.inj (hQL.symm.trans hQ21)"));
  ck("transport.actual_PSV_admissibility",core.includes("hL20 ▸ ha")&&core.includes("hL20 ▸ (hSW ▸ haS)")&&core.includes("hL20 ▸ (hVL' ▸ haV)"));
  ck("old_generic.wrapper_specialization",ds.incoming_sixteen_tail_profile_of_rows.text.includes("hq0 hq8 (Or.inl hq9)")&&ds.incoming_sixteen_tail_profile_of_rows.text.includes("rw [hq9, hR918, hR10] at hlinear"));
  ck("old_core.wrapper_projection",ds.four_step_head749_nine_nine_sixteen_profile.text.includes("exact ⟨h.1, fun hc => ⟨(h.2 hc).1, (h.2 hc).2.1, (h.2 hc).2.2.1⟩⟩"));
  const phys=ds.six_step_head749_width_twenty_one_tenth_exclusion.text,actual=ds.actual196_head749_width_twenty_one_tenth_exclusion.text;
  ck("physical.P_is_same_two_step",phys.includes("let P := iterPairs f L 2")&&phys.includes("iterPairs_from_two f L 4"));
  ck("physical.hback_from_existing_SAME_providers",["two_step_head34_coefficient_bounds","two_step_head34_nine_one_sixth_le_eleven","two_step_head34_nine_one_nine_eighteen_eighth_le_nine","two_step_head34_nine_one_nine_eighteen_upper_seventh_zero"].every(n=>phys.includes(n)));
  ck("physical.projection_exact",phys.includes("exact (hr.2 hupper).2.2.2 hW21 hninth"));
  ck("actual.time_three_preserved",type(ds.actual196_head749_width_twenty_one_tenth_exclusion).includes("(ht : 3 ≤ t)"));
  ck("actual.time_room_derived",actual.includes("obtain ⟨hW7, ht6⟩ := actual_head749_fifth_nine_room"));
  ck("actual.six_ancestor_same_orbit",actual.includes("canonical_exists (orbit 196 (t - 6))")&&actual.includes("Nat.sub_add_cancel ht6"));
  ck("actual.canonical_representation",actual.includes("iterPairs_representation (orbit 196 (t - 6))")&&actual.includes("canonical_columns_agree"));
  ck("actual.carry_upto_width",actual.includes("(carry_congr_upto (iterPairs s L 6).2 (columnSum q W) W hagree")&&actual.includes("(W - 6) (Nat.sub_le W 6)"));
  ck("actual.indices8_9_bounded",actual.includes("have hi8 : 8 < W := by rw [hW21]; decide")&&actual.includes("have hi9 : 9 < W := by rw [hW21]; decide"));
  ck("actual.final_width_and_heads_same",actual.includes("exact hf hthird hfifth hcarry6 (hw.trans hW21) hninth"));
  ck("status.native_pending",api.native_acceptance===false);
  return {schema:"p196-width21-incoming-independent-static-checks-v1",checks,checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,
    identities,counts:{old_publics:oldPublic.length,old_private_headers:oldPrivate.length,old_private_bodies_unchanged:oldPrivate.length-changedOld.length,new_private:newPrivate.length,new_public:newPublic.length,current_public:Object.keys(fullTypes).length},
    full_public_types:fullTypes,full_expanded_types:expanded,raw_full_public_types:rawTypes,raw_full_expanded_types:rawExpanded,type_identities:typePins,audit_applications:applications,
    imports:src.match(/^import .+$/gm),options:src.match(/^set_option .+$/gm),new_private_declarations:newPrivate,native_calls:0,original_artifact_requests:0,payload_reads:0};
}
