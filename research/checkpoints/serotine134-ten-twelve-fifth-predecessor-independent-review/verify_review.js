function block(text,name){const m=[...text.matchAll(/^(?:private )?(?:theorem|def) (\w+)/gm)].find(x=>x[1]===name);if(!m)return null;const tail=text.slice(m.index),next=tail.slice(1).search(/^(?:private (?:theorem|def)|theorem|#print|end)\b/m);let body=next<0?tail:tail.slice(0,next+1);const doc=body.indexOf("\n/--");if(doc>=0)body=body.slice(0,doc);return body.trimEnd();}

function reviewFifth(I,H,block){
 const checks=[],ck=(id,ok,detail)=>checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,ceq=(a,b)=>eq(canon(a),canon(b));
 const R=I.records,pin=(s,p)=>{const h=H(s);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===(p.git_blob||p.git_blob_sha1);};
 for(const [name,r]of Object.entries(R))ck("input."+name,pin(r.content,r.pin));
 const s=R.source.content,a=R.audit.content,b=R.baseline_source.content,ba=R.baseline_audit.content,delta=JSON.parse(R.delta.content),api=JSON.parse(R.api.content),deps=JSON.parse(R.dependencies.content),prior=JSON.parse(R.prior_review.content),oldDeps=JSON.parse(R.baseline_dependencies.content),cp=JSON.parse(R.checkpoint.content);
 const M="P196.Actual196NongrowthAdjacency.TenTwelveElevenNineIncomingProfile",P="2d95ddf4f6ce05a52414ec4e890de29e79a218ed",BP="7c84cf06037d33c4814d8beeb7919d2e7a2e1cf9",last="actual196_ten_twelve_eleven_nine_fifth_predecessor_profile";
 ck("paired_origins",I.reviewed_commit===P&&R.source.commit===P&&R.audit.commit===P&&api.paired_commit===P);
 for(const role of ["source","audit"]){ck("current_declared_"+role,pin(R[role].content,delta.current[role])&&pin(R[role].content,api[role])&&api[role].commit===P&&api[role].path===R[role].path);ck("baseline_declared_"+role,pin(R["baseline_"+role].content,delta.baseline[role])&&delta.baseline[role].commit===BP);}
 ck("prior_genuine_report",prior.schema==="p196-independent-source-api-review-v1"&&prior.status==="SOURCE_API_PASS_NATIVE_PENDING"&&prior.reviewed_commit===BP&&prior.checks_failed===0&&eq(prior.blockers,[])&&prior.native_acceptance===false);
 ck("prior_report_current_binding",pin(R.prior_review.content,deps.same_module_baseline.genuine_independent_review)&&deps.same_module_baseline.genuine_independent_review.commit===R.prior_review.commit&&deps.same_module_baseline.genuine_independent_review.path===R.prior_review.path);
 ck("three_exact_source_patches",delta.source_patches.length===3);
 let x=b;
 for(const p of delta.source_patches){ck("forward_occurrence."+p.label,x.split(p.before).length-1===1);x=x.replace(p.before,p.after);}
 ck("whole_source_forward",x===s);
 for(const p of [...delta.source_patches].reverse()){ck("inverse_occurrence."+p.label,x.split(p.after).length-1===1);x=x.replace(p.after,p.before);}
 ck("whole_source_inverse",x===b);
 ck("complete_audit_append",a===ba+delta.audit_append&&a.slice(0,ba.length)===ba&&H(ba).bytes===6078&&a.slice(-delta.audit_append.length)===delta.audit_append);
 const names=t=>Array.from(t.matchAll(/^(?:private )?(?:theorem|def) (\w+)/gm),m=>m[1]),oldNames=names(b),allNames=names(s),newNames=allNames.filter(n=>!oldNames.includes(n));
 ck("old70_current79",oldNames.length===70&&allNames.length===79&&new Set(allNames).size===79);
 for(const n of oldNames)ck("unchanged_declaration."+n,block(s,n)===block(b,n));
 const expectedNew=["growing_selected_third_scalar","growing_selected_fourth_scalar","ng_0_0_eighteen","ng_0_1_eighteen_impossible","twelve_eighteen_one_eighteen_no_image","twelve_nine_affine_width_at_least_five","growing_three_twelve_ten_ten_profile","actual_selected_fourteen_three_predecessor_profile",last];
 ck("exact_new_declarations",eq(newNames,expectedNew));
 ck("eight_private_one_public",newNames.slice(0,8).every(n=>block(s,n).startsWith("private theorem "))&&block(s,last).startsWith("theorem "));
 const directives=(t,k)=>Array.from(t.matchAll(new RegExp("^"+k+" (.+)$","gm")),m=>m[1]);
 ck("imports_unchanged",eq(directives(s,"import"),directives(b,"import"))&&eq(directives(s,"import"),prior.imports));
 ck("options_unchanged",eq(directives(s,"set_option"),directives(b,"set_option")));
 ck("module_namespace_exact",eq(directives(s,"namespace"),[M])&&eq(directives(s,"end"),[M]));
 ck("audit_single_import",eq(directives(a,"import"),[M]));
 const pub=Array.from(s.matchAll(/^theorem (\w+)\b/gm)),ex=Array.from(a.matchAll(/^example\b/gm)),endpoints=pub.map(m=>M+"."+m[1]),types=[];
 ck("full_four_order",pub.length===4&&ex.length===4&&eq(endpoints,api.endpoint_fqns)&&eq(endpoints.slice(0,3),prior.endpoints)&&endpoints[3]===M+"."+last);
 for(let i=0;i<4;i++){
  const m=pub[i],n=ex[i],fqn=endpoints[i],raws=s.slice(m.index+m[0].length,s.indexOf(":=",m.index+m[0].length)),rawa=a.slice(n.index+n[0].length,a.indexOf(":=",n.index+n[0].length)),full=raws.trim(),fullAudit=rawa.trim(),head=full.slice(0,full.indexOf(" :\n")),args=Array.from(head.matchAll(/\(([A-Za-z_][A-Za-z_0-9]*(?:\s+[A-Za-z_][A-Za-z_0-9]*)*)\s*:/g),z=>z[1].trim().split(/\s+/)).flat();
  ck("full_literal_type."+fqn,full===fullAudit&&api.full_public_types[fqn]===full&&api.full_expanded_types[fqn]===fullAudit);
  ck("raw_type_maps."+fqn,raws.endsWith(" ")&&rawa.endsWith(" ")&&api.raw_public_type_slices[fqn]+" "===raws&&api.raw_expanded_type_slices[fqn]+" "===rawa,{author_map_convention:"Exact slices omit the single ASCII space immediately before :=; independent raw slices retain it."});
  ck("type_pin."+fqn,pin(full,api.type_pins[fqn]));
  ck("ten_callers."+fqn,eq(args,["k","W","d","hk","hc","hW","h0","h1","h2","h3"])&&api.argument_counts[fqn]===10);
  if(i<3)ck("prior_public_type."+fqn,prior.full_public_types[fqn]===full&&prior.full_expanded_types[fqn]===fullAudit);
  types.push({fqn,raw_source:raws,raw_audit:rawa,full_source:full,full_audit:fullAudit,raw_equal:raws===rawa,pin:H(full),arguments:args,header:head});
 }
 ck("raw_layout_truthful",eq(types.map(t=>t.raw_equal),[false,false,true,true]));
 ck("new_caller_guard_only",types[3].header.replace("(hk : 6 ≤ k)","(hk : 5 ≤ k)")===types[2].header);
 const sourceCommands=Array.from(s.matchAll(/^#print axioms (.+)$/gm)),auditCommands=Array.from(a.matchAll(/^#print axioms (.+)$/gm));
 ck("source_full_axiom_commands",eq(sourceCommands.map(m=>m[1]),endpoints));
 ck("audit_full_axiom_commands",eq(auditCommands.map(m=>m[1]),endpoints));
 ck("all_source_commands_inside_namespace",sourceCommands.every(m=>m.index>s.indexOf("namespace "+M+"\n")&&m.index<s.lastIndexOf("end "+M)));
 ck("new_audit_application",delta.audit_append.includes("  exact "+M+"."+last+"\n    k W d hk hc hW h0 h1 h2 h3"));
 ck("no_holes_or_trusted_bypass",!(/\b(sorry|admit|axiom|unsafe|native_decide|by_contra|run_tac|implemented_by)\b/.test(s+"\n"+a)));
 ck("no_linter_or_recursion_escape",!(/set_option\s+(?:linter|warningAsError)/.test(s+"\n"+a))&&eq(directives(s,"set_option"),["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]));
 for(const key of ["accepted_boundary","accepted_outer_one","foundation"])ck("accepted_dependency_unchanged."+key,ceq(deps[key],oldDeps[key]));
 ck("no_new_import_or_execution_claim",eq(deps.new_proof_imports,[])&&deps.new_source_native_acceptance===false&&deps.current_fixed_cohort_changed===false&&["native_calls","validator_calls","original_endpoint_calls","ref_mutations"].every(k=>deps[k]===0));
 ck("checkpoint_pair_prior",cp.source_pair===P&&cp.baseline===BP&&pin(R.prior_review.content,cp.baseline_genuine_peer)&&cp.native_acceptance===false);
 const inner=block(s,"actual_selected_fourteen_three_predecessor_profile"),g=block(s,"growing_three_twelve_ten_ten_profile"),noImage=block(s,"twelve_eighteen_one_eighteen_no_image"),outer=block(s,last);
 ck("actual_ng_pullbacks_same_width",(inner.match(/actual_nongrowing_pullback/g)||[]).length===2&&inner.includes("actual_nongrowing_pullback (k-1) W s 7 5 2 2"));
 ck("actual_growing_predecessor",inner.includes("actual_predecessor (k-2) W t (by omega) hct hW"));
 ck("accepted_global_same_U",inner.includes("Actual196OuterOneGlobal.actual196_outer_one_tail\n          ((k-2)-1) u L hcuRaw huHead"));
 ck("positive_time_mixed_arm_call",inner.includes("(hk : 4 ≤ k)")&&inner.includes("actual_predecessor (k-3) L u (by omega) hcu hL5"));
 ck("width_proved_before_extra_pullback",inner.indexOf("have hL5")<inner.indexOf("actual_predecessor (k-3)")&&block(s,"twelve_nine_affine_width_at_least_five").includes("columnSum_symmetric d L 0"));
 ck("mixed_arm_from_actual_bit_correlation",inner.includes("have hbcEq : b = c")&&inner.includes("have hb0 : b = 0")&&inner.includes("have hc1 : c = 1")&&inner.includes("twelve_eighteen_one_eighteen_no_image"));
 ck("no_image_both_clocks",noImage.includes("growing_outer_at_most_ten")&&noImage.includes("ng_0_0_12")&&noImage.includes("ng_0_0_eighteen")&&noImage.includes("ng_fourteen_second")&&noImage.includes("ng_0_1_eighteen_impossible"));
 ck("actual_cuts_retained_in_generic_profile",g.includes("b = carry p 3 ∧ c = carry p 4 ∧ f = carry p (L-4)")&&g.includes("[1, 1, b, c, f]")&&g.includes("b ≤ c ∧ f ≤ c"));
 ck("new_public_selected_same_R",outer.includes("actual196_ten_twelve_eleven_nine_selected_two_predecessor_profile")&&outer.includes("(k-2) (W-1) r (by omega) hcr hR5 hr0 hr1 hr2 hr3"));
 ck("new_public_actual_time_width_indices",outer.includes("have htimeT : k-2-2 = k-4")&&outer.includes("have htimeU : k-2-3 = k-5")&&outer.includes("have hwidthU : W-1-1 = W-2"));
 ck("public_actual_f_and_width",types[3].full_source.includes("7 ≤ W")&&types[3].full_source.includes("5 ≤ W-2 ∧ b ≤ 1 ∧ f ≤ b")&&types[3].full_source.includes("f = carry (columnSum u (W-2)) ((W-2)-4)"));
 ck("full_column_join_exported",types[3].full_source.includes("∀ i : Nat, i < W-1 →\n        nextColumns (columnSum u (W-2)) (W-2) i = columnSum t (W-1) i"));
 ck("only_new_scalar_checks",I.scalar_results.tested===608&&I.scalar_results.matched===10&&I.scalar_results.results.length===4&&I.scalar_results.failures.length===0);
 for(const r of I.scalar_results.results)ck("new_scalar."+r.name,r.failures.length===0,{tested:r.tested,matched:r.matched});
 return{checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,types,preserved_declarations:oldNames,new_declarations:newNames,scalar_assignments:I.scalar_results.tested,scalar_antecedent_matches:I.scalar_results.matched,scalar_failures:I.scalar_results.failures,native_acceptance:false,operations:{python:0,lean:0,native:0,original_endpoints:0,binary_reads:0,validators:0,old_scalar_reruns:0,source_edits:0,ref_mutations:0}};
}

// H must be the authenticated UTF-8 SHA256/Git-blob hash function recorded in VERIFIER_INPUT_MANIFEST.json.
// Example: reviewFifth(input, H, block). This file performs no native, network, custody or filesystem operation.
