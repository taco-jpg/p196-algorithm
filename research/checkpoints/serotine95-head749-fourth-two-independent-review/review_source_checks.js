function reviewFourthTwo(I,U,G){
const C=[],add=(id,pass,detail=null)=>C.push({id,pass:!!pass,detail}),pin=s=>{const b=U.utf8encode(s);return{bytes:b.length,sha256:U.sha256(b),git_blob:G(b)}},norm=s=>s.replace(/\s+/g," ").trim();
const s=I.source.content,a=I.audit.content,o=I.prior_source.content,api=I.api;
const getType=(s,n)=>{const tag="theorem "+n+"\n",st=s.indexOf(tag)+tag.length;return s.slice(st,s.indexOf(" := by",st))};
const block=t=>{let i=0,end=0;while(i<t.length){while(/\s/.test(t[i]||"")&&i<t.length)i++;if(t[i]!=="(")break;let dep=0;do{if(t[i]==="(")dep++;if(t[i]===")")dep--;i++;}while(i<t.length&&dep);end=i;}return t.slice(0,end)};
const audits=[...a.matchAll(/example\n([\s\S]*?) := by/g)].map(m=>m[1]);
const decls=[...s.matchAll(/^(private )?theorem (\w+)[\s\S]*? := by/gm)].map(m=>({private:!!m[1],name:m[2],header:m[0]}));
const pub=decls.filter(x=>!x.private),pri=decls.filter(x=>x.private),newNames=["nongrowing_upper_one_max_seventeen","nongrowing_four_upper_one","nongrowing_fourteen_upper_zero_low_one","growing_six_nine_next_profile","growing_four_after_three","growing_four_after_twelve","residue_after_one_or_ten","growing_nine_upper_one","nongrowing_nine_upper_one","nongrowing_eighteen_upper_one_low_one","nongrowing_nine_then_eighteen"];
const fqn=n=>api.module+"."+n,types={},typePins={},body=n=>{const start=s.indexOf(" := by",s.indexOf("theorem "+n+"\n"))+6;const matches=[...s.slice(start).matchAll(/^(?:private )?theorem |^#print axioms/mg)];return s.slice(start,matches.length?start+matches[0].index:s.length);};
add("source_identity",pin(s).bytes===35335&&pin(s).sha256==="fc7a1fc0aa150c98645f046a1b77e7fb76fd2d749eafdd48b1593ab8a171ad99"&&pin(s).git_blob===I.source.git_blob);
add("audit_identity",pin(a).bytes===1203&&pin(a).sha256==="0bd838df93af472c612a218e79cc44f9386ecfd65c55c58f4b642b8bfbdf3e54"&&pin(a).git_blob===I.audit.git_blob);
add("paired_origin",I.source.commit===I.audit.commit&&I.source.commit===api.paired_snapshot);
add("one_exact_import",JSON.stringify([...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify(["P196.Actual196NongrowthAdjacency.OuterSevenFourNinePredecessorThirds"]));
add("module_namespace",s.includes("namespace "+api.module+"\n")&&s.trimEnd().endsWith("end "+api.module));
add("two_public_declarations",pub.length===2&&JSON.stringify(pub.map(x=>x.name))===JSON.stringify(api.endpoints));
add("27_private_helpers",pri.length===27);
add("two_expanded_audits",audits.length===2);
for(let j=0;j<2;j++){const n=api.endpoints[j],t=getType(s,n),b=body(n);types[fqn(n)]=t;typePins[fqn(n)]=pin(t);add(n+".full_type",t===api.full_public_types[n]&&pin(t).bytes===[198,212][j]);add(n+".audit_byte_equal",t===audits[j]);add(n+".audit_argument_order",a.includes("exact "+fqn(n)+" "+api.ordered_arguments[n].join(" ")));add(n+".axiom_queries",s.includes("#print axioms "+fqn(n))&&a.includes("#print axioms "+fqn(n)));add(n+".public_zero_omega",!/\bomega\b/.test(b));add(n+".original_caller_block",block(t)===block(getType(o,j===0?"four_step_head749_extra_predecessor_filter":"actual196_head749_extra_predecessor_filter"))); }
add("no_extra_time_premise",types[fqn(api.endpoints[1])].includes("(ht : 3 ≤ t)")&&!types[fqn(api.endpoints[1])].includes("4 ≤ t")&&!types[fqn(api.endpoints[1])].includes("5 ≤ t"));
add("no_extra_width_fifth",!/\bhW\b|\bhfourth\b|\bhfifth\b/.test(block(types[fqn(api.endpoints[0])]))&&!/\bhW\b|\bhfourth\b|\bhfifth\b/.test(block(types[fqn(api.endpoints[1])])) );
add("all_options_fixed",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>s.includes("set_option "+x)&&a.includes("set_option "+x)));
add("audit_namespace",a.includes("open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization"));
add("no_admission_or_unsafe",!/\b(sorry|admit|native_decide|unsafe)\b|^axiom /m.test(s));
add("prior_source_exact",pin(o).bytes===I.reuse.prior_source.bytes&&pin(o).sha256===I.reuse.prior_source.sha256&&pin(o).git_blob===I.reuse.prior_source.git_blob_sha1);
add("genuine_prior_review",I.prior_review.data.reviewed_commit===I.reuse.prior_pair&&I.prior_review.data.checks_failed===0);
for(const h of I.reuse.helpers){const q=pin(h.body);add("reuse."+h.name,s.includes(h.body)&&o.includes(h.body)&&q.bytes===h.bytes&&q.sha256===h.sha256&&q.git_blob===h.git_blob_sha1);}
const h=I.reuse.same_row_setup,q=pin(h.body);add("reuse.complete_same_row_setup",s.includes(h.body)&&o.includes(h.body)&&q.bytes===h.bytes&&q.sha256===h.sha256&&q.git_blob===h.git_blob_sha1);
const natContexts={};for(const n of newNames){const d=pri.find(x=>x.name===n);const before=d.header.slice(0,d.header.indexOf(" :\n"));let count=0;for(const m of d.header.matchAll(/\(([^():]+) : Nat\)/g))count+=m[1].trim().split(/\s+/).length;natContexts[n]=count;add("new_scalar_context."+n,count<=4&&count>=2);}
const pbody=body(api.endpoints[0]),abody=body(api.endpoints[1]),inc=body("predecessor_head6941418_impossible");
add("same_successor_history",pbody.includes("let S : Nat × (Nat → Nat) := (nextWidth p L, nextColumns p L)")&&pbody.includes("iterPairs_from_successor p L 3")&&["V","R","Q"].every((x,j)=>pbody.includes("let "+x+" := iterPairs S.2 S.1 "+(j+1))));
add("Head749_six_actual_arguments",pbody.includes("three_step_head749_predecessor_thirds S.2 S.1 haS hQ0 hQ1 hQ2"));
add("both_correlated_third_branches",pbody.includes("rcases hprofiles with hzero | hnine")&&pbody.includes("predecessor_head690_fourth_positive p L ha")&&pbody.includes("zero_growing_from_zero"));
add("derived_widths",pbody.includes("have hQ7 : 7 ≤ Q.1")&&pbody.includes("have hS6 : 6 ≤ S.1")&&pbody.includes("have hV6 : 6 ≤ V.1"));
add("actual_R_fourth_inverse",norm(pbody).includes("nongrowing_two_inverse (R.2 3) (carry R.2 (R.1 - 4)) hRcut4bound hRhigh3.symm (hQ3.symm.trans hRnongrow3)"));
add("shared_V_high4_quotient",pbody.includes("(hVhigh4.symm.trans hVcut4one) (hR4nine.symm.trans hg4)"));
add("shared_S_high3_high4",pbody.includes("hShigh3.symm hShigh4.symm")&&pbody.includes("(hV3nine.symm.trans hSnongrow3) (hV4eighteen.symm.trans hSnongrow4)"));
add("full_forced_prefix_application",norm(pbody).includes("predecessor_head6941418_impossible p L ha (Nat.le_trans (by decide : 5 ≤ 6) hS6) hS0 hS1 hs2 hS3fourteen hS4eighteen"));
add("incoming_carry_exhaustive",inc.includes("by_cases hc0 : carry p L = 0")&&inc.includes("have hc1 : carry p L = 1 := by omega"));
add("incoming_width_fit",inc.includes("have hL5 : 5 ≤ L")&&inc.includes("have hL4 : 4 ≤ L")&&inc.includes("have hi4 : 4 < L"));
add("nongrowth_chain_all_actual_cuts",["nongrowing_six_inverse","nongrowing_nine_inverse","nongrowing_four_upper_one","nongrowing_fourteen_upper_zero_low_one","nongrowing_upper_one_max_seventeen"].every(x=>inc.includes(x)));
add("growth_both_second_cases",inc.includes("rcases hp1cases with hp1three | hp1twelve")&&inc.includes("growing_four_after_three")&&inc.includes("growing_four_after_twelve"));
add("growth_final_residue_bound",inc.includes("residue_after_one_or_ten (p 2) (carry p (L - 3)) hb3 hp2cases")&&inc.includes("Nat.add_le_add hl hr")&&inc.includes("¬ (14 : Nat) ≤ 11"));
add("nongrowth_final_bound",inc.includes("¬ (18 : Nat) ≤ 17"));
add("actual_same_ancestor",abody.includes("canonical_exists (orbit 196 (t - 4))")&&abody.includes("Nat.sub_add_cancel ht4")&&abody.includes("actual_head749_room t q W ht hq h0 h1 h2"));
add("actual_canonical_transport",norm(abody).includes("iterPairs_representation (orbit 196 (t - 4)) p s L 4 hp (fun _ _ => rfl)")&&abody.includes("canonical_columns_agree")&&abody.includes("(hrep i hi').symm.trans (hcols i hi')"));
add("actual_six_argument_physical_call",abody.includes("four_step_head749_fourth_ne_two s L ha hp0 hp1 hp2"));
add("actual_column_three_transport",abody.includes("rw [hagree 3 (Nat.lt_of_lt_of_le (by decide : 3 < 5) hW5)] at hf"));
add("no_finite_membership_premise",Object.values(types).every(x=>!x.includes("∈")&&!x.includes("List")));
return{checks_run:C.length,checks_passed:C.filter(x=>x.pass).length,checks_failed:C.filter(x=>!x.pass).length,checks:C,module:api.module,endpoints:api.endpoints.map(fqn),full_public_types:types,full_type_pins:typePins,private_helper_count:pri.length,new_scalar_nat_parameters:natContexts,reused_helpers:I.reuse.helpers.map(x=>({name:x.name,bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob_sha1})),reused_setup_pin:q};
}
