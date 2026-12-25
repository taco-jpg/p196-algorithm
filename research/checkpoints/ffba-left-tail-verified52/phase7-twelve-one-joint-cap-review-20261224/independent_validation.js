function validateJoint(i,H){
 const checks=[];const ck=(name,ok)=>{checks.push({name,passed:!!ok});if(!ok)throw new Error(name);};
 const p=H.inspectLeanSource(i.source),norm=s=>s.replace(/\s+/g," ").trim();
 ck("exact_current_source",H.sha256(i.source)===i.manifest.source_sha256&&H.utf8(i.source).length===6690);
 ck("two_exact_endpoints",JSON.stringify(p.audits)===JSON.stringify(i.manifest.endpoints)&&p.audits.length===2);
 ck("actual_current_commit_source",i.actual_source===i.source);
 for(const e of i.endpoints){ck("full_header:"+e.endpoint,p.declarations[e.endpoint].header.replace(/\s*:=\s*$/,"")===e.statement);ck("endpoint_subject:"+e.endpoint,e.source_sha256===i.manifest.source_sha256);}
 ck("three_exact_imports",JSON.stringify(p.imports)===JSON.stringify(i.manifest.imports)&&p.imports.length===3);
 ck("actual_author_tree_scope",i.author_file_count===7);
 ck("exact_original470_context",i.core.pairs.length===470&&H.sha256(i.core_text)===i.deps.accepted_core_sha256);
 for(const d of i.deps.direct){ck("direct_source:"+d.module,H.sha256(i.sources[d.module])===d.source_sha256);ck("direct_pending:"+d.module,!i.core.pairs.some(x=>x.module===d.module));}
 ck("prior_raw_predicate_source",H.sha256(i.predicates)==="edf93e27fe39f79f2646f5f6a5d7fa8673e4450af28bec24dcabc0c7b049d244");
 for(const [n,r] of Object.entries(i.reviews)){ck("adopted_review_pin:"+n,H.sha256(r.text)===r.sha256);ck("adopted_review_subject:"+n,r.text.includes(r.subject));}
 const prior=H.inspectLeanSource(i.sources[i.deps.direct[0].module]);
 const oldh=prior.declarations["UniformCapLeftTailDynamics.returning_phase10_twelve_one_phase7_source"].header.replace(/\s*:=\s*$/,"");
 const newh=p.declarations["UniformCapLeftTailDynamics.returning_phase10_twelve_one_phase7_six_fronts"].header.replace(/\s*:=\s*$/,"");
 const start="    PhaseTenTwelveOneTwoFourTrace Q V B ∧";
 const oldbody=oldh.slice(oldh.indexOf(start)),newbody=newh.slice(newh.indexOf(start));
 const cut=newbody.indexOf("          l=1 ∧");
 ck("complete_prior_output_prefix",norm(newbody.slice(0,cut))===norm(oldbody)+" ∧");
 const oldargs=oldh.slice(oldh.indexOf("\n"),oldh.indexOf(start)),newargs=newh.slice(newh.indexOf("\n"),newh.indexOf(start));
 ck("complete_original_premises",oldargs===newargs);
 ck("one_prior_physical_producer",i.source.split("returning_phase10_twelve_one_phase7_source Q h R z hz hrow10 V B htrace").length===2);
 ck("one_U16_compact_producer",i.source.split("returning_phase7_sixteen_reverse_zero_second Q h hs16 hr0").length===2);
 ck("actual_Q8_upper_producer",i.source.includes("apply returning_phase8_head_ne_sixteen Q h"));
 const upper=H.inspectLeanSource(i.sources[i.deps.direct[1].module]);
 ck("upper_sameQ_public_API",norm(upper.declarations["UniformCapLeftTailDynamics.returning_phase8_head_ne_sixteen"].header).includes("(Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) : (Q 8).headD 0≠16"));
 const front=H.inspectLeanSource(i.sources[i.deps.direct[2].module]);
 ck("compact_sameQ_actual_guard_API",norm(front.declarations["UniformCapLeftTailDynamics.returning_phase7_sixteen_reverse_zero_second"].header).includes("(hs : (Q 7).tail.headD 0=16) (hr : exitCarry (Q 7).tail.tail.reverse 0=0) : (Q 7).tail.tail.headD 0=9"));
 ck("raw_neutral_assumption_explicit",i.source.includes("(ha : a≠16) (hneutral : u=16 → v=9)"));
 ck("raw_same_c_in_both_predicates",i.source.includes("(hfirst : FirstAlignedCell a u c)")&&i.source.includes("(hsecond : SecondAlignedCell x c v d l)"));
 ck("phase7_actual_zero_from_first",i.source.includes("have hc0 : exitCarry (v::F).reverse 0=0")&&i.source.includes("rcases hfirst with h3|h12|h7|h18 <;> omega"));
 ck("physical_same_tail_zero_transport",i.source.includes("simpa only [h7word,hUword,List.tail_cons] using hc0"));
 ck("actual_U16_head_transport",i.source.includes("simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hu"));
 ck("actual_second9_transport",i.source.includes("simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hv9"));
 const call="p b a x k (exitCarry (x::E).reverse 0) u v\n      (exitCarry (v::F).reverse 0) (exitCarry F.reverse 0) l";
 ck("all_three_actual_carries_at_call",i.source.includes(call));
 ck("all_three_actual_carries_at_conclusion",i.source.includes("PhaseSevenTwelveOneJoint.SixFronts p b a x k\n            (exitCarry (x::E).reverse 0) u v\n            (exitCarry (v::F).reverse 0) (exitCarry F.reverse 0) l"));
 ck("neutral_phase8_guard_retained",newh.includes("(x=9 → exitCarry E.reverse 0=1)"));
 ck("whole_phase8_terminal16_retained",newh.includes("phase8Residual E k x=D++[16]"));
 ck("whole_phase7_terminal8_retained",newh.includes("E=N152CarrySeparation.NeutralRunInverse.aligned F l 0++[8]"));
 const expected=[[11,3,3,0,0,0,11,9,1,1,1],[11,3,12,9,1,1,16,9,0,0,1],[11,8,3,5,0,0,11,12,1,0,1],[11,8,3,14,1,1,11,16,1,1,1],[15,13,7,6,0,0,13,12,1,1,1],[15,13,7,15,1,1,13,17,1,0,1]];
 ck("six_declared_rows_metadata_exact",JSON.stringify(i.rows.rows)===JSON.stringify(expected));
 ck("eleven_column_order_exact",JSON.stringify(i.rows.columns)===JSON.stringify(["p","b","a","x","k","e","u","v","c","d","l"]));
 ck("neutral_row_retained_in_source",i.source.includes("(a=12 ∧ x=9 ∧ k=1 ∧ e=1 ∧ u=16 ∧ v=9 ∧ c=0 ∧ d=0 ∧ l=1)"));
 ck("same_forward_inlet_one_derived",i.source.includes("have hl1 : l=1 := by\n    rcases hjoint with hc|hc|hc <;> omega"));
 ck("all_original_tuple_fields_returned",i.source.includes("hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint"));
 ck("no_new_query_or_inverse",!/\b(sorry|admit|native_decide|unsafe|run_tac|evalTactic|by_contra|Nat\.reduceEq)\b/.test(i.source));
 return {status:"PASS_INDEPENDENT_CLOUD_TEXT_INTERFACE_AND_PIN_CHECKS",checks_count:checks.length,checks,execution:{native:0,compiler:0,checker:0,intake:0,query:0,scalar_domain_enumeration:0,accepted_reexecution:0}};
}
