function reviewIntersection(I,U,G){
 const checks=[], add=(id,pass,detail=null)=>checks.push({id,pass:!!pass,detail});
 const pin=s=>{const b=U.utf8encode(s);return{bytes:b.length,sha256:U.sha256(b),git_blob_sha1:G(b)}};
 const norm=s=>s.replace(/\s+/g," ").trim();
 const imports=s=>[...s.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]);
 const getType=(s,n)=>{const t="theorem "+n+"\n",a=s.indexOf(t);if(a<0)throw Error("missing theorem");const st=a+t.length;return s.slice(st,s.indexOf(" := by",st));};
 const auditType=s=>{const st=s.indexOf("example\n")+8;return s.slice(st,s.indexOf(" :=\n",st));};
 const binders=t=>{const out=[];let i=0;while(i<t.length){while(/\s/.test(t[i]||"")&&i<t.length)i++;if(t[i]!== "(")break;let st=i,depth=0;do{if(t[i]==="(")depth++;if(t[i]===")")depth--;i++;}while(i<t.length&&depth);out.push(t.slice(st,i));}return{groups:out,block:t.slice(0,i).trimEnd(),names:out.flatMap(b=>b.slice(1,b.indexOf(":")).trim().split(/\s+/))};};
 const expected={
 physical:{bytes:22758,sha:"b37f9d1bb1af9597fa5ffc367eba1c08ab9a6a3e3c658660ed4d65f7720b854c",auditbytes:2551,auditsha:"8cee49fe5b6e6739b5bdc3168903a781412b9496cef16e3fed877369429af3fb",typebytes:1961,privateCount:16,names:["s","L","ha","h0","h1","h2"],imports:["P196.Actual196NongrowthAdjacency.OuterSevenFourNinePredecessorThirds","P196.Actual196NongrowthAdjacency.OuterSevenFourNineFifthPredecessorArithmetic"]},
 actual:{bytes:13296,sha:"8ecf59e8478dd550ed99041623f33794c04c1ed19f286ddb6e91383bac25e087",auditbytes:4417,auditsha:"26fb46752ce23d0a4860f59c203b67514ed8a6752db21392efac273dd29db3bd",typebytes:3741,privateCount:5,names:["T","D","W","hT","hcanonical","hclock","hheads","hterminal"],imports:["P196.Actual196NongrowthAdjacency.OuterElevenNineActual196NineEightSixProfile","P196.Actual196NongrowthAdjacency.OuterSevenFourNineNineEightPredecessorProfile","P196.Actual196NongrowthAdjacency.OuterElevenNine010aThirdAlignment"]}
 };
 const extracted={};
 for(const role of ["physical","actual"]){
  const S=I[role+"_source"],A=I[role+"_audit"],api=role==="physical"?I.api.physical:I.api.actual196,e=expected[role],n=api.endpoint.split(".").pop();
  const t=getType(S.content,n),a=auditType(A.content),bs=binders(t),sp=pin(S.content),ap=pin(A.content);
  extracted[role]={module:api.module,endpoint:api.endpoint,type:t,type_pin:pin(t),argument_block:bs.block,argument_block_pin:pin(bs.block),names:bs.names,imports:imports(S.content),body:S.content.slice(S.content.indexOf(" := by",S.content.indexOf("theorem "+n)) +6,S.content.indexOf("\n#print axioms",S.content.indexOf("theorem "+n)))};
  add(role+".source_full_identity",sp.bytes===e.bytes&&sp.sha256===e.sha&&sp.git_blob_sha1===S.git_blob);
  add(role+".audit_full_identity",ap.bytes===e.auditbytes&&ap.sha256===e.auditsha&&ap.git_blob_sha1===A.git_blob);
  add(role+".paired_origins",S.commit===A.commit&&S.commit===api.source.commit&&A.commit===api.audit.commit);
  add(role+".module",S.content.includes("\nnamespace "+api.module+"\n")&&S.content.trimEnd().endsWith("end "+api.module));
  add(role+".one_public_theorem",[...S.content.matchAll(/^theorem /gm)].length===1);
  add(role+".private_count",[...S.content.matchAll(/^private theorem /gm)].length===e.privateCount,e.privateCount);
  add(role+".complete_type",pin(t).bytes===e.typebytes&&t===api.full_public_type);
  add(role+".expanded_audit_exact",a===t);
  add(role+".original_caller_names",JSON.stringify(bs.names)===JSON.stringify(e.names));
  add(role+".original_caller_block",bs.block===(role==="physical"?api.original_six_argument_block:api.original_eight_argument_block));
  add(role+".audit_call_order",A.content.includes(api.endpoint+"\n    "+e.names.join(" ")+"\n"));
  add(role+".full_import_list",JSON.stringify(imports(S.content))===JSON.stringify(e.imports));
  add(role+".audit_import_exact",JSON.stringify(imports(A.content))===JSON.stringify([api.module]));
  add(role+".audit_namespace",A.content.includes("OverflowCarryNormalization")&&A.content.includes("CarryHistory"));
  add(role+".axioms_query",S.content.includes("#print axioms "+api.endpoint)&&A.content.includes("#print axioms "+api.endpoint));
  add(role+".options",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>S.content.includes("set_option "+x)&&A.content.includes("set_option "+x)));
  add(role+".no_proof_bypass",!/\b(sorry|admit|native_decide|unsafe)\b|^axiom /m.test(S.content));
  add(role+".public_composition_no_omega",!/\bomega\b/.test(extracted[role].body));
 }
 const p=I.physical_source.content,a=I.actual_source.content,b=extracted.actual.body;
 const patterns=[
 ["physical.same_row_aliases",["let V := iterPairs s L 1","let R := iterPairs s L 2","let Q := iterPairs s L 3"]],
 ["physical.derived_widths",["have hR7 : 7 ≤ R.1 :=","have hV6 : 6 ≤ V.1 :=","have hQseven : 7 ≤ Q.1 :="]],
 ["physical.actual_high_four_five",["folded_carry_transition V.2 V.1 4 hVi4","folded_carry_transition V.2 V.1 5 hVi5","folded_carry_transition R.2 R.1 5 hRi5"]],
 ["physical.same_high_sixth_bounds",["carry_bounded R.2 R.1 haR.2.2.1 (R.1 - 6)","carry_bounded V.2 V.1 haV.2.2.1 (V.1 - 6)"]],
 ["physical.column_five_fit",["5 < R.1 :=","5 < V.1 :=","folded_emission_no_overflow R.2 R.1 5 hRi5","folded_emission_overflow V.2 V.1 5 hVi5"]],
 ["physical.coupled_growth_not_free_bits",["hVhigh4.symm","hVhigh5.symm","hRhigh5.symm","hVcut5bound hVcut6bound hr"]],
 ["physical.middle_pair_forced",["nongrowth_nine_eight_profile (R.2 3) (R.2 4) (carry R.2 (R.1 - 5))","hbounds.1"]],
 ["physical.three_coupled_inverse_calls",["hVprofiles 5 (by decide) hr","hVprofiles 4 (by decide) hr","hVprofiles 7 (by decide) hr"]]
 ];
 for(const [id,ss]of patterns)add(id,ss.every(s=>p.includes(s)));
 add("physical.no_column_six_emission",!/folded_emission_[^\n]*[VR]\.2 [VR]\.1 6/.test(p));
 add("physical.scalar_12_argument_application",norm(p).includes("growing_adjacent_column_bounds (V.2 3) (V.2 4) (carry V.2 (V.1 - 4)) (V.2 2) (R.2 3) (R.2 4) (haV.2.2.1 3 hVi3) hVcut4bound ht hVgrow3 hVgrow4 hzsmall"));
 add("physical.scalar_provider_type_present",I.scalar_source.content.includes("theorem growing_adjacent_column_bounds")&&I.scalar_source.content.includes("z ≤ w + 1 ∧ w ≤ z + 10"));
 add("physical.head749_exact_six_call",p.includes("three_step_head749_predecessor_thirds s L ha h0 h1 h2")&&I.head749_source.content.includes("theorem three_step_head749_predecessor_thirds"));
 add("actual.profile_nine_arguments",norm(b).includes("actual196_nine_eight_six_initial_sixth_profile T D W hT hcanonical hclock hheads hterminal htuple"));
 add("actual.physical_eight_arguments",norm(b).includes("three_step_head749_nine_eight_predecessor_profile S L ha hQ0 hQ1 hQ2 hQ3 hQ4"));
 add("actual.actual_canonical_ancestor",b.includes("canonical_exists (orbit 196 (T - 9 - 3))")&&b.includes("orbit_positive 196 (by decide) (T - 9 - 3)"));
 add("actual.time_room_from_original_hT",b.includes("three_before_window T hT")&&b.includes("Nat.sub_add_cancel ht"));
 add("actual.canonical_same_row_agreement",norm(b).includes("canonical_iter_agreement (orbit 196 (T - 9 - 3)) d (D 0) L (W 0) 3 hd hcQ"));
 add("actual.exact_sixth_cut_transport",norm(b).includes("carry_congr_upto Q.2 (columnSum (D 0) (W 0)) (W 0) hagree.2.1 (W 0 - 6) (Nat.sub_le (W 0) 6)"));
 add("actual.sixth_cut_in_public_type",extracted.actual.type.includes("carry (iterPairs (columnSum d L) L 3).2 ((iterPairs (columnSum d L) L 3).1 - 6) =\n        carry (columnSum (D 0) (W 0)) (W 0 - 6)"));
 add("actual.three_same_column_transports",(b.match(/\(hagree\.2\.1 5 hi5\)/g)||[]).length===3);
 add("actual.accepted_alignment_reused",a.includes("OuterElevenNine010aThirdAlignment.six_step_third_alignment\n      q (W 0) ha hL hclock6 hheads' hthird"));
 add("actual.original_eight_equal_profile",I.prior_profile_actual.content.includes(extracted.actual.argument_block));
 add("actual.no_additional_assumptions",extracted.actual.names.length===8&&I.api.actual196.additional_hypotheses.length===0);
 const delta=I.normalization_delta,patch=delta.patches[0],old=I.original_physical_source.content;
 add("delta.exactly_one_literal",delta.patches.length===1&&old.split(patch.before).length===2&&p.split(patch.after).length===2);
 add("delta.whole_forward",old.replace(patch.before,patch.after)===p);
 add("delta.whole_inverse",p.replace(patch.after,patch.before)===old);
 add("delta.size_29",pin(p).bytes-pin(old).bytes===29);
 add("delta.public_type_unchanged",getType(old,extracted.physical.endpoint.split(".").pop())===extracted.physical.type);
 const R=I.reuse;
 for(const x of R.five_unchanged_physical_helpers){
  const q=pin(x.text);add("reuse.physical."+x.name,p.includes(x.text)&&I.prior_physical_source.content.includes(x.text)&&q.bytes===x.bytes&&q.sha256===x.sha256&&q.git_blob_sha1===x.git_blob_sha1);
 }
 const x=R.unchanged_physical_history_block,q=pin(x.text);
 add("reuse.physical_history",p.includes(x.text)&&I.prior_physical_source.content.includes(x.text)&&q.bytes===x.bytes&&q.sha256===x.sha256&&q.git_blob_sha1===x.git_blob_sha1);
 for(const x of R.five_unchanged_canonical_helpers){
  const q=pin(x.text);add("reuse.actual."+x.name,a.includes(x.text)&&I.prior_actual_source.content.includes(x.text)&&q.bytes===x.bytes&&q.sha256===x.sha256&&q.git_blob_sha1===x.git_blob_sha1);
 }
 add("scope.necessary_only",I.api.list19_changed===false&&I.api.strict_exclusion===false&&I.api.realization_claim===false&&!/\bFalse\b/.test(extracted.actual.type));
 return {schema:"p196-independent-static-source-checks-v1",checks_run:checks.length,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,extracted};
}
