function checkTenSeventeenSource(I,H,parse){
 const checks=[],ck=(name,p)=>checks.push({name,pass:!!p}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ds=parse(I.source),pub=ds.filter(d=>!d.private),A=I.api;
 ck("source_pin",eq(H.pin(I.source),{bytes:A.source.bytes,sha256:A.source.sha256,git_blob_sha1:A.source.git_blob_sha1}));
 ck("audit_pin",eq(H.pin(I.audit),{bytes:A.audit.bytes,sha256:A.audit.sha256,git_blob_sha1:A.audit.git_blob_sha1}));
 ck("paired_origins",A.source.commit===A.paired_source_commit&&A.audit.commit===A.paired_source_commit);
 ck("thirty_five_declarations",ds.length===35);
 ck("two_public_endpoints",pub.length===2&&eq(pub.map(d=>A.module+"."+d.name),A.endpoints));
 ck("twenty_one_literal_helpers",I.reuse.literal_helpers.length===21);
 for(const d of I.reuse.literal_helpers){
  const origin=I.donor_sources.find(s=>s.commit===d.origin.commit&&s.path===d.origin.path);
  ck("literal_"+d.name,!!origin&&origin.content.includes(d.full_declaration)&&I.source.includes(d.full_declaration)&&eq(H.pin(d.full_declaration),{bytes:d.bytes,sha256:d.sha256,git_blob_sha1:d.git_blob_sha1}));
 }
 for(const s of I.donor_sources)ck("complete_donor_"+s.git_blob_sha1,H.pin(s.content).git_blob_sha1===s.git_blob_sha1&&H.pin(s.content).sha256===s.sha256);
 const common=["NgCell","GrowingHead"];
 for(const n of common){const bodies=I.donor_sources.map(s=>parse(s.content).find(d=>d.name===n)?.raw);ck("shared_definition_"+n,bodies.every(b=>b===bodies[0]));}
 const parts=I.assembly.parts.map(p=>p.text).join("");
 ck("complete_source_assembly",parts===I.source);
 ck("assembly_inverse",I.assembly.parts.every(p=>H.pin(p.text).git_blob_sha1===p.git_blob_sha1));
 const examples=[...I.audit.matchAll(/^example\b/gm)];
 ck("two_literal_examples",examples.length===2);
 pub.forEach((d,i)=>{
  const f=A.module+"."+d.name,raw=d.header.slice(("theorem "+d.name).length);
  const ar=I.audit.slice(examples[i].index+7,I.audit.indexOf(":=",examples[i].index));
  ck("full_type_"+d.name,raw===ar&&raw===A.raw_public_types[f]&&ar===A.raw_expanded_types[f]&&raw.trim()===A.full_public_types[f]&&ar.trim()===A.full_expanded_types[f]);
  ck("nine_callers_"+d.name,I.audit.includes("exact "+f+" k W d hk hc hW h0 h1 h2")&&A.explicit_argument_counts[f]===9);
 });
 ck("exact_two_imports",eq(I.source.match(/^import .+$/gm),I.reuse.direct_imports.map(s=>"import "+s)));
 ck("global_transitive_outer_import",I.global_source.content.includes("import P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage"));
 ck("global_source_pin",H.pin(I.global_source.content).git_blob_sha1===I.reuse.accepted_global.git_blob_sha1);
 ck("actual_global_endpoint",I.global_source.content.includes("theorem actual196_outer_one_tail"));
 ck("same_global_row",I.source.includes("Actual196OuterOneGlobal.actual196_outer_one_tail (k-1) a W hac ha0")&&I.source.includes("(hglobal.2.2.2 hpositive).1"));
 ck("both_width_boundaries",I.source.includes("by_cases hfour : W = 4")&&I.source.includes("by_cases hfive : W = 5")&&I.source.includes("[columnSum,reflected,hfive,Nat.reduceSub]"));
 ck("first_both_third_arms",I.source.includes("p 2 = 9+5*b")&&I.source.includes("ng_0_1_9 _ _ _"));
 ck("extra_ng_wrap",I.source.includes("p 2 = 4+2*b+5*c")&&I.source.includes("ng_nine_fourteen_after_ten")&&I.source.includes("b+c ≤ 1"));
 ck("last_same_ng_prefix",I.source.includes("p 0 = 1 ∧ p 1 = 7 ∧ p 2 = 2+b+2*c"));
 ck("selected_growth_formula",I.source.includes("p 0 = 14 ∧ p 1 = 3+9*a ∧ p 2 = 6+9*c"));
 ck("corrected_preliminary_formula",!I.source.includes("3+8*a")&&!I.source.includes("6+a+9*c")&&I.correction.status==="REJECTED_BEFORE_SOURCE");
 ck("retained_old_counterexample",I.reuse.rejected_old_cover.still_rejected===true&&I.reuse.rejected_old_cover.actual_blocker_preserved.scalar_counterexample.x===9);
 ck("selected_original_times",I.source.includes("Canonical (orbit 196 (k-1)) p W")&&I.source.includes("Canonical (orbit 196 (k-2)) r (W-1)")&&I.source.includes("have htime : (k-1)-1 = k-2 := by omega"));
 ck("three_same_predecessor_calls",(I.source.match(/^\s+actual_predecessor /gm)||[]).length===3);
 ck("full_two_selected_joins",(A.full_public_types[A.endpoints[1]].match(/∀ i : Nat/g)||[]).length===2);
 ck("selected_four_cut_lists",["[0,0,0,0]","[0,0,1,1]","[0,1,a,c]","[1,a,c,h]"].every(s=>A.full_public_types[A.endpoints[1]].includes(s)));
 ck("different_time_guards",A.full_public_types[A.endpoints[0]].includes("(hk : 0 < k)")&&A.full_public_types[A.endpoints[1]].includes("(hk : 3 ≤ k)"));
 ck("two_source_prints",A.endpoints.every(f=>I.source.includes("#print axioms "+f))&&(I.source.match(/^#print axioms /gm)||[]).length===2);
 ck("source_prints_inside",A.endpoints.every(f=>I.source.indexOf("#print axioms "+f)<I.source.indexOf("end "+A.module)));
 ck("two_audit_prints",A.endpoints.every(f=>I.audit.includes("#print axioms "+f))&&(I.audit.match(/^#print axioms /gm)||[]).length===2);
 ck("exact_options",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(o=>I.source.includes("set_option "+o)&&I.audit.includes("set_option "+o)));
 ck("no_placeholder",!(/\b(sorry|admit|native_decide|unsafe|axiom)\b/).test(I.source.replace(/#print axioms[^\n]*/g,"")));
 ck("four_new_scalar_only",I.scalar.assignments===532&&I.scalar.antecedents===14&&I.scalar.failures.length===0&&I.scalar.results.length===4&&I.reuse.repeated_old_scalar_assignments===0);
 ck("source_only_status",A.native_acceptance===false&&I.reuse.native_acceptance===false);
 return{schema:"p196-ten-seventeen-nine-author-check-v1",checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,native_acceptance:false,review_status:"AUTHOR_ONLY_INDEPENDENT_REVIEW_PENDING",scalar_diagnostic_reexecuted:false};
}
