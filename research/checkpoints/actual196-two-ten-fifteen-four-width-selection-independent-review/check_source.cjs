"use strict";
function checkSource(input,H) {
 const checks=[]; const check=(name,pass)=>checks.push({name,pass:pass===true});
 const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
 const eq=(a,b)=>canon(a)===canon(b), pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const R=Object.fromEntries(input.references.map(r=>[r.role,r])), C=input.constants;
 const text=role=>{if(!R[role]||typeof R[role].content!=="string")throw Error("Missing complete reference "+role);return R[role].content;};
 const json=role=>JSON.parse(text(role));
 for(const r of input.references){check("complete_reference_pin:"+r.role,eq(H(r.content),pin(r)));check("immutable_reference_locator:"+r.role,/^[0-9a-f]{40}$/.test(r.commit)&&typeof r.path==="string"&&r.path.startsWith("research/checkpoints/"));}
 check("unique_reference_roles",Object.keys(R).length===input.references.length);
 const s=text(C.source_path),audit=text(C.audit_path),api=json("API_BINDINGS.json"),binding=json("ACTUAL_SOURCE_BINDING.json"),deps=json("DEPENDENCIES.json").dependencies;
 check("current_core_identity",input.metadata.core.commit.sha===C.core&&input.metadata.core.commit.tree.sha==="a35664757decbc57979bd22354e3d8d28fdb4356");
 check("actual_core_parent",eq(input.metadata.core.commit.parents.map(p=>p.sha),["2a3a6c419630c3dc84f1e595943bd1716fff24a8"]));
 check("actual_binding_parent",input.metadata.binding.commit.sha===C.binding&&eq(input.metadata.binding.commit.parents.map(p=>p.sha),[C.core]));
 check("actual_author_final",input.metadata.final.commit.sha===C.author_final&&input.metadata.final.commit.tree.sha==="962fd3c272238179c60c71ee3ca7d421b6e564a4");
 check("complete_subject_tree",input.metadata.final.tree.truncated===false&&input.metadata.final.subtree==="3195bb6de2e0798950080f0cbfccb306c8ead6ed");
 for(const r of input.references.filter(r=>r.commit===C.author_final)){
  const relative=r.path.slice(C.prefix.length+1),leaf=input.metadata.final.tree.tree.find(e=>e.path===relative);
  check("actual_author_leaf:"+r.role,!!leaf&&leaf.mode==="100644"&&leaf.type==="blob"&&leaf.sha===r.git_blob&&leaf.size===r.bytes);
 }
 for(const [role,key]of [["source",C.source_path],["audit",C.audit_path]]){
  check("core_author_literal:"+role,text("core:"+role)===text(key)&&R["core:"+role].commit===C.core);
  check("api_exact_origin:"+role,api[role+"_origin"]===C.core);
  check("api_full_pin:"+role,eq(pin(api[role]),H(text(key)))&&api[role].path===C.prefix+"/"+key);
  check("binding_full_pin:"+role,eq(pin(binding[role]),H(text(key)))&&binding[role].path===api[role].path);
  const held=binding["actual_"+role+"_path"];
  check("bound_actual_leaf:"+role,held.leaf.sha===H(text(key)).git_blob&&held.leaf.size===H(text(key)).bytes&&held.leaf.mode==="100644"&&held.leaf.type==="blob");
 }
 check("binding_current_snapshot",binding.reviewed_commit===C.core&&binding.reviewed_tree===input.metadata.core.commit.tree.sha&&binding.module===C.module);
 check("two_public_endpoint_module",api.module===C.module&&api.endpoints.length===2&&api.explicit_imported_types===2&&api.native_acceptance===false);
 const imports=[...s.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]);
 check("exact_four_imports",eq(imports,api.imports)&&imports.length===4);
 check("single_explicit_audit_import",eq([...audit.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),[C.module]));
 check("exact_namespace",s.includes("namespace "+C.module+"\n")&&s.includes("end "+C.module+"\n"));
 for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]){
  check("source_option:"+option,s.includes(option));check("audit_option:"+option,audit.includes(option));
 }
 function stripped(v){return v.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");}
 const clean=stripped(s),cleanAudit=stripped(audit);
 for(const [label,re]of [["proof_placeholders",/\b(sorry|admit|sorryAx)\b/],["introduced_axiom",/^\s*(axiom|constant|opaque)\b/m],["unsafe_or_native_shortcut",/\b(unsafe|native_decide)\b/],["unavailable_tactics",/\b(by_contra|norm_num)\b/]]){
  check("source_no_"+label,!re.test(clean));check("audit_no_"+label,!re.test(cleanAudit));
 }
 check("no_private_reproving",!/^private\b/m.test(clean));
 check("no_source_computation_directive",!/^#(?:eval|reduce|check)\b/m.test(clean));
 check("no_disabled_linter",!/\blinter\b/.test(clean)&&!/\blinter\b/.test(cleanAudit));
 function extract(body,module){
  const matches=[...body.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],out={};
  for(const m of matches){const start=m.index+m[0].length,end=body.indexOf(":=",start);if(end<start)throw Error("Missing theorem body");out[module+"."+m[1]]=body.slice(start,end);}
  return out;
 }
 const publicRaw=extract(s,C.module),examples=[...audit.matchAll(/^example\b/gm)],expandedRaw={};
 check("exact_public_names",eq(Object.keys(publicRaw),api.endpoints));
 check("two_complete_imported_examples",examples.length===2);
 for(let i=0;i<examples.length;i++){const m=examples[i],start=m.index+m[0].length;expandedRaw[api.endpoints[i]]=audit.slice(start,audit.indexOf(":=",start));}
 const full=Object.fromEntries(Object.entries(publicRaw).map(([n,v])=>[n,v.trim()])),expanded=Object.fromEntries(Object.entries(expandedRaw).map(([n,v])=>[n,v.trim()]));
 const maps={full_public_types:full,full_expanded_types:expanded,raw_public_types:publicRaw,raw_expanded_types:expandedRaw};
 for(const [key,map]of Object.entries(maps)){check("api_complete_map:"+key,eq(api[key],map));check("binding_complete_map:"+key,eq(binding[key],map));}
 check("all_raw_types_file",eq(json("RAW_PUBLIC_TYPES.json"),publicRaw));
 check("raw_source_audit_literal",eq(publicRaw,expandedRaw));
 check("trimmed_source_audit_literal",eq(full,expanded));
 check("exact_raw_lengths",eq(api.endpoints.map(e=>H(publicRaw[e]).bytes),[2098,225]));
 check("exact_full_lengths",eq(api.endpoints.map(e=>H(full[e]).bytes),[2092,219]));
 const callers=["k","W","d","hcanon","hW","h0","h1","h2","h3"];
 const auditCalls=[...audit.matchAll(/^\s+exact (P196\.[A-Za-z0-9_.]+) ([^\n]+)$/gm)];
 check("two_literal_audit_callers",auditCalls.length===2);
 for(let i=0;i<api.endpoints.length;i++){
  const e=api.endpoints[i],call=auditCalls[i];
  check("audit_caller_name:"+e,!!call&&call[1]===e);
  check("audit_caller_order:"+e,!!call&&eq(call[2].trim().split(/\s+/),callers));
  check("api_nine_callers:"+e,api.explicit_argument_counts[e]===9&&eq(api.argument_order[e],callers));
  check("api_full_call_record:"+e,eq(api.calls[e],{name:e,args:callers}));
 }
 const prints=v=>[...v.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1]);
 check("source_two_axiom_commands",eq(prints(s),api.endpoints));
 check("audit_two_axiom_commands",eq(prints(audit),api.endpoints));
 check("dependency_order",eq(deps.map(d=>d.id),["c1","a0","a1b0","a1b1"]));
 const consumed={},supplierReviews=[];
 for(let i=0;i<deps.length;i++){
  const d=deps[i],supplier=R["dep:"+d.id+":source"],gref=R["dep:"+d.id+":genuine"],g=JSON.parse(gref.content),module=d.endpoint.slice(0,d.endpoint.lastIndexOf(".")),r=extract(supplier.content,module)[d.endpoint];
  consumed[d.id]={endpoint:d.endpoint,raw:r,bytes:H(r).bytes,source_commit:d.core,source_path:supplier.path,genuine_commit:gref.commit,genuine_path:gref.path,genuine_pin:pin(gref)};
  check("dependency_import:"+d.id,imports[i]===module);
  check("dependency_source_pin:"+d.id,eq(pin(d.source),pin(supplier)));
  check("dependency_raw_current_source:"+d.id,r===d.raw);
  check("dependency_exact_review_source:"+d.id,g.reviewed_commit===d.core&&g.source_origin===d.core);
  check("dependency_review_pin:"+d.id,eq(pin(g.source),pin(supplier))&&g.source.path===supplier.path);
  check("dependency_standard_status:"+d.id,g.schema==="p196-independent-source-api-review-v1"&&g.status==="SOURCE_API_PASS_NATIVE_PENDING"&&g.native_acceptance===false&&g.checks_failed===0&&eq(g.blockers,[]));
  check("dependency_review_contains_endpoint:"+d.id,g.endpoints.includes(d.endpoint));
  for(const key of ["raw_public_types","raw_expanded_types"])check("dependency_consumed_"+key+":"+d.id,g[key][d.endpoint]===r);
  for(const key of ["full_public_types","full_expanded_types"])check("dependency_consumed_"+key+":"+d.id,g[key][d.endpoint]===r.trim());
  check("dependency_nine_callers:"+d.id,eq(g.argument_order[d.endpoint],callers)&&g.explicit_argument_counts[d.endpoint]===9);
  supplierReviews.push({id:d.id,commit:gref.commit,source_commit:d.core,checks:g.checks_passed,qualification:"Prior whole review reused; its checks are not executed or added to this fresh count."});
 }
 const parent=consumed.c1.raw,main=publicRaw[api.endpoints[0]],suffix="∧\n        (a = 0 → 9 ≤ L) ∧\n        (b = 0 → 11 ≤ L ∧ 19 ≤ k) ∧\n        L ≠ 8 ∧ W ≠ 9 ∧ (W = 8 → a = 1 ∧ b = 1) ";
 check("entire_parent_type_literal_prefix",main===parent+suffix);
 check("parent_1956_plus_142",H(parent).bytes===1956&&H(suffix).bytes===142&&H(main).bytes===2098);
 const tuple=m=>m[1].split(",").map(v=>v.trim());
 const parentReturns=[...text("dep:c1:source").matchAll(/^  exact ⟨([\s\S]*?)⟩$/gm)].map(tuple);
 const currentReturns=[...s.matchAll(/^  exact ⟨([\s\S]*?)⟩$/gm)].map(tuple);
 const obtains=[...s.matchAll(/obtain ⟨([\s\S]*?)⟩ :=/g)].map(tuple);
 check("single_parent_return_tuple",parentReturns.length===1&&parentReturns[0].length===40);
 check("full_same_parent_destructuring",obtains.length===2&&eq(obtains[0],parentReturns[0]));
 check("exact_five_new_witness_conditions",currentReturns.length===1&&eq(currentReturns[0],parentReturns[0].concat(["hA","hB","hLne8","hWne9","hW8case"])));
 check("secondary_same_current_destructuring",eq(obtains[1],currentReturns[0]));
 check("parent_original_caller_vector",s.includes("TwoTenFifteenFourFourthSelection.actual196_two_ten_fifteen_four_fourth_selection\n      k W d hcanon hW h0 h1 h2 h3"));
 const sameQ="((k-1)-1) L q hcanQ (Nat.le_trans (by decide : 5 ≤ 7) hL7)";
 check("exact_three_same_q_calls",s.split(sameQ).length-1===3);
 check("three_exact_four_column_projections",(s.match(/hq\.1 hq\.2\.1 hq\.2\.2\.1 hq\.2\.2\.2/g)||[]).length===3);
 check("a0_uses_parent_b1",s.includes("have hb1 : b = 1 := hselectb ha0"));
 check("a0_actual_bound_projection",s.includes("TenFourTwelveEighteenReturnFrontier.actual196_ten_four_twelve_eighteen_four_predecessors")&&s.includes("hq.1 hq.2.1 hq.2.2.1 hq.2.2.2).1"));
 check("a0_consumed_width_nine",consumed.a0.raw.includes("9 ≤ W ∧ ∃ p q r : Nat → Nat"));
 check("b0_forces_a1_by_parent_implication",s.includes("have ha1 : a = 1 := by\n      by_cases ha0 : a = 0\n      · have hb1 := hselectb ha0\n        omega\n      · omega"));
 check("b0_exact_actual_supplier",s.includes("TenThirteenThreeEighteenReturnFrontier.actual196_ten_thirteen_three_eighteen_four_predecessors"));
 check("b0_consumed_width_clock_pair",consumed.a1b0.raw.includes("11 ≤ W ∧ 17 ≤ k ∧"));
 check("clock_lower_bound_same_q",s.includes("have hkQ : 17 ≤ (k-1)-1 := hfront.2.1\n    exact ⟨hfront.1,by omega⟩"));
 check("same_q_simplification_three_arms",s.includes("simp only [ha0,hb1,hc1,")&&s.includes("simp only [ha1,hb0,hc1,")&&s.includes("simp only [ha1,hb1,hc1,"));
 check("width8_complete_a_then_b_cases",s.includes("have hLne8 : L ≠ 8 := by\n    intro hL8\n    by_cases ha0 : a = 0")&&s.includes("have hbound := hA ha0\n      omega\n    have ha1 : a = 1 := by omega\n    by_cases hb0 : b = 0"));
 check("remaining_case_actual_width8_exclusion",s.includes("TenThirteenTwelveEighteenFifthBound.actual196_ten_thirteen_twelve_eighteen_width_ne_eight")&&s.includes("hq.1 hq.2.1 hq.2.2.1 hq.2.2.2) hL8"));
 check("width8_supplier_actual_same_canonical",consumed.a1b1.raw.includes("Canonical (orbit 196 k) d W")&&consumed.a1b1.raw.trim().endsWith("W ≠ 8"));
 check("current_width9_from_parent_successor_width",parent.includes("7 ≤ L ∧ L+1 = W")&&s.includes("have hWne9 : W ≠ 9 := by omega"));
 check("width8_retains_both_nonzero_bits",s.includes("have hW8case : W = 8 → a = 1 ∧ b = 1 := by")&&s.includes("have hna : a ≠ 0 := by")&&s.includes("have hnb : b ≠ 0 := by")&&s.includes("exact ⟨by omega,by omega⟩"));
 check("secondary_literal_projection",s.includes("actual196_two_ten_fifteen_four_width_selection k W d hcanon hW h0 h1 h2 h3\n  exact hWne9"));
 for(const [name,fragment]of [
  ["first_actual_clock","Canonical (orbit 196 (k-1)) p W"],
  ["second_actual_clock","Canonical (orbit 196 ((k-1)-1)) q L"],
  ["first_strict_clock","k-1 < k"],
  ["second_strict_clock","(k-1)-1 < k-1"],
  ["first_all_column_join","nextColumns (columnSum p W) W i = columnSum d W i"],
  ["second_all_column_join","nextColumns (columnSum q L) L i = columnSum p W i"],
  ["first_admissible","Admissible W (columnSum p W)"],
  ["second_admissible","Admissible L (columnSum q L)"],
  ["first_nongrowing","carry (columnSum p W) W = 0"],
  ["second_growing","carry (columnSum q L) L = 1"],
  ["first_prefix","[1,5,7,12]"],
  ["full_growing_family","[10,4+9*a,3+9*b,9+9*c]"],
  ["first_low_carries","[0,0,0,0,1]"],
  ["first_high_carries","[0,0,0,1,0]"],
  ["second_low_carries","[0,1,a,b,c]"],
  ["second_high_carries","[1,a,b,c,t]"],
  ["central_width7","(L = 7 → c = 1 ∧ t = b)"],
  ["central_width8","(L = 8 → c = t)"],
  ["retained_bit_correlations","b ≤ c ∧ t ≤ c"],
  ["retained_parent_selectors","(a = 0 → c = 1) ∧ (a = 0 → b = 1) ∧ c = 1"]]){
   check("complete_parent_retained:"+name,parent.includes(fragment)&&main.includes(fragment));
 }
 check("original_width_hypothesis",main.includes("(hW : 5 ≤ W)")&&parent.includes("8 ≤ W"));
 check("index_four_fits_parent_widths",parent.includes("7 ≤ L")&&parent.includes("carry (columnSum q L) 4")&&parent.includes("carry (columnSum p W) 4"));
 check("no_global_false_endpoint",!full[api.endpoints[0]].endsWith("False")&&!full[api.endpoints[1]].endsWith("False"));
 const author=json("author_checks/AUTHOR_REPORT.json");
 check("author44_separately_attributed",author.checks_passed===44&&author.checks_failed===0&&author.native_acceptance===false);
 check("historical_dependency_prose_preserved",json("DEPENDENCIES.json").dependencies[1].verification.includes("review")&&json("DEPENDENCIES.json").dependencies[3].verification.includes("review"));
 check("review_boundary_no_replay",Object.entries(input.review_boundary).filter(([k])=>k.endsWith("_executed")||k==="native_execution").every(([,v])=>v===false));
 check("prior_own_dependency_review_disclosed",input.review_boundary.own_prior_whole_fifth_bound_review===true&&input.review_boundary.current_source_authored_by_reviewer===false&&input.review_boundary.current_mathematical_consultation===false);
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-native117-width-selection-source-checks-v1",status:failed.length?"FAIL":"PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,blockers:failed.map(x=>x.name),...maps,argument_order:api.argument_order,explicit_argument_counts:api.explicit_argument_counts,calls:api.calls,consumed_dependencies:consumed,prior_reviews_separately_attributed:supplierReviews,parent_raw_bytes:1956,extension_bytes:142,parent_tuple_entries:40,current_tuple_entries:45,original_requests:0,parser_invocations:0,archive_requests:0,native_processes:0,old_suite_executions:0};
}
module.exports={checkSource};
