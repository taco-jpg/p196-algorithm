"use strict";
function reviewDelta(O,D,H) {
 const checks=[]; const add=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail?{detail}:{})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const M=JSON.parse(D.selected_packet),B=D.packet_bodies;
 const get=path=>B[M.files[path].git_blob];
 const S=get("BSixteenEightFourZeroSelectedCallerThirteen.lean");
 const A=get("BSixteenEightFourZeroSelectedCallerThirteen.full2.audit.lean");
 const P=JSON.parse(get("DEPENDENCY_PLAN.json")),P0=JSON.parse(O.plan);
 const R=JSON.parse(get("SCOPE_REPAIR.json"));
 const oldLine="open DecimalDigits FoldedDecimal NormalizationBridge\n";
 const newLine="open DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection\n";
 const count=(s,t)=>s.split(t).length-1;
 add("selected.packet.exact_git",H.pin(D.selected_packet).git_blob==="01be3e872336a55f97f06a3aab05a6eb75ecbf89");
 add("selected.packet.exact19paths",Object.keys(M.files).length===19);
 for(const [path,p] of Object.entries(M.files))add("selected.full_body_pin."+path,typeof B[p.git_blob]==="string"&&eq(H.pin(B[p.git_blob]),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));
 for(const [name,old,newer] of [["source",O.modules[1].source,S],["audit",O.modules[1].audit,A]]) {
  add("delta."+name+".one_original_open",count(old,oldLine)===1);
  add("delta."+name+".one_selected_open",count(newer,newLine)===1);
  add("delta."+name+".exact_forward",old.replace(oldLine,newLine)===newer);
  add("delta."+name+".exact_inverse",newer.replace(newLine,oldLine)===old);
  add("delta."+name+".exact22bytes",H.pin(newer).bytes-H.pin(old).bytes===22);
 }
 add("finding.real_defining_namespace",O.actual_prefix.includes("namespace SevenColumnProjection")&&O.actual_prefix.includes("def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k"));
 add("finding.resolved_in_both",S.includes(newLine)&&A.includes(newLine));
 const filenames=[
 ["SelectedCallerSixthResearch",O.modules[0],"full1.audit"],
 ["BSixteenEightFourZeroSelectedCallerThirteenHistory",O.modules[2],"full1.audit"]
 ];
 for(const [stem,mod,af] of filenames)for(const [key,suffix] of [["source","lean"],["audit",af+".lean"],["imported_audit","imported.lean"]])add("unchanged."+stem+"."+key,get(stem+"."+suffix)===mod[key]);
 add("unchanged.physical_imported_audit",get("BSixteenEightFourZeroSelectedCallerThirteen.imported.lean")===O.modules[1].imported_audit);
 const q="P196.Direct196Overflow.BSixteenEightFourZeroSelectedCallerThirteen";
 const expect=JSON.parse(O.plan);
 expect.pending_providers[q].source=H.pin(S);
 expect.pending_providers[q].audit=H.pin(A);
 const correction={
  finding:"X13-OPEN-01",reviewer:"issue_frontier",
  change:"Add explicit SevenColumnProjection open in physical source and full2 audit; imported module-local opens are not inherited.",
  original_source:H.pin(O.modules[1].source).git_blob,
  original_audit:H.pin(O.modules[1].audit).git_blob,
  original_plan:H.pin(O.plan).git_blob,
  qualification:"Static API finding; no Lean invocation or compiler failure."
 };
 expect.source_review_corrections.push(correction);
 add("plan.exact_two_pins_and_correction_only",eq(P,expect));
 add("plan.all161_provider_rows_literal",eq(P.providers,P0.providers));
 add("plan.all194_graph_entries_literal",eq(P.graph,P0.graph)&&Object.keys(P.graph).length===194);
 add("plan.project296_edges_literal",Object.values(P.graph).flat().filter(x=>!P.standard_roots.includes(x)).length===296);
 add("plan.standard_roots_and_order_literal",eq(P.standard_roots,P0.standard_roots)&&eq(P.topological_order,P0.topological_order));
 add("plan.139qualified22null_retained",P.accepted_object_provider_count===139&&P.historical_source_rows_with_null_object_metadata===22);
 add("plan.source_only_counters_retained",P.status==="SOURCE_ONLY_UNCOMPILED"&&["native_actions","accepted_provider_replays","provider_restorations","object_reads","host_actions","ref_actions"].every(k=>P[k]===0));
 add("plan.original_corrections_literal_prefix",eq(P.source_review_corrections.slice(0,-1),P0.source_review_corrections));
 add("repair.exact_original_source",R.original_source===H.pin(O.modules[1].source).git_blob);
 add("repair.exact_selected_source",R.selected_source===H.pin(S).git_blob);
 add("repair.exact_original_audit",R.original_audit===H.pin(O.modules[1].audit).git_blob);
 add("repair.exact_selected_audit",R.selected_audit===H.pin(A).git_blob);
 add("repair.exact_original_plan",R.original_plan===H.pin(O.plan).git_blob);
 add("repair.exact_selected_plan",R.selected_plan===H.pin(get("DEPENDENCY_PLAN.json")).git_blob);
 add("repair.no_native_failure",R.native_actions===0&&R.compiler_failure===false&&R.status==="SOURCE_SCOPE_CORRECTED_NATIVE_PENDING");
 add("preserved.original_plan",get("preserved/DEPENDENCY_PLAN.before-scope-repair.json")===O.plan);
 add("preserved.original_packet_pin",H.pin(get("preserved/PACKET.before-scope-repair.json")).git_blob===R.original_packet);
 const prev=JSON.parse(D.original_check_result),failures=prev.checks.filter(x=>!x.pass);
 add("preserved.actual675_1_original_check",prev.passed===675&&prev.failed===1&&failures.length===1&&failures[0].id==="X13-OPEN-01");
 const AI0=JSON.parse(get("preserved/AUTHOR_INPUTS.before-scope-repair.json"));
 const AI=JSON.parse(get("AUTHOR_INPUTS.json"));
 const expectedAI=JSON.parse(JSON.stringify(AI0));
 expectedAI.selected_plan=get("DEPENDENCY_PLAN.json");
 expectedAI.modules[1].source=S;expectedAI.modules[1].audit=A;
 add("author_inputs.exact_binding_delta_only",eq(AI,expectedAI));
 add("author_inputs.whole_predicate_literal",AI.old_definition===AI0.old_definition&&AI.new_definition===AI0.new_definition);
 const oldMap=JSON.parse(get("preserved/PACKET.before-scope-repair.json"));
 add("author_checker_and_result_literal",eq(M.files["check_author.js"],oldMap.files["check_author.js"])&&eq(M.files["AUTHOR_RESULT.json"],oldMap.files["AUTHOR_RESULT.json"]));
 add("selected.full4_and_predicate1",M.full_theorems===4&&M.expanded_predicates===1);
 add("selected.no_acceptance_promotion",M.status==="SOURCE_ONLY_UNCOMPILED"&&M.native_actions===0&&M.accepted_modules_delta===0);
 add("selected.scope_preserved",M.scope===oldMap.scope);
 return {schema:"p196.selected-caller-x13.independent-scope-delta-checks.v1",qualification:"Focused static forward/inverse and selected binding checks; original whole review retained, no new mathematical or kernel execution.",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks};
}
if(typeof module!=="undefined")module.exports={reviewDelta};
return reviewDelta;
