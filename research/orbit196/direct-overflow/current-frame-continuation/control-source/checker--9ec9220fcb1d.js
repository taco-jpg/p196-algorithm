return (function authorCheck(inputs,refs){
  const H=(new Function(inputs.integrity))(),rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function check(name,ok,detail=null){rows.push({name,ok:!!ok,detail});}
  for(const[k,pin]of Object.entries(refs))check("whole_input_pin:"+k,eq(H.pin(inputs[k]),pin));
  const p=JSON.parse(inputs.plan),o=JSON.parse(inputs.oldPlan),u=JSON.parse(inputs.uniformPlan),t=p.targets[0];
  const name="Direct196Overflow.COneAOneActualNextStep.actual_live_parent_next_step",module="P196.Direct196Overflow.COneAOneActualNextStep";
  check("module_and_endpoint",t.module===module&&eq(t.theorem_endpoints,[name])&&eq(t.definition_endpoints,[]));
  check("source_pin",eq(t.source,H.pin(inputs.source)));
  check("full_pin",eq(t.audit,H.pin(inputs.full)));
  check("imported_pin",eq(t.imported_audit,H.pin(inputs.imported)));
  check("one_public_theorem_no_new_defs",(inputs.source.match(/^theorem /gm)||[]).length===1&&!/^(?:private )?def |^private theorem /m.test(inputs.source));
  check("no_proof_holes_or_new_axioms",!/\b(?:sorry|admit|native_decide|unsafe)\b|\baxiom\s/.test(inputs.source));
  const header=inputs.source.split("theorem actual_live_parent_next_step\n    ")[1].split(" := by\n")[0];
  check("whole_contract_header",header===t.contracts[0].header);
  const old=o.targets[0].contracts[0],cut=" :\n    14≤n",mark="    ∃ a A b B c C e E f F,\n      ";
  check("caller_inputs_exact",header.slice(0,header.indexOf(cut))===old.header.slice(0,old.header.indexOf(cut)));
  check("caller_arguments_exact",t.contracts[0].arguments===old.arguments);
  const oldOuter=old.header.slice(0,old.header.indexOf(mark)),oldInner=old.header.slice(old.header.indexOf(mark)+mark.length);
  check("outer_conclusion_exact",header.startsWith(oldOuter+mark));
  check("complete_old_inner_literal_conjunct",header.startsWith(oldOuter+mark+"("+oldInner+") ∧\n"));
  check("one_same_existential",(header.match(/∃ a A b B c C e E f F,/g)||[]).length===1);
  check("five_canonical_rows_retained",(oldInner.match(/Canonical \(orbit 196 \(t-/g)||[]).length===5);
  check("five_full_maps_retained",(oldInner.match(/∀ i,i</g)||[]).length===5);
  const extension=`      (columnSum b B 8=17 ∧ columnSum b B 9=9 ∧
       columnSum a A 9=7 ∧ columnSum d n 9=16 ∧
       carry (columnSum b B) 9=1 ∧
       carry (columnSum b B) (B-9)=0 ∧
       carry (columnSum b B) (B-10)=0 ∧
       carry (columnSum a A) (A-10)=1) ∧
      ((columnSum b B 10=1 ∧ columnSum a A 10=11 ∧ columnSum d n 10=2 ∧
        carry (columnSum a A) (A-11)=0 ∧ carry (columnSum d n) (n-10)=0) ∨
       (columnSum b B 10=5 ∧ columnSum a A 10=15 ∧ columnSum d n 10=11 ∧
        carry (columnSum a A) (A-11)=1 ∧ carry (columnSum d n) (n-10)=1)) ∧
      carry (columnSum b B) 11=0 ∧ carry (columnSum a A) 11=1 ∧
      1≤r 11 ∧ (r 11≤4 ∨ r 11=9) ∧
      (columnSum b B 10=1 → r 11=3 ∨ r 11=4 ∨ r 11=9) ∧
      ((r 11=1 ∨ r 11=2) → columnSum b B 10=5)`;
  check("complete_new_extension_exact",header===oldOuter+mark+"("+oldInner+") ∧\n"+extension);
  const oldPrelude=inputs.oldSource.slice(inputs.oldSource.indexOf("  obtain ⟨room,clock"),inputs.oldSource.indexOf("  rcases four with"));
  const newPrelude=inputs.source.slice(inputs.source.indexOf("  obtain ⟨room,clock"),inputs.source.indexOf("  rcases advanced with"));
  check("whole_proof_prelude_inverse_exact",newPrelude.replace("  have advanced := two_growth_next_step B 7","  have four := two_growth_four_nines B 7")===oldPrelude);
  check("factory_used_once",(inputs.source.match(/actual_ten_fifteen_one_live_parents t n d can head/g)||[]).length===1);
  check("uniform_used_once",(inputs.source.match(/two_growth_next_step B 7/g)||[]).length===1);
  check("no_extra_inverse_or_clock_proof",!/\bfastPrefixPredecessors\b|\blookupC\b|\bactual_prefix_mem_from_two\b/.test(inputs.source));
  check("no_old_actual_import",!/^import P196\.Direct196Overflow\.COneAOneActualFourNines$/m.test(inputs.source));
  const full=`import ${module}
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.COneAOneLiveParentFinite
open Direct196Overflow.COneOnePairedNine
set_option autoImplicit false
example ${header} :=
  ${name} ${old.arguments}
#print axioms ${name}
`;
  check("whole_full_audit_exact",inputs.full===full);
  check("whole_imported_audit_exact",inputs.imported===`import ${module}\n#check ${name}\n#print axioms ${name}\n`);
  check("ordered_events_1_0_2_1",eq(p.ordered_native_events,[1,0,2,1])&&(inputs.source.match(/^#print axioms /gm)||[]).length===1&&(inputs.imported.match(/^#(?:check|print axioms) /gm)||[]).length===2&&(inputs.full.match(/^example /gm)||[]).length===1);
  for(const[m,r]of Object.entries(o.providers))check("literal_qualified_row:"+m,eq(p.providers[m],r));
  check("qualified_scope_exact",Object.keys(p.providers).length===85&&p.original_provider_count===83&&p.accepted_new_provider_count===2);
  for(const[m,r]of Object.entries(u.providers))check("uniform_qualified_overlap:"+m,eq(p.providers[m],r));
  const fields=["module","imports","source","audit","imported_audit","theorem_endpoints","definition_endpoints","query_names","full_theorem_count","predicate_bodies","full_literal_declarations","contracts","status","object"];
  for(const[m,r]of Object.entries(o.pending_providers))check("old_pending_identity:"+m,fields.every(k=>eq(p.pending_providers[m][k],r[k])));
  for(const[m,r]of Object.entries(u.pending_providers))check("uniform_pending_literal:"+m,eq(p.pending_providers[m],r));
  const up=p.pending_providers[u.targets[0].module];
  check("uniform_target_identity",Object.entries(u.targets[0]).every(([k,v])=>eq(up[k],v)));
  check("uniform_plan_exact",eq(up.plan,H.pin(inputs.uniformPlan)));
  check("uniform_author_packet",up.author_packet==="10289688d80f858e0749c96746cbaee77b258619");
  check("disclosed_snippet_authorship",p.parents.private_snippet==="cbf7522b60004251b7e71fbc670c25ad5b5dfd12"&&p.parents.snippet_author_disclosure.includes("width_peer"));
  const all={...p.providers,...p.pending_providers,[module]:t},standard=new Set(["Lean","Std"]);
  check("project_nodes_93",Object.keys(all).length===93&&p.node_count===93&&p.reachable_node_count===93);
  check("pending7_uncompiled",Object.keys(p.pending_providers).length===7&&Object.values(p.pending_providers).every(r=>r.status==="SOURCE_ONLY_UNCOMPILED"&&r.object===null));
  for(const[m,r]of Object.entries(all))check("row_import_identity:"+m,eq(p.graph[m],r.imports));
  const seen=new Set(),active=new Set(),top=[];let dag=true,missing=[];
  function visit(m){if(standard.has(m)||seen.has(m))return;if(active.has(m)){dag=false;return;}if(!all[m]){missing.push(m);return;}active.add(m);for(const n of p.graph[m])visit(n);active.delete(m);seen.add(m);top.push(m);}
  visit(module);
  check("acyclic_complete_reachable",dag&&missing.length===0&&seen.size===93);
  check("topological_order_exact",eq(top,p.topological_order));
  const edges=Object.values(p.graph).reduce((n,a)=>n+a.filter(x=>!standard.has(x)).length,0);
  check("project_edges159",edges===159&&p.project_import_edges===159);
  check("standard_roots_literal",eq(p.standard_roots,["Lean","Std"]));
  check("no_native_acceptance",p.status==="SOURCE_ONLY_UNCOMPILED"&&t.status==="SOURCE_ONLY_UNCOMPILED"&&t.object===null);
  const failed=rows.filter(x=>!x.ok);
  return {schema:"p196.c1a1-actual-next-step-author-comparison.v1",status:failed.length?"FINDINGS":"PASS_SOURCE_IDENTITY_AND_SAME_WITNESS_COMPARISON",checks:rows.length,failed:failed.length,failures:failed,rows,native_calls:0,provider_replays:0,inverse_evaluations:0,scalar_enumerations:0,python_tests:"NOT_RUN",lean_status:"SOURCE_ONLY_UNCOMPILED"};
})(inputs,refs);
