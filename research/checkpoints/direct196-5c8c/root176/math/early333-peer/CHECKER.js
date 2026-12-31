return function reviewEarly333(P) {
  "use strict";
  const H=new Function(P.hash_helper.body)(),checks=[];
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pin=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
  const normalize=s=>s.replace(/\s+/g," ").trim();
  const need=(id,ok,detail)=>checks.push({id,passed:!!ok,detail:detail===undefined?null:detail});
  function exact(id,x){const actual=H.pin(x.body);need(id,eq(actual,pin(x.pin)),{expected:pin(x.pin),actual});}
  function imports(s){return [...s.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);}
  function header(s,name,isPrivate=false) {
    const start=(isPrivate?"private ":"")+"theorem "+name;
    const at=s.indexOf(start);
    if(at<0)throw Error("Missing declaration "+name);
    const end=s.indexOf(" := by",at);
    if(end<0)throw Error("Missing proof boundary "+name);
    return s.slice(at,end).trim();
  }
  for(const [k,x] of Object.entries(P.selected))exact("selected.identity."+k,x);
  for(const [k,x] of Object.entries(P.prior_late))exact("prior.identity."+k,x);
  exact("diagnostic.identity",P.original_diagnostic);exact("hash_helper.identity",P.hash_helper);
  for(const a of P.accepted_defining_sources)exact("accepted.body."+a.module,a);
  const S=P.selected.source.body,A=P.selected.full_audit.body,X=P.selected.imported_audit.body;
  const C=JSON.parse(P.selected.contracts.body),N=JSON.parse(P.selected.plan.body),B=JSON.parse(P.prior_late.plan.body);
  const D=JSON.parse(P.original_diagnostic.body),T=N.targets[0],Q=N.pending_providers[0];
  const module="P196.Direct196Overflow.BThreeThreeThreeExclusion";
  const ns="Direct196Overflow.BThreeThreeThreeExclusion";
  const late="P196.Direct196Overflow.BThreeThreeThreeLateExclusion";
  const theoremNames=["actual_three_three_three_early_impossible","actual_three_three_three_impossible"];
  const names=theoremNames.map(n=>ns+"."+n);
  need("source.identity.selected",P.selected.source.pin.git_blob==="8aeae4b0da2aeac9bf538213c6fac08c6d25c6ff");
  need("source.imports",eq(imports(S),["Lean",late]));
  need("source.namespace",S.includes("namespace "+ns+"\n")&&S.includes("end "+ns+"\n"));
  need("source.required_options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000"].every(s=>S.includes(s)));
  need("source.no_holes_or_native_decide",!/^\s*(?:axiom |opaque |unsafe |sorry\b|admit\b)/m.test(S)&&!/\b(?:sorry|admit|native_decide)\b/.test(S));
  need("source.public_theorems",eq([...S.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),theoremNames));
  need("source.private_theorems",eq([...S.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]),["early_rows_checked","early_canonical","early_step","early_orbit"]));
  need("source.private_definitions",eq([...S.matchAll(/^private def (\w+)/gm)].map(m=>m[1]),["earlyRows","earlyValue","earlyWidth","earlyDigit"]));
  need("source.no_public_predicate",!/^def |^abbrev /m.test(S)&&C.definitions.length===0);
  need("source.single_new_kernel_certificate",(S.match(/decide \+kernel/g)||[]).length===1&&S.includes("private theorem early_rows_checked"));
  need("source.no_old_finite_replay",!S.includes("no_palindrome_through_100")&&!S.includes("noPalindromeFor")&&!S.includes("reverseFuel")&&!S.includes("FwdW3.closed")&&!S.includes("lookupC"));
  need("source.total_digit_functions",S.includes("private def earlyValue (t : Nat) : Nat := (earlyRows.getD t (0,0)).1")&&S.includes("private def earlyWidth (t : Nat) : Nat := (earlyRows.getD t (0,0)).2")&&S.includes("private def earlyDigit (t i : Nat) : Nat := earlyValue t / 10^i % 10"));
  need("contract.counts",eq(C.counts,{full_theorems:2,expanded_predicates:0,printed_axiom_endpoints:2}));
  need("contract.module",C.module===module&&C.status==="SOURCE_ONLY_UNCOMPILED");
  const expectedHeaders=[
    "theorem actual_three_three_three_early_impossible (t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (early : t < 100) (head : wordPrefix (columnSum d n) 3 = [3,3,3]) : False",
    "theorem actual_three_three_three_impossible (t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 3 = [3,3,3]) : False"
  ];
  const auditHeaders=[...A.matchAll(/^example([\s\S]*?) := by/gm)].map(m=>normalize("example"+m[1]));
  need("audit.example_count",auditHeaders.length===2);
  for(let i=0;i<2;i++){
    const h=header(S,theoremNames[i]);
    need("public.full_header."+i,normalize(h)===expectedHeaders[i]);
    need("contract.literal_header."+i,C.theorems[i].name===names[i]&&C.theorems[i].literal_header===h);
    need("audit.full_type."+i,auditHeaders[i]===expectedHeaders[i].replace("theorem "+theoremNames[i],"example"));
    need("audit.ordered_application."+i,A.includes("exact _root_."+names[i]+" "+C.theorems[i].ordered_application));
  }
  for(const [key,body] of [["source",S],["full",A],["imported",X]])need("axioms.exact_"+key,eq([...body.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),names));
  need("audits.imports",eq(imports(A),[module])&&eq(imports(X),[module]));
  need("audit.imported_only_queries",X.trim().split("\n").filter(s=>s.trim()).length===3);

  const finite=header(S,"early_rows_checked",true),fc=C.finite_certificate;
  const finiteExpected="private theorem early_rows_checked : earlyValue 0 = 196 ∧ ∀ j : Fin 100, 3 ≤ earlyWidth j.val ∧ 0 < earlyDigit j.val (earlyWidth j.val - 1) ∧ value (earlyDigit j.val) (earlyWidth j.val) = earlyValue j.val ∧ wordPrefix (columnSum (earlyDigit j.val) (earlyWidth j.val)) 3 ≠ [3,3,3] ∧ (j.val < 99 → earlyValue (j.val+1) = earlyValue j.val + value (reflected (earlyDigit j.val) (earlyWidth j.val)) (earlyWidth j.val))";
  need("certificate.complete_literal_scope",normalize(finite)===finiteExpected);
  need("certificate.contract_header",fc.literal_header===finite&&fc.name===ns+".early_rows_checked");
  need("certificate.unexecuted",fc.method==="decide +kernel"&&fc.execution==="NOT_RUN"&&fc.literal_rows===100&&fc.adjacent_transition_checks===99);
  need("certificate.diagnostic_binding",eq(pin(fc.root_diagnostic),pin(P.original_diagnostic.pin)));
  need("certificate.no_orbit_evaluation_in_proposition",!/\borbit\b|\breverse10\b|\breverseFuel\b/.test(finite));
  need("diagnostic.original_status",D.status==="FINITE_DIAGNOSTIC_NOT_LEAN"&&D.start===196&&eq(D.range,[0,99])&&D.states.length===100);
  const block=S.match(/private def earlyRows : List \(Nat × Nat\) := \[([\s\S]*?)\n\]/);
  if(!block)throw Error("No complete literal row block");
  const rows=[...block[1].matchAll(/\((\d+), (\d+)\)/g)].map(m=>({value:m[1],width:Number(m[2])}));
  need("literal_rows.exact_count",rows.length===100);
  need("literal_rows.no_unparsed_entry",block[1].replace(/\((\d+), (\d+)\)/g,"").replace(/[,\s]/g,"")==="");
  for(let j=0;j<100;j++){
    const r=rows[j],d=D.states[j];
    need("literal_rows.saved_value."+j,d.t===j&&r.value===d.n);
    need("literal_rows.candidate_width_text_length."+j,r.width===r.value.length&&r.width>=3);
  }
  need("literal_rows.widths_not_claimed_original",S.includes("added candidate widths")&&S.includes("not fields of that diagnostic")&&fc.candidate_widths.includes("not original diagnostic fields"));
  const api=Object.fromEntries(P.accepted_defining_sources.map(a=>[a.module,a]));
  const foundation=api["P196.Foundations.LychrelDigitSums"].body;
  const palindrome=api["P196.Agent104P620Witness.PalindromeBridge"].body;
  const prefix=api["P196.Agent104P620Witness.ActualPrefix"].body;
  need("api.canonical.definition",foundation.includes("def Canonical (n : Nat) (d : Nat → Nat) (L : Nat) : Prop :=\n  0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n"));
  need("api.reverse10_value.complete_header",normalize(header(foundation,"reverse10_value"))==="theorem reverse10_value (d : Nat → Nat) (L : Nat) (hd : ∀ i, i < L → d i ≤ 9) (hlead : L = 0 ∨ 0 < d (L - 1)) : Lychrel196.reverse10 (value d L) = value (reflected d L) L");
  need("api.canonical_unique.complete_header",normalize(header(palindrome,"canonical_unique"))==="theorem canonical_unique {n : Nat} {d e : Nat → Nat} {L W : Nat} (hd : Canonical n d L) (he : Canonical n e W) : L = W ∧ ∀ i, i < L → d i = e i");
  need("api.wordPrefix.complete_header",normalize(header(prefix,"wordPrefix_eq_range_map"))==="theorem wordPrefix_eq_range_map (q : Nat → Nat) (k : Nat) : wordPrefix q k = (List.range k).map q");
  need("proof.canonical_construction",S.includes("refine ⟨by omega, ?_, checked.2.1, checked.2.2.1⟩")&&S.includes("Nat.mod_lt (earlyValue t / 10^i) (by decide : 0 < 10)")&&S.includes("change earlyValue t / 10^i % 10 ≤ 9"));
  need("proof.step_api_arguments",S.includes("DecimalDigits.reverse10_value (earlyDigit t) (earlyWidth t)\n    can.2.1 (Or.inr can.2.2.1)"));
  need("proof.step_same_positional_value",S.includes("rw [can.2.2.2] at reverse")&&S.includes("congrArg (fun v => earlyValue t + v) reverse")&&S.includes("(checked.2.2.2.2 ht).symm"));
  need("proof.induction_base",S.includes("| zero =>\n      intro _ht\n      exact early_rows_checked.1.symm"));
  need("proof.induction_successor_bound",S.includes("| succ t ih =>\n      intro ht\n      change step (orbit 196 t) = earlyValue (t+1)\n      rw [ih (by omega), early_step t (by omega)]"));
  need("proof.same_numeric_canonical",S.includes("rw [early_orbit t early]\n    exact numericCan")&&S.includes("obtain ⟨sameWidth,sameDigit⟩ := canonical_unique can tableCan"));
  need("proof.both_digit_indices",S.includes("have inWidth : i < n := by omega")&&S.includes("have reflectedInWidth : n-1-i < n := by omega")&&S.includes("rw [sameDigit i inWidth, sameDigit (n-1-i) reflectedInWidth]"));
  need("proof.same_width_and_prefix",S.includes("by rw [sameWidth]")&&S.includes("exact sameColumn i (List.mem_range.mp hi)")&&S.includes("checked.2.2.2.1 (samePrefix.symm.trans head)"));
  need("proof.late_branch_exact_api",S.includes("_root_.Direct196Overflow.BThreeThreeThreeLateExclusion.actual_three_three_three_late_impossible\n      t n d can late head"));
  need("proof.total_clock_partition",S.includes("by_cases late : 100 ≤ t")&&S.includes("actual_three_three_three_early_impossible t n d can (by omega) head"));
  need("proof.no_new_entrance_width_guard",!/\(.*(?:room|width|hL|hn)\s*:\s*\d+\s*≤/.test(C.theorems[1].literal_header));

  need("plan.selected_status",N.status==="SOURCE_ONLY_UNCOMPILED"&&N.native_actions===0&&N.accepted_provider_replays===0&&N.object_acquisitions===0);
  need("plan.counts",N.inherited_provider_count===26&&N.pending_provider_count===1&&N.target_count===1&&N.node_count===28&&N.reachable_node_count===28&&N.project_import_edges===43);
  need("plan.providers_exact_keys",eq(Object.keys(N.providers),Object.keys(B.providers))&&Object.keys(N.providers).length===26);
  for(const [m,row] of Object.entries(N.providers)) {
    need("plan.whole_inherited_row."+m,eq(row,B.providers[m]));
    need("plan.inherited_source_object_identity."+m,typeof row.source.git_blob==="string"&&/^[a-f0-9]{40}$/.test(row.source.git_blob)&&typeof row.object.git_blob==="string"&&/^[a-f0-9]{40}$/.test(row.object.git_blob));
    need("plan.inherited_import_row."+m,eq(N.graph[m],row.imports)&&eq(N.graph[m],B.graph[m]));
  }
  need("plan.pending_literal_target",N.pending_providers.length===1&&eq(Q,B.targets[0]));
  need("plan.pending_not_accepted",Q.module===late&&Q.status==="SOURCE_ONLY_UNCOMPILED"&&Q.object===null&&N.providers[late]===undefined);
  need("plan.pending_exact_source_audits",eq(pin(Q.source),pin(P.prior_late.source.pin))&&eq(pin(Q.audit),pin(P.prior_late.full_audit.pin))&&eq(pin(Q.imported_audit),pin(P.prior_late.imported_audit.pin)));
  need("plan.pending_imports",eq(Q.imports,imports(P.prior_late.source.body))&&eq(N.graph[late],Q.imports));
  need("plan.new_target_exact_source_audits",eq(pin(T.source),pin(P.selected.source.pin))&&eq(pin(T.audit),pin(P.selected.full_audit.pin))&&eq(pin(T.imported_audit),pin(P.selected.imported_audit.pin)));
  need("plan.new_target_headers",T.module===module&&eq(T.imports,imports(S))&&eq(N.graph[module],T.imports)&&eq(T.theorem_endpoints,names)&&T.definition_endpoints.length===0&&T.full_theorems===2&&T.predicate_bodies===0);
  need("plan.target_pending_source_only",T.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null&&N.providers[module]===undefined);
  need("plan.parent_exact_pin",N.parent_plans.length===1&&eq(pin(N.parent_plans[0]),pin(P.prior_late.plan.pin)));
  need("plan.standard_roots_literal",eq(N.standard_roots,B.standard_roots)&&eq(N.standard_roots,["Lean","Std"]));
  const graphKeys=Object.keys(N.graph),top=N.topological_order,pos=new Map(top.map((m,i)=>[m,i]));
  need("graph.exact_nodes",graphKeys.length===28&&new Set(graphKeys).size===28&&top.length===28&&new Set(top).size===28&&graphKeys.every(m=>pos.has(m)));
  let edges=0,ordered=true,resolved=true;
  for(const [m,imps] of Object.entries(N.graph))for(const x of imps){
    if(N.graph[x]){edges++;if(!(pos.get(x)<pos.get(m)))ordered=false;}
    else if(!N.standard_roots.includes(x))resolved=false;
  }
  need("graph.project_edge_count",edges===43);need("graph.topological_order",ordered);need("graph.all_imports_resolve",resolved);
  const visited=new Set();
  function visit(m){if(visited.has(m))return;visited.add(m);for(const x of N.graph[m]||[])if(N.graph[x])visit(x);}
  visit(module);
  need("graph.minimal_complete_reachability",visited.size===28&&graphKeys.every(m=>visited.has(m)));
  need("graph.minimal_target_closure",eq(N.minimal_target_closures[module],top)&&top.at(-1)===module);
  need("graph.old_rows_and_order_retained",eq(top.slice(0,-1),B.topological_order)&&Object.keys(B.graph).every(m=>eq(N.graph[m],B.graph[m])));

  for(const a of P.accepted_defining_sources){
    need("api.accepted_literal_record."+a.module,eq(a.record,N.providers[a.module]));
    need("api.actual_source_bound."+a.module,eq(pin(a.pin),pin(a.record.source)));
  }
  const prior=JSON.parse(P.prior_late.completed_report.body);
  need("reuse.prior_peer_exact",P.prior_late.completed_peer.pin.git_blob==="d28f239ab1ee9557802915f15e551297b4ba4027"&&P.prior_late.completed_report.pin.git_blob==="d8046576831ce80af71f6253a13c0eb449c999aa");
  need("reuse.prior_source_scope",prior.status==="PASS_SOURCE_API_PEER_NO_FINDING_SOURCE_ONLY_UNCOMPILED"&&prior.selected.core.source.git_blob===P.prior_late.source.pin.git_blob&&prior.actual.failed===0&&prior.findings.length===0);
  need("scope.no_orbit_transition_or_native_evaluation",P.scope.no_orbit_or_transition_evaluation===true&&P.scope.no_kernel_Lean_Python_native===true);
  const failures=checks.filter(x=>!x.passed);
  return {
    schema:"p196-early333-independent-source-api-checks-v1",
    status:failures.length?"FINDINGS":"PASS_SOURCE_API_METADATA_ONLY",
    passed:checks.length-failures.length,failed:failures.length,findings:failures,
    literal_rows:rows.length,public_theorems:2,public_predicates:0,
    graph:{providers:26,pending:1,target:1,nodes:graphKeys.length,project_edges:edges},
    new_kernel_certificate:"NOT_RUN",
    operations:{new_orbit_experiment:0,transition_evaluation:0,old_table_evaluation:0,accepted_provider_proof_replay:0,Lean:0,kernel:0,Python:0,native:0,ref_workflow_actions:0},
    checks
  };
};
