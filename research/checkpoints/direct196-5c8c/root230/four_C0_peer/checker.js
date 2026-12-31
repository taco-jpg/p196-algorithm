return function Checker(I,R,H) {
  const out=[], ck=(name,pass,detail)=>out.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  const J=s=>JSON.parse(s), eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
  const equal=(a,b)=>eq(canon(a),canon(b)), norm=s=>s.replace(/\s+/g," ").trim();
  const pinOnly=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
  for(const [k,p] of Object.entries(R.files)) ck("exact_input:"+k,equal(H.pin(I[k]),p));
  const S=I.Source,F=I.Full,A=I.Imported,O=J(I.OldPlan),P=J(I.Plan),B=J(I.Original85);
  const raw=J(I.Raw), evidence=J(I.Evidence), custody=J(I.Custody),delta=J(I.PromotionDelta);
  const target=P.targets[0],ns="Direct196Overflow.BFourCZeroEighthCaps.",name="P196.Direct196Overflow.BActualFourEighteenFiveHighBlock";
  ck("target_source_pin",equal(target.source,H.pin(S)));
  ck("target_full_pin",equal(target.audit,H.pin(F)));
  ck("target_imported_pin",equal(target.imported_audit,H.pin(A)));
  ck("source_imports",eq([...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]),target.imports));
  const defs=[...S.matchAll(/^def (\w+)/gm)].map(m=>m[1]),ths=[...S.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]);
  ck("five_public_declarations",eq(defs,["familyHead","recordedBlocks"])&&eq(ths,["cached_tree_coverage","recorded_case","actual_czero_four_heads_impossible"]));
  ck("all_public_queries_exact",eq(target.query_names,[...defs,...ths].map(x=>ns+x)));
  ck("no_holes_custom_axioms_or_native_decide",!/\b(sorry|admit|native_decide)\b|^\s*(?:unsafe\s+)?axiom\s/m.test(S));
  ck("ordinary_kernel_finite_obligations",(S.match(/\bdecide \+kernel\b/g)||[]).length===2&&!/\bby_contra\b/.test(S));
  const expectedFull=[];
  const defBodies={};
  for(const c of target.contracts){
    const short=c.name.slice(ns.length),tag=c.kind==="definition"?"def":"theorem";
    const match=S.match(new RegExp("^"+tag+" "+short+"([\\s\\S]*?) :=","m"));
    ck("whole_header:"+short,!!match&&norm(match[1])===norm(c.header));
    if(c.kind==="definition"){
      const start=S.indexOf(":=",match.index)+2, tail=S.slice(start);
      const body=tail.slice(0,tail.indexOf("\n\n")).trim();
      defBodies[short]=body;
      ck("whole_definition:"+short,body===c.body);
      expectedFull.push("example (variant : Fin 4) : "+c.name+" variant = "+c.body+" := rfl");
    } else expectedFull.push("example "+c.header+" := "+c.name+" "+c.arguments);
  }
  const actualExamples=F.slice(F.indexOf("example "),F.indexOf("#print axioms")).trim();
  ck("full_examples_whole_typed_exact",norm(actualExamples)===norm(expectedFull.join("\n")));
  const queries=s=>[...s.matchAll(/^#(?:print axioms|check) (.+)$/gm)].map(m=>m[1]);
  ck("source_queries_exact",eq(queries(S).map(n=>n.includes(".")?n:ns+n),target.query_names));
  ck("full_queries_exact",eq(queries(F),target.query_names));
  ck("imported_checks_and_axioms_exact",eq(queries(A),[...target.query_names,...target.query_names]));
  ck("events5_0_10_5",eq(target.source_stage_query_contract,[5,0,10,5]));
  ck("full_counts2defs3theorems",target.predicate_bodies===2&&target.full_theorem_count===3&&target.full_literal_declarations===5);
  ck("namespace_wordCode_qualified",S.includes("SevenColumn.Certificate.wordCode ((hs.getD 0 []).take 3)")&&S.includes("SevenColumn.Certificate.wordCode (c.take 3)"));
  ck("boolean_mem_change_explicit",S.includes("change ¬ (lookupC Agent124.FwdW3.fset")&&S.includes(").isSome = true ∨"));
  ck("private_supplier_namespace_exact",S.includes("`P196.Direct196Overflow.BActualFourEighteenFiveHighBlock")&&S.includes("`Direct196Overflow.BActualFourEighteenFiveHighBlock")&&S.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"));
  ck("three_exact_supplier_calls",(S.match(/reuseCZeroFourPrevious\[previous_with_fast_head\]/g)||[]).length===3);
  ck("actual_no_caller_clock_width",norm(target.contracts.find(c=>c.name.endsWith("actual_czero_four_heads_impossible")).header)===norm("(variant : Fin 4) (t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 7=familyHead variant) : False"));
  function arrays(s){const a=[];for(let i=0;i<s.length;i++){if(s[i]!=="[")continue;let d=0,j=i;for(;j<s.length;j++){if(s[j]==="[")d++;else if(s[j]==="]"&&!--d)break;}a.push(J(s.slice(i,j+1)));i=j;}return a;}
  const heads=arrays(defBodies.familyHead),blocks=arrays(defBodies.recordedBlocks);
  ck("four_heads_literal",eq(heads,raw.targets)&&heads.length===4);
  ck("raw12_rows_missing0",raw.rows.length===12&&raw.missing.length===0);
  const rows=new Map(raw.rows.map(r=>[JSON.stringify(r.word),r]));
  ck("raw_rows_unique",rows.size===12);
  for(let v=0;v<4;v++){
    const collected=[],d=heads[v], rd=rows.get(JSON.stringify(d));
    for(const a of rd.all)for(const b of rows.get(JSON.stringify(a)).all)for(const c of rows.get(JSON.stringify(b)).all)collected.push([c,b,a,d]);
    ck("raw_path_complete_without_evaluation:"+v,eq(collected,blocks[v])&&eq(collected,raw.paths[v].chronological));
    ck("raw_path_count:"+v,raw.paths[v].raw_paths===[17,5,5,9][v]&&collected.length===raw.paths[v].raw_paths);
    ck("variant_terminal_and_chronology:"+v,collected.every(x=>x.length===4&&x.every(w=>w.length===7)&&eq(x[3],d)));
  }
  const flat=blocks.flat(), ecases=evidence.cases;
  ck("saved_evidence_has_all36_paths",eq(ecases.map(c=>c.heads),flat));
  ck("evidence_counts29empty7reject",equal(evidence.counts,{raw:36,new_empty:29,saved_rejected:7}));
  const allKeys=[...I.Tree.matchAll(/\.node\s+(\d+)\s+/g),...I.Data0.matchAll(/\.node\s+(\d+)\s+/g),...I.Data1.matchAll(/\.node\s+(\d+)\s+/g)].map(m=>Number(m[1]));
  const keys=new Set(allKeys);ck("original4194_keys_including15_tree_nodes",keys.size===4194&&[...I.Tree.matchAll(/\.node\s+(\d+)\s+/g)].length===15);
  const wordCode=w=>w.reduce((a,x)=>a*19+x,1);
  for(let i=0;i<ecases.length;i++){
    const e=ecases[i];
    ck("evidence_case_variant:"+i,eq(e.heads[3],heads[e.variant]));
    if(e.kind==="SAVED_4194_REJECTION")ck("literal_original_key_absence:"+i,eq(e.oldest_head3,e.heads[0].slice(0,3))&&!keys.has(wordCode(e.oldest_head3)),{head:e.oldest_head3,code:wordCode(e.oldest_head3)});
    else ck("saved_empty_trace_shape_only:"+i,e.kind==="NEW_EMPTY_EIGHTH_TRACE"&&e.empty===true&&e.masks.length===4&&e.masks[0]===524287&&e.masks[3]===0);
  }
  const mirrors=[...S.matchAll(/have mirror := ad\.2\.2\.2\.1 (\d+) \(by omega\)\s+rw \[show n-1-(\d+)=(\d+) by omega,v(\d+),v(\d+)\] at mirror/g)];
  ck("all40_reflection_cases_present",mirrors.length===40);
  for(let k=0;k<mirrors.length;k++){const m=mirrors[k],v=Math.floor(k/10),i=+m[1],j=+m[3],n=i+j+1;
    ck("in_width_reflection_contradiction:"+v+":"+n,i===+m[2]&&i===+m[4]&&j===+m[5]&&n===k%10+3&&i<n&&j<n&&i<7&&j<7&&heads[v][i]!==heads[v][j]);}
  ck("variant0_width7_uses1and5",+mirrors[4][1]===1&&+mirrors[4][3]===5);
  ck("derived_width13_and_clock19",S.includes("have room : 13≤n")&&S.includes("have clock : 19≤t")&&S.includes("numeric196_width_bounds t")&&S.includes("canonical_unique can canE"));
  ck("clock2_rejection_on_same_oldest_row",S.includes("(((t-1)-1)-1) nC c canC (by omega)")&&S.includes("change ¬ Mem Agent124.FwdW3.fset (wordPrefix (columnSum c nC) 3) at rejected"));
  ck("same_three_full_rows_and_maps",S.includes("three_step_empty_impossible nC nB nA n")&&S.includes("(by omega) adC stepC.1 stepC.2")&&S.includes("(by omega) adB stepB.1 stepB.2")&&S.includes("(by omega) adA stepA.1 stepA.2")&&S.includes("(adD.2.2.1 7 (by omega)) emptyActual"));
  ck("original_numeric_bounds_API",norm(I.Foundation).includes(norm("theorem numeric196_width_bounds (K : Nat) : ∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧ K+11 ≤ 4*W ∧ 2*W ≤ K+7")));
  ck("original_canonical_unique_API",norm(I.PalindromeBridge).includes(norm("(hd : Canonical n d L) (he : Canonical n e W) : L = W ∧ ∀ i, i < L → d i = e i")));
  ck("accepted1902_private_API",norm(I.Actual1902).includes(norm("(clock : 0<t) (room : 8≤n) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 7=w) : ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ n≤K+1 ∧ 7≤K ∧ Admissible K (columnSum e K) ∧ wordPrefix (columnSum e K) 7∈fastPrefixPredecessors w ∧ PhysicalStep K n (columnSum e K) (columnSum d n)")));
  ck("accepted_trace_API",I.Trace.includes("theorem three_step_empty_impossible")&&I.Trace.includes("(lastBound : q3 7 ≤ 18)")&&I.Trace.includes("(List.range 19) = []) : False"));
  ck("accepted_clock2_API",norm(I.Clock).includes(norm("theorem actual_prefix_mem_from_two (t L : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d L) (afterTwo : 2≤t) : 4≤L ∧ Mem Agent124.FwdW3.fset (wordPrefix (columnSum d L) 3)")));
  ck("original_boolean_Mem_definition",I.Forward.includes("def Mem (t : CodeTree) (w : List Nat) : Prop := (lookupC t (wordCode w)).isSome = true"));
  ck("original_wordCode_definition",I.WordCode.includes("def wordCode (w : Word) : Nat := w.foldl (fun a d => 19 * a + d) 1"));
  const allRows={...P.providers,...P.pending_providers,...Object.fromEntries(P.targets.map(x=>[x.module,x]))}, roots=new Set(P.standard_roots);
  ck("graph90_155_allreachable_metadata",Object.keys(allRows).length===90&&P.node_count===90&&P.reachable_node_count===90&&P.project_import_edges===155);
  let edges=0;for(const [m,r] of Object.entries(allRows)){const ds=r.imports;ck("graph_row:"+m,eq(ds,P.graph[m])&&ds.every(x=>roots.has(x)||x in allRows));edges+=ds.filter(x=>!roots.has(x)).length;}
  ck("graph_actual_edge_count155",edges===155);
  const seen=new Set();function walk(m){if(seen.has(m)||roots.has(m))return;seen.add(m);for(const d of allRows[m].imports)walk(d);}walk(target.module);
  ck("graph_all90_reachable",seen.size===90);
  const order=new Map(P.topological_order.map((x,i)=>[x,i]));
  ck("literal_topology_valid",order.size===90&&Object.entries(allRows).every(([m,r])=>r.imports.every(d=>roots.has(d)||order.get(d)<order.get(m))));
  ck("promotion_targets_graph_topology_literal",equal(P.targets,O.targets)&&equal(P.graph,O.graph)&&equal(P.topological_order,O.topological_order));
  for(const [m,r] of Object.entries(O.providers))ck("old88_literal:"+m,equal(P.providers[m],r));
  ck("accepted89_pending0",Object.keys(P.providers).length===89&&Object.keys(P.pending_providers).length===0&&P.provider_count===89&&P.pending_provider_count===0);
  const oldActual=O.pending_providers[name],newActual=P.providers[name];
  for(const k of Object.keys(oldActual).filter(x=>!["status","object","authority"].includes(x)))ck("1902_retained_field:"+k,equal(oldActual[k],newActual[k]));
  ck("1902_object_and_custody",equal(newActual.object,custody.original_object)&&equal(newActual.authority.custody_adoption,H.pin(I.Custody)));
  ck("1902_report_manifest_exact",equal(newActual.authority.report,custody.complete_original_report)&&equal(newActual.authority.publication_manifest,custody.manifest));
  ck("1902_original_native_source_exact",custody.source===H.pin(I.Actual1902).git_blob&&custody.original_run===53009048897&&newActual.authority.run.run_id===custody.original_run&&newActual.authority.run.job_id===custody.original_job);
  ck("1902_publisher_no_native_replay",custody.publication_run===53012059269&&custody.failed===0&&custody.completion.post_attempts===13&&custody.completion.verified_blobs===13&&custody.completion.native_calls===0&&custody.completion.test_calls===0&&newActual.authority.provider_recompilation===false);
  ck("promotion6_accepted_followons",P.original_provider_count===83&&P.accepted_followon_provider_count===6&&P.pending_custody_only.length===0);
  ck("old_plan_and_custody_preserved",equal(P.parents.previous_pending_custody_plan,H.pin(I.OldPlan))&&equal(P.parents.actual1902_custody,H.pin(I.Custody)));
  const nonchanges=["schema","targets","graph","topological_order","standard_roots","target_count","node_count","reachable_node_count","project_import_edges","native_actions","provider_replays","object_acquisitions","inverse_evaluations","orbit_computations","original_provider_count"];
  ck("promotion_only_allowed_top_fields",nonchanges.every(k=>equal(P[k],O[k])));
  ck("promotion_delta_exact_pins",equal(delta.old_plan,H.pin(I.OldPlan))&&equal(delta.new_plan,H.pin(I.Plan))&&equal(delta.builder,H.pin(I.PromotionBuilder))&&delta.failed===0);
  let literal85=0;for(const [m,r] of Object.entries(B.providers)){const q=P.providers[m];if(equal(q,r))literal85++;ck("original85_source_object_imports:"+m,!!q&&equal(pinOnly(q.source),pinOnly(r.source))&&equal(pinOnly(q.object),pinOnly(r.object))&&equal(q.imports,r.imports));}
  ck("original85_84literal_one6frepresentation",literal85===84&&Object.keys(B.providers).length===85);
  for(const [k,m] of [["Actual1902",name],["Trace","P196.Direct196Overflow.EighthBoundaryTrace"],["Clock","P196.Direct196Overflow.ActualPrefixFromTwo"],["Foundation","P196.Foundations.LychrelDigitSums"],["PalindromeBridge","P196.Agent104P620Witness.PalindromeBridge"],["CodeCert","P196.Agent117P2641.Agent124CodeCert"],["Tree","P196.Agent124ForwardInvariant.A124W3Tree"],["Data0","P196.Agent124ForwardInvariant.A124W3Data000"],["Data1","P196.Agent124ForwardInvariant.A124W3Data001"],["Forward","P196.Agent124ForwardInvariant.Agent124Forward"]])ck("read_original_source_identity:"+k,equal(pinOnly(P.providers[m].source),H.pin(I[k])));
  ck("target_still_uncompiled_and_no_new_native",target.status==="SOURCE_ONLY_UNCOMPILED"&&target.object===null&&P.native_actions===0&&P.provider_replays===0&&P.inverse_evaluations===0&&P.orbit_computations===0);
  return {schema:"p196.four-c0-distinct-source-peer-result.v1",status:out.every(x=>x.pass)?"PASS_SOURCE_ONLY_UNCOMPILED":"FAIL_REVIEW_CHECKS",passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass).length,checks:out,scope:"Static byte/source/API/cached-path/authority comparisons only. No inverse, scalar kernel, orbit, Lean, provider, object or original-log evaluation. Saved empty masks are compared only, not independently recomputed.",source:H.pin(S),selected_plan:H.pin(I.Plan)};
};
