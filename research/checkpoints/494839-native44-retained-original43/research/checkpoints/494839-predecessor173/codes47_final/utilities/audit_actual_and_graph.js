function auditQ24ActualAndGraph(input,H) {
  const checks=[],actualTransports=[],guardBindings=[],codeRoutes=[],graphComparisons=[];
  function check(id,ok){checks.push({id,pass:!!ok});if(!ok)throw Object.assign(Error(id),{checks});}
  const stable=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(stable):Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])]))):x;
  const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
  const files=input.files,byPath=new Map(files.map(x=>[x.path,x])),json=p=>JSON.parse(byPath.get(p).text),api=input.api;
  const own=new Map(api.own.map(x=>[x.name,x])),called=(module,name)=>api.called.find(x=>x.module===module&&x.name===name);
  const cut=own.get("caps_seed24_impossible"),guardSupplier=called("P196.W20ScalarT240.PersistentColumnActualGuards","caps_persistent_one_column_guards");
  const crop=own.get("crop_extended_guard"),capsCrop=own.get("caps_crop_extended_guard");
  check("crop.full_prefix_length",crop.type.includes("(hlen : n+1≤Q.length)")&&crop.body.includes("[List.length_take,Nat.min_eq_left hlen]"));
  check("crop.exact_take_composition",crop.body.includes("[Nat.add_sub_cancel,List.take_take,\n    Nat.min_eq_left (by omega : n≤n+1)]"));
  check("caps_crop.actual_length",capsCrop.body.includes("(caps_head_data width rows hc (b+s) ht).source_length")&&capsCrop.body.includes("exact crop_extended_guard s n (rows.getD (b+s) []) (by omega) h"));
  check("cut.complete_width_h27_h36",cut.type.includes("(hw13 : 13≤width)")&&cut.type.includes("take 7=[14,13,6,4,6,5,2]")&&cut.type.includes("getD 4 0=13")&&cut.type.includes("take 12=seed24) : False"));
  const pattern=/have m(\d+) := caps_tree_forward_mem width rows hc b hb (\d+) \(by decide\) (\d+)\n    \(by decide\) \(by omega\) pAt(\d+) pTree(\d+) \(targetGuard (\d+)\) m(\d+) guard(\d+) step(\d+)/g;
  const matches=[...cut.body.matchAll(pattern)];
  check("actual.exact_21_transports",matches.length===21&&cut.body.split("caps_tree_forward_mem").length===22);
  let depth=12;
  for(let k=0;k<matches.length;k++){
    const s=24+k,n=s+1,m=matches[k],next=depth-(s%4===0?1:0);
    const fields=m.slice(1).map(Number);
    check("actual.fields."+s,eq(fields,[n,s,depth,s,n,n,s,n,s]));
    check("actual.guard_signature."+n,cut.body.includes("have guard"+n+" : targetGuard "+n+" ((Q "+n+").take "+next+")=true :="));
    check("actual.guard_supplier_call."+n,cut.body.includes("caps_crop_extended_guard width rows hc b hb "+n+" "+next+" (by decide) (by omega) g"+n));
    check("actual.supplier_depth."+n,guardSupplier.type.includes("extendedGuard "+n+" ((rows.getD (b+"+n+") []).take "+(next+1)+")=true"));
    check("actual.destination_change."+n,cut.body.includes("change (Q "+n+").take "+next+"∈pAt"+n+" at m"+n));
    check("actual.phase_range."+s,s<=52&&depth>0&&depth<=13&&next>0);
    actualTransports.push({source_phase:s,target_phase:n,source_depth:depth,target_depth:next,actual_base:"b=0 or80 or160",same_rows:"rows.getD (b+s)[] -> rows.getD (b+(s+1))[]",full_call:m[0],certificate:"step"+s,certificate_full:own.get("step"+s).full});
    guardBindings.push({phase:n,target_depth:next,supplier_depth:next+1,supplier:guardSupplier.full_pin,crop:crop.full_pin,actual_crop:capsCrop.full_pin});
    depth=next;
  }
  check("actual.empty45_end",depth===6&&cut.body.includes("simpa only [empty45,List.not_mem_nil] using m45"));
  const predecessor=called("P196.W20ScalarT240.Terminal22Selected220IncomingCover","caps_original_selected220_same_context_cover");
  const endpoint=own.get("caps_original_selected220_future_code_cover");
  const prefix=t=>t.slice(t.indexOf("    (width : Nat)"),t.indexOf(" :\n    15≤width →"));
  check("wrapper.exact_original15",prefix(endpoint.type)===prefix(predecessor.type));
  check("wrapper.explicit_width15",endpoint.type.includes(" :\n    15≤width →"));
  check("wrapper.no_public_h27",!endpoint.type.includes("(h27"));
  check("wrapper.derived_h27",endpoint.body.includes("Terminal20TwelvePhase27Guard.caps_phase20_low_twelve_phase27_prefix\n    width rows hc b hb (by omega) h20 hA hB hC hD h18 hN h21).1"));
  check("wrapper.same_i_and_code",endpoint.body.includes("⟨i,code,facts,code_eq,correlated⟩")&&endpoint.body.includes("refine ⟨i,code,facts,?_,code_eq,correlated⟩"));
  check("wrapper.actual_code_rewrite",endpoint.body.includes("rewrite [code_eq]\n  exact member"));
  const bridge=own.get("caps_seed24_from_prefixes");
  check("bridge.actual22_edge",bridge.body.includes("caps_window_partial_edge width rows hc b hb\n    22 (by decide) 12 (by decide) hw12"));
  check("bridge.actual23_edge",bridge.body.includes("caps_window_partial_edge width rows hc b hb\n    23 (by decide) 12 (by decide) hw12"));
  check("bridge.same22_carry",bridge.body.includes("⟨highCarry (b+22) (Q 22) 12,Nat.lt_succ_of_le bound⟩"));
  check("bridge.same23_carry",bridge.body.includes("rewrite [p23,h23] at e23"));
  check("bridge.output_orientation",bridge.body.includes("exact raw23.trans middle23_forward"));
  check("bridge.finite_zero_inputs",own.get("zero22_forward").type.includes("(c : Fin 2)")&&own.get("zero22_forward").body.includes("∀ d : Fin 2,"));
  check("bridge.fixed_nine_carry",own.get("nine22_forward").type.includes("partialRaw 22 nine22 1"));
  check("bridge.fixed_middle_carry",own.get("middle23_forward").type.includes("partialRaw 23 middle23 1"));
  check("bridge.low_all_three_bases",own.get("nine22_low").body.includes("rcases hb with rfl | rfl | rfl <;> decide +kernel"));
  const zero=own.get("caps_nine_no_zero_zero"),one=own.get("caps_nine_no_one_one");
  check("old_zero.clock_one_phase22",zero.body.includes("ClockOneBoundaryCompatibility.caps_boundary_compatible\n    width rows hc (b+22) ht 12 (by decide) hw12"));
  check("old_zero.same_equal_carries",zero.body.includes("hc23.trans hc22.symm"));
  check("old_zero.low_difference",zero.body.includes("rewrite [nine22_low b hb,hc22]"));
  check("old_one.clock_zero_phase21",one.body.includes("ClockZeroThreeRowBoundaryCompatibility.caps_boundary_impossible\n    width rows hc (b+21) ht 12 1 (by decide) hw12 hclock"));
  check("old_one.actual_low21",one.type.includes("lowCarry (b+21) (rows.getD (b+21) []) 12=0"));
  check("old_one.actual_high21",one.type.includes("highCarry (b+21) (rows.getD (b+21) []) 12=1"));
  check("old_one.same_low22",one.body.includes("change (norm ((rows.getD (b+22) []).take 12)\n      (leftLow (b+22) (cut (b+22)))).2=1"));
  check("old_one.same_high22_23",one.body.includes("simpa only [hn1] using hc22")&&one.body.includes("simpa only [hn1,hn2,ha,Nat.sub_zero] using hc23"));
  check("code.condition_exact",own.get("futureCarryCondition").body.trim()==="if i.val=0 then True else if i.val=1 then c23=0 else c22+c23=1");
  const domains=[[0,1,2,3,4,5,6,7],[0,1,4,5],[1,2,5,6],[1,2,5,6]];
  check("code.domain_definition",own.get("futureCodeDomain").body.trim()==="if i.val=0 then [0,1,2,3,4,5,6,7]\n  else if i.val=1 then [0,1,4,5] else [1,2,5,6]");
  const context=json("reference/CONTEXT_JOIN.json"),routes=json("AUTHOR_COMPARISON.json").actual_code_routes;
  const missing=[];
  for(let i=0;i<4;i++)for(let code=0;code<8;code++){
    const c22=code%2,c23=Math.floor(code/2)%2,c24=Math.floor(code/4);
    const allowed=i===0||i===1&&c23===0||i>=2&&c22+c23===1;
    check("code.domain_equivalence."+i+"."+code,domains[i].includes(code)===allowed);
    if(!allowed){
      const route=c22===0&&c23===0?"old_clock_one":i===2?"old_three_row":"new_same_Q24_certificate";
      codeRoutes.push({i,preimage_id:[171,165,164,166][i],code,c22,c23,c24,route});
      missing.push({case_index:i,packed_actual_code:code});
    }
  }
  check("code.all_twelve",codeRoutes.length===12&&codeRoutes.filter(x=>x.route==="new_same_Q24_certificate").length===6);
  check("code.original_missing_set",eq(missing,context.absent_codes_require_physical_proof.map(x=>({case_index:x.case_index,packed_actual_code:x.packed_actual_code}))));
  check("code.existing_six",eq(codeRoutes.filter(x=>x.route!=="new_same_Q24_certificate").map(x=>[x.i,x.code]).sort(),routes.existing_boundary_six.map(x=>[x.i,x.code]).sort()));
  check("code.new_six",eq(codeRoutes.filter(x=>x.route==="new_same_Q24_certificate").map(x=>[x.i,x.code]).sort(),routes.new_seed707_six.map(x=>[x.i,x.code]).sort()));
  check("code.four_prior_obligations_preserved",eq(routes.earlier_four_unchanged,context.earlier_negative_choices_require_existing_certificates));
  check("code.sixteen_selected_obligations_preserved",eq(routes.selected_sixteen_unchanged,context.selected_choices));
  check("code.c24_bound_same_edge",own.get("caps_case_future_code_mem").body.includes("caps_window_partial_edge width rows hc b hb\n    24 (by decide) 12 (by decide) (by omega)")&&own.get("caps_case_future_code_mem").body.includes("(partial_bounds 24 _ _ _ e24).2 condition"));
  const graph=json("IMPORTS_AND_QUALIFICATIONS.json"),cover=json("reference/COVER_GRAPH.json"),native=json("reference/NATIVE195_RESTORATION_HISTORY.json");
  const gm=new Map(graph.records.map(x=>[x.module,x])),cm=new Map(cover.records.map(x=>[x.module,x]));
  check("graph.unique270",graph.records.length===270&&gm.size===270);
  const topo=new Map(graph.topological_order.map((m,i)=>[m,i]));
  check("graph.topological_nodes",topo.size===270&&graph.topological_order.length===270);
  for(const r of graph.records){
    check("graph.topo_present."+r.module,topo.has(r.module));
    for(const d of r.imports)check("graph.edge."+r.module+"."+d,graph.external.includes(d)||gm.has(d)&&topo.get(d)<topo.get(r.module));
    let origin="new_authored";
    if(cm.has(r.module)){
      const old=cm.get(r.module);
      if(r.module==="P196.W20ScalarT240.ClockZeroFiveRowBoundaryCompatibility"){
        check("graph.boundary_repair_history",eq(r.previous_historical_record,old));
        check("graph.boundary_repair_pin",r.source.git_blob==="de6dabc346f9dfaad1e1ca756ef6b4dd30f6d53a"&&r.independent_source_peer.git_blob==="a73b168aeb19b0603390efd6eee57973bf3e31e8");
        origin="closed_proof_only_boundary_repair";
      }else{
        const clean=JSON.parse(JSON.stringify(r));delete clean.full_source_file;if(!("source" in old))delete clean.source;
        check("graph.exact_cover_record."+r.module,eq(clean,old));origin="exact_inherited_cover_record";
      }
    }else if(r.full_original_record){
      const basis=[...native.foundation_bundle.selected,...native.original_objects].find(x=>x.module===r.module);
      check("graph.exact_original."+r.module,!!basis&&eq(basis,r.full_original_record));
      check("graph.original_imports."+r.module,eq(native.imports[r.module],r.imports));origin="exact_native195_full_original";
    }else if(r.historical_subject_record){
      check("graph.exact_old_subject."+r.module,eq(native.subjects.find(x=>x.module===r.module),r.historical_subject_record));
      check("graph.old_subject_imports."+r.module,eq(native.imports[r.module],r.imports));origin="exact_historical_subject_no_new_outcome";
    }else if(r.module==="P196.W20ScalarT240.Terminal22ThirteenPrefixScaffold"){
      check("graph.scaffold_history",eq(r.previous_historical_record.historical_subject_record,native.subjects.find(x=>x.module===r.module)));
      check("graph.scaffold_current",r.source.git_blob==="027bcd10eb7e752fc25a4692a80526178a06b466"&&r.status==="PROOF_ONLY_REPAIRED_SOURCE_NOT_INVOKED");origin="closed_proof_only_scaffold_repair";
    }else if(r.module==="P196.W20ScalarT240.PersistentColumnActualGuards"){
      check("graph.actual_guard_source",r.source.git_blob==="f1b8c1055afa717d402d3159cc45bdf3f5d90ad9"&&r.status==="EXACT_SOURCE_ONLY_NO_NEW_NATIVE_OUTCOME_CLAIM");origin="unchanged_pending_guard_supplier";
    }else{
      check("graph.owned_source."+r.module,r.status==="NEW_AUTHOR_SOURCE_NOT_INVOKED"&&api.own.some(x=>x.module===r.module));origin="new_authored_source_not_invoked";
    }
    if(r.full_source_file){
      const file=byPath.get(r.full_source_file);check("graph.full_source."+r.module,!!file&&eq(file.pin,r.source));
      check("graph.full_imports."+r.module,eq([...file.text.matchAll(/^import (.+)$/gm)].map(m=>m[1]),r.imports));
    }
    graphComparisons.push({module:r.module,origin,status:r.status,full_record:r});
  }
  const visited=new Set();function visit(m){if(visited.has(m)||graph.external.includes(m))return;visited.add(m);for(const d of gm.get(m).imports)visit(d);}
  visit(graph.root);check("graph.complete_minimal_closure",visited.size===270);
  check("graph.original_root",graph.root==="P196.W20ScalarT240.Terminal24Selected220CarryCodeCutFutureCodes");
  return{checks,actualTransports,guardBindings,codeRoutes,graphComparisons,complete_own_actual_declarations:api.own.filter(x=>/CutActual|CutFutureCodes/.test(x.module)),qualification:{source_status:"NOT_INVOKED",pending_finite_bit_statements:680,prior_four_earlier_choices:"REMAIN_SEPARATE",sixteen_selected_early_membership_certificates:"REMAIN_SEPARATE",no_final_root_exclusion:true,no_missing_json_row_premise:true,no_transition_or_kernel_evaluation:true},counts:{actual_transports:21,actual_guards:21,code_routes:12,existing_boundary_routes:6,new_Q24_routes:6,graph_nodes:270}};
}