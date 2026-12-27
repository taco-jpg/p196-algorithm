function reviewInitialCodeRefined(input,H){
 const checks=[];const ck=(id,pass,detail)=>{checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(id);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const core=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const small=p=>({bytes:p.bytes,sha256:p.sha256});
 const {api,sourceMap,independent,authorFiles,authorIndex,source,draft0,draft1}=input;
 for(const row of api.source_map){
  const actual=sourceMap[row.module];ck("source.exists."+row.module,!!actual);
  ck("source.pin."+row.module,eq(core(H.pin(actual.text)),core(row.pin)));
 }
 for(const row of authorIndex.files){
  ck("author.path."+row.path,typeof authorFiles[row.path]==="string");
  ck("author.pin."+row.path,eq(core(H.pin(authorFiles[row.path])),core(row.pin)));
 }
 for(const r of [...api.own,...api.called]){
  const id=r.module+"."+r.name,actual=sourceMap[r.module],match=independent.filter(x=>x.module===r.module&&x.name===r.name);
  ck("api.unique."+id,match.length===1);
  const ref=match[0];
  for(const field of ["full","type","body","separator","qualified_name","start_byte","end_byte"])ck("api."+field+"."+id,r[field]===ref[field]);
  ck("api.source_pin."+id,eq(core(r.source),core(actual.pin)));
  ck("api.full_pin."+id,eq(small(H.pin(r.full)),small(r.full_pin)));
  ck("api.type_pin."+id,eq(small(H.pin(r.type)),small(r.type_pin)));
  ck("api.body_pin."+id,eq(small(H.pin(r.body)),small(r.body_pin)));
  ck("api.reconstruct."+id,r.type+r.separator+r.body===r.full);
  ck("api.byte_interval."+id,eq(H.utf8(actual.text).slice(r.start_byte,r.end_byte),H.utf8(r.full)));
 }
 const own=n=>api.own.find(x=>x.name===n),called=n=>api.called.find(x=>x.name===n);
 const literals=text=>[...text.matchAll(/\[(?:\d+,)*\d+\]/g)].map(m=>JSON.parse(m[0]));
 const residual=literals(called("residualHeadTree").body),even=literals(own("evenResidualHeadTree").body),odd=literals(own("oddResidualHeadTree").body);
 const keys=xs=>xs.map(x=>JSON.stringify(x)).sort();
 ck("heads.six",residual.length===6);ck("heads.two",even.length===2);ck("heads.four",odd.length===4);
 ck("heads.exact_partition",eq(keys(residual),keys([...even,...odd])));
 ck("heads.disjoint",even.every(x=>!keys(odd).includes(JSON.stringify(x))));
 for(const [i,row]of [...even,...odd].entries()){
  ck("head.length."+i,row.length===13);
  ck("head.prefix."+i,eq(row.slice(0,11),[18,11,6,13,16,15,9,7,6,11,18]));
 }
 ck("heads.even_last",eq(even.map(x=>x[12]),[6,8]));
 ck("heads.odd_last",eq(odd.map(x=>x[12]),[15,17,15,17]));
 ck("heads.odd_index11",eq(odd.map(x=>x[11]),[0,0,9,9]));
 ck("gate.exact",called("gateOne").body.trim()==="decide ((q.getD 12 0+eta)/10=required)");
 ck("coded_tree.parity",own("codedResidualHeadTree").body.trim()==="if code%2=0 then evenResidualHeadTree else oddResidualHeadTree");
 ck("finite.code_bound",own("residual_code_gate_all").type.includes("∀ code : Fin 8"));
 ck("finite.eta_bound",own("residual_code_gate_all").type.includes("∀ eta : Fin 2"));
 ck("finite.closed_goal",own("residual_code_gate_all").body.trim()==="by\n  decide +kernel");
 ck("finite.implication_only",own("residual_code_gate_all").type.includes("gateOne (code.val%2) q eta.val=true →"));
 ck("finite.members_source",own("residual_code_gate_all").type.includes("(members residualHeadTree).all"));
 ck("finite.to_pointwise",own("residual_head_code_split").body.includes("List.all_eq_true.mp (residual_code_gate_all code eta) q hmem"));
 ck("pointwise.same_gate",own("residual_head_code_split").body.includes("exact implication hgate"));
 const actual=own("caps_residual_head_code_split");
 ck("actual.rowfacts_same_row",actual.body.includes("caps_three_column_row_facts width rows hc b hb 22 (by decide) 12 hw15"));
 ck("actual.bounds_used",["facts.second_le","facts.third_le","facts.inward_le","facts.high_one_eq"].every(s=>actual.body.includes(s)));
 ck("actual.high13",actual.body.includes("let eta : Fin 2 :=\n    ⟨highCarry (b+22) (rows.getD (b+22) []) 13,by omega⟩"));
 ck("actual.packed_gate",actual.body.includes("(caps_packed_future_gates width rows hc b hb hw15 code hcode).1.1"));
 ck("actual.width15",actual.type.includes("(hw15 : 15≤width)"));
 ck("actual.no_added_phase_guards",!actual.type.includes("h27")&&!actual.type.includes("h36"));
 const high=called("RowFacts").full;
 ck("rowfacts.coefficient_bounds",high.includes("second_le : Q.getD (n+1) 0≤18")&&high.includes("third_le : Q.getD (n+2) 0≤18"));
 ck("rowfacts.inward_bound",high.includes("inward_le : highCarry t Q (n+3)≤1"));
 ck("rowfacts.exact_high_one",high.includes("high_one_eq : highCarry t Q (n+1)=\n    (Q.getD (n+1) 0+(Q.getD (n+2) 0+highCarry t Q (n+3))/10)/10"));
 ck("coded.old_one_retained",own("codedOne22").body.trim()===".join Terminal22Preimage171Earlier.oneTree22 (.leaf (codedResidualHeadTree code))");
 ck("coded.two_retained",own("InitialCodedCover").body.includes("(Terminal22Selected16InitialFresh.initialTwoForest code)"));
 ck("coded.third_retained",own("InitialCodedCover").body.includes("(three22 code)"));
 ck("coded.same_cover",own("InitialCodedCover").body.includes("ActualThreeForestSequence.Cover rows b 22 15 (codedOne22 code)"));
 const bridge=own("caps_initial_coded_cover");
 ck("cover.same_code_premise",bridge.type.includes("(code : Fin 8)")&&bridge.type.includes("(hcode : code.val="));
 ck("cover.split_old_residual",bridge.body.includes("List.mem_append.mp hOne"));
 ck("cover.two_branch_exact",bridge.body.includes("exact Or.inr (Or.inl hTwo)"));
 ck("cover.third_branch_exact",bridge.body.includes("exact Or.inr (Or.inr hThree)"));
 const final=own("caps_original_selected16_initial_coded_cover"),prior=called("caps_original_selected16_initial_cover");
 const repaired=prior.type.replace("caps_original_selected16_initial_cover","caps_original_selected16_initial_coded_cover").replace("InitialCover rows b code.val","InitialCodedCover rows b code.val");
 ck("original15.entire_type_only_cover_change",repaired===final.type);
 ck("original15.same_invoke",final.body.includes("caps_original_selected16_initial_cover width rows hc b hb hw12\n      h20 hA hB hC hD h18 hN h21 h36 hw15 hV hK hxy"));
 ck("original15.same_actual_witnesses",final.body.includes("exact ⟨i,code,facts,member,code_eq,correlated,refined⟩"));
 ck("original15.same_refinement",final.body.includes("width rows hc b hb hw15 code code_eq initial"));
 const finiteStart="theorem residual_code_gate_all",nextStart="\ntheorem residual_head_code_split";
 const block=s=>s.slice(s.indexOf(finiteStart),s.indexOf(nextStart));
 ck("history.finite_change_only",draft0.replace(block(draft0),block(draft1))===draft1);
 const openLine="open Terminal22Selected16ActualCover Terminal22Selected220IncomingCover\n";
 ck("history.open_change_only",source.replace(openLine,"")===draft1);
 ck("history.open_once",source.split(openLine).length===2);
 const printed=[...source.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
 ck("own.ten",api.own.length===10);ck("called.twenty_three",api.called.length===23);ck("whole.sixteen",api.source_map.length===16);
 ck("prints.five",eq(printed,api.own.filter(r=>r.kind==="theorem").map(r=>r.name))&&printed.length===5);
 ck("no.escape",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(source.replace(/^#print axioms .+$/gm,"")));
 ck("resource_limits",source.includes("set_option maxHeartbeats 4000000\n")&&source.includes("set_option maxRecDepth 10000\n"));
 return{schema:"p196-initial-code-refined-independent-comparison-v1",status:"CLOSED_SOURCE_MATH_API_NATIVE_PENDING",counts:{checks:checks.length,own:api.own.length,called:api.called.length,sources:api.source_map.length,prints:printed.length,author_paths:authorIndex.files.length},checks,complete_own:api.own,complete_called:api.called,literal_partition:{retained:residual,even,odd},original_final_type:prior.type,current_final_type:final.type,source_map:api.source_map,qualifications:["No kernel or finite predicate was evaluated.","No query, extraction, native or host action was performed.","The fixed implication is reviewed symbolically from the six literals and the exact carry gate;96 bounded assignments remain a Lean source certificate, not an observed compile result.","All provider obligations and inherited native qualifications remain."]};
}
