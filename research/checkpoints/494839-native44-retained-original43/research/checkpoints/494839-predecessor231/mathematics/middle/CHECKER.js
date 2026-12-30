function checkMiddleSource(source,api,sources,H,priorSource){
 const checks=[];
 const check=(name,ok,detail={})=>checks.push({name,pass:!!ok,...detail});
 const samePin=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const byPin=new Map([[source.pin.git_blob,source],...Object.values(sources).map(x=>[x.pin.git_blob,x])]);
 check("current_source_identity",samePin(H.pin(source.text),source.pin));
 for(const r of api.whole_sources){
  const s=byPin.get(r.pin.git_blob);
  check("whole_identity:"+r.module,!!s&&samePin(H.pin(s.text),r.pin));
  check("whole_path:"+r.module,!!s&&r.path.endsWith(r.module.replace(/\./g,"/")+".lean.txt"));
 }
 for(const r of [...api.own,...api.called]){
  const s=byPin.get(r.source.git_blob),key=r.module+"."+r.name;
  check("source_bound:"+key,!!s&&samePin(s.pin,r.source));
  if(!s)continue;
  const bytes=H.utf8(s.text),slice=bytes.slice(r.span.start_byte,r.span.end_byte),full=H.utf8(r.full);
  check("complete_span:"+key,slice.length===full.length&&slice.every((v,i)=>v===full[i]));
  check("reconstruction:"+key,r.type+r.separator+r.body===r.full);
  check("full_pin:"+key,samePin(H.pin(r.full),r.full_pin));
  check("type_pin:"+key,samePin(H.pin(r.type),r.type_pin));
  check("body_pin:"+key,samePin(H.pin(r.body),r.body_pin));
  check("physical_path:"+key,r.source_file===(r.module===source.module?
     "source/"+r.module.replace(/\./g,"/")+".lean.txt":sources[r.module].path));
 }
 const prints=[...source.text.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 check("prints_exact",JSON.stringify(prints)===JSON.stringify(api.prints));
 check("eight_prints",prints.length===8);
 const expected=["take_getD","pair_cells","triple_tail_cells","take_three_of_pair",
  "middle_incoming_arithmetic","incoming_run_middle_adjacent","caps_middle_adjacent",
  "caps_middle_fourth_band","fifteen_outgoing_arithmetic","outgoing_run_fifteen_fourth",
  "caps_third15_fourth","caps_third14_fourth"];
 check("twelve_owned_complete",JSON.stringify(api.own.map(x=>x.name))===JSON.stringify(expected));
 check("new_source_no_axiom_sorry_or_native_decide",!/\b(sorry|admit|native_decide)\b|^axiom\s/m.test(source.text));
 check("no_graph_or_query_dependency",!/^import .*?(Graph|Certificate|Enumeration|SavedResult)/m.test(source.text));
 check("ordinary_omega_arithmetic",api.own.filter(x=>x.name==="middle_incoming_arithmetic"||x.name==="fifteen_outgoing_arithmetic").every(x=>/\bomega\b/.test(x.body)));
 check("middle_predecessor_disjunction",source.text.includes("b+8 = z ∨ b = z+1"));
 check("middle_adjacent_interval",source.text.includes("z ≤ y+9 ∧ y ≤ z+2"));
 check("fifteen_fourth_three_values",source.text.includes("y = 12 ∨ y = 13 ∨ y = 17"));
 check("fifteen_actual_carry",source.text.includes("A.getD 3 0 = 12 → (s 4).hiA = 1"));
 for(const name of ["caps_middle_adjacent","caps_middle_fourth_band","caps_third15_fourth","caps_third14_fourth"]){
  const r=api.own.find(x=>x.name===name);
  check(name+":same_caps",r.type.includes("(hc : capsB width rows = true)"));
  check(name+":same_base",r.type.includes("(hb : b = 0 ∨ b = 80 ∨ b = 160)"));
  check(name+":width_five",r.type.includes("(hw : 5 ≤ width)"));
 }
 check("actual_incoming_canonical",source.text.includes("Terminal73WholeIncoming.caps_run width rows hc b hb"));
 check("actual_outgoing_canonical",source.text.includes("Terminal73WholeSuffix.caps_run width rows hc b hb"));
 check("same_actual_phase73_word",source.text.includes("let A := rows.getD (b+73) []"));
 check("existing_fifteen_inlet_reused",source.text.includes("Terminal73ThreeCellInlets.caps_inlet73_1215"));
 check("existing_fourteen_inlet_reused",source.text.includes("Terminal73ThreeCellInlets.caps_inlet73_1214"));
 check("fourteen_propositional_rewrite",source.text.includes("rw [hz] at band\n  change 14"));
 check("separate_prior_3759_unchanged",samePin(H.pin(priorSource.text),priorSource.pin)&&priorSource.pin.git_blob==="3759f4ff084fec14bddcaea7de4b748621706589");
 return {schema:"terminal73-middle-third-static-comparison-v1",
  checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),
  counts:api.counts,operations:{source_identity_and_text_checks:true,lean:false,
  physical_predicates:false,finite_query:false,graph_replay:false,native:false}};
}