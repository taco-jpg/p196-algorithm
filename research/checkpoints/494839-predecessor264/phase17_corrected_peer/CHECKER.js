function reviewPhase17(input,H) {
 const checks=[]; const ck=(name,pass)=>checks.push({name,pass:!!pass});
 const {api,oldApi,oldSource,inverse,contract,diagnosis,index,handoff,native,pure,fileReadback}=input;
 const whole=new Map(api.whole_sources.map(w=>[w.module,w]));
 const own=new Map(api.own_declarations.map(r=>[r.name,r]));
 const oldOwn=new Map(oldApi.own_declarations.map(r=>[r.name,r]));
 const alg=whole.get("P196.W20ScalarT240.Terminal17ThreeFutureAlgebra").source_text;
 const actual=whole.get("P196.W20ScalarT240.Terminal17ThreeFutureActual").source_text;
 for(const f of fileReadback)ck("indexed_file:"+f.path,f.pass);
 ck("file_count",fileReadback.length===41&&handoff.counts.files===43);
 for(const w of whole.values()){
  ck("whole_pin:"+w.module,JSON.stringify(H.pin(w.source_text))===JSON.stringify(w.pin));
  ck("whole_index:"+w.module,JSON.stringify(index.files[w.path])===JSON.stringify(w.pin));
  ck("whole_imports:"+w.module,JSON.stringify([...w.source_text.matchAll(/^import (\S+)$/gm)].map(x=>x[1]))===JSON.stringify(w.imports));
 }
 for(const r of [...api.own_declarations,...api.called_declarations]){
  const w=whole.get(r.module),s=r.span,key=r.source_scoped_id;
  ck("source_pin:"+key,JSON.stringify(r.source)===JSON.stringify(w.pin));
  ck("source_path:"+key,r.source_file===w.path);
  ck("full_char_span:"+key,w.source_text.slice(s.char_start,s.char_end)===r.full);
  ck("utf8_start:"+key,H.utf8(w.source_text.slice(0,s.char_start)).length===s.byte_start);
  ck("utf8_end:"+key,H.utf8(w.source_text.slice(0,s.char_end)).length===s.byte_end);
  ck("type_body_join:"+key,r.type+r.separator+r.body===r.full);
  for(const k of ["full","type","body"])ck(k+"_pin:"+key,JSON.stringify(H.pin(r[k]))===JSON.stringify(r[k+"_pin"]));
 }
 ck("counts",api.own_declarations.length===26&&api.called_declarations.length===20&&whole.size===11&&api.prints.length===9);
 let forward=oldSource,reverse=alg;
 for(const r of inverse.regions){ck("inverse_before_pin:"+r.name,JSON.stringify(H.pin(r.before))===JSON.stringify(r.before_pin));ck("inverse_after_pin:"+r.name,JSON.stringify(H.pin(r.after))===JSON.stringify(r.after_pin));ck("inverse_unique_before:"+r.name,forward.split(r.before).length===2);forward=forward.replace(r.before,r.after);}
 for(const r of [...inverse.regions].reverse()){ck("inverse_unique_after:"+r.name,reverse.split(r.after).length===2);reverse=reverse.replace(r.after,r.before);}
 ck("whole_forward_inverse",forward===alg);ck("whole_reverse_inverse",reverse===oldSource);
 ck("whole_inverse_pins",JSON.stringify(H.pin(oldSource))===JSON.stringify(inverse.baseline)&&JSON.stringify(H.pin(alg))===JSON.stringify(inverse.current));
 const changed=new Set(inverse.regions.map(r=>r.name));
 ck("exact_four_regions",[...changed].join(",")==="SevenProfile,TripleProfile,future_at_2,future_at_7");
 for(const r of api.own_declarations){const old=oldOwn.get(r.name);ck("public_type_exact:"+r.name,r.type===old.type);if(!changed.has(r.name))ck("unchanged_full:"+r.name,r.full===old.full);}
 const lines=t=>t.split("\n").filter(l=>/^(import |set_option |#print axioms )/.test(l));
 ck("imports_options_prints_exact",JSON.stringify(lines(oldSource))===JSON.stringify(lines(alg)));
 ck("actual_whole_exact",actual===oldApi.whole_sources.find(w=>w.module.endsWith(".Terminal17ThreeFutureActual")).source_text);
 ck("no_unchecked_escape",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(alg+"\n"+actual));
 const expected={0:[[11,1],[16,0]],2:[[9,1],[11,1],[12,0],[14,0],[14,1],[16,0],[16,1],[18,1]],5:[[1,1],[6,0]],7:[[1,1],[2,0],[4,0],[6,0],[6,1],[8,1],[9,0]]};
 const sorted=x=>JSON.stringify(x.map(a=>a.join(",")).sort());
 let literal=0,direct=0,kernel=0;
 for(const [k,pairs] of Object.entries(expected)){
  ck("contract_allowed_pairs:"+k,sorted(contract.allowed_r_inlet_by_k[k])===sorted(pairs));
  ck("diagnosis_allowed_pairs:"+k,sorted(diagnosis.corrected_allowed_pairs[k])===sorted(pairs));
  const b=own.get("future_at_"+k).body;
  ck("complete_r_values:"+k,b.includes("have values : "+Array.from({length:19},(_,i)=>"r.val="+i).join(" ∨ ")+" := by omega"));
  ck("complete_fin_choices:"+k,b.includes("have choices : "+Array.from({length:19},(_,i)=>"r=("+i+" : Fin 19)").join(" ∨ ")+" := by"));
  ck("ordered_r_arms:"+k,b.includes("rcases choices with "+Array.from({length:19},(_,i)=>"hr"+i).join(" | ")));
  const branches=b.split("  · subst r\n").slice(1);ck("nineteen_r_branches:"+k,branches.length===19);
  for(let r=0;r<branches.length;r++){
   const br=branches[r],arms=br.split("    · subst a\n").slice(1);
   ck("binary_inlet_split:"+k+","+r,arms.length===2&&br.includes("have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2)")&&br.includes("rcases ha with ha | ha"));
   for(let a=0;a<arms.length;a++){
    literal++;const yes=pairs.some(p=>p[0]===r&&p[1]===a);
    if(yes){direct++;ck("direct_profile_arm:"+[k,r,a],arms[a].trim()==="intro b c d e f g h _ _ _ _\n      change TripleProfile "+k+" "+r+" "+a+"\n      unfold TripleProfile SevenProfile\n      decide");}
    else{kernel++;ck("closed_kernel_arm:"+[k,r,a],arms[a].trim()==="decide +kernel");}
   }
  }
 }
 ck("literal_counts",literal===152&&direct===19&&kernel===133);
 ck("exact_seven_profile",own.get("SevenProfile").full==="def SevenProfile (r a : Nat) : Prop :=\n  ((r=2 ∨ r=4 ∨ r=6 ∨ r=9) ∧ a=0) ∨ ((r=1 ∨ r=6 ∨ r=8) ∧ a=1)");
 ck("counterexample_pair_included",expected[7].some(p=>p[0]===1&&p[1]===1)&&JSON.stringify(diagnosis.explicit_hand_derived_counterexample.bits)==="[1,0,1,0,0,0,0,0]");
 for(const [dest,src,depth] of [[18,17,3],[19,18,3],[20,19,3],[21,20,2],[22,21,2],[23,22,2],[24,23,2],[25,24,1]]){
  const b=own.get("row"+dest).body;ck("row_phase:"+dest,b.includes("step "+src+" "));ck("row_depth:"+dest,b.trim().endsWith(".take "+depth));
 }
 const gate=own.get("FutureGate").full;
 ck("gate_actual_pair_ports",gate.includes("PairProfile k.val ((r.val+a.val)/10)\n    (((row19 k r a b).getD 2 0+c.val)/10)"));
 ck("gate_heads",gate.includes("headDigit (row22 k r a b c d e)=18")&&gate.includes("headDigit (row24 k r a b c d e f g)=14")&&gate.includes("headDigit (row25 k r a b c d e f g h) ∈ [6,8]"));
 ck("gate_conclusion",gate.includes("TripleProfile k.val r.val a.val"));
 for(const [phase,k,depth,bit] of [[17,3,3,"a"],[18,3,3,"b"],[19,3,3,"c"],[20,3,2,"d"],[21,2,2,"e"],[22,2,2,"f"],[23,2,2,"g"],[24,2,1,"h"]]){
  const hw=k===3?"hw":"hw2";
  const call="obtain ⟨"+bit+","+bit+"a,e"+phase+"⟩ := caps_forward_prefix width rows hc base hb\n    "+phase+" (by decide) "+k+" (by decide) "+hw+" "+depth+" (by decide)";
  ck("actual_edge:"+phase,actual.includes(call));
 }
 for(const [name,pattern] of [
  ["internal_k_bound","have kb : k≤18 := ports.2.2.1"],
  ["internal_r_bound","have rb : r≤18 := ports.2.2.1"],
  ["same_pair_supplier","caps_phase17_pair_profile width rows hc base hb hw2 k kb pairentry"],
  ["actual_cut17","have a_cut : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=a.val := aa.symm"],
  ["actual_cut19","have c_cut : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 3=c.val := ca.symm"],
  ["recursive_cut17","rw [value17,a_cut] at rec17"],
  ["recursive_cut19","rw [value19,c_cut] at rec19"],
  ["pair_gate_rewrite","rw [rec17,rec19] at pair"],
  ["actual_gate_call","future_certificate K R a b c d e f g h pairGate"],
  ["phase25_both_heads","headDomain (base+25)=[6,8]"]
 ])ck(name,actual.includes(pattern));
 const endpoint=own.get("caps_phase17_triple_profile").type;
 ck("endpoint_width3",endpoint.includes("(hw : 3≤width)"));
 ck("no_caller_selection",!/(PairProfile|FutureGate|TripleProfile|Selection)/.test(endpoint.split(" :\n    TripleProfile")[0]));
 ck("corollary_scope",own.get("caps_phase17_107_five_seven_excluded").type.includes("(hr : r=5 ∨ r=7)"));
 for(const [p,label,scope] of [[native,"full",[2,28,30,9]],[pure,"pure",[1,7,8,6]]]){
  const s=p.scope;ck("native_scope:"+label,JSON.stringify([s.subjects,s.accepted_originals,s.modules,s.audits])===JSON.stringify(scope)&&s.pending_imports===0);
  ck("native_limits:"+label,p.limits.wall_seconds===1200&&p.limits.address_space_bytes===6442450944&&p.limits.max_heartbeats===8000000);
  ck("no_author_calls:"+label,p.author_native_calls===0&&p.accepted_source_replays===0&&p.physical_query_replays===0);
  const order=p.dependency_order;ck("native_order_count:"+label,order.length===s.modules&&new Set(order).size===order.length);
  for(const m of order)ck("native_import_order:"+label+":"+m,p.complete_import_map[m].every(d=>d==="Std"||(order.includes(d)&&order.indexOf(d)<order.indexOf(m))));
 }
 return {schema:"frontier-phase17-corrected-independent-peer-v1",status:checks.every(c=>c.pass)?"SOURCE_CONTRACT_AND_CALLER_CLOSED":"FAIL",pass:checks.filter(c=>c.pass).length,fail:checks.filter(c=>!c.pass).length,checks,finite_proof_shape:{literal_arms:literal,direct_allowed:direct,closed_kernel_obligations:kernel},no_native_invocation:true,no_finite_predicate_evaluation:true,no_query_or_arc_regeneration:true};
}
