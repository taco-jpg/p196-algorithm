function generateLate162SavedCertificates(late, prior, projection) {
  "use strict";
  const need=(b,m)=>{if(!b)throw Error(m);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  need(late.status==="COMPLETE"&&late.nodes.length===3728&&late.edges.length===7454&&late.context_table.length===716,"EXACT_LATE_ORIGINAL");
  need(prior.status==="COMPLETE"&&prior.nodes.length===2118&&prior.edges.length===3912&&prior.witnesses.length===716,"EXACT_PRIOR_ORIGINAL");
  need(projection.late_live.length===1&&projection.late_live[0].root===118&&eq(projection.late_live[0].prefix,[12,14,12,6,9]),"EXACT_LIVE_LITERAL");
  const newDead=new Set(projection.prior87_further_dead.map(r=>r.root));
  const retained=projection.prior87_retained.map(r=>r.root);
  need(newDead.size===29&&eq(retained,[0,1,3,4,9,11,13,23,24]),"EXACT_PRIOR_REFINEMENT");
  const lateSelected=n=>n.context_ids.some(c=>late.context_table[c].root!==118);
  const earlySelected=n=>n.context_ids.some(c=>newDead.has(c));
  const cmp=(a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;};
  const lateLayers=[],earlyLayers=[];
  function layer(data,s,predicate){
    const l=data.layers.find(x=>x.phase===s);need(l,"LAYER_EXISTS");
    const ns=l.node_ids.map(id=>data.nodes[id]).filter(predicate);
    const rows=ns.map(n=>n.prefix).slice().sort(cmp);
    need(new Set(rows.map(q=>q.join(","))).size===rows.length,"LITERAL_UNIQUE");
    need(ns.every(n=>n.phase===s&&n.prefix.length===13-Math.floor((s-21)/4)),"SAVED_ROW_DEPTH");
    return {phase:s,node_ids:ns.map(n=>n.id),rows};
  }
  for(let s=53;s<=65;s++)lateLayers.push(layer(late,s,lateSelected));
  for(let s=45;s<=53;s++)earlyLayers.push(layer(prior,s,earlySelected));
  need(lateLayers[0].rows.length===161&&lateLayers.at(-1).rows.length===0,"DEAD_161_EMPTY65");
  need(earlyLayers[0].rows.length===29,"EARLY29");
  const late53Set=new Set(lateLayers[0].rows.map(q=>q.join(",")));
  need(earlyLayers.at(-1).rows.every(q=>late53Set.has(q.join(","))),"EARLY53_EXISTING_LATE_DEAD");
  const joins=[],obligations=[];
  function bindSaved(data,layers,tag,finalRows){
    const nextByPhase=new Map(layers.map(l=>[l.phase,new Set(l.node_ids)]));
    const bySource=new Map();
    for(const e of data.edges){if(!bySource.has(e.source_id))bySource.set(e.source_id,[]);bySource.get(e.source_id).push(e);}
    for(const l of layers.slice(0,-1))for(const id of l.node_ids){
      const es=bySource.get(id)||[];need(es.length===2&&eq(es.map(e=>e.eta).sort(),[0,1]),"TWO_SAVED_OBLIGATIONS");
      for(const e of es){
        need((e.target_id!==null)===(e.partial_edge.value&&e.target_guard.value),"SAVED_LABEL_ONLY");
        if(e.target_id!==null){
          need(nextByPhase.get(l.phase+1).has(e.target_id),"RECORDED_CONTEXT_CLOSURE");
          if(tag==="early"&&l.phase===52)need(finalRows.has(data.nodes[e.target_id].prefix.join(",")),"LATE_TREE_TARGET");
          joins.push({family:tag,source:id,edge:e.id,target:e.target_id,phase:l.phase,eta:e.eta});
        }
        obligations.push({family:tag,phase:l.phase,source:id,edge:e.id,eta:e.eta,target:e.target_id,
          source_context_ids:e.source_context_ids,carried_context_ids:e.carried_context_ids,
          stored_partial_edge:e.partial_edge.value,stored_guard:e.target_guard.value});
      }
    }
  }
  bindSaved(late,lateLayers,"late",null);bindSaved(prior,earlyLayers,"early",late53Set);
  const lateStem="Terminal22Selected16CodeOneThirdLateThrough69";
  const earlyStem="Terminal22Selected16CodeOneThirdResidualThrough69";
  const oldStem="Terminal22Selected16CodeOneThirdResidualThrough53";
  const lm="P196.W20ScalarT240."+lateStem,ln="W20ScalarT240."+lateStem;
  const em="P196.W20ScalarT240."+earlyStem,en="W20ScalarT240."+earlyStem;
  const om="P196.W20ScalarT240."+oldStem;
  const files=[],partitions=[],j=JSON.stringify;
  const tree=xs=>{if(!xs.length)return".empty";const m=Math.floor(xs.length/2);return"(.node "+tree(xs.slice(0,m))+" "+j(xs[m])+" "+tree(xs.slice(m+1))+")";};
  const header=(ns,imports)=>imports.map(x=>"import "+x).join("\n")+"\n\nnamespace "+ns+
    "\nopen ExceptionalPrefix PrefixTreeMembership PrefixTreeForest\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 100000\n\n";
  const add=(stem,ns,suffix,imports,body)=>files.push({module:"P196.W20ScalarT240."+stem+suffix,path:"source/P196/W20ScalarT240/"+stem+suffix+".lean.txt",
    text:header(ns,imports)+body+"\nend "+ns+"\n"});
  const guardBody="abbrev guard := LatePrefixTransport.headGuard\n\n"+
    "theorem guard_eq_headGuard (s : Nat) (q : List Nat) :\n    guard s q=LatePrefixTransport.headGuard s q := rfl\n\n"+
    "/-- Only converts the existing finite forest certificate to its member form. -/\n"+
    "theorem forest_step_members\n    (s : Nat) (srcs : List (List Nat)) (dst : Forest)\n    (gd : List Nat → Bool) (h : forestStepClaim s srcs dst gd) :\n"+
    "    ∀ c : Fin 2, srcs.all (fun q => decide (\n"+
    "      partialEdgeB s q ((partialRaw s q c.val).drop (advance s)) c.val=true →\n"+
    "      gd ((partialRaw s q c.val).drop (advance s))=true →\n"+
    "      (partialRaw s q c.val).drop (advance s)∈forestMembers dst))=true := by\n"+
    "  intro c\n  apply List.all_eq_true.mpr\n  intro q hq\n  simp only [decide_eq_true_eq]\n  intro he hg\n"+
    "  have certificate := of_decide_eq_true (List.all_eq_true.mp (h c) q hq)\n"+
    "  exact forest_contains_mem _ dst (certificate he hg)\n\n"+
    "#print axioms guard_eq_headGuard\n#print axioms forest_step_members\n";
  add(lateStem,ln,"Guards",["P196.W20ScalarT240.LatePrefixTransport","P196.W20ScalarT240.PrefixTreeForest"],guardBody);
  for(const l of lateLayers){
    const s=l.phase;let b="def deadAt"+s+" : List (List Nat) := "+j(l.rows)+"\n\n"+
      "def deadTree"+s+" : PrefixTree :=\n  "+tree(l.rows)+"\n\n"+
      "def deadForest"+s+" : Forest := .leaf deadTree"+s+"\n\n"+
      "theorem dead_members"+s+" : forestMembers deadForest"+s+"=deadAt"+s+" := by\n  rfl\n\n";
    if(s===53)b+="def live53 : List Nat := [12,14,12,6,9]\n\n";
    b+="#print axioms dead_members"+s+"\n";
    add(lateStem,ln,"Tree"+s,[lm+"Guards"],b);
  }
  function appendExpr(xs){return xs.length===1?xs[0]:"("+xs[0]+" ++ "+appendExpr(xs.slice(1))+")";}
  function appendProof(s,names,proofs,dst,gd){if(names.length===1)return proofs[0];
    return "(PrefixTreeForest.append_sources "+s+" "+names[0]+" "+appendExpr(names.slice(1))+" "+dst+" "+gd+" "+proofs[0]+" "+appendProof(s,names.slice(1),proofs.slice(1),dst,gd)+")";}
  function step(stem,ns,l,tag,src,dst,gd,imports){
    const s=l.phase,names=[],proofs=[],prints=[];let b="";
    for(let o=0;o<l.rows.length;o+=16){
      const i=names.length,name=tag+"Part"+s+"_"+String(i).padStart(3,"0"),proof=tag+"PartStep"+s+"_"+String(i).padStart(3,"0"),rows=l.rows.slice(o,o+16);
      names.push(name);proofs.push(proof);prints.push(proof);
      partitions.push({family:tag,phase:s,index:i,start:o,rows,definition:name,theorem:proof,target_forest:dst,guard:gd});
      b+="def "+name+" : List (List Nat) := "+j(rows)+"\n\n"+
       "theorem "+proof+" :\n    forestStepClaim "+s+" "+name+" "+dst+" "+gd+" := by\n"+
       "  unfold forestStepClaim\n  decide +kernel\n\n";
    }
    const n=tag+"Step"+s;b+="theorem "+n+" :\n    forestStepClaim "+s+" "+src+" "+dst+" "+gd+" := by\n";
    if(names.length)b+="  change forestStepClaim "+s+" "+appendExpr(names)+" "+dst+" "+gd+"\n  exact "+appendProof(s,names,proofs,dst,gd)+"\n\n";
    else b+="  unfold forestStepClaim\n  decide +kernel\n\n";
    prints.push(n);b+=prints.map(p=>"#print axioms "+p).join("\n")+"\n";
    add(stem,ns,"Step"+s,imports,b);
  }
  for(const l of lateLayers.slice(0,-1))step(lateStem,ln,l,"dead","deadAt"+l.phase,"deadForest"+(l.phase+1),"(guard "+(l.phase+1)+")",[lm+"Tree"+l.phase,lm+"Tree"+(l.phase+1)]);
  let finite="theorem input_partition :\n    "+oldStem+".fullAt53.all (fun q => decide (q∈deadAt53 ∨ q=live53))=true := by\n  decide +kernel\n\n"+
    "theorem dead53_count : deadAt53.length=161 := by decide +kernel\n\n"+
    "theorem dead_empty65 : deadAt65=[] := by rfl\n\n"+
    "theorem live_not_dead : live53∉deadAt53 := by decide +kernel\n\n"+
    "#print axioms input_partition\n#print axioms dead53_count\n#print axioms dead_empty65\n#print axioms live_not_dead\n";
  add(lateStem,ln,"Finite",lateLayers.slice(0,-1).map(l=>lm+"Step"+l.phase).concat([om+"Tree53"]),finite);
  const basicParams="    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n"+
    "    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)";
  let actual="/-- The161 dead roots close by65; the completed search continued to69. -/\n"+
    "theorem caps_dead53_excluded\n"+basicParams+" (hw5 : 5≤width)\n"+
    "    (hentry : (rows.getD (b+53) []).take 5∈deadAt53) : False := by\n";
  for(let s=53;s<65;s++){
    const k=13-Math.floor((s-21)/4),nk=13-Math.floor((s+1-21)/4),prev=s===53?"hentry":"h"+s;
    actual+="  have h"+(s+1)+" : (rows.getD (b+"+(s+1)+") []).take "+nk+"∈deadAt"+(s+1)+" := by\n"+
      "    simpa only [dead_members"+(s+1)+"] using\n"+
      "      (LatePrefixTransport.caps_late_guarded_forward_mem width rows hc b hb\n"+
      "        "+s+" (by decide) (by decide) "+k+" (by decide) (by omega)\n"+
      "        deadAt"+s+" (forestMembers deadForest"+(s+1)+") (guard "+(s+1)+") "+prev+"\n"+
      "        (by simpa only [guard] using\n"+
      "          (LatePrefixTransport.caps_late_head_guard width rows hc b hb\n"+
      "            "+(s+1)+" (by decide) (by decide) "+nk+" (by decide)))\n"+
      "        (forest_step_members "+s+" deadAt"+s+" deadForest"+(s+1)+" (guard "+(s+1)+") deadStep"+s+"))\n";
  }
  actual+="  simpa only [dead_empty65,List.not_mem_nil] using h65\n\n"+
    "theorem caps_phase53_unique\n"+basicParams+" (hw5 : 5≤width)\n"+
    "    (hentry : (rows.getD (b+53) []).take 5∈"+oldStem+".fullAt53) :\n"+
    "    (rows.getD (b+53) []).take 5=live53 := by\n"+
    "  have hp := of_decide_eq_true (List.all_eq_true.mp input_partition _ hentry)\n"+
    "  rcases hp with hdead | heq\n"+
    "  · exact False.elim (caps_dead53_excluded width rows hc b hb hw5 hdead)\n"+
    "  · exact heq\n\n"+
    "#print axioms caps_dead53_excluded\n#print axioms caps_phase53_unique\n";
  add(lateStem,ln,"Actual",[lm+"Finite"],actual);
  for(const l of earlyLayers.slice(0,-1)){
    const s=l.phase;let b="def extraAt"+s+" : List (List Nat) := "+j(l.rows)+"\n\n"+
      "def extraTree"+s+" : PrefixTree :=\n  "+tree(l.rows)+"\n\n"+
      "def extraForest"+s+" : Forest := .leaf extraTree"+s+"\n\n"+
      "theorem extra_members"+s+" : forestMembers extraForest"+s+"=extraAt"+s+" := by\n  rfl\n\n";
    if(s===45)b+="def retained45 : List (List Nat) := "+j(retained.map(id=>prior.root_summaries[id].prefix))+"\n\n";
    b+="#print axioms extra_members"+s+"\n";
    add(earlyStem,en,"Tree"+s,[om+"Guards","P196.W20ScalarT240.PrefixTreeForest"],b);
  }
  for(const l of earlyLayers.slice(0,-1)){
    const s=l.phase,dst=s===52?lateStem+".deadForest53":"extraForest"+(s+1);
    step(earlyStem,en,l,"extra","extraAt"+s,dst,"("+oldStem+".guard "+(s+1)+")",
      [em+"Tree"+s,s===52?lm+"Tree53":em+"Tree"+(s+1)]);
  }
  finite="theorem prior_live_partition :\n    "+oldStem+".live45.all (fun q => decide (q∈extraAt45 ∨ q∈retained45))=true := by\n  decide +kernel\n\n"+
    "theorem extra45_count : extraAt45.length=29 := by decide +kernel\n\n"+
    "theorem retained45_count : retained45.length=9 := by decide +kernel\n\n"+
    "theorem extra_retained_disjoint : extraAt45.all (fun q => decide (q∉retained45))=true := by\n  decide +kernel\n\n"+
    "#print axioms prior_live_partition\n#print axioms extra45_count\n#print axioms retained45_count\n#print axioms extra_retained_disjoint\n";
  add(earlyStem,en,"Finite",earlyLayers.slice(0,-1).map(l=>em+"Step"+l.phase).concat([om+"Tree45"]),finite);
  const fullParams=basicParams+" (hw15 : 15≤width)\n"+
    "    (h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])\n"+
    "    (h36 : (rows.getD (b+36) []).getD 4 0=13)";
  actual="/-- Only29 additional old surviving roots are recertified. Old49 remain reused. -/\n"+
    "theorem caps_additional45_excluded\n"+fullParams+"\n"+
    "    (hentry : (rows.getD (b+45) []).take 7∈extraAt45) : False := by\n"+
    "  have hg := "+oldStem+".caps_guards46_to53 width rows hc b hb hw15 h27 h36\n";
  for(let s=45;s<53;s++){
    const k=13-Math.floor((s-21)/4),nk=13-Math.floor((s+1-21)/4),prev=s===45?"hentry":"h"+s;
    const dst=s===52?lateStem+".deadForest53":"extraForest"+(s+1);
    const at=s===52?lateStem+".deadAt53":"extraAt"+(s+1),mem=s===52?lateStem+".dead_members53":"extra_members"+(s+1);
    actual+="  have h"+(s+1)+" : (rows.getD (b+"+(s+1)+") []).take "+nk+"∈"+at+" := by\n"+
      "    simpa only ["+mem+"] using\n"+
      "      (caps_forest_forward_mem width rows hc b hb "+s+" (by decide)\n"+
      "        "+k+" (by decide) (by omega) extraAt"+s+" "+dst+" ("+oldStem+".guard "+(s+1)+")\n"+
      "        "+prev+" (hg "+(s+1)+" (by decide) (by decide)) extraStep"+s+")\n";
  }
  actual+="  exact "+lateStem+".caps_dead53_excluded width rows hc b hb (by omega) h53\n\n"+
    "theorem caps_live45_refined\n"+fullParams+"\n"+
    "    (hentry : (rows.getD (b+45) []).take 7∈"+oldStem+".live45) :\n"+
    "    (rows.getD (b+45) []).take 7∈retained45 := by\n"+
    "  have hp := of_decide_eq_true (List.all_eq_true.mp prior_live_partition _ hentry)\n"+
    "  rcases hp with hextra | hkeep\n"+
    "  · exact False.elim (caps_additional45_excluded width rows hc b hb hw15 h27 h36 hextra)\n"+
    "  · exact hkeep\n\n"+
    "theorem caps_initial45_cover\n"+fullParams+"\n"+
    "    (hentry : (rows.getD (b+45) []).take 7∈"+oldStem+".initial45) :\n"+
    "    (rows.getD (b+45) []).take 7∈retained45 ∧\n"+
    "      (rows.getD (b+53) []).take 5="+lateStem+".live53 := by\n"+
    "  have old := "+oldStem+".caps_initial45_cover width rows hc b hb hw15 h27 h36 hentry\n"+
    "  exact ⟨caps_live45_refined width rows hc b hb hw15 h27 h36 old.1,\n"+
    "    "+lateStem+".caps_phase53_unique width rows hc b hb (by omega) old.2⟩\n\n"+
    "#print axioms caps_additional45_excluded\n#print axioms caps_live45_refined\n#print axioms caps_initial45_cover\n";
  add(earlyStem,en,"Actual",[em+"Finite",lm+"Actual",om+"Actual"],actual);
  const contextOpen="open JointChargeSupport\nopen Terminal22Selected16CodeOneThirdThrough27\n\n";
  const conjunction="    (rows.getD (b+36) []).take 10∈Terminal22Selected16CodeOneThirdThrough45.live36 ∧\n"+
    "      (rows.getD (b+45) []).take 7∈retained45 ∧\n"+
    "      (rows.getD (b+53) []).take 5="+lateStem+".live53";
  let context=contextOpen+
    "theorem caps_residual45_cover\n"+fullParams+"\n"+
    "    (hentry : (rows.getD (b+45) []).take 7∈\n"+
    "      Terminal22Selected16CodeOneThirdPhase45Residual.residualAt45) :\n"+
    "    (rows.getD (b+45) []).take 7∈retained45 ∧\n"+
    "      (rows.getD (b+53) []).take 5="+lateStem+".live53 := by\n"+
    "  have old := "+oldStem+".caps_residual45_cover width rows hc b hb hw15 h27 h36 hentry\n"+
    "  exact ⟨caps_live45_refined width rows hc b hb hw15 h27 h36 old.1,\n"+
    "    "+lateStem+".caps_phase53_unique width rows hc b hb (by omega) old.2⟩\n\n"+
    "theorem caps_full45_cover\n"+fullParams+"\n"+
    "    (hentry : (rows.getD (b+45) []).take 7∈Terminal22Selected16CodeOneThirdThrough45.fullAt45) :\n"+
    "    (rows.getD (b+45) []).take 7∈retained45 ∧\n"+
    "      (rows.getD (b+53) []).take 5="+lateStem+".live53 := by\n"+
    "  have old := "+oldStem+".caps_full45_cover width rows hc b hb hw15 h27 h36 hentry\n"+
    "  exact ⟨caps_live45_refined width rows hc b hb hw15 h27 h36 old.1,\n"+
    "    "+lateStem+".caps_phase53_unique width rows hc b hb (by omega) old.2⟩\n\n"+
    "theorem caps_head27_cover\n"+basicParams+" (hw15 : 15≤width)\n"+
    "    (hhead : (rows.getD (b+27) []).take 12=head27) :\n"+conjunction+" := by\n"+
    "  have h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2] := by\n"+
    "    have hh := congrArg (fun q : List Nat => q.take 7) hhead\n"+
    "    simpa only [List.take_take,Nat.min_eq_left (by decide : 7≤12)] using hh\n"+
    "  have h36 := Terminal22Selected16CodeOneThirdThrough36.caps_head27_fifth36\n"+
    "    width rows hc b hb (by omega) hhead\n"+
    "  have old := "+oldStem+".caps_head27_cover width rows hc b hb hw15 hhead\n"+
    "  exact ⟨old.1,caps_live45_refined width rows hc b hb hw15 h27 h36 old.2.1,\n"+
    "    "+lateStem+".caps_phase53_unique width rows hc b hb (by omega) old.2.2⟩\n\n";
  const code="    (hcode : 1=\n      highCarry (b+22) (rows.getD (b+22) []) 12+\n"+
    "        2*highCarry (b+23) (rows.getD (b+23) []) 12+\n"+
    "        4*highCarry (b+24) (rows.getD (b+24) []) 12)\n";
  context+="theorem caps_pending_third_one_cover\n"+basicParams+" (hw15 : 15≤width)\n"+code+
    "    (hmem : (rows.getD (b+22) []).take 15∈\n"+
    "      PrefixTreeMembership.members (Terminal22Selected16InitialFresh.pendingThirdTree 1)) :\n"+conjunction+" := by\n"+
    "  have hh := caps_pending_third_one_head27 width rows hc b hb hw15 hcode hmem\n"+
    "  exact caps_head27_cover width rows hc b hb hw15 hh\n\n"+
    "/-- The existing Fresh alternative is retained without a new exclusion claim. -/\n"+
    "theorem caps_gate_filtered_code_one_cover\n"+basicParams+" (hw15 : 15≤width)\n"+code+
    "    (hcover : Terminal22Selected16InitialGateFiltered.GateFilteredCover rows b 1) :\n"+
    "    (rows.getD (b+22) []).take 15∈\n"+
    "      PrefixTreeMembership.members (Terminal22Selected16Fresh.forcedTree 22 1) ∨\n"+
    "      ((rows.getD (b+36) []).take 10∈Terminal22Selected16CodeOneThirdThrough45.live36 ∧\n"+
    "        (rows.getD (b+45) []).take 7∈retained45 ∧\n"+
    "        (rows.getD (b+53) []).take 5="+lateStem+".live53) := by\n"+
    "  rcases caps_gate_filtered_code_one_head27 width rows hc b hb hw15 hcode hcover with hFresh | hh\n"+
    "  · exact Or.inl hFresh\n  · exact Or.inr (caps_head27_cover width rows hc b hb hw15 hh)\n\n"+
    ["caps_residual45_cover","caps_full45_cover","caps_head27_cover","caps_pending_third_one_cover","caps_gate_filtered_code_one_cover"].map(n=>"#print axioms "+n).join("\n")+"\n";
  add(earlyStem,en,"Context",[em+"Actual",om+"Context"],context);
  need(files.length===47,"EXACT_SOURCE_COUNT");
  need(files.every(f=>!f.text.includes("native_decide")&&!/\bsorry\b/.test(f.text)),"NO_ADMISSIONS");
  return {files,layers:{late:lateLayers,early:earlyLayers},partitions,joins,obligations,
    live53:[12,14,12,6,9],retained45:retained.map(id=>({root:id,prefix:prior.root_summaries[id].prefix})),
    prior_dead_reused:projection.prior87_old_dead,
    source_status:"NOT_INVOKED",
    qualification:"Literal serialization and stored context/edge binding only. Every finite step still proves the full physical checker and exact guard implication for both Fin2 bits; no stored outcome or absence is a Lean premise. Native verification pending."};
}