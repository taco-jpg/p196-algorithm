function buildH10MemoryRepair(old, plan) {
 const word=s=>{const xs=[...s.slice(0,-1)].map(c=>c.charCodeAt(0)-97),slot=s.charCodeAt(s.length-1)-65;return "⟨["+xs.join(", ")+ "], "+(slot===0?"none":"some "+(2*(slot-1)))+"⟩";};
 const list=ws=>"["+ws.map(word).join(", ")+"]",pad=(n,w=3)=>String(n).padStart(w,"0"),changes=[];
 function edit(label,before,after){const start=old.indexOf(before);if(start<0||old.indexOf(before,start+1)!==-1)throw Error("nonunique edit "+label);changes.push({label,start,end:start+before.length,before,after});}
 function insert(label,anchor,text){const start=old.indexOf(anchor);if(start<0||old.indexOf(anchor,start+1)!==-1)throw Error("nonunique anchor "+label);changes.push({label,start,end:start,before:"",after:text});}
 function memberCases(variable,definition,count,names,decideWrap){
  return "  apply List.all_eq_true.mpr\n  intro "+variable+" hmem\n"+
    "  simp only ["+definition+", List.mem_cons, List.not_mem_nil, or_false] at hmem\n"+
    "  rcases hmem with "+Array(count).fill("rfl").join(" | ")+"\n"+
    names.map(n=>"  · exact "+(decideWrap?"decide_eq_true "+n:n)+"\n").join("");
 }
 let h3="/- Each finite inverse row is checked separately. The aggregate uses\nproved constants instead of reducing the complete row bank at once. -/\n";
 plan.rows.forEach((r,i)=>{
  h3+="private theorem h3_inverse_row_"+pad(i,2)+" :\n    predecessors "+word(r.word)+" = ["+word(r.parent)+"] ∧\n    predecessors "+word(r.parent)+" = ["+word(r.grandparent)+"] := by\n";
  h3+=r.word==="kdnerjkhA"?"  exact ⟨alias_predecessor_list, alias_parent_predecessor_list⟩\n\n":"  decide\n\n";
 });
 plan.rows.forEach((r,i)=>{h3+="private theorem h3_grandparent_row_"+pad(i,2)+" :\n    (if ("+word(r.word)+" : Word) ∈ survivors8 then true else\n      (predecessors "+word(r.grandparent)+").all\n        (fun p => decide (V p % 11 ≠ 0))) = true := by\n  decide\n\n";});
 insert("separate H3 local certificate declarations","private theorem inverse_rows_checked :",h3);
 edit("assemble inverse row certificate",
 "private theorem inverse_rows_checked :\n    inverseRows.all (fun r =>\n      decide (predecessors r.1 = [r.2.1] ∧\n        predecessors r.2.1 = [r.2.2])) = true := by\n  decide\n",
 "private theorem inverse_rows_checked :\n    inverseRows.all (fun r =>\n      decide (predecessors r.1 = [r.2.1] ∧\n        predecessors r.2.1 = [r.2.2])) = true := by\n"+
 memberCases("r","inverseRows",plan.rows.length,plan.rows.map((_,i)=>"h3_inverse_row_"+pad(i,2)),true));
 edit("assemble rejected grandparent certificate",
 "private theorem rejected_grandparents_checked :\n    inverseRows.all (fun r =>\n      if r.1 ∈ survivors8 then true else\n        (predecessors r.2.2).all (fun w => decide (V w % 11 ≠ 0))) = true := by\n  decide\n",
 "private theorem rejected_grandparents_checked :\n    inverseRows.all (fun r =>\n      if r.1 ∈ survivors8 then true else\n        (predecessors r.2.2).all (fun w => decide (V w % 11 ≠ 0))) = true := by\n"+
 memberCases("r","inverseRows",plan.rows.length,plan.rows.map((_,i)=>"h3_grandparent_row_"+pad(i,2)),false));
 edit("preserve first named step equality",
 "    subst w2\n    have hm1 := ready_predecessor_mem w1 r.2.1 h1 he1\n",
 "    have hm1 := ready_predecessor_mem w1 r.2.1 h1 (he1.trans hw2)\n");
 edit("preserve second named step equality",
 "    subst w1\n    have hm0 := ready_predecessor_mem w0 r.2.2 h0 he0\n",
 "    have hm0 := ready_predecessor_mem w0 r.2.2 h0 (he0.trans hw1)\n");
 let h10=String.raw`/- Each finite certificate reduces only one predecessor layer.
The depth-ten conclusion is assembled from opaque proved rows. -/
private theorem h10_false_from_parent_cover
    (n : Nat) (w : Word) (ps : List Word)
    (hcover : (predecessors w).all
      (fun p => decide (V p % 11 = 0 → p ∈ ps)) = true)
    (hchildren : ∀ p, p ∈ ps → historyCheck n p = false) :
    historyCheck (n + 1) w = false := by
  cases h : historyCheck (n + 1) w with
  | false => rfl
  | true =>
    change (validPredecessors w).any (fun p => historyCheck n p) = true at h
    obtain ⟨p, hp, hc⟩ := List.any_eq_true.mp h
    have hv := (valid_predecessors_exact p w).mp hp
    have hm : p ∈ predecessors w := (List.mem_filter.mp hp).1
    have himp : V p % 11 = 0 → p ∈ ps :=
      of_decide_eq_true (List.all_eq_true.mp hcover p hm)
    have hf : historyCheck n p = false := hchildren p (himp hv.1.2)
    have hbad : false = true := hf.symm.trans hc
    cases hbad

private theorem h10_true_from_parent
    (n : Nat) (p w : Word) (hp : ModElevenReady p)
    (he : stepWord p = w) (hh : historyCheck n p = true) :
    historyCheck (n + 1) w = true := by
  change (validPredecessors w).any (fun v => historyCheck n v) = true
  exact List.any_eq_true.mpr
    ⟨p, (valid_predecessors_exact p w).mpr ⟨hp, he⟩, hh⟩

`;
 const coverIds=new Map(plan.negative_covers.map((r,i)=>[r.word,i]));
 plan.negative_covers.forEach((r,i)=>{h10+="private theorem h10_parent_cover_"+pad(i)+" :\n    (predecessors "+word(r.word)+").all\n      (fun p => decide (V p % 11 = 0 → p ∈ ("+list(r.valid_mod11_candidates)+" : List Word))) = true := by\n  decide\n\n";});
 const ids=new Map(plan.negative_nodes.map((r,i)=>[r.key,i]));
 plan.negative_nodes.forEach((r,i)=>{
  h10+="private theorem h10_negative_"+pad(i)+" :\n    historyCheck "+r.depth+" "+word(r.word)+" = false := by\n"+
   "  apply h10_false_from_parent_cover "+(r.depth-1)+" "+word(r.word)+"\n    "+list(r.parents)+" h10_parent_cover_"+pad(coverIds.get(r.word))+"\n  intro p hp\n";
  if(!r.parents.length)h10+="  simp only [List.not_mem_nil] at hp\n\n";
  else {h10+="  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp\n  rcases hp with "+r.parents.map(()=>"rfl").join(" | ")+"\n";
    r.parents.forEach(p=>{const j=ids.get((r.depth-1)+"/"+p);if(j===undefined||j>=i)throw Error("non-topological child");h10+="  · exact h10_negative_"+pad(j)+"\n";});h10+="\n";}
 });
 h10+="private theorem h10_positive_00 :\n    historyCheck 0 "+word(plan.positive_path[0])+" = true := by\n  decide\n\n";
 for(let i=0;i<10;i++){
  const p=word(plan.positive_path[i]),w=word(plan.positive_path[i+1]);
  h10+="private theorem h10_positive_edge_"+pad(i,2)+" :\n    ModElevenReady "+p+" ∧ stepWord "+p+" = "+w+" := by\n  decide\n\n";
  h10+="private theorem h10_positive_"+pad(i+1,2)+" :\n    historyCheck "+(i+1)+" "+w+" = true :=\n  h10_true_from_parent "+i+" "+p+" "+w+"\n    h10_positive_edge_"+pad(i,2)+".1 h10_positive_edge_"+pad(i,2)+".2 h10_positive_"+pad(i,2)+"\n\n";
 }
 const survivorNames=[];
 plan.truth.forEach((r,i)=>{
  const name="h10_survivor_value_"+pad(i,2);survivorNames.push(name);
  h10+="private theorem "+name+" :\n    historyCheck 10 "+word(r.word)+" = decide (("+word(r.word)+" : Word) = actualTarget) := by\n";
  h10+=r.result?"  rw [h10_positive_10]\n":"  rw [h10_negative_"+pad(ids.get("10/"+r.word))+"]\n";
  h10+="  rfl\n\n";
 });
 insert("finite DAG certificates instead of recursive history evaluation",
 "/-- The saved H3 classification reduces this check to its eight exact\nsurvivors.",h10);
 edit("assemble depth ten survivor certificate",
 "private theorem survivor_ten_checked :\n    survivors8.all (fun w =>\n      decide (historyCheck 10 w = decide (w = actualTarget))) = true := by\n  decide\n",
 "private theorem survivor_ten_checked :\n    survivors8.all (fun w =>\n      decide (historyCheck 10 w = decide (w = actualTarget))) = true := by\n"+
 memberCases("w","survivors8",8,survivorNames,true));
 let startup="/- Startup computations are separate bounded kernel checks. -/\n";
 for(let i=0;i<15;i++)startup+="private theorem h10_startup_row_"+pad(i,2)+" :\n    foldPrefix (iterPairs seed196Columns 3 "+i+").1\n      (iterPairs seed196Columns 3 "+i+").2 ∈ startupFifteen := by\n  decide\n\n";
 insert("separate startup checks","private theorem startup_fifteen_checked :",startup);
 const alts=Array.from({length:15},(_,i)=>"i.val = "+i).join(" ∨ ");
 let st="  intro i\n  have hi : "+alts+" := by omega\n  rcases hi with "+Array(15).fill("hi").join(" | ")+"\n";
 for(let i=0;i<15;i++)st+="  · simpa only [hi] using h10_startup_row_"+pad(i,2)+"\n";
 edit("assemble startup certificate",
 "private theorem startup_fifteen_checked :\n    ∀ i : Fin 15,\n      foldPrefix (iterPairs seed196Columns 3 i.val).1\n        (iterPairs seed196Columns 3 i.val).2 ∈ startupFifteen := by\n  decide\n",
 "private theorem startup_fifteen_checked :\n    ∀ i : Fin 15,\n      foldPrefix (iterPairs seed196Columns 3 i.val).1\n        (iterPairs seed196Columns 3 i.val).2 ∈ startupFifteen := by\n"+st);
 changes.sort((a,b)=>a.start-b.start||a.end-b.end);
 let result="",last=0;
 for(const [i,e]of changes.entries()){if(e.start<last)throw Error("overlapping spans");e.index=i+1;result+=old.slice(last,e.start)+e.after;last=e.end;}
 result+=old.slice(last);
 let back=result;
 for(let i=changes.length-1;i>=0;i--){const e=changes[i],at=e.start+changes.slice(0,i).reduce((s,z)=>s+z.after.length-z.before.length,0);if(back.slice(at,at+e.after.length)!==e.after)throw Error("inverse span");back=back.slice(0,at)+e.before+back.slice(at+e.after.length);}
 if(back!==old)throw Error("inverse reconstruction");
 return{source:result,spans:changes,counts:{row_certificates:78,parent_covers:coverIds.size,negative_depth_nodes:ids.size,positive_steps:10,positive_base:1,survivor_values:8,startup_rows:15,generic_helpers:2},max_single_raw_parent_count:Math.max(...plan.negative_covers.map(r=>r.full_parent_count))};
}