export const numericSource = function(s,a){
 const nums=Array.from({length:19},(_,i)=>i).join(",");
 let out=`import P196.PeriodicCapReturn.LeftFiveEval\n\nnamespace PeriodicCapReturn.LeftFiveCheck\nset_option Elab.async false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 4000000\n\n/-- A kernel slice has19 roots; explicit intermediate rows preserve the original block. -/\nprivate def row (s a b c : Nat) : Bool :=\n  (List.range 19).all (fun d=>Eval.eagerRejectNine s a b c d)\n\nprivate theorem block_of_rows (s a b : Nat)\n    (h : ∀ c∈List.range 19, row s a b c=true) : block s a b=true := by\n  simpa only [block,row,List.all_eq_true,Eval.eagerRejectNine_eq] using h\n\nprivate theorem certificate_of_blocks (s a : Nat)\n    (h : ∀ b∈List.range 19, block s a b=true) : certificate s a=true := by\n  simpa only [certificate,List.all_eq_true] using h\n\n`;
 for(let b=0;b<19;b++){
  for(let c=0;c<19;c++)out+=`private theorem r${b}_${c} : row ${s} ${a} ${b} ${c}=true := by decide +kernel\n`;
  out+=`\nprivate theorem b${b} : block ${s} ${a} ${b}=true := by\n  apply block_of_rows ${s} ${a} ${b}\n  intro c hc\n  have hr : List.range 19=[${nums}] := rfl\n  simp only [hr,List.mem_cons,List.not_mem_nil,or_false] at hc\n  rcases hc with ${Array(19).fill("rfl").join("|")}\n`;
  for(let c=0;c<19;c++)out+=`  · exact r${b}_${c}\n`;
  out+=`\n#check b${b}\n\n`;
 }
 out+=`theorem checked_s${s}_h${a} : certificate ${s} ${a}=true := by\n  apply certificate_of_blocks ${s} ${a}\n  intro b hb\n  have hr : List.range 19=[${nums}] := rfl\n  simp only [hr,List.mem_cons,List.not_mem_nil,or_false] at hb\n  rcases hb with ${Array(19).fill("rfl").join("|")}\n`;
 for(let b=0;b<19;b++)out+=`  · exact b${b}\n`;
 out+=`\n#print axioms checked_s${s}_h${a}\nend PeriodicCapReturn.LeftFiveCheck\n`;
 return out;
};
