function recoverLabeledSource(data,old){
 const labels=[6,7,8,9,11];const seq=q=>"["+q.join(",")+"]";
 function tree(q){if(!q.length)return".empty";const n=Math.floor(q.length/2);return"(.node "+tree(q.slice(0,n))+" "+seq(q[n])+" "+tree(q.slice(n+1))+")";}
 const name="Terminal37N12FifteenTerminalProfile";
 let t="import P196.W20ScalarT240.Terminal20TwelvePhase36FifteenForced\nimport P196.W20ScalarT240.PrefixTreeMembership\n\nnamespace W20ScalarT240."+name+"\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 100000\n\n";
 t+="def label (d : Fin 5) : Nat := [6,7,8,9,11].getD d.val 0\n\n";
 for(let s=37;s<=45;s++){t+=`def tree${s} (d : Fin 5) : PrefixTree :=\n  match d.val with\n`;labels.forEach((d,i)=>{const qs=data.records.find(r=>r.D===d&&r.phase===s).states.map(q=>q.slice()).sort((a,b)=>{for(let j=0;j<a.length;j++)if(a[j]!==b[j])return a[j]-b[j];return 0;});t+=`  | ${i} => `+tree(qs)+"\n";});t+=`  | _ => .empty\ndef at${s} (d : Fin 5) : List (List Nat) := members (tree${s} d)\n\n`;}
 t+="theorem seedCover : ∀ d : Fin 5, contains [12,11,4,7,12,label d] (tree37 d)=true := by\n  decide +kernel\n\n";
 t+="theorem offsetCover : ∀ T : Fin 19, T.val∈[0,1,2,3,5] → ∃ d : Fin 5, label d=T.val+6 := by\n  decide +kernel\n\n";
 for(let s=37;s<45;s++)t+=`theorem step${s} : ∀ d : Fin 5, treeStepClaim ${s} (at${s} d) (tree${s+1} d) (fun _ => true) := by\n  decide +kernel\n\n`;
 t+=`theorem finalProfile : ∀ d : Fin 5,
    (at45 d).all (fun q => decide (q∈Terminal53.terminalDomain 45 →
      (label d=6 ∧ q∈[[4,5,10,9],[4,5,12,14]]) ∨
      (label d=11 ∧ q=[4,5,10,9])))=true := by
  decide +kernel

theorem caps_phase37_labeled_terminal_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw6 : 6≤width)
    (d : Fin 5)
    (h37 : (rows.getD (b+37) []).take 6=[12,11,4,7,12,label d]) :
    (label d=6 ∧ (rows.getD (b+45) []).take 4∈[[4,5,10,9],[4,5,12,14]]) ∨
    (label d=11 ∧ (rows.getD (b+45) []).take 4=[4,5,10,9]) := by
  have reach37 : (rows.getD (b+37) []).take 6∈at37 d := by
    rw [h37]
    exact contains_mem _ _ (seedCover d)
`;
 for(let s=37;s<45;s++){const k=s<=40?6:5,r=k-(s%4===0?1:0);t+=`  have reach${s+1} : (rows.getD (b+${s+1}) []).take ${r}∈at${s+1} d := by\n    exact caps_tree_forward_mem width rows hc b hb ${s} (by decide)\n      ${k} (by decide) (by omega) (at${s} d) (tree${s+1} d) (fun _ => true)\n      reach${s} (by rfl) (step${s} d)\n`;}
 t+=`  have profile := of_decide_eq_true (List.all_eq_true.mp (finalProfile d) _ reach45)
  have terminal := Terminal53Caps.caps_offset_terminal_profile width rows hc b hb
    45 (by decide) (by decide)
  exact profile terminal

`;
 const start=old.indexOf("theorem caps_phase20_low_twelve_phase36_fifteen_forced"),end=old.indexOf(" :\n    (rows.getD (b+36) []).getD 5 0=15 ∧",start);
 if(start<0||end<0)throw Error("header");
 t+=old.slice(start,end).replace("caps_phase20_low_twelve_phase36_fifteen_forced","caps_phase20_low_twelve_phase45_correlated_profile")+` :
    ((rows.getD (b+36) []).getD 6 0=0 ∧
      (rows.getD (b+45) []).take 4∈[[4,5,10,9],[4,5,12,14]]) ∨
    ((rows.getD (b+36) []).getD 6 0=5 ∧
      (rows.getD (b+45) []).take 4=[4,5,10,9]) := by
  have prior := Terminal20TwelvePhase36FifteenForced.caps_phase20_low_twelve_phase36_fifteen_forced
    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21 h27 h36
  rcases prior with ⟨_,_,_,_,_,_,hT,h37⟩
  let T := (rows.getD (b+36) []).getD 6 0
  change T∈[0,1,2,3,5] at hT
  have tb : T<19 := by
    have hh := hT
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
    omega
  obtain ⟨d,hd⟩ := offsetCover ⟨T,tb⟩ hT
  change label d=T+6 at hd
  have p37 : (rows.getD (b+37) []).take 6=[12,11,4,7,12,label d] := by
    rw [hd]
    exact h37
  have result := caps_phase37_labeled_terminal_profile width rows hc b hb (by omega) d p37
  rw [hd] at result
  rcases result with ⟨ht,h45⟩ | ⟨ht,h45⟩
  · exact Or.inl ⟨by change T=0; omega,h45⟩
  · exact Or.inr ⟨by change T=5; omega,h45⟩

`;
 for(const x of["seedCover","offsetCover",...Array.from({length:8},(_,i)=>"step"+(37+i)),"finalProfile","caps_phase37_labeled_terminal_profile","caps_phase20_low_twelve_phase45_correlated_profile"])t+="#print axioms "+x+"\n";
 return t+"end W20ScalarT240."+name+"\n";
}
