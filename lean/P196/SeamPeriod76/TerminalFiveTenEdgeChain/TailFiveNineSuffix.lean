import P196.SeamPeriod76.TerminalFiveTenEdgeChain.TailFivePhaseThirteen

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction

set_option Elab.async false

/-! A new source ending [3,9,10,4] refines the terminal5 construction.
The complete-word normalization follows the earlier suffix proofs, while the
new retained block [0,1,1,4] prepares the actual phase14 right boundary. -/

private theorem digits_pair_bound (L H : List Nat)
    (hl : ∀ x ∈ L, x<10) (hh : ∀ x ∈ H, x<10) :
    ∀ x ∈ List.zipWith (· + ·) L H, x≤18 := by
  intro x hx
  rw [← List.map_uncurry_zip_eq_zipWith] at hx
  obtain ⟨⟨a,b⟩,hab,hx⟩ := List.mem_map.mp hx
  obtain ⟨ha,hb⟩ := List.of_mem_zip hab
  have ha' := hl a ha
  have hb' := hh b hb
  change a+b=x at hx
  omega

theorem mid39104_phase10_suffix (A : List Nat) (hA : ∀ x ∈ A, x≤18) :
    ∃ D, (∀ x ∈ D, x≤18) ∧
      oddNineOut (tailTenOut (tailOutCore 16 5 (A ++ [3,9,10,4])))=
        D ++ [0,1,1,4] := by
  let a := (norm 10 A 1).2
  let e := (norm 10 A.reverse 0).2
  have ha : a≤1 := norm_carry_le_one 10 (by decide) A 1 hA (by decide)
  have he : e≤1 := norm_carry_le_one 10 (by decide) A.reverse 0
    (fun x hx => hA x (List.mem_reverse.mp hx)) (by decide)
  have hlowA : norm 10 (A ++ [3,9,10,4]) 1=
      ((norm 10 A 1).1 ++ [3+a,9,0,5],0) := by
    have ad : (3+a)/10=0 := by omega
    have am : (3+a)%10=3+a := by omega
    rw [norm_append]
    change ((norm 10 A 1).1 ++ (norm 10 [3,9,10,4] a).1,
      (norm 10 [3,9,10,4] a).2)=_
    simp [norm,ad,am]
  have hhighA : norm 10 (A ++ [3,9,10,4]).reverse 0=
      ([4,0,0,4] ++ (norm 10 A.reverse 0).1,e) := by
    simp [List.reverse_append,norm_append,norm,e]
  let R := List.zipWith (· + ·) (norm 10 A 1).1 (norm 10 A.reverse 0).1.reverse
  let B := (12+e) :: R
  have hcore : tailOutCore 16 5 (A ++ [3,9,10,4])=B ++ [7+a,9,0,9,10] := by
    unfold tailOutCore
    rw [hlowA,hhighA]
    have hl : (norm 10 A 1).1.length=(norm 10 A.reverse 0).1.reverse.length := by
      simp [norm_length]
    have hm : (16+e)%10=6+e := by omega
    simp only [Prod.fst,Prod.snd,hm,List.reverse_append,List.reverse_cons,
      List.reverse_nil,List.cons_append,List.nil_append,List.append_assoc,Nat.add_zero]
    rw [List.zipWith_cons_cons,List.zipWith_append hl]
    change (6+(6+e)) :: (R ++ [3+a+4,9,0,9,10])=B ++ [7+a,9,0,9,10]
    rw [show 6+(6+e)=12+e by omega,show 3+a+4=7+a by omega]
    rfl
  have hR : ∀ x ∈ R, x≤18 := digits_pair_bound _ _
    (norm_digit_lt 10 (by decide) A 1)
    (fun x hx => norm_digit_lt 10 (by decide) A.reverse 0 x (List.mem_reverse.mp hx))
  have hB : ∀ x ∈ B, x≤18 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact hR x hx
  let b := (norm 10 B 1).2
  let f := (norm 10 B.reverse 0).2
  have hb : b≤1 := norm_carry_le_one 10 (by decide) B 1 hB (by decide)
  have hf : f≤1 := norm_carry_le_one 10 (by decide) B.reverse 0
    (fun x hx => hB x (List.mem_reverse.mp hx)) (by decide)
  have hlowB : norm 10 (B ++ [7+a,9,0,9,10]) 1=
      ((norm 10 B 1).1 ++ [7+a+b,9,0,9,0],1) := by
    have bd : (7+a+b)/10=0 := by omega
    have bm : (7+a+b)%10=7+a+b := by omega
    rw [norm_append]
    change ((norm 10 B 1).1 ++ (norm 10 [7+a,9,0,9,10] b).1,
      (norm 10 [7+a,9,0,9,10] b).2)=_
    simp [norm,bd,bm]
  have hhighB : norm 10 (B ++ [7+a,9,0,9,10]).reverse 1=
      ([1,0,1,9,7+a] ++ (norm 10 B.reverse 0).1,f) := by
    have ad : (7+a)/10=0 := by omega
    have am : (7+a)%10=7+a := by omega
    simp [List.reverse_append,norm_append,norm,ad,am,f]
  let L := (norm 10 B 1).1 ++ [7+a+b]
  let H := (7+f) :: (norm 10 B.reverse 0).1.reverse
  let E := List.zipWith (· + ·) L H
  have hlen : L.length=H.length := by simp [L,H,norm_length]
  have hld : ∀ x ∈ L, x<10 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact norm_digit_lt 10 (by decide) B 1 x hx
    · have := List.mem_singleton.mp hx
      omega
  have hhd : ∀ x ∈ H, x<10 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact norm_digit_lt 10 (by decide) B.reverse 0 x (List.mem_reverse.mp hx)
  have hE : ∀ x ∈ E, x≤18 := digits_pair_bound L H hld hhd
  have hmiddle : tailTenOut (B ++ [7+a,9,0,9,10])=E ++ [16+a,9,10,0,2] := by
    unfold tailTenOut
    rw [hlowB,hhighB]
    have hz := List.zipWith_append (f := fun u v : Nat => u+v)
      (l₁' := [9,0,9,0,1]) (l₂' := [7+a,9,1,0,1]) hlen
    simp only [List.zipWith_cons_cons,List.zipWith_nil_left] at hz
    rw [show 9+(7+a)=16+a by omega] at hz
    simpa [L,H,E,List.reverse_append,List.append_assoc] using hz
  let c := (norm 10 E 1).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) E 1 hE (by decide)
  have hlowE : norm 10 (E ++ [16+a,9,10,0,2]) 1=
      ((norm 10 E 1).1 ++ [6+a+c,0,1,1,2],0) := by
    have ad : (16+a+c)/10=1 := by omega
    have am : (16+a+c)%10=6+a+c := by omega
    rw [norm_append]
    change ((norm 10 E 1).1 ++ (norm 10 [16+a,9,10,0,2] c).1,
      (norm 10 [16+a,9,10,0,2] c).2)=_
    simp [norm,ad,am]
  have hhighE : (norm 10 (E ++ [16+a,9,10,0,2]).reverse 0).1.reverse=
      (norm 10 E.reverse 1).1.reverse ++ [7+a,0,0,0,2] := by
    have ad : (16+a+1)/10=1 := by omega
    have am : (16+a+1)%10=7+a := by omega
    simp [List.reverse_append,norm_append,norm,ad,am]
  let F := List.zipWith (· + ·) (norm 10 E 1).1 (norm 10 E.reverse 1).1.reverse
  let D := F ++ [13+2*a+c]
  have hF : ∀ x ∈ F, x≤18 := digits_pair_bound _ _
    (norm_digit_lt 10 (by decide) E 1)
    (fun x hx => norm_digit_lt 10 (by decide) E.reverse 1 x (List.mem_reverse.mp hx))
  have hD : ∀ x ∈ D, x≤18 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hF x hx
    · have := List.mem_singleton.mp hx
      omega
  refine ⟨D,hD,?_⟩
  rw [hcore,hmiddle]
  unfold oddNineOut
  rw [hlowE,hhighE]
  simp only [Prod.fst]
  rw [List.zipWith_append (by simp [norm_length])]
  change F ++ [6+a+c+(7+a),0,1,1,4]=D ++ [0,1,1,4]
  rw [show 6+a+c+(7+a)=13+2*a+c by omega]
  simp [D]

#print axioms mid39104_phase10_suffix

end N76FlexibleCaps
