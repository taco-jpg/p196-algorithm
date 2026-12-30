import P196.SeamPeriod76.TerminalFiveTenEdgeChain.TailFiveRepairAssembly

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction

set_option Elab.async false

/-! This strengthens the already verified TailFiveTenFourSuffix result
by exposing its actual carry dependence. The normalization proof is reused with
attribution; the new information is the equality r=2*norm(A,1).exit+d, d<=1,
which allows the following physical phase13 continuation under an actual port. -/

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

theorem mid104_phase10_carry_suffix (A : List Nat) (hA : ∀ x ∈ A, x≤18) :
    ∃ D d, (∀ x ∈ D, x≤18) ∧ d≤1 ∧
      oddNineOut (tailTenOut (tailOutCore 16 5 (A ++ [10,4])))=
        D ++ [2*(norm 10 A 1).2+d,1,4] := by
  let c := (norm 10 A 1).2
  let e := (norm 10 A.reverse 1).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) A 1 hA (by decide)
  have he : e≤1 := norm_carry_le_one 10 (by decide) A.reverse 1
    (fun x hx => hA x (List.mem_reverse.mp hx)) (by decide)
  have hlowA : norm 10 (A ++ [10,4]) 1=((norm 10 A 1).1 ++ [c,5],0) := by
    have cd : (10+c)/10=1 := by omega
    have cm : (10+c)%10=c := by omega
    rw [norm_append]
    change ((norm 10 A 1).1 ++ (norm 10 [10,4] c).1,(norm 10 [10,4] c).2)=_
    simp [norm,cd,cm]
  have hhighA : norm 10 (A ++ [10,4]).reverse 0=
      ([4,0] ++ (norm 10 A.reverse 1).1,e) := by
    simp [List.reverse_append,norm_append,norm,e]
  let R := List.zipWith (· + ·) (norm 10 A 1).1 (norm 10 A.reverse 1).1.reverse
  let B := (12+e) :: R
  have hcore : tailOutCore 16 5 (A ++ [10,4])=B ++ [c,9,10] := by
    unfold tailOutCore
    rw [hlowA,hhighA]
    have hl : (norm 10 A 1).1.length=(norm 10 A.reverse 1).1.reverse.length := by
      simp [norm_length]
    have hm : (16+e)%10=6+e := by omega
    simp only [Prod.fst,Prod.snd,hm,List.reverse_append,List.reverse_cons,
      List.reverse_nil,List.cons_append,List.nil_append,List.append_assoc,Nat.add_zero]
    rw [List.zipWith_cons_cons,List.zipWith_append hl]
    change (6+(6+e)) :: (R ++ [c,9,10])=B ++ [c,9,10]
    rw [show 6+(6+e)=12+e by omega]
    rfl
  have hR : ∀ x ∈ R, x≤18 := digits_pair_bound _ _
    (norm_digit_lt 10 (by decide) A 1)
    (fun x hx => norm_digit_lt 10 (by decide) A.reverse 1 x (List.mem_reverse.mp hx))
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
  have hlowB : norm 10 (B ++ [c,9,10]) 1=
      ((norm 10 B 1).1 ++ [c+b,9,0],1) := by
    have cd : (c+b)/10=0 := by omega
    have cm : (c+b)%10=c+b := by omega
    rw [norm_append]
    change ((norm 10 B 1).1 ++ (norm 10 [c,9,10] b).1,(norm 10 [c,9,10] b).2)=_
    simp [norm,cd,cm]
  have hhighB : norm 10 (B ++ [c,9,10]).reverse 1=
      ([1,0,c+1] ++ (norm 10 B.reverse 0).1,f) := by
    have cd : (c+1)/10=0 := by omega
    have cm : (c+1)%10=c+1 := by omega
    simp [List.reverse_append,norm_append,norm,cd,cm,f]
  let L := (norm 10 B 1).1 ++ [c+b]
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
  have hmiddle : tailTenOut (B ++ [c,9,10])=E ++ [10+c,0,2] := by
    unfold tailTenOut
    rw [hlowB,hhighB]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [9,0,1]) (l₂' := [c+1,0,1]) hlen
    simp only [List.zipWith_cons_cons,List.zipWith_nil_left] at hz
    rw [show 9+(c+1)=10+c by omega] at hz
    simpa [L,H,E,List.reverse_append,List.append_assoc] using hz
  let d := (norm 10 E 1).2
  have hd : d≤1 := norm_carry_le_one 10 (by decide) E 1 hE (by decide)
  have hlowE : norm 10 (E ++ [10+c,0,2]) 1=
      ((norm 10 E 1).1 ++ [c+d,1,2],0) := by
    have cd : (10+c+d)/10=1 := by omega
    have cm : (10+c+d)%10=c+d := by omega
    rw [norm_append]
    change ((norm 10 E 1).1 ++ (norm 10 [10+c,0,2] d).1,(norm 10 [10+c,0,2] d).2)=_
    simp [norm,cd,cm]
  have hhighE : (norm 10 (E ++ [10+c,0,2]).reverse 0).1.reverse=
      (norm 10 E.reverse 1).1.reverse ++ [c,0,2] := by
    have cd : (10+c)/10=1 := by omega
    have cm : (10+c)%10=c := by omega
    simp [List.reverse_append,norm_append,norm,cd,cm]
  let D := List.zipWith (· + ·) (norm 10 E 1).1 (norm 10 E.reverse 1).1.reverse
  have hD : ∀ x ∈ D, x≤18 := digits_pair_bound _ _
    (norm_digit_lt 10 (by decide) E 1)
    (fun x hx => norm_digit_lt 10 (by decide) E.reverse 1 x (List.mem_reverse.mp hx))
  refine ⟨D,d,hD,hd,?_⟩
  rw [hcore,hmiddle]
  unfold oddNineOut
  rw [hlowE,hhighE]
  simp only [Prod.fst]
  rw [List.zipWith_append (by simp [norm_length])]
  change D ++ [c+d+c,1,4]=D ++ [2*c+d,1,4]
  rw [show c+d+c=2*c+d by omega]

#print axioms mid104_phase10_carry_suffix

end N76FlexibleCaps
