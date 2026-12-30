import P196.Boundaries.Seam76.ResetEntryLimits.PhaseTwelveTailTen

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction

set_option Elab.async false

/-! This extends the previously frozen reset037 construction to an actual
source parameter s<=9 and its actual low-carry bound. Its old zero case and the later normalization identities
are attributed to ResetSevenSuffix. The new range addresses backward source
compatibility; no predecessor is assumed or asserted. -/

private theorem digits_pair_bound (L H : List Nat)
    (hl : ∀ x ∈ L, x < 10) (hh : ∀ x ∈ H, x < 10) :
    ∀ x ∈ List.zipWith (· + ·) L H, x ≤ 18 := by
  intro x hx
  rw [← List.map_uncurry_zip_eq_zipWith] at hx
  obtain ⟨⟨a,b⟩,hab,hx⟩ := List.mem_map.mp hx
  obtain ⟨ha,hb⟩ := List.of_mem_zip hab
  have ha' := hl a ha
  have hb' := hh b hb
  change a+b=x at hx
  omega

/-- The three-coefficient reset makes the phase10 suffix [r,1,13], with
r in3..4. Every carry used below is the exit of its displayed actual word. -/
theorem reset_s37_phase10_suffix (s : Nat) (hs : s ≤ 9) (A : List Nat) (hA : ∀ x ∈ A, x ≤ 18)
    (hreset : s+(norm 10 A 1).2 ≤ 9) :
    ∃ D r, (∀ x ∈ D, x ≤ 18) ∧ 3 ≤ r ∧ r ≤ 4 ∧
      oddNineOut (tailTenOut (tailOutCore 16 7 (A ++ [s,3,7]))) =
        D ++ [r,1,13] := by
  let c := (norm 10 A 1).2
  let e := (norm 10 A.reverse 0).2
  have hc : c ≤ 1 := norm_carry_le_one 10 (by decide) A 1 hA (by decide)
  have he : e ≤ 1 := norm_carry_le_one 10 (by decide) A.reverse 0
    (fun x hx => hA x (List.mem_reverse.mp hx)) (by decide)
  have hsreset : s+c ≤ 9 := hreset
  have cd : (s+c)/10=0 := by omega
  have cm : (s+c)%10=s+c := by omega
  have sd : s/10=0 := by omega
  have sm : s%10=s := by omega
  have hlowA : norm 10 (A ++ [s,3,7]) 1 =
      ((norm 10 A 1).1 ++ [s+c,3,7],0) := by
    rw [norm_append]
    change ((norm 10 A 1).1 ++ (norm 10 [s,3,7] c).1,
      (norm 10 [s,3,7] c).2)=_
    simp [norm,cd,cm]
  have hhighA : norm 10 (A ++ [s,3,7]).reverse 0 =
      ([7,3,s] ++ (norm 10 A.reverse 0).1,e) := by
    simp [List.reverse_append,norm_append,norm,e,sd,sm]
  let R := List.zipWith (· + ·) (norm 10 A 1).1 (norm 10 A.reverse 0).1.reverse
  let B := (12+e) :: (R ++ [2*s+c])
  have hcore : tailOutCore 16 7 (A ++ [s,3,7]) = B ++ [6,14,14] := by
    unfold tailOutCore
    rw [hlowA,hhighA]
    have hl : (norm 10 A 1).1.length = (norm 10 A.reverse 0).1.reverse.length := by
      simp [norm_length]
    have hm : (16+e)%10=6+e := by omega
    simp only [Prod.fst,Prod.snd,hm,List.reverse_append,List.reverse_cons,
      List.reverse_nil,List.cons_append,List.nil_append,List.append_assoc,Nat.add_zero]
    rw [List.zipWith_cons_cons,List.zipWith_append hl]
    change (6+(6+e)) :: (R ++ [s+c+s,6,14,14]) = B ++ [6,14,14]
    rw [show 6+(6+e)=12+e by omega, show s+c+s=2*s+c by omega]
    simp [B]
  have hRb : ∀ x ∈ R, x ≤ 18 := digits_pair_bound _ _
    (norm_digit_lt 10 (by decide) A 1)
    (fun x hx => norm_digit_lt 10 (by decide) A.reverse 0 x (List.mem_reverse.mp hx))
  have hB : ∀ x ∈ B, x ≤ 18 := by
    intro x hx
    simp only [B,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | hx | rfl
    · omega
    · exact hRb x hx
    · omega
  let b := (norm 10 B 1).2
  let f := (norm 10 B.reverse 0).2
  have hb : b ≤ 1 := norm_carry_le_one 10 (by decide) B 1 hB (by decide)
  have hf : f ≤ 1 := norm_carry_le_one 10 (by decide) B.reverse 0
    (fun x hx => hB x (List.mem_reverse.mp hx)) (by decide)
  have hlowB : norm 10 (B ++ [6,14,14]) 1 =
      ((norm 10 B 1).1 ++ [6+b,4,5],1) := by
    have hd : (6+b)/10=0 := by omega
    have hm : (6+b)%10=6+b := by omega
    rw [norm_append]
    change ((norm 10 B 1).1 ++ (norm 10 [6,14,14] b).1,
      (norm 10 [6,14,14] b).2)=_
    simp [norm,hd,hm]
  have hhighB : norm 10 (B ++ [6,14,14]).reverse 1 =
      ([5,5,7] ++ (norm 10 B.reverse 0).1,f) := by
    simp [List.reverse_append,norm_append,norm,f]
  let L := (norm 10 B 1).1 ++ [6+b]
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
  have hE : ∀ x ∈ E, x ≤ 18 := digits_pair_bound L H hld hhd
  have hmiddle : tailTenOut (B ++ [6,14,14]) = E ++ [11,10,6] := by
    unfold tailTenOut
    rw [hlowB,hhighB]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [4,5,1]) (l₂' := [7,5,5]) hlen
    simpa [L,H,E,List.reverse_append,List.append_assoc] using hz
  let d := (norm 10 E 1).2
  have hd : d ≤ 1 := norm_carry_le_one 10 (by decide) E 1 hE (by decide)
  have hlowE : norm 10 (E ++ [11,10,6]) 1 =
      ((norm 10 E 1).1 ++ [1+d,1,7],0) := by
    have hd0 : (11+d)/10=1 := by omega
    have hm : (11+d)%10=1+d := by omega
    rw [norm_append]
    change ((norm 10 E 1).1 ++ (norm 10 [11,10,6] d).1,
      (norm 10 [11,10,6] d).2)=_
    simp [norm,hd0,hm]
  have hhighE : (norm 10 (E ++ [11,10,6]).reverse 0).1.reverse =
      (norm 10 E.reverse 1).1.reverse ++ [2,0,6] := by
    simp [List.reverse_append,norm_append,norm]
  let D := List.zipWith (· + ·) (norm 10 E 1).1 (norm 10 E.reverse 1).1.reverse
  have hD : ∀ x ∈ D, x ≤ 18 := digits_pair_bound _ _
    (norm_digit_lt 10 (by decide) E 1)
    (fun x hx => norm_digit_lt 10 (by decide) E.reverse 1 x (List.mem_reverse.mp hx))
  refine ⟨D,3+d,hD,by omega,by omega,?_⟩
  rw [hcore,hmiddle]
  unfold oddNineOut
  rw [hlowE,hhighE]
  simp only [Prod.fst]
  rw [List.zipWith_append (by simp [norm_length])]
  change D ++ [1+d+2,1,13]=D ++ [3+d,1,13]
  rw [show 1+d+2=3+d by omega]

#print axioms reset_s37_phase10_suffix

end N76FlexibleCaps
