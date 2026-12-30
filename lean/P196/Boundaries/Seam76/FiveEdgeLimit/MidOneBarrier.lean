import P196.Boundaries.Seam76.FiveEdgeLimit.PhaseElevenBarrier

namespace N76FlexibleCaps
open Agent120.Neutral MovingWall N76CycleLift N76Construction
set_option Elab.async false

private theorem pair_bound (L H : List Nat)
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

private theorem core_mid1 (A : List Nat) (hA : ∀ x ∈ A, x ≤ 18) :
    ∃ B r, (∀ x ∈ B, x ≤ 18) ∧ 2 ≤ r ∧ r ≤ 3 ∧
      tailOutCore 16 5 (A ++ [1]) = B ++ [r,10] := by
  let c := (norm 10 A 1).2
  let e := (norm 10 A.reverse 0).2
  let R := List.zipWith (· + ·) (norm 10 A 1).1 (norm 10 A.reverse 0).1.reverse
  have hc : c ≤ 1 := norm_carry_le_one 10 (by decide) A 1 hA (by decide)
  have he : e ≤ 1 := norm_carry_le_one 10 (by decide) A.reverse 0
    (fun x hx => hA x (List.mem_reverse.mp hx)) (by decide)
  have hlow : norm 10 (A ++ [1]) 1 = ((norm 10 A 1).1 ++ [1+c],0) := by
    have hd : (1+c)/10=0 := by omega
    have hm : (1+c)%10=1+c := by omega
    rw [norm_append]
    change ((norm 10 A 1).1 ++ [(1+c)%10],(1+c)/10)=_
    rw [hd,hm]
  have hhigh : norm 10 (A ++ [1]).reverse 0 =
      (1 :: (norm 10 A.reverse 0).1,e) := by
    simp [List.reverse_append,norm_append,norm,e]
  have hform : tailOutCore 16 5 (A ++ [1]) = (12+e) :: (R ++ [2+c,10]) := by
    unfold tailOutCore
    rw [hlow,hhigh]
    have hl : (norm 10 A 1).1.length = (norm 10 A.reverse 0).1.reverse.length := by
      simp [norm_length]
    have hm : (16+e)%10=6+e := by omega
    simp only [Prod.fst,Prod.snd,hm,List.reverse_cons,List.cons_append,List.append_assoc]
    rw [List.zipWith_cons_cons,List.zipWith_append hl]
    change (6+(6+e)) :: (R ++ [(1+c)+1,10]) = _
    rw [show 6+(6+e)=12+e by omega,show (1+c)+1=2+c by omega]
  have hKA : ∀ x ∈ A ++ [1], x ≤ 18 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hA x hx
    · have := List.mem_singleton.mp hx
      omega
  have hb := tailOutCore_bounded 16 5 (A ++ [1]) (by decide) hKA
  refine ⟨(12+e)::R,2+c,?_,by omega,by omega,?_⟩
  · intro x hx
    apply hb x
    rw [hform]
    exact List.mem_append_left _ hx
  · simpa only [List.cons_append] using hform

private theorem tail10_pair (B : List Nat) (r : Nat)
    (hB : ∀ x ∈ B, x ≤ 18) (hr : r ≤ 8) :
    ∃ D, (∀ x ∈ D, x ≤ 18) ∧ tailTenOut (B ++ [r,10]) = D ++ [r+1,2] := by
  let d := (norm 10 B 1).2
  let e := (norm 10 B.reverse 0).2
  have hd : d ≤ 1 := norm_carry_le_one 10 (by decide) B 1 hB (by decide)
  have he : e ≤ 1 := norm_carry_le_one 10 (by decide) B.reverse 0
    (fun x hx => hB x (List.mem_reverse.mp hx)) (by decide)
  have hlow : norm 10 (B ++ [r,10]) 1 =
      ((norm 10 B 1).1 ++ [r+d,0],1) := by
    have hdiv : (r+d)/10=0 := by omega
    have hmod : (r+d)%10=r+d := by omega
    rw [norm_append]
    change ((norm 10 B 1).1 ++ (norm 10 [r,10] d).1,(norm 10 [r,10] d).2)=_
    simp [norm,hdiv,hmod]
  have hhigh : norm 10 (B ++ [r,10]).reverse 1 =
      ([1,r+1] ++ (norm 10 B.reverse 0).1,e) := by
    have hdiv : (r+1)/10=0 := by omega
    have hmod : (r+1)%10=r+1 := by omega
    simp [List.reverse_append,norm_append,norm,hdiv,hmod,e]
  let L := (norm 10 B 1).1 ++ [r+d]
  let H := (7+e) :: (norm 10 B.reverse 0).1.reverse
  let D := List.zipWith (· + ·) L H
  have hlen : L.length=H.length := by simp [L,H,norm_length]
  have hld : ∀ x ∈ L, x<10 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact norm_digit_lt 10 (by decide) B 1 x hx
    · have hx' : x=r+d := List.mem_singleton.mp hx
      omega
  have hhd : ∀ x ∈ H, x<10 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact norm_digit_lt 10 (by decide) B.reverse 0 x (List.mem_reverse.mp hx)
  refine ⟨D,pair_bound L H hld hhd,?_⟩
  unfold tailTenOut
  rw [hlow,hhigh]
  have hz := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [0,1]) (l₂' := [r+1,1]) hlen
  simpa [L,H,D,List.reverse_append,List.append_assoc,Nat.add_comm] using hz

private theorem odd9_small_pair (D : List Nat) (r : Nat)
    (hD : ∀ x ∈ D, x ≤ 18) (hr : r ≤ 8) :
    ∃ C x, (∀ y ∈ C, y ≤ 18) ∧ x = 2*r+(norm 10 D 1).2 ∧
      oddNineOut (D ++ [r,2]) = C ++ [x,4] := by
  let c := (norm 10 D 1).2
  have hc : c ≤ 1 := norm_carry_le_one 10 (by decide) D 1 hD (by decide)
  have hlow : norm 10 (D ++ [r,2]) 1 = ((norm 10 D 1).1 ++ [r+c,2],0) := by
    have hd : (r+c)/10=0 := by omega
    have hm : (r+c)%10=r+c := by omega
    rw [norm_append]
    change ((norm 10 D 1).1 ++ (norm 10 [r,2] c).1,(norm 10 [r,2] c).2)=_
    simp [norm,hd,hm]
  have hhigh : (norm 10 (D ++ [r,2]).reverse 0).1.reverse =
      (norm 10 D.reverse 0).1.reverse ++ [r,2] := by
    have hd : r/10=0 := by omega
    have hm : r%10=r := by omega
    simp [List.reverse_append,norm_append,norm,hd,hm]
  let R := List.zipWith (· + ·) (norm 10 D 1).1 (norm 10 D.reverse 0).1.reverse
  have hRb : ∀ x ∈ R, x ≤ 18 := pair_bound _ _
    (norm_digit_lt 10 (by decide) D 1)
    (fun x hx => norm_digit_lt 10 (by decide) D.reverse 0 x (List.mem_reverse.mp hx))
  refine ⟨R,2*r+c,hRb,rfl,?_⟩
  unfold oddNineOut
  rw [hlow,hhigh]
  simp only [Prod.fst]
  rw [List.zipWith_append (by simp [norm_length])]
  change R ++ [r+c+r,4] = R ++ [2*r+c,4]
  rw [show r+c+r=2*r+c by omega]

/-- The previous phase10 proof exported only the last4. This refinement
retains its preceding coefficient, which is needed for phase11 compatibility.
The local normalization identities are strengthened from the frozen PhaseTen proof. -/
theorem mid1_phase10_adjacent_pair (A : List Nat) (hA : ∀ x ∈ A, x ≤ 18) :
    ∃ D x, (∀ v ∈ D, v ≤ 18) ∧ 6 ≤ x ∧ x ≤ 9 ∧
      oddNineOut (tailTenOut (tailOutCore 16 5 (A ++ [1]))) = D ++ [x,4] := by
  obtain ⟨B,r,hB,hr0,hr1,hcore⟩ := core_mid1 A hA
  obtain ⟨E,hE,hpair⟩ := tail10_pair B r hB (by omega)
  obtain ⟨D,x,hD,hx,hfinal⟩ := odd9_small_pair E (r+1) hE (by omega)
  have hc := norm_carry_le_one 10 (by decide) E 1 hE (by decide)
  refine ⟨D,x,hD,by omega,by omega,?_⟩
  rw [hcore,hpair]
  exact hfinal

/-- The K=A++[1] refinement reaches phase10, but its exact next seam
cannot pass the unchanged original phase11 checker for any target. -/
theorem mid1_phase11_impossible (A Z : List Nat) (hA : ∀ x ∈ A, x ≤ 18) :
    let Q := oddNineOut (tailTenOut (tailOutCore 16 5 (A ++ [1])))
    mwedgeOK 10 (localEdge 11 (nextSeam 10 Q) Z) ≠ true := by
  obtain ⟨D,x,hD,hx0,hx1,hform⟩ := mid1_phase10_adjacent_pair A hA
  dsimp only
  rw [hform]
  exact phase10_pair_cannot_continue11 D Z x hD hx0 hx1

#print axioms mid1_phase10_adjacent_pair
#print axioms mid1_phase11_impossible
end N76FlexibleCaps
