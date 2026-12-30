import P196.Boundaries.Seam76.ResetEntryLimits.ResetSevenSuffix

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour

set_option Elab.async false

/-! This physical extension uses the same phase10 frame and complete-window
method as PhaseTenPair13. The new penultimate1 branch retains the coefficient
before it, so the next odd step has an actual zero low exit. -/

theorem phase10_reset037_next (h r : Nat) (P : List Nat)
    (hh0 : 5 ≤ h) (hh1 : h ≤ 6) (hr0 : 3 ≤ r) (hr1 : r ≤ 4)
    (hP : ∀ y ∈ P, y ≤ 18) :
    ∃ D, D.length=P.length+1 ∧ (∀ y ∈ D, y ≤ 18) ∧
      mwedgeOK 10 (localEdge 10 (h :: (P ++ [r,1,13]))
        ((h+6) :: (D ++ [r+1,5])))=true ∧
      nextSeam 10 (h :: (P ++ [r,1,13]))=(h+6) :: (D ++ [r+1,5]) := by
  let c := (norm 10 P 0).2
  let d := (norm 10 P.reverse 0).2
  have hc : c ≤ 1 := norm_carry_le_one 10 (by decide) P 0 hP (by decide)
  have hd : d ≤ 1 := norm_carry_le_one 10 (by decide) P.reverse 0
    (fun y hy => hP y (List.mem_reverse.mp hy)) (by decide)
  have hlow : norm 10 (h :: (P ++ [r,1,13])) 0 =
      (h :: ((norm 10 P 0).1 ++ [r+c,1,3]),1) := by
    have hdiv : h/10=0 := by omega
    have hmod : h%10=h := by omega
    have rdiv : (r+c)/10=0 := by omega
    have rmod : (r+c)%10=r+c := by omega
    rw [norm]
    simp only [Nat.add_zero,hdiv,hmod]
    rw [norm_append]
    change (h :: ((norm 10 P 0).1 ++ (norm 10 [r,1,13] c).1),
      (norm 10 [r,1,13] c).2)=_
    simp [norm,rdiv,rmod]
  have hhigh : norm 10 (h :: (P ++ [r,1,13])).reverse 1 =
      ([4,2,r] ++ ((norm 10 P.reverse 0).1 ++ [h+d]),0) := by
    have rdiv : r/10=0 := by omega
    have rmod : r%10=r := by omega
    have hdiv : (h+d)/10=0 := by omega
    have hmod : (h+d)%10=h+d := by omega
    simp only [List.reverse_cons,List.reverse_append,List.reverse_nil,
      List.cons_append,List.nil_append,List.append_assoc]
    simp only [norm,norm_append,Nat.add_zero,rdiv,rmod]
    change (4 :: 2 :: r%10 :: ((norm 10 P.reverse (r/10)).1 ++
      [(h+(norm 10 P.reverse (r/10)).2)%10]),(h+(norm 10 P.reverse (r/10)).2)/10)=_
    rw [rdiv,rmod]
    change (4 :: 2 :: r :: ((norm 10 P.reverse 0).1 ++ [(h+d)%10]),(h+d)/10)=_
    rw [hdiv,hmod]
  let L := (norm 10 P 0).1 ++ [r+c]
  let H := (h+d) :: (norm 10 P.reverse 0).1.reverse
  let D := List.zipWith (· + ·) L H
  have hL : L.length=P.length+1 := by simp [L,norm_length]
  have hH : H.length=P.length+1 := by simp [H,norm_length]
  have hDlen : D.length=P.length+1 := by simp [D,hL,hH]
  have hld : ∀ y ∈ L, y<10 := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact norm_digit_lt 10 (by decide) P 0 y hy
    · have := List.mem_singleton.mp hy
      omega
  have hhd : ∀ y ∈ H, y<10 := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · exact norm_digit_lt 10 (by decide) P.reverse 0 y (List.mem_reverse.mp hy)
  have hDb : ∀ y ∈ D, y ≤ 18 := by
    intro y hy
    change y ∈ List.zipWith (· + ·) L H at hy
    rw [← List.map_uncurry_zip_eq_zipWith] at hy
    obtain ⟨⟨a,b⟩,hab,hy⟩ := List.mem_map.mp hy
    obtain ⟨ha,hb⟩ := List.of_mem_zip hab
    have ha' := hld a ha
    have hb' := hhd b hb
    change a+b=y at hy
    omega
  have hfr := frames_checked ⟨10,by decide⟩
  have hl : lowInlet 10=0 := congrArg Frame.lowIn hfr
  have hh : highInlet 10 0=1 := congrArg Frame.highIn hfr
  have hlh : lowHead 10 1=[1] := congrArg Frame.lowHead1 hfr
  have hhl : highLeft 10 0=[6] := congrArg Frame.highLeft0 hfr
  have hhr : highRight 10 1=[] := congrArg Frame.highRight1 hfr
  have hp : prefixMatches 10 0 := of_decide_eq_true (congrArg Frame.prefix0 hfr)
  have hs : suffixMatches 10 1 := of_decide_eq_true (congrArg Frame.suffix1 hfr)
  have htl : targetLeft 10=[] := congrArg Frame.targetLeft hfr
  have htr : targetRight 10=[5] := congrArg Frame.targetRight hfr
  have hwindow : middleWindow 10 (h :: (P ++ [r,1,13])) =
      (h+6) :: (D ++ [r+1,5,5]) := by
    unfold middleWindow middleOut
    simp only [seamLow,seamHigh,hl,hh,hlow,hhigh,Prod.fst,Prod.snd,hlh,hhl,hhr]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [1,3,1]) (l₂' := [r,2,4]) (hL.trans hH.symm)
    have hh' := congrArg (List.cons (h+6)) hz
    simpa [L,H,D,List.reverse_append,List.append_assoc,Nat.add_comm] using hh'
  have hQ : ∀ y ∈ h :: (P ++ [r,1,13]), y ≤ 18 := by
    intro y hy
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | hy | rfl | rfl | rfl
    · omega
    · exact hP y hy
    · omega
    · decide
    · decide
  have he : mwedgeOK 10 (localEdge 10 (h :: (P ++ [r,1,13]))
      ((h+6) :: (D ++ [r+1,5])))=true := by
    apply (localEdge_iff_window_variable 10 (by decide) _ _ hQ).mpr
    change prefixMatches 10 (seamHigh 10 (h :: (P ++ [r,1,13]))).2 ∧
      middleWindow 10 (h :: (P ++ [r,1,13])) =
        targetMiddle 10 ((h+6) :: (D ++ [r+1,5])) ∧
      suffixMatches 10 (seamLow 10 (h :: (P ++ [r,1,13]))).2
    refine ⟨?_,?_,?_⟩
    · simpa only [seamHigh,hh,hhigh,Prod.snd] using hp
    · simpa only [targetMiddle,htl,htr,List.nil_append,List.cons_append,
        List.append_assoc] using hwindow
    · simpa only [seamLow,hl,hlow,Prod.snd] using hs
  exact ⟨D,hDlen,hDb,he,((accepted_iff_nextSeam 10 (by decide) _ _).mp he).2.symm⟩

/-- The retained small coefficient resets the low carry before terminal5;
the full odd successor therefore has final coefficient10. -/
theorem odd_small5_tail10 (C : List Nat) (y : Nat)
    (hC : ∀ x ∈ C, x ≤ 18) (hy : y ≤ 8) :
    ∃ D, (∀ x ∈ D, x ≤ 18) ∧ oddNineOut (C ++ [y,5])=D ++ [10] := by
  let c := (norm 10 C 1).2
  have hc : c ≤ 1 := norm_carry_le_one 10 (by decide) C 1 hC (by decide)
  have hd : (y+c)/10=0 := by omega
  have hm : (y+c)%10=y+c := by omega
  have yd : y/10=0 := by omega
  have ym : y%10=y := by omega
  have hlow : norm 10 (C ++ [y,5]) 1 = ((norm 10 C 1).1 ++ [y+c,5],0) := by
    rw [norm_append]
    change ((norm 10 C 1).1 ++ (norm 10 [y,5] c).1,(norm 10 [y,5] c).2)=_
    simp [norm,hd,hm]
  have hhigh : (norm 10 (C ++ [y,5]).reverse 0).1.reverse =
      (norm 10 C.reverse 0).1.reverse ++ [y,5] := by
    simp [List.reverse_append,norm_append,norm,yd,ym]
  let D := List.zipWith (· + ·) (norm 10 C 1).1 (norm 10 C.reverse 0).1.reverse ++ [2*y+c]
  have hDb : ∀ x ∈ D, x ≤ 18 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rw [← List.map_uncurry_zip_eq_zipWith] at hx
      obtain ⟨⟨a,b⟩,hab,hx⟩ := List.mem_map.mp hx
      obtain ⟨ha,hb⟩ := List.of_mem_zip hab
      have ha' := norm_digit_lt 10 (by decide) C 1 a ha
      have hb' := norm_digit_lt 10 (by decide) C.reverse 0 b (List.mem_reverse.mp hb)
      change a+b=x at hx
      omega
    · have := List.mem_singleton.mp hx
      omega
  refine ⟨D,hDb,?_⟩
  unfold oddNineOut
  rw [hlow,hhigh]
  simp only [Prod.fst]
  rw [List.zipWith_append (by simp [norm_length])]
  simp [D,Nat.two_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

#print axioms phase10_reset037_next
#print axioms odd_small5_tail10

end N76FlexibleCaps
