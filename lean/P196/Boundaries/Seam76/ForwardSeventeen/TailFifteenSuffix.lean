import P196.Boundaries.Seam76.Leading11Chain.LeadingElevenAssembly

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction

set_option Elab.async false

/-- Refine the previously proved terminal10 output by retaining its actual
penultimate coefficient. The existing bounded-tail theorem supplies its bound. -/
theorem odd_zero67_pair (G : List Nat) (y : Nat)
    (hG : ∀ x ∈ G, x≤18) (hy0 : 6≤y) (hy1 : y≤7) :
    ∃ H w, (∀ x ∈ H, x≤18) ∧ 12≤w ∧ w≤15 ∧
      oddThirteenOut (G ++ [y,5])=H ++ [w,10] := by
  let c := (norm 10 G 0).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) G 0 hG (by decide)
  have yd : (y+c)/10=0 := by omega
  have ym : (y+c)%10=y+c := by omega
  have y0 : y/10=0 := by omega
  have y1 : y%10=y := by omega
  have hlo : norm 10 (G ++ [y,5]) 0=
      ((norm 10 G 0).1 ++ [y+c,5],0) := by
    rw [norm_append]
    change ((norm 10 G 0).1 ++ (norm 10 [y,5] c).1,(norm 10 [y,5] c).2)=_
    simp [norm,yd,ym]
  have hhi : (norm 10 (G ++ [y,5]).reverse 0).1.reverse=
      (norm 10 G.reverse 0).1.reverse ++ [y,5] := by
    simp [List.reverse_append,norm_append,norm,y0,y1]
  let H := List.zipWith (· + ·) (norm 10 G 0).1 (norm 10 G.reverse 0).1.reverse
  have hform : oddThirteenOut (G ++ [y,5])=H ++ [2*y+c,10] := by
    unfold oddThirteenOut
    rw [hlo,hhi]
    simp only [Prod.fst]
    rw [List.zipWith_append (by simp [norm_length])]
    change H ++ [y+c+y,10]=H ++ [2*y+c,10]
    rw [show y+c+y=2*y+c by omega]
  obtain ⟨J,hJ,hJform⟩ := odd_zero_small5_tail10 G y hG (by omega)
  have heq : H ++ [2*y+c]=J := by
    exact List.append_cancel_right (show (H ++ [2*y+c]) ++ [10]=J ++ [10] from
      by simpa only [List.append_assoc] using hform.symm.trans hJform)
  have hH : ∀ x ∈ H, x≤18 := by
    intro x hx
    apply hJ x
    rw [← heq]
    exact List.mem_append_left _ hx
  exact ⟨H,2*y+c,hH,by omega,by omega,hform⟩

theorem fourteen_pair12_15_tail (H : List Nat) (w : Nat)
    (hH : ∀ x ∈ H, x≤18) (hw0 : 12≤w) (hw1 : w≤15) :
    ∃ R r, 4≤r ∧ r≤7 ∧ fourteenTailTenOut (H ++ [w])=R ++ [r] := by
  let c := (norm 10 H 0).2
  let e := (norm 10 H.reverse 1).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) H 0 hH (by decide)
  have wd : (w+c)/10=1 := by omega
  have w1 : (w+1)/10=1 := by omega
  have wm : (w+1)%10=w-9 := by omega
  have hlo : norm 10 (H ++ [w]) 0=
      ((norm 10 H 0).1 ++ [(w+c)%10],1) := by
    rw [norm_append]
    change ((norm 10 H 0).1 ++ [(w+c)%10],(w+c)/10)=_
    rw [wd]
  have hhi : norm 10 (H ++ [w]).reverse 1=
      ((w-9) :: (norm 10 H.reverse 1).1,e) := by
    simp [List.reverse_append,norm_append,norm,w1,wm,e]
  let L := (norm 10 H 0).1 ++ [(w+c)%10]
  let U := (7+e) :: (norm 10 H.reverse 1).1.reverse
  let R := List.zipWith (· + ·) L U
  have hlen : L.length=U.length := by simp [L,U,norm_length]
  refine ⟨R,w-8,by omega,by omega,?_⟩
  unfold fourteenTailTenOut
  rw [hlo,hhi]
  have hz := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [1]) (l₂' := [w-9]) hlen
  simpa [L,U,R,List.append_assoc,show 1+(w-9)=w-8 by omega] using hz

/-- Right propagation through the same complete words gives a small final
coefficient in the actual phase15 source. No left-prefix premise is needed. -/
theorem suffix0114_phase15_tail (D : List Nat) (hD : ∀ x ∈ D, x≤18) :
    let Q10 := D ++ [0,1,1,4]
    let Q13 := nextSeam 12 (oddNineOut (nextSeam 10 Q10))
    let Q14 := oddThirteenOut Q13
    ∃ R r, 4≤r ∧ r≤7 ∧ nextSeam 14 Q14=R ++ [r] := by
  obtain ⟨E,hE,hform11⟩ := tailFour_011_suffix D hD
  have hC10 : ∀ x ∈ D ++ [0,1,1], x≤18 := by
    intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with hx | rfl | rfl | rfl
    · exact hD x hx
    · decide
    · decide
    · decide
  have he10 := phase10_tail4_accepted (D ++ [0,1,1]) hC10
  have hn10 := ((accepted_iff_nextSeam 10 (by decide) _ _).mp he10).2
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hn10
  rw [hform11] at hn10
  obtain ⟨F,z,hF,hz0,hz1,hform12⟩ := odd125_suffix E hE
  obtain ⟨G,hG,hform13⟩ := twelve_z4_suffix F z hF hz0 hz1
  have hC12 : ∀ x ∈ F ++ [z,4], x≤18 := by
    intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with hx | rfl | rfl
    · exact hF x hx
    · omega
    · decide
  have he12 := phase12_tail10_accepted (F ++ [z,4]) hC12
  have hn12 := ((accepted_iff_nextSeam 12 (by decide) _ _).mp he12).2
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hn12
  rw [hform13] at hn12
  obtain ⟨H,w,hH,hw0,hw1,hform14⟩ := odd_zero67_pair G (z+4) hG (by omega) (by omega)
  have hHw : ∀ x ∈ H ++ [w], x≤18 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hH x hx
    · have := List.mem_singleton.mp hx
      omega
  have he14 := phase14_tail10_accepted (H ++ [w]) hHw
  have hn14 := ((accepted_iff_nextSeam 14 (by decide) _ _).mp he14).2
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hn14
  dsimp only
  rw [← hn10,hform12,← hn12,hform14,← hn14]
  exact fourteen_pair12_15_tail H w hH hw0 hw1

/-- Zero actual low exit makes the final retained coefficient after phase15
exactly10. All coefficients of the complete preceding word are bounded. -/
theorem fifteen_low_zero_tail10 (A : List Nat) (hA : ∀ x ∈ A, x≤18)
    (hzero : (norm 10 A 1).2=0) :
    ∃ D, (∀ x ∈ D, x≤18) ∧ fifteenResetOut A=D ++ [10] := by
  let e := (norm 10 A.reverse 0).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) A.reverse 0
    (fun x hx => hA x (List.mem_reverse.mp hx)) (by decide)
  let R := List.zipWith (· + ·) (norm 10 A 1).1 (norm 10 A.reverse 0).1.reverse
  let D := [0,1+e] ++ R
  have hR : ∀ x ∈ R, x≤18 := by
    intro x hx
    change x ∈ List.zipWith (· + ·) _ _ at hx
    rw [← List.map_uncurry_zip_eq_zipWith] at hx
    obtain ⟨⟨a,b⟩,hab,hx⟩ := List.mem_map.mp hx
    obtain ⟨ha,hb⟩ := List.of_mem_zip hab
    have ha' := norm_digit_lt 10 (by decide) A 1 a ha
    have hb' := norm_digit_lt 10 (by decide) A.reverse 0 b (List.mem_reverse.mp hb)
    change a+b=x at hx
    omega
  have hD : ∀ x ∈ D, x≤18 := by
    intro x hx
    simp only [D,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (rfl | rfl) | hx
    · decide
    · omega
    · exact hR x hx
  refine ⟨D,hD,?_⟩
  unfold fifteenResetOut
  rw [hzero,List.zipWith_append (by simp [norm_length])]
  simp [D,R,e,List.append_assoc]

#print axioms odd_zero67_pair
#print axioms fourteen_pair12_15_tail
#print axioms suffix0114_phase15_tail
#print axioms fifteen_low_zero_tail10

end N76FlexibleCaps
