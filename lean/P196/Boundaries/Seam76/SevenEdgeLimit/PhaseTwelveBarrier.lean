import P196.Boundaries.Seam76.SevenEdgeLimit.TailSevenAssembly

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour

set_option Elab.async false

/-- The actual phase12 right border rejects the interval12..15.
The source coefficient bounds are obtained from the putative original edge. -/
theorem phase12_tail12_15_impossible (B Z : List Nat) (y : Nat)
    (hy0 : 12 ≤ y) (hy1 : y ≤ 15) :
    mwedgeOK 10 (localEdge 12 (B ++ [y]) Z) ≠ true := by
  intro he
  have hb := ((accepted_iff_nextSeam 12 (by decide) _ _).mp he).1.1
  have hB : ∀ x ∈ B, x ≤ 18 := by
    intro x hx
    exact hb x (List.mem_append_left _ hx)
  have h := frames_checked ⟨12,by decide⟩
  have hl : lowInlet 12=0 := congrArg Frame.lowIn h
  have hh : highInlet 12 0=1 := congrArg Frame.highIn h
  have hlh : lowHead 12 1=[1] := congrArg Frame.lowHead1 h
  have hhr : highRight 12 1=[] := congrArg Frame.highRight1 h
  have hhl0 : highLeft 12 0=[2] := congrArg Frame.highLeft0 h
  have hhl1 : highLeft 12 1=[3] := congrArg Frame.highLeft1 h
  have htl : targetLeft 12=[] := congrArg Frame.targetLeft h
  have htr : targetRight 12=[2] := congrArg Frame.targetRight h
  have cl := norm_carry_le_one 10 (by decide) B 0 hB (by decide)
  have hd : (y+(norm 10 B 0).2)/10=1 := by omega
  have hlo : (seamLow 12 (B ++ [y])).2=1 := by
    unfold seamLow
    rw [hl,norm_append]
    change (y+(norm 10 B 0).2)/10=1
    exact hd
  have hhi := seamHigh_exit_le 12 (B ++ [y]) hb
  have hc01 : (seamHigh 12 (B ++ [y])).2=0 ∨ (seamHigh 12 (B ++ [y])).2=1 := by omega
  have hleftlen : (highLeft 12 (seamHigh 12 (B ++ [y])).2).length=1 := by
    rcases hc01 with hc | hc
    · simp only [hc,hhl0,List.length_cons,List.length_nil]
    · simp only [hc,hhl1,List.length_cons,List.length_nil]
  have hhigh : (seamHigh 12 (B ++ [y])).1.reverse =
      (norm 10 B.reverse ((y+1)/10)).1.reverse ++ [(y+1)%10] := by
    simp [seamHigh,hh,List.reverse_append,norm_append,norm]
  have hlen : (seamLow 12 (B ++ [y])).1.length =
      (highLeft 12 (seamHigh 12 (B ++ [y])).2 ++
        (norm 10 B.reverse ((y+1)/10)).1.reverse).length := by
    simp [seamLow_length,hleftlen,norm_length,Nat.add_comm]
  have hw := ((localEdge_iff_window_variable 12 (by decide) _ _ hb).mp he).2.1
  unfold middleOut targetMiddle at hw
  rw [hlo,hlh,hhr,htl,htr,hhigh] at hw
  simp only [List.nil_append,List.append_nil] at hw
  rw [← List.append_assoc,List.zipWith_append hlen] at hw
  have ht := congrArg List.getLast? hw
  simp only [List.getLast?_append,List.getLast?_singleton,Option.or_some,
    List.zipWith_cons_cons,List.zipWith_nil_left] at ht
  have heq : 1+(y+1)%10=2 := Option.some.inj ht
  omega

theorem odd6_7_phase12_impossible (C Z : List Nat) (z : Nat)
    (hC : ∀ x ∈ C, x ≤ 18) (hz0 : 6 ≤ z) (hz1 : z ≤ 7) :
    mwedgeOK 10 (localEdge 12 (oddNineOut (C ++ [z])) Z) ≠ true := by
  let c := (norm 10 C 1).2
  have hc : c ≤ 1 := norm_carry_le_one 10 (by decide) C 1 hC (by decide)
  have hlow : norm 10 (C ++ [z]) 1 = ((norm 10 C 1).1 ++ [z+c],0) := by
    have hd : (z+c)/10=0 := by omega
    have hm : (z+c)%10=z+c := by omega
    rw [norm_append]
    change ((norm 10 C 1).1 ++ [(z+c)%10],(z+c)/10)=_
    rw [hd,hm]
  have hhigh : (norm 10 (C ++ [z]).reverse 0).1.reverse =
      (norm 10 C.reverse 0).1.reverse ++ [z] := by
    have hd : z/10=0 := by omega
    have hm : z%10=z := by omega
    simp [List.reverse_append,norm_append,norm,hd,hm]
  let D := List.zipWith (· + ·) (norm 10 C 1).1 (norm 10 C.reverse 0).1.reverse
  have hform : oddNineOut (C ++ [z])=D ++ [2*z+c] := by
    unfold oddNineOut
    rw [hlow,hhigh]
    simp only [Prod.fst]
    rw [List.zipWith_append (by simp [norm_length])]
    change D ++ [z+c+z]=D ++ [2*z+c]
    rw [show z+c+z=2*z+c by omega]
  rw [hform]
  exact phase12_tail12_15_impossible D Z (2*z+c) (by omega) (by omega)

#print axioms phase12_tail12_15_impossible
#print axioms odd6_7_phase12_impossible

end N76FlexibleCaps
