import P196.Agent104P620Witness.PrefixInverse

/-!
A target-four ninth coefficient conflicts with the SAME two growing maps
and the retained next nongrowing reverse carry.
-/
namespace Actual196FirstGrowingFifteenEThreeTwelveFourExclusionScalar
open SevenColumn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem four_output_reverse_one
    (h r s : Nat) (hr : r<2) (hs : s<2)
    (hh : h=lowDigit 4 0+lowDigit 4 r)
    (hcarry : SevenColumn.carry h s=1) : r=1 := by
  simp only [lowDigit,Nat.add_zero,Nat.reduceMod] at hh
  simp only [SevenColumn.carry] at hcarry
  omega

private theorem nine_reverse_one
    (r : Nat) (hr : r<2)
    (hcarry : SevenColumn.carry 9 r=1) : r=1 := by
  simp only [SevenColumn.carry] at hcarry
  omega

private theorem digit_upper (a p : Nat) : lowDigit a p≤9 := by
  change (a+p)%10≤9
  exact Nat.le_of_lt_succ (Nat.mod_lt (a+p) (by decide : 0<10))

private theorem bounded_reverse_one
    (i r : Nat) (hi : i≤9) (hr : r<2)
    (hcarry : SevenColumn.carry i r=1) : i=9 := by
  simp only [SevenColumn.carry] at hcarry
  omega

private theorem fourteen_ninth_residue
    (j : Nat) (hj : j≤14) (hdigit : lowDigit j 1=9) : j=8 := by
  simp only [lowDigit] at hdigit
  omega

private theorem eight_reverse_zero
    (r : Nat) (hr : r<2) : SevenColumn.carry 8 r=0 := by
  simp only [SevenColumn.carry]
  omega

theorem twelve_four_tenth_impossible
    (j i jr jrNext ir irNext h hrNext : Nat)
    (hjr : jr<2) (hjrNext : jrNext<2)
    (hir : ir<2) (hirNext : irNext<2) (hhrNext : hrNext<2)
    (hj : j≤14)
    (hJprevious : SevenColumn.carry 9 jr=1)
    (hJreverse : SevenColumn.carry j jrNext=jr)
    (hI : i=lowDigit j 1+lowDigit 9 jr)
    (hIreverse : SevenColumn.carry i irNext=ir)
    (hH : h=lowDigit 4 0+lowDigit 4 ir)
    (hHreverse : SevenColumn.carry h hrNext=1) : False := by
  have hjrOne := nine_reverse_one jr hjr hJprevious
  have hirOne := four_output_reverse_one h ir hrNext hir hhrNext hH hHreverse
  have hiDigit : i=lowDigit j 1 := by
    simpa only [hjrOne,lowDigit,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using hI
  have hiUpper : i≤9 := Nat.le_trans (Nat.le_of_eq hiDigit) (digit_upper j 1)
  have hiCarry : SevenColumn.carry i irNext=1 := hIreverse.trans hirOne
  have hiNine := bounded_reverse_one i irNext hiUpper hirNext hiCarry
  have hjEight := fourteen_ninth_residue j hj (hiDigit.symm.trans hiNine)
  have hjZero : SevenColumn.carry j jrNext=0 := by
    rw [hjEight]
    exact eight_reverse_zero jrNext hjrNext
  exact Nat.one_ne_zero (hjrOne.symm.trans (hJreverse.symm.trans hjZero))

#print axioms twelve_four_tenth_impossible

end Actual196FirstGrowingFifteenEThreeTwelveFourExclusionScalar
