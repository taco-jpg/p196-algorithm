import P196.NeutralNineCap.SparseFour
import P196.NeutralNineCap.Rotation

/-! Transport the checked support and suffix consequences to the three
actual lap roots used by the constructor. The entire228-edge return and
the same inlet stream are shifted together by the existing Rotation theorem.
This file supplies application interfaces, not a new rotation principle. -/
namespace NeutralNineCap

open N76UniformCapAccounting

set_option Elab.async false
set_option maxHeartbeats 3000000

theorem returning_neutral_lap_root_ten_options (C : Nat → Nat)
    (Q : Nat → List Nat) (h : ReturningNeutralRightCap C Q)
    (j : Fin 3) (P : List Nat) (a : Nat)
    (hroot : Q (76*j.val)=P++[a,10,4]) : a∈[1,3,5,10,12,14] := by
  have hj : 76*j.val<228 := by have hj := j.isLt; omega
  have hr := returning_neutral_rotate C Q h (76*j.val) (by omega)
  have hroot' : (fun t => Q ((t+76*j.val)%228)) 0=P++[a,10,4] := by
    simpa only [Nat.zero_add,Nat.mod_eq_of_lt hj] using hroot
  exact returning_neutral_root_ten_options _ _ hr P a hroot'

theorem returning_neutral_lap_root_not_tail914 (C : Nat → Nat)
    (Q : Nat → List Nat) (h : ReturningNeutralRightCap C Q)
    (j : Fin 3) (P : List Nat) : Q (76*j.val)≠P++[9,1,4] := by
  intro hroot
  have hj : 76*j.val<228 := by have hj := j.isLt; omega
  have hr := returning_neutral_rotate C Q h (76*j.val) (by omega)
  apply returning_neutral_full_root_not_tail914 _ _ hr ([9,9]++P)
  simpa only [Nat.zero_add,Nat.mod_eq_of_lt hj,List.append_assoc] using
    congrArg (fun W : List Nat => [9,9]++W) hroot

theorem returning_neutral_lap_root_four_defects (C : Nat → Nat)
    (Q : Nat → List Nat) (hW : ConstantCapWidth Q) (hpos : 0<(Q 0).length)
    (h : ReturningNeutralRightCap C Q) (j : Fin 3) :
    4≤((Q (76*j.val)).filter (fun x => decide (x≠9))).length := by
  have hj : 76*j.val<228 := by have hj := j.isLt; omega
  have hr := returning_neutral_rotate C Q h (76*j.val) (by omega)
  have hW' : ConstantCapWidth (fun t => Q ((t+76*j.val)%228)) := by
    intro t ht
    have h1 := hW ((t+76*j.val)%228) (Nat.mod_lt _ (by decide))
    have h2 := hW (76*j.val) hj
    simpa only [Nat.zero_add,Nat.mod_eq_of_lt hj] using h1.trans h2.symm
  have hp' : 0<((fun t => Q ((t+76*j.val)%228)) 0).length := by
    simpa only [Nat.zero_add,Nat.mod_eq_of_lt hj,hW (76*j.val) hj] using hpos
  have hh := returning_neutral_root_four_defects _ _ hW' hp' hr
  simpa only [Nat.zero_add,Nat.mod_eq_of_lt hj] using hh

/-- At each real lap root, the prefix before the last three coefficients
cannot be entirely neutral. For width20 this is the constructor's first17
coefficients, so its disjunction of bit mismatches with9 is necessary. -/
theorem returning_neutral_lap_root_prefix_not_nines (C : Nat → Nat)
    (Q : Nat → List Nat) (hW : ConstantCapWidth Q) (hpos : 0<(Q 0).length)
    (h : ReturningNeutralRightCap C Q) (j : Fin 3) (P T : List Nat)
    (hroot : Q (76*j.val)=P++T) (hlen : T.length=3) :
    P≠List.replicate P.length 9 := by
  intro hp
  have hh := returning_neutral_lap_root_four_defects C Q hW hpos h j
  rw [hroot,List.filter_append,List.length_append] at hh
  have hz : (P.filter (fun x => decide (x≠9))).length=0 := by
    rw [hp]
    simp
  rw [hz] at hh
  have hb := List.length_filter_le (fun x => decide (x≠9)) T
  omega

#print axioms returning_neutral_lap_root_ten_options
#print axioms returning_neutral_lap_root_not_tail914
#print axioms returning_neutral_lap_root_four_defects
#print axioms returning_neutral_lap_root_prefix_not_nines
end NeutralNineCap
