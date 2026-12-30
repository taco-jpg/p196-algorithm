import P196.W20ScalarT240.Terminal53TwoFourthLateAlgebra
import P196.W20ScalarT240.Terminal53TwoFourthActual
import P196.W20ScalarT240.Terminal57SevenThirdActual
import P196.W20ScalarT240.Terminal57NineThirdActual

namespace W20ScalarT240.Terminal53TwoFourthLate
open ExceptionalPrefix ColumnNormalization Terminal53TwoFourth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have v := congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using v

private theorem reject_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (x : Fin 19) (a b c d : Fin 2)
    (p : ActualProfile rows base x a b c d)
    (bad : x.val∈[3,8]) : False := by
  have middle55 : (row55 x a b).take 2=[7,6] := by
    rw [←p.q55,List.take_take]
    exact p.trace53.2.2.1
  have middle56 : (row56 x a b c).take 2=[14,12] := by
    rw [←p.q56,List.take_take]
    exact p.trace53.2.2.2
  have value57 := take_value _ _ 3 2 (by decide) p.q57
  have second57 : (row57 x a b c d).getD 1 0∈[2,7,9] := by
    rw [←take_value _ _ 3 1 (by decide) p.q57]
    exact p.second57
  have pair57 : (rows.getD (base+57) []).take 2=(row57 x a b c d).take 2 := by
    have crop := congrArg (List.take 2) p.q57
    simpa only [List.take_take] using crop
  rcases certificate x a b c d bad p.gate55 middle55 middle56 second57 with
    ⟨entry,excluded⟩ | ⟨entry,values⟩
  · have actual_entry : (rows.getD (base+57) []).take 2=[8,7] :=
      pair57.trans entry
    have allowed := (Terminal57SevenThird.caps_phase57_seven_selected_values
      width rows hc base hb actual_entry).1
    rw [value57] at allowed
    exact excluded allowed
  · have actual_entry : (rows.getD (base+57) []).take 2=[8,9] :=
      pair57.trans entry
    have range : (rows.getD (base+57) []).getD 2 0∈[7,8,9,10] := by
      rw [value57]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at values ⊢
      omega
    obtain ⟨y,e,f,g,h,later⟩ :=
      Terminal57NineThird.caps_phase57_nine_third_profile
        width rows hc base hb actual_entry range
    have seven : (rows.getD (base+57) []).getD 2 0=7 :=
      later.third57_eq.symm.trans later.third57_seven
    rw [value57] at seven
    simp only [List.mem_cons,List.not_mem_nil,or_false] at values
    omega

theorem caps_phase53_two_three_eight_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+53) []).take 3=[12,10,2])
    (hbad : (rows.getD (base+53) []).getD 3 0∈[3,8]) : False := by
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5)
    (caps_width_five width rows hc)
  obtain ⟨x,a,b,c,d,p⟩ :=
    caps_phase53_two_fourth_profile width rows hc base hb hw4 hentry
  exact reject_profile width rows hc base hb x a b c d p
    (by simpa only [p.xval] using hbad)

/-- Retain the complete earlier53 profile while appending only the new
phase57 consequence. All suffix witnesses still refer to the same rows. -/
theorem caps_phase53_two_fourth_late_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+53) []).take 3=[12,10,2]) :
    ∃ x : Fin 19, ∃ a b c d : Fin 2,
      ActualProfile rows base x a b c d ∧ x.val∉[3,8] := by
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5)
    (caps_width_five width rows hc)
  obtain ⟨x,a,b,c,d,p⟩ :=
    caps_phase53_two_fourth_profile width rows hc base hb hw4 hentry
  exact ⟨x,a,b,c,d,p,fun bad => reject_profile width rows hc base hb x a b c d p bad⟩

#print axioms caps_phase53_two_three_eight_excluded
#print axioms caps_phase53_two_fourth_late_profile
end W20ScalarT240.Terminal53TwoFourthLate
