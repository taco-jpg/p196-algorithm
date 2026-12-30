import P196.W20ScalarT240.Terminal49FiveTwoLate
import P196.W20ScalarT240.Terminal53SevenTrapBridge
import P196.W20ScalarT240.Terminal57SevenThirdActual

namespace W20ScalarT240.Terminal49SevenTrapEntry
open ExceptionalPrefix ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value := congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

theorem caps_phase49_seven_trap_entry
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h49 : (rows.getD (base+49) []).getD 2 0=5)
    (h57 : (rows.getD (base+57) []).take 2=[8,7]) :
    ∃ i : Fin 2,
      (rows.getD (base+56) []).take 4=[14,12,13,9*i.val] ∧
      (rows.getD (base+57) []).take 3=[8,7,4] := by
  obtain ⟨y,z,a,b,c,d,e,f,g,h,joined⟩ :=
    Terminal49FiveTwoLate.caps_phase49_five_late_profile width rows hc base hb h49
  obtain ⟨x,A,B,C,D,p,_bad⟩ := joined.2.1
  have cover := Terminal49FiveTwoLate.caps_phase49_five_refined_fourth53
    width rows hc base hb h49
  have hx : x.val∈[2,4,6,7,9] := by simpa only [p.xval] using cover
  have q55 : (Terminal53TwoFourth.row55 x A B).take 2=[7,6] := by
    have cropped := congrArg (List.take 2) p.q55
    simp only [List.take_take,Nat.min_eq_left (by decide : 2≤4)] at cropped
    exact cropped.symm.trans p.trace53.2.2.1
  have q56 : (Terminal53TwoFourth.row56 x A B C).take 2=[14,12] := by
    have cropped := congrArg (List.take 2) p.q56
    simp only [List.take_take,Nat.min_eq_left (by decide : 2≤4)] at cropped
    exact cropped.symm.trans p.trace53.2.2.2
  have second57 : (Terminal53TwoFourth.row57 x A B C D).getD 1 0=7 := by
    rw [←take_value _ _ 3 1 (by decide) p.q57]
    exact take_value _ _ 2 1 (by decide) h57
  have third57 : (Terminal53TwoFourth.row57 x A B C D).getD 2 0∈[0,4] := by
    rw [←take_value _ _ 3 2 (by decide) p.q57]
    exact (Terminal57SevenThird.caps_phase57_seven_selected_values
      width rows hc base hb h57).1
  obtain ⟨fixed57,fixed56⟩ := Terminal53SevenTrapBridge.certificate
    x A B C D hx p.gate55 q55 q56 second57 third57
  have final57 := p.q57.trans fixed57
  rcases fixed56 with low | high
  · exact ⟨0,by simpa using p.q56.trans low,final57⟩
  · exact ⟨1,by simpa using p.q56.trans high,final57⟩

#print axioms caps_phase49_seven_trap_entry
end W20ScalarT240.Terminal49SevenTrapEntry
