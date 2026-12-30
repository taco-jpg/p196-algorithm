import P196.W20ScalarT240.Terminal69OneSixSevenFifthActual
import P196.W20ScalarT240.Terminal73ThirteenFourFiveClosedActual

namespace W20ScalarT240.Terminal69OneSixSmallRefined
open ColumnNormalization Terminal69OneSixSevenFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

theorem caps_phase69_one_six_small_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (w : Nat)
    (entry : (rows.getD (base+69) []).take 5=[12,10,1,6,w])
    (lower : 9≤w) (upper : w≤15) :
    ∃ z : Fin 19, ∃ a b c d : Fin 2,
      Terminal69OneSixSevenFifth.ActualProfile width rows base 6 z a b c d ∧
      SixCover z.val a.val b.val c.val d.val
        (row70 6 z a) (row71 6 z a b)
        (row72 6 z a b c) (row73 6 z a b c d) ∧
      z.val=9 ∧ a.val=0 := by
  obtain ⟨z,a,b,c,d,p,h⟩:=
    caps_phase69_one_six_small_profile width rows hc base hb w entry lower upper
  have saved:=h
  have fixed : z.val=9 ∧ a.val=0 := by
    rcases h with
      ⟨wcase,acase,h70,h71,h72,h73⟩ |
      ⟨wcase,acase,bcase,ccase,h70,h71,h72,h73⟩ |
      ⟨wcase,acase,ccase,h70,h71,h72,h73⟩ |
      ⟨wcase,acase,bcase,ccase,h70,h71,h72,h73⟩
    · exact ⟨wcase,acase⟩
    · have small : 4+d.val=4 ∨ 4+d.val=5 := by have bound:=d.isLt; omega
      exact False.elim
        (Terminal73ThirteenFourFiveClosed.caps_phase73_thirteen_four_five_excluded
          width rows hc base hb (4+d.val) small (p.q73.trans h73))
    · have small : 4+d.val=4 ∨ 4+d.val=5 := by have bound:=d.isLt; omega
      exact False.elim
        (Terminal73ThirteenFourFiveClosed.caps_phase73_thirteen_four_five_excluded
          width rows hc base hb (4+d.val) small (p.q73.trans h73))
    · have small : 4+d.val=4 ∨ 4+d.val=5 := by have bound:=d.isLt; omega
      exact False.elim
        (Terminal73ThirteenFourFiveClosed.caps_phase73_thirteen_four_five_excluded
          width rows hc base hb (4+d.val) small (p.q73.trans h73))
  exact ⟨z,a,b,c,d,p,saved,fixed⟩

theorem caps_phase69_one_six_small_refined_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (w : Nat)
    (entry : (rows.getD (base+69) []).take 5=[12,10,1,6,w])
    (lower : 9≤w) (upper : w≤15) :
    w=9 ∧ highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 5=0 := by
  obtain ⟨z,a,b,c,d,p,h,fixed⟩:=
    caps_phase69_one_six_small_refined_profile width rows hc base hb w entry lower upper
  have value : z.val=w := p.wval.trans (take_value _ _ 5 4 (by decide) entry)
  exact ⟨value.symm.trans fixed.1,p.acut.symm.trans fixed.2⟩

theorem caps_phase69_one_six_nine_high_sixth_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (z : Nat)
    (high : 10≤z)
    (entry : (rows.getD (base+69) []).take 6=[12,10,1,6,9,z]) : False := by
  have entry5 : (rows.getD (base+69) []).take 5=[12,10,1,6,9] := by
    have h:=congrArg (List.take 5) entry
    simpa only [List.take_take,Nat.min_eq_left (by decide : 5≤6)] using h
  have zero:=(caps_phase69_one_six_small_refined_ports
    width rows hc base hb 9 entry5 (by decide) (by decide)).2
  have length_take:=congrArg List.length entry
  simp only [List.length_take,List.length_cons,List.length_nil] at length_take
  have hi : 5<(rows.getD (base+69) []).length := by omega
  have value : (rows.getD (base+69) []).getD 5 0=z :=
    take_value _ _ 6 5 (by decide) entry
  have recurrence:=highCarryAt_eq (rows.getD (base+69) []) (scalarCarry (base+69)) 5 hi
  rw [zero,value] at recurrence
  omega

theorem caps_phase69_one_six_fourteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+69) []).take 5=[12,10,1,6,14]) : False := by
  have ports:=caps_phase69_one_six_small_refined_ports
    width rows hc base hb 14 entry (by decide) (by decide)
  omega

#print axioms caps_phase69_one_six_small_refined_profile
#print axioms caps_phase69_one_six_small_refined_ports
#print axioms caps_phase69_one_six_nine_high_sixth_excluded
#print axioms caps_phase69_one_six_fourteen_excluded
end W20ScalarT240.Terminal69OneSixSmallRefined
