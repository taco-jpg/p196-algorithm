import P196.W20ScalarT240.Terminal57SixtyFiveRefined
import P196.W20ScalarT240.Terminal65FifteenFourthActual

namespace W20ScalarT240.Terminal57SevenThirteen
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Coordinates: fourth57, cut57four, second61, third61, cut61three, cut65two. -/
def Selected (x a y z e t : Nat) : Prop :=
  (x,a,y,z,e,t)∈[(3,0,6,4,0,0),(4,0,6,8,1,0),
    (7,1,6,4,0,0),(8,1,6,8,1,0),
    (13,1,8,11,1,0),(18,0,8,11,1,0)]

private theorem filter_selected (k x a y z e v t : Nat)
    (h : Terminal57SixtyFive.Selection57 k x a y z e v t)
    (hk : k=9) (not_fifteen : v≠15) :
    v=13 ∧ Selected x a y z e t := by
  simp only [Terminal57SixtyFive.Selection57,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at h
  rcases h with
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  all_goals simp_all [Selected]

private theorem selected_cut_zero (x a y z e t : Nat)
    (h : Selected x a y z e t) : t=0 := by
  simp only [Selected,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  all_goals rfl

structure ActualProfile (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal57SixtyFive.Actual57Profile rows base 9
  selected : Selected ((rows.getD (base+57) []).getD 3 0)
    (highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4)
    ((rows.getD (base+61) []).getD 1 0)
    ((rows.getD (base+61) []).getD 2 0)
    (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3)
    (highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 2)
  second65 : (rows.getD (base+65) []).getD 1 0=13
  cut65_two : highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 2=0

theorem profile_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (prior : Terminal57SixtyFive.Actual57Profile rows base 9) :
    ActualProfile rows base := by
  have not_fifteen : (rows.getD (base+65) []).getD 1 0≠15 := by
    intro high
    exact Terminal65FifteenFourth.caps_phase65_fifteen_excluded
      width rows hc base hb high
  have result := filter_selected 9 _ _ _ _ _ _ _ prior.selection rfl not_fifteen
  exact {
    prior := prior,
    selected := result.2,
    second65 := result.1,
    cut65_two := selected_cut_zero _ _ _ _ _ _ result.2 }

theorem caps_phase57_seven_thirteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+57) []).take 3=[8,9,7]) :
    ActualProfile rows base :=
  profile_refined width rows hc base hb
    (Terminal57SixtyFive.caps_phase57_refined_profile
      width rows hc base hb 9 (Or.inr rfl) entry)

theorem caps_phase57_seven_thirteen_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+57) []).take 3=[8,9,7]) :
    (rows.getD (base+65) []).getD 1 0=13 ∧
    highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 2=0 ∧
    Selected ((rows.getD (base+57) []).getD 3 0)
      (highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4)
      ((rows.getD (base+61) []).getD 1 0)
      ((rows.getD (base+61) []).getD 2 0)
      (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3)
      (highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 2) := by
  have p := caps_phase57_seven_thirteen_profile width rows hc base hb entry
  exact ⟨p.second65,p.cut65_two,p.selected⟩

#print axioms profile_refined
#print axioms caps_phase57_seven_thirteen_profile
#print axioms caps_phase57_seven_thirteen_ports
end W20ScalarT240.Terminal57SevenThirteen
