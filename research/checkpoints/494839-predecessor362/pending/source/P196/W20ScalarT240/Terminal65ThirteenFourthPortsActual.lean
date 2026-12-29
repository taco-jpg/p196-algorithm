import P196.W20ScalarT240.Terminal65ThirteenFourFourthActual
import P196.W20ScalarT240.Terminal65ThirteenSixFourthActual
import P196.W20ScalarT240.Terminal65ThirteenSevenFourthActual
import P196.W20ScalarT240.Terminal65ThirteenNextActual

namespace W20ScalarT240.Terminal65ThirteenFourthPorts
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The accepted source65 fourth/cut4 relations, grouped by its third value. -/
def Port (r v k : Nat) : Prop :=
  (r=4 ∧ v=0 ∧ k=0) ∨
  (r=6 ∧ (v,k)∈[(2,1),(7,0),(3,0),(7,1),(3,1),(8,0),(4,0),(8,1)]) ∨
  (r=7 ∧ (v,k)∈[(3,0),(7,1),(3,1),(8,0)]) ∨
  (r=8 ∧ (v,k)∈[(9,1),(14,1),(10,0)])

instance instDecidablePort (r v k : Nat) : Decidable (Port r v k) := by
  unfold Port
  infer_instance

/-- Each alternative retains its complete accepted actual profile.
No suffix carry or later-row witness is replaced by an independent value set. -/
def History (rows : List (List Nat)) (base r : Nat) : Prop :=
  (r=4 ∧ ∃ w : Fin 19, ∃ a b c : Fin 2,
    Terminal65ThirteenFourFourth.ActualProfile rows base w a b c) ∨
  (r=6 ∧ ∃ w : Fin 19, ∃ a b c d : Fin 2,
    Terminal65ThirteenSixFourth.ActualProfile rows base w a b c d) ∨
  (r=7 ∧ ∃ w : Fin 19, ∃ a b c d : Fin 2,
    Terminal65ThirteenSevenFourth.ActualProfile rows base w a b c d) ∨
  (r=8 ∧ ∃ w : Fin 19, ∃ a b c d : Fin 2,
    Terminal65ThirteenNext.EightActualProfile rows base w a b c d)

structure ActualProfile (rows : List (List Nat)) (base r : Nat) : Prop where
  entry : (rows.getD (base+65) []).take 3=[5,13,r]
  history : History rows base r
  port : Port r ((rows.getD (base+65) []).getD 3 0)
    (highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4)

private theorem history_ports (rows : List (List Nat)) (base r : Nat)
    (history : History rows base r) :
    Port r ((rows.getD (base+65) []).getD 3 0)
      (highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4) := by
  unfold History at history
  unfold Port
  rcases history with ⟨rfl,w,a,b,c,p⟩ | ⟨rfl,w,a,b,c,d,p⟩ |
    ⟨rfl,w,a,b,c,d,p⟩ | ⟨rfl,w,a,b,c,d,p⟩
  · exact Or.inl ⟨rfl,p.wval.symm.trans p.fourth_zero,
      p.acut.symm.trans p.first_zero⟩
  · have selected := Terminal65ThirteenSixFourth.profile_ports
      _ _ _ _ _ _ _ _ _ p.selected
    have pairs : (w.val,a.val)∈
        [(2,1),(7,0),(3,0),(7,1),(3,1),(8,0),(4,0),(8,1)] := by
      exact List.mem_map_of_mem
        (f := fun t : Nat × Nat × Nat => (t.1,t.2.1)) selected
    refine Or.inr (Or.inl ⟨rfl,?_⟩)
    simpa only [p.trace.wval,p.trace.acut] using pairs
  · have selected := Terminal65ThirteenSevenFourth.profile_ports
      _ _ _ _ _ _ _ p.selected
    have pairs : (w.val,a.val)∈[(3,0),(7,1),(3,1),(8,0)] := by
      simpa only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
        using selected.1
    refine Or.inr (Or.inr (Or.inl ⟨rfl,?_⟩))
    simpa only [p.trace.wval,p.trace.acut] using pairs
  · have selected := Terminal65ThirteenNext.eight_source_ports
      _ _ _ _ p.selected.1
    have pairs : (w.val,a.val)∈[(9,1),(14,1),(10,0)] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
      rcases selected with ⟨hw,ha,_⟩ | ⟨hw,ha⟩
      · rcases hw with hw | hw
        · exact Or.inl ⟨hw,ha⟩
        · exact Or.inr (Or.inl ⟨hw,ha⟩)
      · exact Or.inr (Or.inr ⟨hw,ha⟩)
    refine Or.inr (Or.inr (Or.inr ⟨rfl,?_⟩))
    simpa only [p.trace.wval,p.trace.acut] using pairs

/-- Original caps/base plus the actual65 triple suffice.
The selected accepted history stays attached to the same source rows. -/
theorem caps_phase65_thirteen_fourth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (r : Nat) (hr : r∈[4,6,7,8])
    (entry : (rows.getD (base+65) []).take 3=[5,13,r]) :
    ActualProfile rows base r := by
  have history : History rows base r := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl,
        Terminal65ThirteenFourFourth.caps_phase65_thirteen_four_fourth_profile
          width rows hc base hb entry⟩
    · exact Or.inr (Or.inl ⟨rfl,
        Terminal65ThirteenSixFourth.caps_phase65_thirteen_six_fourth_profile
          width rows hc base hb entry⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,
        Terminal65ThirteenSevenFourth.caps_phase65_thirteen_seven_fourth_profile
          width rows hc base hb entry⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl,
        Terminal65ThirteenNext.caps_phase65_thirteen_eight_profile
          width rows hc base hb entry⟩))
  exact ⟨entry,history,history_ports rows base r history⟩

theorem caps_phase65_thirteen_fourth_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (r : Nat) (hr : r∈[4,6,7,8])
    (entry : (rows.getD (base+65) []).take 3=[5,13,r]) :
    Port r ((rows.getD (base+65) []).getD 3 0)
      (highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4) := by
  exact (caps_phase65_thirteen_fourth_profile width rows hc base hb r hr entry).port

#print axioms caps_phase65_thirteen_fourth_profile
#print axioms caps_phase65_thirteen_fourth_ports
end W20ScalarT240.Terminal65ThirteenFourthPorts
