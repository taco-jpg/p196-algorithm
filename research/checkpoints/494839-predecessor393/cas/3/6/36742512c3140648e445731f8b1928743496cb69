import P196.W20ScalarT240.Terminal65SeventeenFourthActual
import P196.W20ScalarT240.Terminal65ThirteenSevenFourthActual

/-! Pending thin composition. Reuses the shared actual68 moving-column
exclusion without reproving it. All actual65/69 histories remain retained. -/
namespace W20ScalarT240.Terminal65SeventeenClean
open ColumnNormalization Terminal65SeventeenFourth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

def GoodSource (w a c z : Nat) : Prop :=
  c=1 ∧ (w,a,z)∈[(2,1,11),(3,0,13),(7,0,11),(7,1,13)]

theorem good_ports (w a c z : Nat) (h : GoodSource w a c z) :
    w∈[2,3,7] ∧ z∈[11,13] ∧ (w=3 → a=0 ∧ z=13) := by
  simp only [GoodSource,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (w : Fin 19) (a b c d : Fin 2) : Prop where
  prior : SeventeenActualProfile rows base w a b c d
  selected : GoodSource w.val a.val c.val ((row69 17 w a b c d).getD 2 0)
  cut69_three_zero :
    highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 3=0

theorem caps_phase65_seventeen_seventeen_clean_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+65) []).take 3=[5,17,17]) :
    ∃ w : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base w a b c d := by
  obtain ⟨w,a,b,c,d,p⟩ := caps_phase65_seventeen_seventeen_profile width rows hc base hb hentry
  obtain ⟨u,z,E,F,G,H,later⟩ := p.later69
  have mode : u.val=1 := later.ucut.trans p.cut69two
  have same69 := later.q69.symm.trans p.trace.q69
  have third := congrArg (fun q : List Nat => q.getD 2 0) same69
  change z.val=(row69 17 w a b c d).getD 2 0 at third
  have good : GoodSource w.val a.val c.val ((row69 17 w a b c d).getD 2 0) := by
    rcases p.selected.1 with good | bad
    · exact good
    · have hz : z.val=15 := third.trans bad.2.2.1
      have trap := p.selected.2 bad.2.2.1
      have Eone : E.val=1 := by
        have formula := later.selected.1
        have gb := G.isLt
        omega
      exact False.elim
        (Terminal65ThirteenSevenFourth.caps_phase68_three_eighteen_five_nine_excluded
          width rows hc base hb (p.trace.q68.trans trap.1)
          (p.trace.dcut.symm.trans trap.2) (later.acut.symm.trans Eone))
  have ports := good_ports w.val a.val c.val _ good
  have Ez : E.val=0 := by
    have formula := later.selected.1
    have zcases := ports.2.1
    rw [← third] at zcases
    simp only [List.mem_cons,List.not_mem_nil,or_false] at zcases
    omega
  exact ⟨w,a,b,c,d,{
    prior := p
    selected := good
    cut69_three_zero := later.acut.symm.trans Ez }⟩

theorem caps_phase65_seventeen_seventeen_fourth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+65) []).take 3=[5,17,17]) :
    (rows.getD (base+65) []).getD 3 0∈[2,3,7] := by
  obtain ⟨w,a,b,c,d,p⟩ :=
    caps_phase65_seventeen_seventeen_clean_profile width rows hc base hb hentry
  have values := (good_ports w.val a.val c.val _ p.selected).1
  simpa only [p.prior.trace.wval] using values

theorem caps_phase65_seventeen_seventeen_three_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+65) []).take 3=[5,17,17])
    (hthree : (rows.getD (base+65) []).getD 3 0=3) :
    highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4=0 ∧
    (rows.getD (base+69) []).getD 2 0=13 ∧
    highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 3=0 := by
  obtain ⟨w,a,b,c,d,p⟩ :=
    caps_phase65_seventeen_seventeen_clean_profile width rows hc base hb hentry
  have hw : w.val=3 := p.prior.trace.wval.trans hthree
  have pair := (good_ports w.val a.val c.val _ p.selected).2.2 hw
  have actual69 := congrArg (fun q : List Nat => q.getD 2 0) p.prior.trace.q69
  have third : (rows.getD (base+69) []).getD 2 0=
      (row69 17 w a b c d).getD 2 0 := by
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,
      show 2<3 from by decide,↓reduceIte] using actual69
  exact ⟨p.prior.trace.acut.symm.trans pair.1,third.trans pair.2,p.cut69_three_zero⟩

#print axioms good_ports
#print axioms caps_phase65_seventeen_seventeen_clean_profile
#print axioms caps_phase65_seventeen_seventeen_fourth_values
#print axioms caps_phase65_seventeen_seventeen_three_ports
end W20ScalarT240.Terminal65SeventeenClean
