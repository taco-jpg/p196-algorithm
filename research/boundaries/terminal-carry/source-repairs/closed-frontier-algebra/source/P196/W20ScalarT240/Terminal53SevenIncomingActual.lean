import P196.W20ScalarT240.Terminal53SevenIncomingAlgebra
import P196.W20ScalarT240.Terminal53IncomingBoundsActual
import P196.W20ScalarT240.Terminal53SevenReturnActual
import P196.W20ScalarT240.Terminal56FifteenProfileActual
import P196.W20ScalarT240.Terminal57FiveReturnGlobalActual
import P196.W20ScalarT240.MovingColumnDualTrap

namespace W20ScalarT240.Terminal53SevenIncoming
open ExceptionalPrefix ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem phase_edge
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s : Nat) (hs : s≤64) :
    edgeB width (base+s) (rows.getD (base+s) [])
      (rows.getD (base+(s+1)) [])=true := by
  have ht : base+s<240 := by omega
  have hn : base+s+1<240 := by omega
  have he := actual_edge width rows hc (base+s) ht
  rw [Nat.mod_eq_of_lt hn] at he
  simpa only [Nat.add_assoc] using he

private theorem profile_ports
    (rows : List (List Nat)) (base : Nat)
    (s t u v : Fin 19) (d : Fin 2)
    (p : Terminal53IncomingBounds.ActualProfile rows base s t u v d)
    (hentry : (rows.getD (base+53) []).take 3=[12,10,7]) :
    (u.val=5 ∨ u.val=14) ∧
    4≤(rows.getD (base+53) []).getD 3 0 ∧
    ((rows.getD (base+53) []).getD 3 0=4 →
      u.val=14 ∧ v.val=9 ∧ d.val=0) := by
  have crop : (rows.getD (base+53) []).take 3=
      (Terminal53IncomingBounds.row53 s.val t.val u.val v.val d.val).take 3 := by
    simpa only [List.take_take] using congrArg (List.take 3) p.q53
  have hp := crop.symm.trans hentry
  have result := incoming_ports s.val t.val u.val v.val d.val p.source
    (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ v.isLt)
    (Nat.le_of_lt_succ d.isLt) hp
  have value := take_value _ _ 4 3 (by decide) p.q53
  refine ⟨result.1,?_,?_⟩
  · rw [value]
    exact result.2.1
  · intro four
    exact result.2.2 (value.symm.trans four)

/-- The source52 and target53 high cuts are separately identified at
depths five and four. Their equality is not assumed. -/
private theorem profile_four_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+53) []).take 3=[12,10,7])
    (w : Fin 19) (a b c e : Fin 2)
    (p : Terminal53SevenReturn.ActualProfile rows base w a b c e)
    (s t u v : Fin 19) (d : Fin 2)
    (q : Terminal53IncomingBounds.ActualProfile rows base s t u v d)
    (hfour : (rows.getD (base+53) []).getD 3 0=4) : False := by
  have chosen := (profile_ports rows base s t u v d q hentry).2.2 hfour
  have a0 := four_cut_zero _ _ _ _ _ p.selection (p.wval.trans hfour)
  have source : highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 5=0 :=
    q.dcut.symm.trans chosen.2.2
  have target : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4=0 :=
    p.acut.symm.trans a0
  have hw5 := caps_width_five width rows hc
  have he52 := phase_edge width rows hc base hb 52 (by decide)
  have ports := edge_ports width (base+52) _ _ he52
  have i3 : 3<(rows.getD (base+52) []).length := by
    rw [ports.1]
    omega
  have i4 : 4<(rows.getD (base+52) []).length := by
    rw [ports.1]
    omega
  have low3bound := ports.2.2.2.1 3
  have low4 : lowCarryAt (rows.getD (base+52) [])
      (leftLow (base+52) (cut (base+52))) 4=1 := by
    have step := lowCarryAt_succ (rows.getD (base+52) [])
      (leftLow (base+52) (cut (base+52))) 3 i3
    rw [←q.uval,chosen.1] at step
    have binary : lowCarryAt (rows.getD (base+52) [])
        (leftLow (base+52) (cut (base+52))) 3=0 ∨
        lowCarryAt (rows.getD (base+52) [])
          (leftLow (base+52) (cut (base+52))) 3=1 := by omega
    rcases binary with h | h <;>
      simpa only [h] using step
  have low5 : lowCarryAt (rows.getD (base+52) [])
      (leftLow (base+52) (cut (base+52))) 5=1 := by
    calc
      _ = ((rows.getD (base+52) []).getD 4 0+
          lowCarryAt (rows.getD (base+52) [])
            (leftLow (base+52) (cut (base+52))) 4)/10 :=
        lowCarryAt_succ _ _ 4 i4
      _ = 1 := by rw [←q.vval,chosen.2.1,low4]
  have previous : highDigitAt (rows.getD (base+52) [])
      (scalarCarry (base+52)) 4=9 := by
    calc
      _ = ((rows.getD (base+52) []).getD 4 0+
          highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 5)%10 :=
        highDigitAt_eq _ _ 4 i4
      _ = 9 := by rw [←q.vval,chosen.2.1,source]
  have before : base+52-1=base+51 := by omega
  have he51 : edgeB width (base+52-1) (rows.getD (base+51) [])
      (rows.getD (base+52) [])=true := by
    simpa only [before] using phase_edge width rows hc base hb 51 (by decide)
  have next : (base+52+1)%240=base+53 := by omega
  exact MovingColumnDualTrap.moving_no_dual_trap width (base+52)
    (rows.getD (base+51) []) (rows.getD (base+52) []) (rows.getD (base+53) [])
    he51 he52
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    5 (by decide) hw5 low5 source
    (by simpa only [next] using target) previous

theorem caps_phase53_seven_fourth_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+53) []).take 3=[12,10,7]) :
    4≤(rows.getD (base+53) []).getD 3 0 := by
  obtain ⟨s,t,u,v,d,p⟩ :=
    Terminal53IncomingBounds.caps_phase52_incoming53_profile width rows hc base hb
  exact (profile_ports rows base s t u v d p hentry).2.1

theorem caps_phase53_seven_four_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+53) []).take 3=[12,10,7])
    (hfour : (rows.getD (base+53) []).getD 3 0=4) : False := by
  obtain ⟨w,a,b,c,e,p⟩ :=
    Terminal53SevenReturn.caps_phase53_seven_return_profile width rows hc base hb hentry
  obtain ⟨s,t,u,v,d,q⟩ :=
    Terminal53IncomingBounds.caps_phase52_incoming53_profile width rows hc base hb
  exact profile_four_excluded width rows hc base hb hentry w a b c e p s t u v d q hfour

structure ActualProfile (rows : List (List Nat)) (base : Nat) : Prop where
  seven : ∃ w : Fin 19, ∃ a b c d : Fin 2,
    Terminal53SevenReturn.ActualProfile rows base w a b c d
  incoming52 : ∃ s t u v : Fin 19, ∃ d : Fin 2,
    Terminal53IncomingBounds.ActualProfile rows base s t u v d
  incoming56 : ∃ z : Fin 10, ∃ x w : Fin 19, ∃ c d : Fin 2,
    Terminal56FifteenProfile.IncomingProfile rows base z x w c d
  five : (rows.getD (base+57) []).getD 2 0=5 →
    ∃ z : Fin 10, ∃ x w : Fin 19, ∃ c d : Fin 2,
      Terminal56FifteenProfile.FiveProfile rows base z x w c d
  five_future : (rows.getD (base+57) []).getD 2 0=5 →
    Terminal57FiveReturnGlobal.ActualProfile rows base
  source52_fourth : (rows.getD (base+52) []).getD 3 0=5 ∨
    (rows.getD (base+52) []).getD 3 0=14
  fourth53 : (rows.getD (base+53) []).getD 3 0∈[6,8,9]

/-- The original caller is unchanged. Both incoming52 and all accepted
seven-return/fifteen-source/five-future histories remain available. -/
theorem caps_phase53_seven_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+53) []).take 3=[12,10,7]) :
    ActualProfile rows base := by
  obtain ⟨w,a,b,c,e,p⟩ :=
    Terminal53SevenReturn.caps_phase53_seven_return_profile width rows hc base hb hentry
  obtain ⟨s,t,u,v,d,q⟩ :=
    Terminal53IncomingBounds.caps_phase52_incoming53_profile width rows hc base hb
  have ports := profile_ports rows base s t u v d q hentry
  have notfour : (rows.getD (base+53) []).getD 3 0≠4 :=
    profile_four_excluded width rows hc base hb hentry w a b c e p s t u v d q
  have old : (rows.getD (base+53) []).getD 3 0∈[1,2,4,6,8,9] := by
    rw [←p.wval]
    exact (Terminal53SevenReturn.selected_values _ _ _ _ _ p.selection).1
  have values : (rows.getD (base+53) []).getD 3 0∈[6,8,9] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at old ⊢
    have lower := ports.2.1
    omega
  have source52 : (rows.getD (base+52) []).getD 3 0=5 ∨
      (rows.getD (base+52) []).getD 3 0=14 := by
    rw [←q.uval]
    exact ports.1
  exact {
    seven := ⟨w,a,b,c,e,p⟩,
    incoming52 := ⟨s,t,u,v,d,q⟩,
    incoming56 := Terminal56FifteenProfile.caps_phase56_fifteen_incoming_profile
      width rows hc base hb p.triple56,
    five := fun hfive => Terminal56FifteenProfile.caps_phase57_five_correlated_profile
      width rows hc base hb hfive,
    five_future := fun hfive => Terminal57FiveReturnGlobal.caps_phase57_five_return_profile
      width rows hc base hb hfive,
    source52_fourth := source52,
    fourth53 := values }

theorem caps_phase53_seven_fourth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+53) []).take 3=[12,10,7]) :
    (rows.getD (base+53) []).getD 3 0∈[6,8,9] :=
  (caps_phase53_seven_incoming_profile width rows hc base hb hentry).fourth53

/-- Exact source54 entry for the separate source56-fourth-ten closure.
No next-column assertion is added here. -/
theorem caps_phase53_seven_ten_source54
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+53) []).take 3=[12,10,7])
    (hten : (rows.getD (base+56) []).getD 3 0=10) :
    (rows.getD (base+53) []).take 4=[12,10,7,9] ∧
    (rows.getD (base+54) []).take 4=[5,1,15,18] ∧
    highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4=0 := by
  obtain ⟨w,a,b,c,d,p⟩ :=
    Terminal53SevenReturn.caps_phase53_seven_return_profile width rows hc base hb hentry
  have ten : (Terminal53SevenReturn.row56 w a b c).getD 3 0=10 :=
    (take_value _ _ 4 3 (by decide) p.q56).symm.trans hten
  have chosen := ten_source _ _ _ _ _ p.selection ten
  have q53 : (rows.getD (base+53) []).take 4=[12,10,7,9] := by
    simpa only [chosen.1] using p.q53
  have q54 : (rows.getD (base+54) []).take 4=[5,1,15,18] := by
    have image := p.q54
    unfold Terminal53SevenReturn.row54 at image
    rw [chosen.1,chosen.2.1] at image
    exact image
  exact ⟨q53,q54,p.ccut.symm.trans chosen.2.2.1⟩

#print axioms caps_phase53_seven_fourth_lower
#print axioms caps_phase53_seven_four_excluded
#print axioms caps_phase53_seven_incoming_profile
#print axioms caps_phase53_seven_fourth_values
#print axioms caps_phase53_seven_ten_source54
end W20ScalarT240.Terminal53SevenIncoming
