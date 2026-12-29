import P196.W20ScalarT240.Terminal53SevenIncomingActual
import P196.W20ScalarT240.Terminal56FifteenTenClosedActual

namespace W20ScalarT240.Terminal53SevenRefined
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem nine_forces_ten (x a c w z : Nat)
    (h : Terminal53SevenReturn.Selection x a c w z) (hx : x=9) : w=10 := by
  simp only [Terminal53SevenReturn.Selection,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩
  all_goals omega

private theorem remaining_selected (x a c w z : Nat)
    (h : Terminal53SevenReturn.Selection x a c w z) (hx : x∈[6,8]) :
    (x,a,c,w,z)∈[(6,0,1,9,5),(6,1,1,1,7),(8,1,1,9,5)] := by
  simp only [Terminal53SevenReturn.Selection,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩
  all_goals simp_all

structure ActualProfile (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal53SevenIncoming.ActualProfile rows base
  fourth53 : (rows.getD (base+53) []).getD 3 0∈[6,8]
  correlated :
    ((rows.getD (base+53) []).getD 3 0,
      highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4,
      highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4,
      (rows.getD (base+56) []).getD 3 0,
      (rows.getD (base+57) []).getD 2 0)∈
        [(6,0,1,9,5),(6,1,1,1,7),(8,1,1,9,5)]

/-- This is a thin original-caller join. The full incomingSeven history
is preserved; the separate pending global source56-ten obstruction is reused. -/
theorem caps_phase53_seven_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry53 : (rows.getD (base+53) []).take 3=[12,10,7]) :
    ActualProfile rows base := by
  have prior := Terminal53SevenIncoming.caps_phase53_seven_incoming_profile
    width rows hc base hb entry53
  obtain ⟨w,a,b,c,d,p⟩ := prior.seven
  have value56 : (rows.getD (base+56) []).getD 3 0=
      (Terminal53SevenReturn.row56 w a b c).getD 3 0 :=
    take_value _ _ 4 3 (by decide) p.q56
  have value57 : (rows.getD (base+57) []).getD 2 0=
      (Terminal53SevenReturn.row57 w a b c d).getD 2 0 :=
    take_value _ _ 3 2 (by decide) p.q57
  have notnine : (rows.getD (base+53) []).getD 3 0≠9 := by
    intro nine
    have scalar := nine_forces_ten _ _ _ _ _ p.selection (p.wval.trans nine)
    have ten : (rows.getD (base+56) []).getD 3 0=10 := value56.trans scalar
    obtain ⟨z55,x55,w56,c55,d56,inc⟩ := prior.incoming56
    have wten : w56.val=10 := inc.moving.wval.trans ten
    have entry56 : (rows.getD (base+56) []).take 4=[14,12,15,10] := by
      simpa only [wten] using inc.moving.q56
    exact Terminal56FifteenTenClosed.caps_phase56_fifteen_ten_excluded
      width rows hc base hb entry56
  have values : (rows.getD (base+53) []).getD 3 0∈[6,8] := by
    have old := prior.fourth53
    simp only [List.mem_cons,List.not_mem_nil,or_false] at old ⊢
    omega
  have wvalues : w.val∈[6,8] := by
    rw [p.wval]
    exact values
  have chosen := remaining_selected _ _ _ _ _ p.selection wvalues
  have correlated :
      ((rows.getD (base+53) []).getD 3 0,
        highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4,
        highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4,
        (rows.getD (base+56) []).getD 3 0,
        (rows.getD (base+57) []).getD 2 0)∈
          [(6,0,1,9,5),(6,1,1,1,7),(8,1,1,9,5)] := by
    simpa only [p.wval,p.acut,p.ccut,←value56,←value57] using chosen
  exact { prior := prior, fourth53 := values, correlated := correlated }

theorem caps_phase53_seven_six_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry53 : (rows.getD (base+53) []).take 3=[12,10,7]) :
    (rows.getD (base+53) []).getD 3 0∈[6,8] :=
  (caps_phase53_seven_refined_profile width rows hc base hb entry53).fourth53

#print axioms caps_phase53_seven_refined_profile
#print axioms caps_phase53_seven_six_eight
end W20ScalarT240.Terminal53SevenRefined
