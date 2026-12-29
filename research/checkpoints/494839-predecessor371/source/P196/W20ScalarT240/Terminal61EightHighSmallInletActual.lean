import Lean
import P196.W20ScalarT240.Terminal61EightHighSmallInletAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenLowFutureClosed

namespace W20ScalarT240.Terminal61EightHighSmallInlet
open ColumnNormalization Terminal61EightHighFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196High61CutTwo" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_cut_two_five)
elab "p196High61Shift62" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.no_shift62)
elab "p196High61Move64" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.no_move64)

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤69) : base+s<240 := by
  omega

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

/-- Exact accepted private transport proofs are referenced, while the
new inlet exclusion retains the entire accepted High61 profile. -/
theorem profile_small_inlet_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (w x : Fin 19) (a b c d k : Fin 2)
    (p : Terminal61EightHighFifth.ActualProfile width rows base w x a b c d k)
    (hw : w.val=16)
    (hcase : (x.val=8 ∧ a.val=1) ∨ (x.val=9 ∧ a.val=0)) : False := by
  have ew : w=(16 : Fin 19) := Fin.ext hw
  subst w
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤7) p.width_seven
  obtain ⟨u,y,t,A,B,C,D,E,F,G,H,old⟩ := p.prior
  obtain ⟨Y61,Z61,A61,B62,C63,D64,third61⟩ := old.future.later61.earlier61
  obtain ⟨e2,f2,g2,h2,two61⟩ := third61.earlier61
  have oldCut63 : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 2=1 :=
    two61.carry63_eq.symm.trans two61.carry63_one
  have oldCut64 : highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 2=0 :=
    two61.carry64_eq.symm.trans two61.carry64_zero
  have gate63 : CutTwo (row63 16 x a b) c.val=1 :=
    (p196High61CutTwo width rows hc (base+63)
      (phase_lt base 63 hb (by decide)) hw5 _ p.q63 c p.ccut).symm.trans oldCut63
  have gate64 : CutTwo (row64 16 x a b c) d.val=0 :=
    (p196High61CutTwo width rows hc (base+64)
      (phase_lt base 64 hb (by decide)) hw5 _ p.q64 d p.dcut).symm.trans oldCut64
  have actual65 : (rows.getD (base+65) []).take 2=[5,13] := by
    simpa only [List.take_take] using congrArg (List.take 2) p.later65.entry
  have reduced65 : (rows.getD (base+65) []).take 2=
      (row65 16 x a b c d).take 2 := by
    simpa only [List.take_take] using congrArg (List.take 2) p.q65
  have head65 : (row65 16 x a b c d).take 2=[5,13] :=
    reduced65.symm.trans actual65
  have vthird := take_value _ _ 4 2 (by decide) p.q65
  have vfourth := take_value _ _ 4 3 (by decide) p.q65
  have port65 : Terminal65ThirteenFourthPorts.Port
      ((row65 16 x a b c d).getD 2 0) ((row65 16 x a b c d).getD 3 0) k.val := by
    simpa only [vthird,vfourth,p.kcut] using p.later65.port
  have no62 := p196High61Shift62 width rows hc base hb hw5 _
    p.q62 b c p.bcut p.ccut
  have no64 := p196High61Move64 width rows hc base hb hw5 _
    p.q64 d k p.dcut p.kcut
  exact small_inlet_excluded x a b c d k hcase gate63 gate64 head65 port65 no62 no64

theorem caps_phase56_six_sixteen_small_inlets
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hw : (rows.getD (base+61) []).getD 3 0=16) :
    ¬ (((rows.getD (base+61) []).getD 4 0=8 ∧
          highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=1) ∨
       ((rows.getD (base+61) []).getD 4 0=9 ∧
          highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=0)) := by
  intro hbad
  obtain ⟨w,x,a,b,c,d,k,p⟩ :=
    Terminal56SixSixteenLowFutureClosed.caps_phase56_six_sixteen_high_profile
      width rows hc base hb h56 h16
  have caseValues : (x.val=8 ∧ a.val=1) ∨ (x.val=9 ∧ a.val=0) := by
    simpa only [p.xval,p.acut] using hbad
  exact profile_small_inlet_excluded width rows hc base hb
    w x a b c d k p (p.wval.trans hw) caseValues

#print axioms profile_small_inlet_excluded
#print axioms caps_phase56_six_sixteen_small_inlets
end W20ScalarT240.Terminal61EightHighSmallInlet
