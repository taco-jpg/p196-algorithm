import P196.W20ScalarT240.Terminal17ElevenHighFifthAlgebra
import P196.W20ScalarT240.Terminal21ThirteenLowFourthActual
import P196.W20ScalarT240.Terminal13HighForcedFuture
import P196.W20ScalarT240.Terminal13TwelveSixthActual

namespace W20ScalarT240.Terminal17ElevenHighFifth
open ColumnNormalization ActualPrefixForward ExceptionalPrefix Terminal76Boundary
open Terminal17ElevenLowInlet
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤52) : base+s<240 := by
  rcases hb with rfl | rfl | rfl <;> omega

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

/-- The five inlets belong respectively to phase17/18/19/20 cut5 and phase21 cut4. -/
def ActualProfile (rows : List (List Nat)) (base : Nat) : Prop :=
  Profile ((rows.getD (base+17) []).getD 4 0)
    (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5)
    (highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 5)
    (highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 5)
    (highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 5)
    (highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4)
    ((rows.getD (base+18) []).take 5) ((rows.getD (base+19) []).take 5)
    ((rows.getD (base+20) []).take 5) ((rows.getD (base+21) []).take 4)

theorem caps_low11_high13_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    ActualProfile rows base := by
  have hw6 := Terminal11LowWidthBoundary.caps_low11_width_six
    width rows hc base hb k11 hentry
  have hw5 : 5≤width := by omega
  have hw4 : 4≤width := by omega
  have future := Terminal13HighForcedFuture.caps_low11_high13_forced_future
    width rows hc base hb k11 hentry h13one
  obtain ⟨x,y,a0,b0,c0,d0,e0,f0,p⟩ :=
    Terminal13TwelveSixth.caps_high13_sixth_seventh_profile
      width rows hc base hb k11 hentry h13one
  let v : Nat := Terminal13TwelveSixth.fifth17 x.val a0.val b0.val c0.val d0.val
  have q17 : (rows.getD (base+17) []).take 5=[10,7,8,11,v] := p.q17five
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  have vb : v≤18 := ports17.2.2.1 v (List.mem_of_mem_take (by rw [q17]; simp))
  let V : Fin 19 := ⟨v,by omega⟩
  have value17 : (rows.getD (base+17) []).getD 4 0=v :=
    take_value _ _ 5 4 (by decide) q17
  obtain ⟨a,aa,e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 5 (by decide) hw5 5 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) [])
      (scalarCarry (base+17)) 5 := aa
  have rec17 := highCarryAt_eq (rows.getD (base+17) [])
    (scalarCarry (base+17)) 4 (by rw [ports17.1]; omega)
  rw [value17,←acut] at rec17
  have gate17 : (V.val+a.val)/10=1 := rec17.symm.trans future.cut17
  have q18 : (rows.getD (base+18) []).take 5=row18 V a := by
    change (rows.getD (base+18) []).take 5=
      (step 17 ((rows.getD (base+17) []).take 5) a.val).take 5 at e17
    simpa only [q17,row18] using e17
  obtain ⟨b,ba,e18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 5 (by decide) hw5 5 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+18) [])
      (scalarCarry (base+18)) 5 := ba
  have q19 : (rows.getD (base+19) []).take 5=row19 V a b := by
    change (rows.getD (base+19) []).take 5=
      (step 18 ((rows.getD (base+18) []).take 5) b.val).take 5 at e18
    simpa only [q18,row19] using e18
  obtain ⟨c,ca,e19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 5 (by decide) hw5 5 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+19) [])
      (scalarCarry (base+19)) 5 := ca
  have q20 : (rows.getD (base+20) []).take 5=row20 V a b c := by
    change (rows.getD (base+20) []).take 5=
      (step 19 ((rows.getD (base+19) []).take 5) c.val).take 5 at e19
    simpa only [q19,row20] using e19
  obtain ⟨d,da,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 5 (by decide) hw5 4 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+20) [])
      (scalarCarry (base+20)) 5 := da
  have q21 : (rows.getD (base+21) []).take 4=row21 V a b c d := by
    change (rows.getD (base+21) []).take 4=
      (step 20 ((rows.getD (base+20) []).take 5) d.val).take 4 at e20
    simpa only [q20,row21] using e20
  have value19 : (rows.getD (base+19) []).getD 4 0=(row19 V a b).getD 4 0 :=
    take_value _ _ 5 4 (by decide) q19
  have len19 := (edge_ports width (base+19) _ _
    (actual_edge width rows hc (base+19) (phase_lt base 19 hb (by decide)))).1
  have rec19 := highCarryAt_eq (rows.getD (base+19) [])
    (scalarCarry (base+19)) 4 (by rw [len19]; omega)
  rw [value19,←ccut] at rec19
  have gate19 : ((row19 V a b).getD 4 0+c.val)/10=0 :=
    rec19.symm.trans future.cut19
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  let ebit : Nat := highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4
  have eb : ebit≤1 := ports21.2.2.2.2.1 4
  let e : Fin 2 := ⟨ebit,by omega⟩
  have ecut : e.val=highCarryAt (rows.getD (base+21) [])
      (scalarCarry (base+21)) 4 := rfl
  have value21 : (rows.getD (base+21) []).getD 3 0=(row21 V a b c d).getD 3 0 :=
    take_value _ _ 4 3 (by decide) q21
  have cover21 := Terminal21ThirteenLowFourth.caps_phase21_thirteen_low_fourth_cover
    width rows hc base hb hw4 future.q21 future.cut21
  rw [value21,←ecut] at cover21
  have checked := certificate V a b c d e gate17 gate19 cover21
  unfold ActualProfile
  simpa only [value17,q18,q19,q20,q21,acut,bcut,ccut,dcut,ecut] using checked

theorem caps_low11_high13_fifth_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    Terminal13TwelveConditional.FiveValues ((rows.getD (base+17) []).getD 4 0) := by
  exact profile_fifth_cover _ _ _ _ _ _ _ _ _ _
    (caps_low11_high13_fifth_profile width rows hc base hb k11 hentry h13one)

#print axioms caps_low11_high13_fifth_profile
#print axioms caps_low11_high13_fifth_cover
end W20ScalarT240.Terminal17ElevenHighFifth
