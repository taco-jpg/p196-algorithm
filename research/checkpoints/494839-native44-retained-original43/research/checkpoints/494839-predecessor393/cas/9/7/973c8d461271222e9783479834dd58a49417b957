import P196.W20ScalarT240.Terminal13TwelveSixthActual
import P196.W20ScalarT240.Terminal13HighTwelveFuture
import P196.W20ScalarT240.Terminal17ElevenLowInlet
import P196.W20ScalarT240.Terminal21ThirteenHighActual

namespace W20ScalarT240.Terminal13HighForcedFuture
open ColumnNormalization Terminal13TwelveSixth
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

theorem caps_low11_high13_cut17_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=1 := by
  have hw := Terminal11LowWidthBoundary.caps_low11_width_six width rows hc base hb k11 hentry
  obtain ⟨x,y,a,b,c,d,e,f,p⟩ :=
    caps_high13_sixth_seventh_profile width rows hc base hb k11 hentry h13one
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (by omega))
  have bit := ports17.2.2.2.2.1 4
  rcases (by omega :
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=0 ∨
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=1) with zero | one
  · exact False.elim (Terminal17ElevenLowInlet.caps_phase17_eleven_low_inlet_excluded
      width rows hc base hb (by omega) (fifth17 x.val a.val b.val c.val d.val)
      p.q17five (fifth17_lower x.val a.val b.val c.val d.val) zero)
  · exact one

theorem caps_low11_high13_cut21_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3=0 := by
  have one := caps_low11_high13_cut17_one width rows hc base hb k11 hentry h13one
  have sel := Terminal13HighTwelveFuture.caps_low11_high13_selected_twelve
    width rows hc base hb k11 hentry h13one
  have q21 : (rows.getD (base+21) []).take 3=[9,5,13] := by
    rcases sel.2 with low | high
    · have zero := low.1
      omega
    · exact high.2.2.2.2
  have hw := Terminal11LowWidthBoundary.caps_low11_width_six width rows hc base hb k11 hentry
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (by omega))
  have bit := ports21.2.2.2.2.1 3
  rcases (by omega :
      highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3=0 ∨
      highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3=1) with zero | high
  · exact zero
  · exact False.elim (Terminal21ThirteenHigh.caps_phase21_thirteen_high_excluded
      width rows hc base hb (by omega) q21 high)

structure ForcedFuture (rows : List (List Nat)) (base : Nat) : Prop where
  cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=1
  cut19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 4=0
  cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3=0
  cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 3=1
  q18 : (rows.getD (base+18) []).take 4=[1,15,17,3]
  q19 : (rows.getD (base+19) []).take 4=[6,7,14,11]
  q20 : (rows.getD (base+20) []).take 4=[12,15,9,3]
  q21 : (rows.getD (base+21) []).take 3=[9,5,13]
  q22 : (rows.getD (base+22) []).take 3=[18,11,6]
  q23 : (rows.getD (base+23) []).take 3=[16,11,8]
  q24 : (rows.getD (base+24) []).take 3=[14,3,18]
  q25 : (rows.getD (base+25) []).take 2=[8,12]

theorem caps_low11_high13_forced_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    ForcedFuture rows base := by
  have one := caps_low11_high13_cut17_one width rows hc base hb k11 hentry h13one
  have zero := caps_low11_high13_cut21_zero width rows hc base hb k11 hentry h13one
  have selected := Terminal13HighTwelveFuture.caps_low11_high13_selected_twelve
    width rows hc base hb k11 hentry h13one
  rcases selected.2 with low | sel
  · have bad := low.1
    omega
  · have value21 : (rows.getD (base+21) []).getD 2 0=13 :=
      take_value _ _ 3 2 (by decide) sel.2.2.2.2
    have future := Terminal13HighTwelveFuture.caps_low11_high13_three_futures
      width rows hc base hb k11 hentry h13one
    rcases future with f | f | f
    · have bad := f.1
      omega
    · exact {
        cut17 := one
        cut19 := selected.1
        cut21 := zero
        cut23 := f.2.2.1
        q18 := sel.2.1
        q19 := sel.2.2.1
        q20 := sel.2.2.2.1
        q21 := sel.2.2.2.2
        q22 := f.2.2.2.1
        q23 := f.2.2.2.2.1
        q24 := f.2.2.2.2.2.1
        q25 := f.2.2.2.2.2.2 }
    · have bad := f.2.1
      omega

#print axioms caps_low11_high13_cut17_one
#print axioms caps_low11_high13_cut21_zero
#print axioms caps_low11_high13_forced_future
end W20ScalarT240.Terminal13HighForcedFuture
