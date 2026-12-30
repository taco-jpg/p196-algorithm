import P196.W20ScalarT240.Terminal17SixteenSixthFutureAlgebra
import P196.W20ScalarT240.Terminal17HighSixthActual
import P196.W20ScalarT240.Terminal25ElevenFourthActual

namespace W20ScalarT240.Terminal17SixteenSixthFuture
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem caps_low11_high13_sixteen_phase22
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=16) :
    (rows.getD (base+22) []).take 5=[18,11,6,9,9] ∧
    highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 5=0 := by
  obtain ⟨j,x,a,b,c,d,e,f,p⟩ := Terminal17HighSixth.caps_low11_high13_sixth_profile
    width rows hc base hb k11 hentry h13one
  have j4 : j=4 := index_sixteen j (p.jval.trans hv)
  subst j
  have pairs := Terminal17HighSixth.cover_sixteen x.val a.val p.cover
  have choice : ∃ i : Fin 2, x=xChoice i ∧ a=aChoice i := by
    rcases pairs with ⟨hx,ha⟩ | ⟨hx,ha⟩
    · refine ⟨0,?_,?_⟩
      · apply Fin.ext
        change x.val=0
        exact hx
      · apply Fin.ext
        change a.val=1
        exact ha
    · refine ⟨1,?_,?_⟩
      · apply Fin.ext
        change x.val=5
        exact hx
      · apply Fin.ext
        change a.val=0
        exact ha
  obtain ⟨i,hx,ha⟩ := choice
  rw [hx,ha] at p
  have r := certificate i b c d e f p.gate21cover p.gate22
  exact ⟨p.q22.trans r.2.2.2.2.2.2,p.fcut.symm.trans r.2.2.1⟩

theorem caps_phase22_1811699_zero_phase25
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (hentry : (rows.getD (base+22) []).take 5=[18,11,6,9,9])
    (hcut : highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 5=0) :
    ∃ g : Fin 2,
      g.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5 ∧
      (rows.getD (base+25) []).take 4=[8,12,11,10+g.val] := by
  obtain ⟨a,aa,e22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 5 (by decide) hw 5 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+22) [])
      (scalarCarry (base+22)) 5 := aa
  have a0 : a.val=0 := acut.trans hcut
  have q23 : (rows.getD (base+23) []).take 5=[16,11,8,15,18] := by
    change (rows.getD (base+23) []).take 5=
      (step 22 ((rows.getD (base+22) []).take 5) a.val).take 5 at e22
    rw [hentry,a0] at e22
    exact e22.trans (final_trace 0 0).1
  obtain ⟨g,ga,e23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 5 (by decide) hw 5 (by decide)
  have gcut : g.val=highCarryAt (rows.getD (base+23) [])
      (scalarCarry (base+23)) 5 := ga
  have q24 : (rows.getD (base+24) []).take 5=[14,3,18,11,17+g.val] := by
    change (rows.getD (base+24) []).take 5=
      (step 23 ((rows.getD (base+23) []).take 5) g.val).take 5 at e23
    rw [q23] at e23
    exact e23.trans (final_trace g 0).2.1
  obtain ⟨h,ha,e24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 5 (by decide) hw 4 (by decide)
  have hcut : h.val=highCarryAt (rows.getD (base+24) [])
      (scalarCarry (base+24)) 5 := ha
  have q25 : (rows.getD (base+25) []).take 4=[8,12,11,10+g.val] := by
    change (rows.getD (base+25) []).take 4=
      (step 24 ((rows.getD (base+24) []).take 5) h.val).take 4 at e24
    rw [q24] at e24
    exact e24.trans (final_trace g h).2.2
  exact ⟨g,gcut,q25⟩

theorem caps_low11_high13_sixteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=16) : False := by
  have hw6 := Terminal11LowWidthBoundary.caps_low11_width_six
    width rows hc base hb k11 hentry
  obtain ⟨q22,h22⟩ := caps_low11_high13_sixteen_phase22
    width rows hc base hb k11 hentry h13one hv
  obtain ⟨g,gcut,q25⟩ := caps_phase22_1811699_zero_phase25
    width rows hc base hb (by omega) q22 h22
  exact Terminal25ElevenFourth.caps_phase25_81211_ten_add_excluded
    width rows hc base hb (by omega) g q25

theorem caps_low11_high13_four_fifths
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    (rows.getD (base+17) []).getD 4 0=10 ∨
    (rows.getD (base+17) []).getD 4 0=11 ∨
    (rows.getD (base+17) []).getD 4 0=14 ∨
    (rows.getD (base+17) []).getD 4 0=15 := by
  have cover := Terminal17ElevenHighFifth.caps_low11_high13_fifth_cover
    width rows hc base hb k11 hentry h13one
  have ne16 := caps_low11_high13_sixteen_excluded
    width rows hc base hb k11 hentry h13one
  rcases cover with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact (ne16 h).elim

#print axioms caps_low11_high13_sixteen_phase22
#print axioms caps_phase22_1811699_zero_phase25
#print axioms caps_low11_high13_sixteen_excluded
#print axioms caps_low11_high13_four_fifths
end W20ScalarT240.Terminal17SixteenSixthFuture
