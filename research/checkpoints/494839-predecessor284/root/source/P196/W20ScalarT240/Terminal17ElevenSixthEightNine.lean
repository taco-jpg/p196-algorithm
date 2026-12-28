import P196.W20ScalarT240.Terminal17ElevenEarlySixthActual
import P196.W20ScalarT240.Terminal17ElevenReturnClosed
import P196.W20ScalarT240.Terminal25OtherFourthActual

namespace W20ScalarT240.Terminal17ElevenEarlySixth
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have h : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using h

private theorem small_fourth (g : Fin 2) (h : 11≤7+g.val) : False := by
  have bound := g.isLt
  omega

private theorem remaining_values (x : Nat) (lo : 5≤x) (hi : x≤9)
    (h5 : x≠5) (h6 : x≠6) (h7 : x≠7) : x=8 ∨ x=9 := by omega

theorem caps_phase21_951379_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (q21 : (rows.getD (base+21) []).take 5=[9,5,13,7,9])
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=0) : False := by
  obtain ⟨e,eraw,t21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 5 (by decide) hw 5 (by decide)
  have ecut : e.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5 := eraw
  have e0 : e.val=0 := ecut.trans cut21
  have q22 : (rows.getD (base+22) []).take 5=[18,11,6,15,18] := by
    change (rows.getD (base+22) []).take 5=
      (step 21 ((rows.getD (base+21) []).take 5) e.val).take 5 at t21
    rw [q21,e0] at t21
    exact t21.trans (nine_tail_rows 0 0 0).1
  obtain ⟨f,_fraw,t22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 5 (by decide) hw 5 (by decide)
  have q23 : (rows.getD (base+23) []).take 5=[16,11,8,12,15] := by
    change (rows.getD (base+23) []).take 5=
      (step 22 ((rows.getD (base+22) []).take 5) f.val).take 5 at t22
    rw [q22] at t22
    exact t22.trans (nine_tail_rows f 0 0).2.1
  obtain ⟨g,_graw,t23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 5 (by decide) hw 5 (by decide)
  have q24 : (rows.getD (base+24) []).take 5=[14,3,18,5,11+g.val] := by
    change (rows.getD (base+24) []).take 5=
      (step 23 ((rows.getD (base+23) []).take 5) g.val).take 5 at t23
    rw [q23] at t23
    exact t23.trans (nine_tail_rows f g 0).2.2.1
  obtain ⟨h,_hraw,t24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 5 (by decide) hw 4 (by decide)
  have q25 : (rows.getD (base+25) []).take 4=[8,12,14,7+g.val] := by
    change (rows.getD (base+25) []).take 4=
      (step 24 ((rows.getD (base+24) []).take 5) h.val).take 4 at t24
    rw [q24] at t24
    exact t24.trans (nine_tail_rows f g h).2.2.2
  have q25three : (rows.getD (base+25) []).take 3=[8,12,14] := by
    have cropped := congrArg (fun q : List Nat => q.take 3) q25
    simpa only [List.take_take] using cropped
  have profile := Terminal25OtherFourth.caps_phase25_fourteen_profile
    width rows hc base hb (Nat.le_trans (by decide : 4≤5) hw) q25three
  have lower := fourteen_lower _ _ _ _ _ _ _ _ _ profile
  have value25 : (rows.getD (base+25) []).getD 3 0=7+g.val :=
    take_value _ _ 4 3 (by decide) q25
  rw [value25] at lower
  exact small_fourth g lower

theorem caps_low11_high13_eleven_sixth_six_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11)
    (hsix : (rows.getD (base+17) []).getD 5 0=6) : False := by
  have hw := Terminal11LowWidthBoundary.caps_low11_width_six
    width rows hc base hb k11 hentry
  obtain ⟨j,x,a,b,c,d,e,f,p⟩ := Terminal17HighSixth.caps_low11_high13_sixth_profile
    width rows hc base hb k11 hentry h13one
  have j1 : j=1 := Terminal17ElevenSixth.index_eleven j (p.jval.trans hv)
  subst j
  have x6 : x=(6 : Fin 19) := Fin.ext (p.xval.trans hsix)
  rw [x6] at p
  have links := Terminal17ElevenReturn.caps_low11_high13_eleven_return_cuts
    width rows hc base hb k11 hentry h13one hv
  have equal :
      ((Terminal17HighSixth.row21 1 6 a b c d).getD 4 0+e.val)/10=
      ((Terminal17HighSixth.row19 1 6 a b).getD 5 0+c.val)/10 :=
    p.inner21.symm.trans (links.1.trans p.inner19)
  have result := six_gate a b c d e equal
  exact caps_phase21_951379_zero_excluded width rows hc base hb
    (Nat.le_trans (by decide : 5≤6) hw) (p.q21.trans result.2.2.2)
    (p.ecut.symm.trans result.2.2.1)

theorem caps_low11_high13_eleven_sixth_seven_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11)
    (hseven : (rows.getD (base+17) []).getD 5 0=7) : False := by
  obtain ⟨j,x,a,b,c,d,e,f,p⟩ := Terminal17HighSixth.caps_low11_high13_sixth_profile
    width rows hc base hb k11 hentry h13one
  have j1 : j=1 := Terminal17ElevenSixth.index_eleven j (p.jval.trans hv)
  subst j
  have x7 : x=(7 : Fin 19) := Fin.ext (p.xval.trans hseven)
  rw [x7] at p
  have links := Terminal17ElevenReturn.caps_low11_high13_eleven_return_cuts
    width rows hc base hb k11 hentry h13one hv
  exact seven_incompatible a b c d e (p.inner21.symm.trans (links.1.trans p.inner19))

theorem caps_low11_high13_eleven_sixth_eight_or_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11) :
    (rows.getD (base+17) []).getD 5 0=8 ∨ (rows.getD (base+17) []).getD 5 0=9 := by
  exact remaining_values _
    (caps_low11_high13_eleven_sixth_lower width rows hc base hb k11 hentry h13one hv)
    (Terminal17ElevenSixth.caps_low11_high13_eleven_sixth_upper width rows hc base hb
      k11 hentry h13one hv)
    (caps_low11_high13_eleven_sixth_five_excluded width rows hc base hb k11 hentry h13one hv)
    (caps_low11_high13_eleven_sixth_six_excluded width rows hc base hb k11 hentry h13one hv)
    (caps_low11_high13_eleven_sixth_seven_excluded width rows hc base hb k11 hentry h13one hv)

theorem caps_low11_high13_eleven_sixth_cut_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11) :
    (((rows.getD (base+17) []).getD 5 0=8 ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=1) ∨
     ((rows.getD (base+17) []).getD 5 0=9 ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=0)) ∧
    highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 5=1 := by
  have cover := caps_low11_high13_eleven_sixth_eight_or_nine
    width rows hc base hb k11 hentry h13one hv
  obtain ⟨j,x,a,b,c,d,e,f,p⟩ := Terminal17HighSixth.caps_low11_high13_sixth_profile
    width rows hc base hb k11 hentry h13one
  have j1 : j=1 := Terminal17ElevenSixth.index_eleven j (p.jval.trans hv)
  subst j
  have small : x.val=8 ∨ x.val=9 := by simpa only [p.xval] using cover
  have selected := eight_nine_source_cut x.val a.val p.cover small
  rcases selected with ⟨x8,a1⟩ | ⟨x9,a0⟩
  · have cut : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 5=1 := by
      have xe : x=(8 : Fin 19) := Fin.ext x8
      have ae : a=(1 : Fin 2) := Fin.ext a1
      have inner := p.inner19
      rw [xe,ae] at inner
      exact inner.trans (eight_nine_cut19 b c).1
    exact ⟨Or.inl ⟨p.xval.symm.trans x8,p.acut.symm.trans a1⟩,cut⟩
  · have cut : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 5=1 := by
      have xe : x=(9 : Fin 19) := Fin.ext x9
      have ae : a=(0 : Fin 2) := Fin.ext a0
      have inner := p.inner19
      rw [xe,ae] at inner
      exact inner.trans (eight_nine_cut19 b c).2
    exact ⟨Or.inr ⟨p.xval.symm.trans x9,p.acut.symm.trans a0⟩,cut⟩

theorem caps_low11_high13_eleven_return_ten
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11) :
    highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 5=1 ∧
    highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4=1 ∧
    highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 4=0 ∧
    (rows.getD (base+21) []).take 4=[9,5,13,8] ∧
    (rows.getD (base+22) []).take 4=[18,11,6,18] ∧
    (rows.getD (base+23) []).take 4=[16,11,8,15] ∧
    (rows.getD (base+24) []).take 4=[14,3,18,10] ∧
    (rows.getD (base+25) []).take 3=[8,12,10] := by
  have one := (caps_low11_high13_eleven_sixth_cut_profile
    width rows hc base hb k11 hentry h13one hv).2
  have closed := Terminal17ElevenReturn.caps_low11_high13_eleven_return_closed
    width rows hc base hb k11 hentry h13one hv
  rcases closed.reduced with low | high
  · exact False.elim ((by decide : (1 : Nat)≠0) (one.symm.trans low.1))
  · exact high

#print axioms caps_phase21_951379_zero_excluded
#print axioms caps_low11_high13_eleven_sixth_six_excluded
#print axioms caps_low11_high13_eleven_sixth_seven_excluded
#print axioms caps_low11_high13_eleven_sixth_eight_or_nine
#print axioms caps_low11_high13_eleven_sixth_cut_profile
#print axioms caps_low11_high13_eleven_return_ten
end W20ScalarT240.Terminal17ElevenEarlySixth
