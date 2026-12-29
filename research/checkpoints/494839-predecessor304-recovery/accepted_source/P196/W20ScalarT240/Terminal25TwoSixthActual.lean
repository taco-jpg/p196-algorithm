import P196.W20ScalarT240.Terminal25TwoSixthAlgebra
import P196.W20ScalarT240.Terminal13NineReturnTwoActual
import P196.W20ScalarT240.Terminal29TripleFutureActual

namespace W20ScalarT240.Terminal25TwoSixth
open ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤31) : base+s<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hq : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun t : List Nat => t.getD i 0) hq
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem packed_bound (m g : Fin 2) : 2*m.val+g.val<4 := by omega

private theorem no_ten (a k : Nat) (h : Selected 10 a k) : False := by
  rcases selected_sixth 10 a k h with h | h | h
  · exact (by decide : 10≠7) h
  · exact (by decide : 10≠8) h.1
  · exact (by decide : 10≠9) h.1

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (z : Fin 4) (a b c d e f g : Fin 2) : Prop where
  acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6
  bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 6
  ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 6
  dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 6
  ecut : e.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5
  fcut : f.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 5
  gcut : g.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 5
  q25 : (rows.getD (base+25) []).take 6=[8,12,10,1,2,7+z.val]
  q26 : (rows.getD (base+26) []).take 6=row26 z a
  q27 : (rows.getD (base+27) []).take 6=row27 z a b
  q28 : (rows.getD (base+28) []).take 6=row28 z a b c
  q29 : (rows.getD (base+29) []).take 5=row29 z a b c d
  q30 : (rows.getD (base+30) []).take 5=row30 z a b c d e
  q31 : (rows.getD (base+31) []).take 5=row31 z a b c d e f
  cut31three : highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 3=1
  gate31 : ((row31 z a b c d e f).getD 3 0+
    ((row31 z a b c d e f).getD 4 0+g.val)/10)/10=1
  selected : Selected (7+z.val) a.val ((rows.getD (base+29) []).getD 3 0)

theorem caps_phase25_two_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (z : Fin 4)
    (q25 : (rows.getD (base+25) []).take 6=[8,12,10,1,2,7+z.val]) :
    ∃ a b c d e f g : Fin 2, ActualProfile rows base z a b c d e f g := by
  obtain ⟨a,aa,e25⟩ := caps_forward_prefix width rows hc base hb
    25 (by decide) 6 (by decide) (Nat.le_trans (by decide) hw) 6 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6 := aa
  have q26 : (rows.getD (base+26) []).take 6=row26 z a := by
    change (rows.getD (base+26) []).take 6=
      (step 25 ((rows.getD (base+25) []).take 6) a.val).take 6 at e25
    simpa only [q25,row26] using e25
  obtain ⟨b,ba,e26⟩ := caps_forward_prefix width rows hc base hb
    26 (by decide) 6 (by decide) (Nat.le_trans (by decide) hw) 6 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 6 := ba
  have q27 : (rows.getD (base+27) []).take 6=row27 z a b := by
    change (rows.getD (base+27) []).take 6=
      (step 26 ((rows.getD (base+26) []).take 6) b.val).take 6 at e26
    simpa only [q26,row27] using e26
  obtain ⟨c,ca,e27⟩ := caps_forward_prefix width rows hc base hb
    27 (by decide) 6 (by decide) (Nat.le_trans (by decide) hw) 6 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 6 := ca
  have q28 : (rows.getD (base+28) []).take 6=row28 z a b c := by
    change (rows.getD (base+28) []).take 6=
      (step 27 ((rows.getD (base+27) []).take 6) c.val).take 6 at e27
    simpa only [q27,row28] using e27
  obtain ⟨d,da,e28⟩ := caps_forward_prefix width rows hc base hb
    28 (by decide) 6 (by decide) (Nat.le_trans (by decide) hw) 5 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 6 := da
  have q29 : (rows.getD (base+29) []).take 5=row29 z a b c d := by
    change (rows.getD (base+29) []).take 5=
      (step 28 ((rows.getD (base+28) []).take 6) d.val).take 5 at e28
    simpa only [q28,row29] using e28
  obtain ⟨e,ea,e29⟩ := caps_forward_prefix width rows hc base hb
    29 (by decide) 5 (by decide) (Nat.le_trans (by decide) hw) 5 (by decide)
  have ecut : e.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5 := ea
  have q30 : (rows.getD (base+30) []).take 5=row30 z a b c d e := by
    change (rows.getD (base+30) []).take 5=
      (step 29 ((rows.getD (base+29) []).take 5) e.val).take 5 at e29
    simpa only [q29,row30] using e29
  obtain ⟨f,fa,e30⟩ := caps_forward_prefix width rows hc base hb
    30 (by decide) 5 (by decide) (Nat.le_trans (by decide) hw) 5 (by decide)
  have fcut : f.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 5 := fa
  have q31 : (rows.getD (base+31) []).take 5=row31 z a b c d e f := by
    change (rows.getD (base+31) []).take 5=
      (step 30 ((rows.getD (base+30) []).take 5) f.val).take 5 at e30
    simpa only [q30,row31] using e30
  have ports31 := edge_ports width (base+31) _ _
    (actual_edge width rows hc (base+31) (phase_lt base 31 hb (by decide)))
  let g : Fin 2 := ⟨highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 5,
    Nat.lt_succ_of_le (ports31.2.2.2.2.1 5)⟩
  have gcut : g.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 5 := rfl
  have val3 : (rows.getD (base+31) []).getD 3 0=(row31 z a b c d e f).getD 3 0 :=
    take_value _ _ 5 3 (by decide) q31
  have val4 : (rows.getD (base+31) []).getD 4 0=(row31 z a b c d e f).getD 4 0 :=
    take_value _ _ 5 4 (by decide) q31
  have rec4 : highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 4=
      ((row31 z a b c d e f).getD 4 0+g.val)/10 := by
    have rr := highCarryAt_eq (rows.getD (base+31) []) (scalarCarry (base+31)) 4
      (by rw [ports31.1]; exact Nat.lt_of_lt_of_le (by decide : 4<6) hw)
    rw [val4,←gcut] at rr
    exact rr
  have rec3 := highCarryAt_eq (rows.getD (base+31) []) (scalarCarry (base+31)) 3
    (by rw [ports31.1]; exact Nat.lt_of_lt_of_le (by decide : 3<6) hw)
  rw [val3,rec4] at rec3
  have cut31 := Terminal29TripleFuture.caps_phase31_cut3_one width rows hc base hb
  have gate31 : ((row31 z a b c d e f).getD 3 0+
      ((row31 z a b c d e f).getD 4 0+g.val)/10)/10=1 := rec3.symm.trans cut31
  have checked := certificate z a b c d e f g gate31
  have val29 : (rows.getD (base+29) []).getD 3 0=(row29 z a b c d).getD 3 0 :=
    take_value _ _ 5 3 (by decide) q29
  have selected : Selected (7+z.val) a.val ((rows.getD (base+29) []).getD 3 0) := by
    rw [val29]
    exact checked
  exact ⟨a,b,c,d,e,f,g,{
    acut := acut, bcut := bcut, ccut := ccut, dcut := dcut,
    ecut := ecut, fcut := fcut, gcut := gcut,
    q25 := q25, q26 := q26, q27 := q27, q28 := q28,
    q29 := q29, q30 := q30, q31 := q31,
    cut31three := cut31, gate31 := gate31, selected := selected }⟩

theorem caps_phase25_two_sixth_ten_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (hentry : (rows.getD (base+25) []).take 6=[8,12,10,1,2,10]) : False := by
  obtain ⟨a,b,c,d,e,f,g,p⟩ := caps_phase25_two_sixth_profile
    width rows hc base hb hw 3 hentry
  exact no_ten a.val _ p.selected

def OriginalProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop :=
  ∃ p q r s j u v w h : Fin 2,
    Terminal13NineReturnTwo.ActualProfile rows base k11 p q r s j u v w h ∧
    ∃ z : Fin 4, ∃ a b c d e f g : Fin 2,
      z.val=2*(Terminal13NineReturnTwo.mode p r).val+w.val ∧
      ActualProfile rows base z a b c d e f g

theorem caps_low11_phase13_seven_eleven_nine_two_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=9) :
    11≤width ∧ OriginalProfile rows base k11 := by
  obtain ⟨hw,p,q,r,s,j,u,v,w,h,prior⟩ :=
    Terminal13NineReturnTwo.caps_low11_phase13_seven_eleven_nine_two_profile
      width rows hc base hb k11 hentry hfifth hsixth hcut heighth
  let z : Fin 4 := ⟨2*(Terminal13NineReturnTwo.mode p r).val+w.val,
    packed_bound (Terminal13NineReturnTwo.mode p r) w⟩
  have q25 : (rows.getD (base+25) []).take 6=[8,12,10,1,2,7+z.val] := by
    simpa only [z,Nat.add_assoc] using prior.q25fixed
  obtain ⟨a,b,c,d,e,f,g,later⟩ := caps_phase25_two_sixth_profile
    width rows hc base hb (Nat.le_trans (by decide) hw) z q25
  exact ⟨hw,p,q,r,s,j,u,v,w,h,prior,z,a,b,c,d,e,f,g,rfl,later⟩

theorem caps_low11_phase13_seven_eleven_nine_two_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=9) :
    11≤width ∧ OriginalProfile rows base k11 ∧
    Selected ((rows.getD (base+25) []).getD 5 0)
      (highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6)
      ((rows.getD (base+29) []).getD 3 0) := by
  obtain ⟨hw,profile⟩ := caps_low11_phase13_seven_eleven_nine_two_sixth_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth
  refine ⟨hw,profile,?_⟩
  obtain ⟨p,q,r,s,j,u,v,w,h,prior,z,a,b,c,d,e,f,g,zval,later⟩ := profile
  have value : (rows.getD (base+25) []).getD 5 0=7+z.val :=
    take_value _ _ 6 5 (by decide) later.q25
  rw [value,←later.acut]
  exact later.selected

#print axioms caps_phase25_two_sixth_profile
#print axioms caps_phase25_two_sixth_ten_excluded
#print axioms caps_low11_phase13_seven_eleven_nine_two_sixth_profile
#print axioms caps_low11_phase13_seven_eleven_nine_two_refined
end W20ScalarT240.Terminal25TwoSixth
