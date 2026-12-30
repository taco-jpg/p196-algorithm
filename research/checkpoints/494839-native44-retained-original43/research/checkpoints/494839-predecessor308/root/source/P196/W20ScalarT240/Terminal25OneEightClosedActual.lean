import P196.W20ScalarT240.Terminal25OneEightClosedAlgebra
import P196.W20ScalarT240.Terminal29TripleFutureActual

namespace W20ScalarT240.Terminal25OneEightClosed
open ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤31) : base+t<240 := by omega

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

private theorem prefix_width (q : List Nat) (width : Nat) (hlen : q.length=width)
    (hentry : q.take 6=[8,12,10,1,1,8]) : 6≤width := by
  have lengths := congrArg List.length hentry
  rw [List.length_take,hlen] at lengths
  change min 6 width=6 at lengths
  omega

private theorem small_not_high (x c : Nat) (hx : x≤7) (hc : c≤1)
    (h : (x+c)/10=1) : False := by omega

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (a b c d e f : Fin 2) : Prop where
  acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6
  bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 6
  ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 6
  dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 6
  ecut : e.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5
  fcut : f.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 5
  q25 : (rows.getD (base+25) []).take 6=[8,12,10,1,1,8]
  q26 : (rows.getD (base+26) []).take 6=row26 a
  q27 : (rows.getD (base+27) []).take 6=row27 a b
  q28 : (rows.getD (base+28) []).take 6=row28 a b c
  q29 : (rows.getD (base+29) []).take 5=row29 a b c d
  q30 : (rows.getD (base+30) []).take 5=row30 a b c d e
  q31 : (rows.getD (base+31) []).take 5=row31 a b c d e f
  fourth_upper : (rows.getD (base+31) []).getD 3 0≤7

theorem caps_phase25_one_eight_trace
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+25) []).take 6=[8,12,10,1,1,8]) :
    6≤width ∧ ∃ a b c d e f : Fin 2, ActualProfile rows base a b c d e f := by
  have ports25 := edge_ports width (base+25) _ _
    (actual_edge width rows hc (base+25) (phase_lt base 25 hb (by decide)))
  have hw6 : 6≤width := prefix_width _ width ports25.1 hentry
  obtain ⟨a,aa,forward25⟩ := caps_forward_prefix width rows hc base hb
    25 (by decide) 6 (by decide) hw6 6 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6 := aa
  have q26 : (rows.getD (base+26) []).take 6=row26 a := by
    change (rows.getD (base+26) []).take 6=
      (step 25 ((rows.getD (base+25) []).take 6) a.val).take 6 at forward25
    simpa only [hentry,row26] using forward25
  obtain ⟨b,bb,forward26⟩ := caps_forward_prefix width rows hc base hb
    26 (by decide) 6 (by decide) hw6 6 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 6 := bb
  have q27 : (rows.getD (base+27) []).take 6=row27 a b := by
    change (rows.getD (base+27) []).take 6=
      (step 26 ((rows.getD (base+26) []).take 6) b.val).take 6 at forward26
    simpa only [q26,row27] using forward26
  obtain ⟨c,cc,forward27⟩ := caps_forward_prefix width rows hc base hb
    27 (by decide) 6 (by decide) hw6 6 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 6 := cc
  have q28 : (rows.getD (base+28) []).take 6=row28 a b c := by
    change (rows.getD (base+28) []).take 6=
      (step 27 ((rows.getD (base+27) []).take 6) c.val).take 6 at forward27
    simpa only [q27,row28] using forward27
  obtain ⟨d,dd,forward28⟩ := caps_forward_prefix width rows hc base hb
    28 (by decide) 6 (by decide) hw6 5 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 6 := dd
  have q29 : (rows.getD (base+29) []).take 5=row29 a b c d := by
    change (rows.getD (base+29) []).take 5=
      (step 28 ((rows.getD (base+28) []).take 6) d.val).take 5 at forward28
    simpa only [q28,row29] using forward28
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤6) hw6
  obtain ⟨e,ee,forward29⟩ := caps_forward_prefix width rows hc base hb
    29 (by decide) 5 (by decide) hw5 5 (by decide)
  have ecut : e.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5 := ee
  have q30 : (rows.getD (base+30) []).take 5=row30 a b c d e := by
    change (rows.getD (base+30) []).take 5=
      (step 29 ((rows.getD (base+29) []).take 5) e.val).take 5 at forward29
    simpa only [q29,row30] using forward29
  obtain ⟨f,ff,forward30⟩ := caps_forward_prefix width rows hc base hb
    30 (by decide) 5 (by decide) hw5 5 (by decide)
  have fcut : f.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 5 := ff
  have q31 : (rows.getD (base+31) []).take 5=row31 a b c d e f := by
    change (rows.getD (base+31) []).take 5=
      (step 30 ((rows.getD (base+30) []).take 5) f.val).take 5 at forward30
    simpa only [q30,row31] using forward30
  have value31 : (rows.getD (base+31) []).getD 3 0=(row31 a b c d e f).getD 3 0 :=
    take_value _ (row31 a b c d e f) 5 3 (by decide) q31
  have upper : (rows.getD (base+31) []).getD 3 0≤7 := by
    rw [value31]
    exact fourth_bound a b c d e f
  exact ⟨hw6,a,b,c,d,e,f,{
    acut := acut, bcut := bcut, ccut := ccut, dcut := dcut, ecut := ecut, fcut := fcut,
    q25 := hentry, q26 := q26, q27 := q27, q28 := q28, q29 := q29, q30 := q30,
    q31 := q31, fourth_upper := upper }⟩

theorem caps_phase25_one_eight_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+25) []).take 6=[8,12,10,1,1,8]) : False := by
  obtain ⟨hw6,a,b,c,d,e,f,profile⟩ := caps_phase25_one_eight_trace width rows hc base hb hentry
  have ports31 := edge_ports width (base+31) _ _
    (actual_edge width rows hc (base+31) (phase_lt base 31 hb (by decide)))
  have recurrence : highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 3=
      ((rows.getD (base+31) []).getD 3 0+
        highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 4)/10 :=
    highCarryAt_eq _ _ 3
      (by rw [ports31.1]; exact Nat.lt_of_lt_of_le (by decide : 3<6) hw6)
  have high := Terminal29TripleFuture.caps_phase31_cut3_one width rows hc base hb
  exact small_not_high _ _ profile.fourth_upper (ports31.2.2.2.2.1 4)
    (recurrence.symm.trans high)

#print axioms caps_phase25_one_eight_trace
#print axioms caps_phase25_one_eight_excluded
end W20ScalarT240.Terminal25OneEightClosed
