import P196.W20ScalarT240.Terminal13CommonFourteenReturnAlgebra
import P196.W20ScalarT240.Terminal13NineNineSixActual
import P196.W20ScalarT240.Terminal33NineEightFourteenActual

namespace W20ScalarT240.Terminal13CommonFourteenReturn
open ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤34) : base+t<240 := by omega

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

private theorem actual_gate
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t i : Nat) (ht : t<240) (hi : i<width) (value next old : Nat)
    (hv : (rows.getD t []).getD i 0=value)
    (hn : highCarryAt (rows.getD t []) (scalarCarry t) (i+1)=next)
    (ho : highCarryAt (rows.getD t []) (scalarCarry t) i=old) :
    (value+next)/10=old := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have rec := highCarryAt_eq (rows.getD t []) (scalarCarry t) i
    (by rw [ports.1]; exact hi)
  rw [hv,hn,ho] at rec
  exact rec.symm

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d e : Fin 2) : Prop where
  prior : Terminal29SevenHigh33.ActualProfile rows base x a b c d e
  returning : ∃ t : Fin 4, ∃ g h : Fin 2,
    Terminal13NineNineSix.ReturnActualProfile rows base t g h
  value29 : (rows.getD (base+29) []).getD 7 0=14
  cut29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 8=1
  cut30 : highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 8=1
  cut31 : highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 8=1
  q29 : (rows.getD (base+29) []).take 8=[17,11,12,9,8,15,7,14]
  q30 : (rows.getD (base+30) []).take 8=[15,4,5,9,18,10,16,9]
  q31 : (rows.getD (base+31) []).take 8=[8,10,9,15,8,10,8,7]
  q32 : (rows.getD (base+32) []).take 8=[18,1,0,11,18,0,17,15]
  q33 : (rows.getD (base+33) []).take 7=[10,1,2,11,9,8,14]

theorem caps_phase29_fourteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw9 : 9≤width)
    (entry29 : (rows.getD (base+29) []).take 7=[17,11,12,9,8,15,7])
    (entry31 : (rows.getD (base+31) []).take 7=[8,10,9,15,8,10,8])
    (cut29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 7=1)
    (cut31 : highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 7=0)
    (value33 : (rows.getD (base+33) []).getD 6 0=14)
    (cut33 : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 7=1) :
    ∃ x : Fin 19, ∃ a b c d e : Fin 2, ActualProfile rows base x a b c d e := by
  have hw8 : 8≤width := Nat.le_trans (by decide : 8≤9) hw9
  obtain ⟨x,a,b,c,d,e,prior⟩ :=
    Terminal29SevenHigh33.caps_phase29_seven_high33_profile
      width rows hc base hb hw8 entry29 cut29 cut31
  obtain ⟨t,g,h,returning⟩ := Terminal13NineNineSix.caps_phase31_fourteen_profile
    width rows hc base hb hw8 entry31 prior.lower31 prior.upper31 cut31 value33
  have gate29 := actual_gate width rows hc (base+29) 7
    (phase_lt base 29 hb (by decide))
    (Nat.lt_of_lt_of_le (by decide : 7<9) hw9)
    x.val a.val 1 prior.xval.symm prior.acut.symm cut29
  have value31 := take_value _ _ 8 7 (by decide) prior.q31
  have chosen := certificate x a b gate29 (value31.symm.trans returning.eighth31)
  rcases chosen with low | zero | high
  · obtain ⟨hx,ha,hb30,q30,q31⟩ := low
    have q29 : (rows.getD (base+29) []).take 8=[17,11,12,9,8,15,7,9] := by
      simpa only [hx] using prior.q29
    have inlet29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 8=1 :=
      prior.acut.symm.trans ha
    exact False.elim (Terminal13NineNineReturn.caps_phase29_eighth_nine_excluded
      width rows hc base hb hw8 q29 inlet29)
  · obtain ⟨hx,ha,q30,q31⟩ := zero
    have row30 : (rows.getD (base+30) []).take 8=[15,4,5,9,18,10,16,0] :=
      prior.q30.trans q30
    exact False.elim (Terminal13NineNineSix.caps_phase30_eighth_zero_excluded
      width rows hc base hb hw9 row30 returning.inlet31 cut33)
  · obtain ⟨hx,ha,hb30,q30,q31⟩ := high
    exact ⟨x,a,b,c,d,e,{
      prior := prior
      returning := ⟨t,g,h,returning⟩
      value29 := prior.xval.symm.trans hx
      cut29 := prior.acut.symm.trans ha
      cut30 := prior.bcut.symm.trans hb30
      cut31 := returning.inlet31
      q29 := by simpa only [hx] using prior.q29
      q30 := prior.q30.trans q30
      q31 := prior.q31.trans q31
      q32 := returning.row32
      q33 := returning.row33 }⟩

structure OriginalProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal33NineEightFourteen.OriginalProfile rows base k11
  returned : ∃ x : Fin 19, ∃ a b c d e : Fin 2, ActualProfile rows base x a b c d e

theorem caps_original_fourteen_return_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6) :
    12≤width ∧ OriginalProfile rows base k11 := by
  obtain ⟨hw,prior⟩ := Terminal33NineEightFourteen.caps_original_high33_fourteen_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  obtain ⟨B,C,fourteen⟩ := prior.extension
  have old := prior.prior.prior.prior
  obtain ⟨x,a,b,c,d,e,returned⟩ := caps_phase29_fourteen_profile
    width rows hc base hb (Nat.le_trans (by decide : 9≤12) hw)
    old.q29 old.q31 old.cut29 old.cut31 fourteen.seventh33 fourteen.cut33
  exact ⟨hw,{ prior := prior, returned := ⟨x,a,b,c,d,e,returned⟩ }⟩

theorem caps_original_fourteen_return_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6) :
    (rows.getD (base+29) []).take 8=[17,11,12,9,8,15,7,14] ∧
    highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 8=1 ∧
    highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 8=1 ∧
    highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 8=1 := by
  have complete := caps_original_fourteen_return_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  obtain ⟨x,a,b,c,d,e,returned⟩ := complete.2.returned
  exact ⟨returned.q29,returned.cut29,returned.cut30,returned.cut31⟩

#print axioms caps_phase29_fourteen_profile
#print axioms caps_original_fourteen_return_profile
#print axioms caps_original_fourteen_return_ports
end W20ScalarT240.Terminal13CommonFourteenReturn
