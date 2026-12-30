import P196.W20ScalarT240.Terminal17EightTenNinthReturnAlgebra
import P196.W20ScalarT240.Terminal13TwelveSixTenthActual
import P196.W20ScalarT240.Terminal25OneEightClosedActual

namespace W20ScalarT240.Terminal17EightTenNinthReturn
open ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤25) : base+t<240 := by omega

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

private theorem prefix_width (q p : List Nat) (width n : Nat)
    (hlen : q.length=width) (plen : p.length=n) (hq : q.take n=p) : n≤width := by
  have lengths := congrArg List.length hq
  rw [List.length_take,hlen,plen] at lengths
  omega

private theorem fifth_from_eighth (q p : List Nat) (s h : Nat)
    (hn : 7<q.length) (hq : q.take 8=p)
    (cut8 : highCarryAt q s 8=h) (cut5 : highCarryAt q s 5=1) :
    (p.getD 5 0+(p.getD 6 0+(p.getD 7 0+h)/10)/10)/10=1 := by
  have value5 := take_value q p 8 5 (by decide) hq
  have value6 := take_value q p 8 6 (by decide) hq
  have value7 := take_value q p 8 7 (by decide) hq
  have rec5 : highCarryAt q s 5=(q.getD 5 0+highCarryAt q s 6)/10 :=
    highCarryAt_eq q s 5 (Nat.lt_trans (by decide : 5<7) hn)
  have rec6 : highCarryAt q s 6=(q.getD 6 0+highCarryAt q s 7)/10 :=
    highCarryAt_eq q s 6 (Nat.lt_trans (by decide : 6<7) hn)
  have rec7 : highCarryAt q s 7=(q.getD 7 0+highCarryAt q s 8)/10 :=
    highCarryAt_eq q s 7 hn
  rw [value7,cut8] at rec7
  rw [value6,rec7] at rec6
  rw [value5,rec6,cut5] at rec5
  exact rec5.symm

private theorem bit_cases : ∀ a : Fin 2, a=0 ∨ a=1 := by decide +kernel

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (n : Fin 3) (a b c d e f g h : Fin 2) : Prop where
  later : Terminal21EightFourteen.ActualProfile rows base
  acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 9
  bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 9
  ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 9
  dcut : d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 9
  ecut : e.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8
  fcut : f.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 8
  gcut : g.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 8
  hcut : h.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 8
  q17 : (rows.getD (base+17) []).take 9=[10,7,6,8,16,16,8,10,16+n.val]
  q18 : (rows.getD (base+18) []).take 9=row18 n a
  q19 : (rows.getD (base+19) []).take 9=row19 n a b
  q20 : (rows.getD (base+20) []).take 9=row20 n a b c
  q21 : (rows.getD (base+21) []).take 8=row21 n a b c d
  q22 : (rows.getD (base+22) []).take 8=row22 n a b c d e
  q23 : (rows.getD (base+23) []).take 8=row23 n a b c d e f
  q24 : (rows.getD (base+24) []).take 8=row24 n a b c d e f g
  q25 : (rows.getD (base+25) []).take 7=row25 n a b c d e f g h
  selected : Selection ((rows.getD (base+21) []).take 8) ((rows.getD (base+25) []).take 7)
  reduced : ReturnCover ((rows.getD (base+25) []).take 6)

theorem caps_phase17_eight_ten_high_ninth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (n : Fin 3)
    (hentry : (rows.getD (base+17) []).take 9=[10,7,6,8,16,16,8,10,16+n.val]) :
    9≤width ∧ ∃ a b c d e f g h : Fin 2, ActualProfile rows base n a b c d e f g h := by
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  have hw9 : 9≤width :=
    prefix_width _ [10,7,6,8,16,16,8,10,16+n.val] width 9 ports17.1 rfl hentry
  have hw8 : 8≤width := Nat.le_trans (by decide : 8≤9) hw9
  obtain ⟨a,aa,forward17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 9 (by decide) hw9 9 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 9 := aa
  have q18 : (rows.getD (base+18) []).take 9=row18 n a := by
    change (rows.getD (base+18) []).take 9=
      (step 17 ((rows.getD (base+17) []).take 9) a.val).take 9 at forward17
    simpa only [hentry,row18] using forward17
  obtain ⟨b,bb,forward18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 9 (by decide) hw9 9 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 9 := bb
  have q19 : (rows.getD (base+19) []).take 9=row19 n a b := by
    change (rows.getD (base+19) []).take 9=
      (step 18 ((rows.getD (base+18) []).take 9) b.val).take 9 at forward18
    simpa only [q18,row19] using forward18
  obtain ⟨c,cc,forward19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 9 (by decide) hw9 9 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 9 := cc
  have q20 : (rows.getD (base+20) []).take 9=row20 n a b c := by
    change (rows.getD (base+20) []).take 9=
      (step 19 ((rows.getD (base+19) []).take 9) c.val).take 9 at forward19
    simpa only [q19,row20] using forward19
  obtain ⟨d,dd,forward20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 9 (by decide) hw9 8 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 9 := dd
  have q21 : (rows.getD (base+21) []).take 8=row21 n a b c d := by
    change (rows.getD (base+21) []).take 8=
      (step 20 ((rows.getD (base+20) []).take 9) d.val).take 8 at forward20
    simpa only [q20,row21] using forward20
  have q21five : (rows.getD (base+21) []).take 5=[9,5,13,8,14] := by
    have crop := congrArg (fun q : List Nat => q.take 5) q21
    have shape := first_five n a b c d
    simpa only [List.take_take] using crop.trans shape
  have later := (Terminal21EightFourteen.caps_phase21_eight_thirteen_fifteen_profile
    width rows hc base hb (Nat.le_trans (by decide : 5≤9) hw9)
    14 (Or.inr (Or.inl rfl)) q21five).2
  have high24five : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5=1 :=
    later.2.2.2.2.2.1
  obtain ⟨e,ee,forward21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 8 (by decide) hw8 8 (by decide)
  have ecut : e.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8 := ee
  have q22 : (rows.getD (base+22) []).take 8=row22 n a b c d e := by
    change (rows.getD (base+22) []).take 8=
      (step 21 ((rows.getD (base+21) []).take 8) e.val).take 8 at forward21
    simpa only [q21,row22] using forward21
  obtain ⟨f,ff,forward22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 8 (by decide) hw8 8 (by decide)
  have fcut : f.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 8 := ff
  have q23 : (rows.getD (base+23) []).take 8=row23 n a b c d e f := by
    change (rows.getD (base+23) []).take 8=
      (step 22 ((rows.getD (base+22) []).take 8) f.val).take 8 at forward22
    simpa only [q22,row23] using forward22
  obtain ⟨g,gg,forward23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 8 (by decide) hw8 8 (by decide)
  have gcut : g.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 8 := gg
  have q24 : (rows.getD (base+24) []).take 8=row24 n a b c d e f g := by
    change (rows.getD (base+24) []).take 8=
      (step 23 ((rows.getD (base+23) []).take 8) g.val).take 8 at forward23
    simpa only [q23,row24] using forward23
  obtain ⟨h,hh,forward24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 8 (by decide) hw8 7 (by decide)
  have hcut : h.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 8 := hh
  have q25 : (rows.getD (base+25) []).take 7=row25 n a b c d e f g h := by
    change (rows.getD (base+25) []).take 7=
      (step 24 ((rows.getD (base+24) []).take 8) h.val).take 7 at forward24
    simpa only [q24,row25] using forward24
  have ports24 := edge_ports width (base+24) _ _
    (actual_edge width rows hc (base+24) (phase_lt base 24 hb (by decide)))
  have gate24 : ((row24 n a b c d e f g).getD 5 0+
      ((row24 n a b c d e f g).getD 6 0+
        ((row24 n a b c d e f g).getD 7 0+h.val)/10)/10)/10=1 :=
    fifth_from_eighth _ (row24 n a b c d e f g) _ _
      (by rw [ports24.1]; exact Nat.lt_of_lt_of_le (by decide : 7<9) hw9)
      q24 hcut.symm high24five
  have selected : Selection ((rows.getD (base+21) []).take 8)
      ((rows.getD (base+25) []).take 7) := by
    simpa only [q21,q25] using certificate n a b c d e f g h gate24
  have excluded : ((rows.getD (base+25) []).take 7).take 6≠[8,12,10,1,1,8] := by
    intro bad
    have literal : (rows.getD (base+25) []).take 6=[8,12,10,1,1,8] := by
      simpa only [List.take_take] using bad
    exact Terminal25OneEightClosed.caps_phase25_one_eight_excluded width rows hc base hb literal
  have reduced : ReturnCover ((rows.getD (base+25) []).take 6) := by
    simpa only [List.take_take] using selection_remove_eight _ _ selected excluded
  exact ⟨hw9,a,b,c,d,e,f,g,h,{
    later := later, acut := acut, bcut := bcut, ccut := ccut, dcut := dcut,
    ecut := ecut, fcut := fcut, gcut := gcut, hcut := hcut,
    q17 := hentry, q18 := q18, q19 := q19, q20 := q20, q21 := q21,
    q22 := q22, q23 := q23, q24 := q24, q25 := q25,
    selected := selected, reduced := reduced }⟩

def OriginalProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop :=
  Terminal13TwelveSixTenth.ActualProfile rows base k11 ∧
  ∃ n : Fin 3, ∃ a b c d e f g h : Fin 2, ActualProfile rows base n a b c d e f g h

theorem caps_low11_phase13_twelve_six_return_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6) :
    11≤width ∧ OriginalProfile rows base k11 := by
  obtain ⟨hw,prior⟩ := Terminal13TwelveSixTenth.caps_low11_phase13_twelve_six_tenth_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  have retained : Terminal13TwelveSixTenth.ActualProfile rows base k11 := prior
  obtain ⟨_x,_a,_b,c,_d,_e,_xv,_ac,_bc,_cc,_dc,_ec,
    _q13,_q14,_q15,_q16,_q17,reduced,_high17⟩ := prior.2
  obtain ⟨n,entry⟩ : ∃ n : Fin 3,
      (rows.getD (base+17) []).take 9=[10,7,6,8,16,16,8,10,16+n.val] := by
    rcases reduced with arm | arm
    · rcases bit_cases c with rfl | rfl
      · exact ⟨0,arm.2.2.2.2.2⟩
      · exact ⟨1,arm.2.2.2.2.2⟩
    · exact ⟨2,arm.2.2.2.2.2.2⟩
  obtain ⟨_width,a,b,c,d,e,f,g,h,result⟩ :=
    caps_phase17_eight_ten_high_ninth_profile width rows hc base hb n entry
  exact ⟨hw,retained,n,a,b,c,d,e,f,g,h,result⟩

theorem caps_low11_phase13_twelve_six_return_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6) :
    ReturnCover ((rows.getD (base+25) []).take 6) := by
  obtain ⟨_width,profile⟩ := caps_low11_phase13_twelve_six_return_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  obtain ⟨_n,_a,_b,_c,_d,_e,_f,_g,_h,result⟩ := profile.2
  exact result.reduced

#print axioms caps_phase17_eight_ten_high_ninth_profile
#print axioms caps_low11_phase13_twelve_six_return_profile
#print axioms caps_low11_phase13_twelve_six_return_cover
end W20ScalarT240.Terminal17EightTenNinthReturn
