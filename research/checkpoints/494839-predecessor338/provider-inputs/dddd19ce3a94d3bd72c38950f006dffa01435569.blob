import P196.W20ScalarT240.Terminal13SevenElevenEighthAlgebra
import P196.W20ScalarT240.Terminal13SevenElevenIncomingActual

namespace W20ScalarT240.Terminal13SevenElevenEighth
open ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤17) : base+t<240 := by omega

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

private theorem take_succ_getD (q : List Nat) (n : Nat) (hn : n<q.length) :
    q.take (n+1)=q.take n ++ [q.getD n 0] := by
  induction q generalizing n with
  | nil => simp at hn
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      exact congrArg (fun p : List Nat => x::p)
        (ih n (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn))

private theorem quotient_lower (x : Nat) (a : Fin 2) (h : (x+a.val)/10=1) :
    9≤x := by
  have bound : a.val≤1 := Nat.le_of_lt_succ a.isLt
  omega

private theorem bit_zero_of_not_one (a : Fin 2) (h : a.val≠1) : a.val=0 := by
  have bound : a.val≤1 := Nat.le_of_lt_succ a.isLt
  omega

def ActualProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop :=
  Terminal13SevenElevenIncoming.EighthProfile rows base k11 ∧
  Terminal17SixteenSeventh.ActualProfile rows base ∧
  ∃ x : Fin 19, ∃ a b c d e : Fin 2,
    x.val=(rows.getD (base+13) []).getD 7 0 ∧
    a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 8 ∧
    b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 8 ∧
    c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 8 ∧
    d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 8 ∧
    e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7 ∧
    (rows.getD (base+13) []).take 8=[8,6,6,8,7,11,9,x.val] ∧
    (rows.getD (base+14) []).take 8=row14 x.val a ∧
    (rows.getD (base+15) []).take 8=row15 x.val a b ∧
    (rows.getD (base+16) []).take 8=row16 x.val a b c ∧
    (rows.getD (base+17) []).take 7=row17 x.val a b c d ∧
    Profile x.val a.val b.val c.val d.val e.val
      ((rows.getD (base+14) []).take 8) ((rows.getD (base+15) []).take 8)
      ((rows.getD (base+16) []).take 8) ((rows.getD (base+17) []).take 7)

theorem caps_low11_phase13_seven_eleven_high_eighth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1) :
    9≤width ∧ ActualProfile rows base k11 := by
  obtain ⟨hw,incoming⟩ :=
    Terminal13SevenElevenIncoming.caps_low11_phase13_seven_eleven_high_eighth_profile
      width rows hc base hb k11 hentry hfifth hsixth hcut
  have refined :=
    Terminal17SixteenSeventhClosed.caps_low11_phase13_seven_eleven_high_seventh_refined
      width rows hc base hb k11 hentry hfifth hsixth hcut
  have retained : Terminal13SevenElevenIncoming.EighthProfile rows base k11 := incoming
  have upper : (rows.getD (base+13) []).getD 7 0≤12 := by
    obtain ⟨_j,_i,_p,_q,_r,_s,_b,_c,_d,_e,_q12,_pv,_qv,_rv,_sv,
      _bc,_cc,_dc,_ec,_pp,_qq,_rr,_link,_q13,_value,upper⟩ := incoming.2
    exact upper
  obtain ⟨_b7,_d7,high13seven,_bcut7,_bcut6,high15seven,_dcut7,
    q13seven,_q14seven,_q15seven,_q16seven,_q17six⟩ := incoming.1.1.2
  have hw8 : 8≤width := Nat.le_trans (by decide : 8≤9) hw
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (phase_lt base 13 hb (by decide)))
  let x : Fin 19 := ⟨(rows.getD (base+13) []).getD 7 0,
    Nat.lt_of_le_of_lt upper (by decide : 12<19)⟩
  have xval : x.val=(rows.getD (base+13) []).getD 7 0 := rfl
  have q13 : (rows.getD (base+13) []).take 8=[8,6,6,8,7,11,9,x.val] := by
    rw [take_succ_getD _ 7
      (by rw [ports13.1]; exact Nat.lt_of_lt_of_le (by decide : 7<8) hw8),q13seven]
    rfl
  obtain ⟨a,aa,forward13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 8 (by decide) hw8 8 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 8 := aa
  have q14 : (rows.getD (base+14) []).take 8=row14 x.val a := by
    change (rows.getD (base+14) []).take 8=
      (step 13 ((rows.getD (base+13) []).take 8) a.val).take 8 at forward13
    simpa only [q13,row14] using forward13
  obtain ⟨b,bb,forward14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 8 (by decide) hw8 8 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 8 := bb
  have q15 : (rows.getD (base+15) []).take 8=row15 x.val a b := by
    change (rows.getD (base+15) []).take 8=
      (step 14 ((rows.getD (base+14) []).take 8) b.val).take 8 at forward14
    simpa only [q14,row15] using forward14
  obtain ⟨c,cc,forward15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 8 (by decide) hw8 8 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 8 := cc
  have q16 : (rows.getD (base+16) []).take 8=row16 x.val a b c := by
    change (rows.getD (base+16) []).take 8=
      (step 15 ((rows.getD (base+15) []).take 8) c.val).take 8 at forward15
    simpa only [q15,row16] using forward15
  obtain ⟨d,dd,forward16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 8 (by decide) hw8 7 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 8 := dd
  have q17 : (rows.getD (base+17) []).take 7=row17 x.val a b c d := by
    change (rows.getD (base+17) []).take 7=
      (step 16 ((rows.getD (base+16) []).take 8) d.val).take 7 at forward16
    simpa only [q16,row17] using forward16
  have ports15 := edge_ports width (base+15) _ _
    (actual_edge width rows hc (base+15) (phase_lt base 15 hb (by decide)))
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7,
    Nat.lt_succ_of_le (ports17.2.2.2.2.1 7)⟩
  have ecut : e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7 := rfl
  have rec13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 7=
      ((rows.getD (base+13) []).getD 7 0+
        highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 8)/10 :=
    highCarryAt_eq _ _ 7
      (by rw [ports13.1]; exact Nat.lt_of_lt_of_le (by decide : 7<8) hw8)
  have gate13 : (x.val+a.val)/10=1 := by
    rw [high13seven,←xval,←acut] at rec13
    exact rec13.symm
  have value15 : (rows.getD (base+15) []).getD 7 0=(row15 x.val a b).getD 7 0 :=
    take_value _ (row15 x.val a b) 8 7 (by decide) q15
  have rec15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 7=
      ((rows.getD (base+15) []).getD 7 0+
        highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 8)/10 :=
    highCarryAt_eq _ _ 7
      (by rw [ports15.1]; exact Nat.lt_of_lt_of_le (by decide : 7<8) hw8)
  have gate15 : ((row15 x.val a b).getD 7 0+c.val)/10=0 := by
    rw [high15seven,value15,←ccut] at rec15
    exact rec15.symm
  have value17 : (rows.getD (base+17) []).getD 6 0=(row17 x.val a b c d).getD 6 0 :=
    take_value _ (row17 x.val a b c d) 7 6 (by decide) q17
  have prior : Terminal17SixteenSeventhClosed.ThreePairCover
      ((row17 x.val a b c d).getD 6 0) e.val := by
    simpa only [value17,←ecut] using refined.2.2
  have twelve : x.val=12 → a.val=0 := by
    intro hx
    apply bit_zero_of_not_one a
    intro ha
    exact Terminal13SevenElevenIncoming.caps_low11_phase13_seven_eleven_high_eighth_twelve_excluded
      width rows hc base hb k11 hentry hfifth hsixth hcut
      (xval.symm.trans hx) (acut.symm.trans ha)
  have selected := certificate x.val a b c d e
    (quotient_lower x.val a gate13) upper gate13 gate15 prior twelve
  have actualSelected : Profile x.val a.val b.val c.val d.val e.val
      ((rows.getD (base+14) []).take 8) ((rows.getD (base+15) []).take 8)
      ((rows.getD (base+16) []).take 8) ((rows.getD (base+17) []).take 7) := by
    simpa only [q14,q15,q16,q17] using selected
  exact ⟨hw,retained,refined.2.1,x,a,b,c,d,e,xval,acut,bcut,ccut,dcut,ecut,
    q13,q14,q15,q16,q17,actualSelected⟩

theorem caps_low11_phase13_seven_eleven_high_eighth_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1) :
    FourPairCover ((rows.getD (base+13) []).getD 7 0)
      (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 8) := by
  obtain ⟨_hw,p⟩ := caps_low11_phase13_seven_eleven_high_eighth_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut
  obtain ⟨x,a,b,c,d,e,xval,acut,_bcut,_ccut,_dcut,_ecut,
    _q13,_q14,_q15,_q16,_q17,selected⟩ := p.2.2
  simpa only [xval,acut] using profile_pairs _ _ _ _ _ _ _ _ _ _ selected

theorem caps_low11_phase13_seven_eleven_high_eighth_cut_modes
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1) :
    CutModes ((rows.getD (base+13) []).getD 7 0)
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6) := by
  obtain ⟨hw,p⟩ := caps_low11_phase13_seven_eleven_high_eighth_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut
  obtain ⟨x,a,b,c,d,e,xval,_acut,_bcut,_ccut,_dcut,ecut,
    _q13,_q14,_q15,_q16,_q17,selected⟩ := p.2.2
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  have value17 : ((rows.getD (base+17) []).take 7).getD 6 0=
      (rows.getD (base+17) []).getD 6 0 :=
    (take_value (rows.getD (base+17) []) ((rows.getD (base+17) []).take 7)
      7 6 (by decide) rfl).symm
  have rec17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=
      ((rows.getD (base+17) []).getD 6 0+
        highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7)/10 :=
    highCarryAt_eq _ _ 6
      (by rw [ports17.1]; exact Nat.lt_of_lt_of_le (by decide : 6<9) hw)
  have modes := profile_cut_modes _ _ _ _ _ _ _ _ _ _ selected
  simpa only [xval,value17,ecut,←rec17] using modes

#print axioms caps_low11_phase13_seven_eleven_high_eighth_profile
#print axioms caps_low11_phase13_seven_eleven_high_eighth_cover
#print axioms caps_low11_phase13_seven_eleven_high_eighth_cut_modes
end W20ScalarT240.Terminal13SevenElevenEighth
