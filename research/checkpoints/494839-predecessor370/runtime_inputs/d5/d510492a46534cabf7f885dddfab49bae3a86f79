import P196.W20ScalarT240.Terminal13SevenElevenNineTenthAlgebra
import P196.W20ScalarT240.Terminal13SevenElevenNineNinthActual
import P196.W20ScalarT240.ShiftedColumnDeadEnds

namespace W20ScalarT240.Terminal13SevenElevenNineTenth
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

private theorem scalar12_ne_source (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (d : Fin 2) :
    scalar (base+12)≠7+9*d.val := by
  intro h
  have db : d.val≤1 := Nat.le_of_lt_succ d.isLt
  rcases hb with rfl | rfl | rfl
  · change 8=7+9*d.val at h
    omega
  · change 14=7+9*d.val at h
    omega
  · change 2=7+9*d.val at h
    omega

private theorem width_ten (width : Nat) (hw : 10≤width) (hn : ¬11≤width) :
    width=10 := by omega

private theorem low_quotient_upper (u a : Nat) (h : (u+a)/10=0) :
    u≤9 := by omega

private theorem one_from_not_zero (a : Fin 2) (h : a.val≠0) : a.val=1 := by
  have ab : a.val≤1 := Nat.le_of_lt_succ a.isLt
  omega

def IncomingTenthProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop :=
  Terminal13SevenElevenNineNinth.ActualProfile rows base k11 ∧
  ∃ j i : Fin 2, ∃ p q r s t z : Fin 19, ∃ b c d e f g : Fin 2,
    (rows.getD (base+12) []).take 11=
      source12eleven k11 j i p.val q.val r.val s.val t.val z.val ∧
    p.val=(rows.getD (base+12) []).getD 5 0 ∧
    q.val=(rows.getD (base+12) []).getD 6 0 ∧
    r.val=(rows.getD (base+12) []).getD 7 0 ∧
    s.val=(rows.getD (base+12) []).getD 8 0 ∧
    t.val=(rows.getD (base+12) []).getD 9 0 ∧
    z.val=(rows.getD (base+12) []).getD 10 0 ∧
    b.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 6 ∧
    c.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 7 ∧
    d.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 8 ∧
    e.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 9 ∧
    f.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 10 ∧
    g.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 11 ∧
    (p.val=4 ∨ p.val=13) ∧ q.val=7+9*b.val ∧ r.val=2+9*c.val ∧
    s.val=7+9*d.val ∧ t.val=7+9*e.val ∧
    f.val=(z.val+g.val)/10 ∧
    (rows.getD (base+13) []).take 10=
      image13ten k11 j i p.val q.val r.val s.val t.val z.val g.val ∧
    (rows.getD (base+13) []).getD 9 0=
      (z.val+e.val)%10+(7+9*e.val+f.val)%10 ∧
    6≤(rows.getD (base+13) []).getD 9 0

theorem caps_low11_phase13_seven_eleven_nine_tenth_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=9) :
    11≤width ∧ IncomingTenthProfile rows base k11 := by
  obtain ⟨hw10,prior⟩ :=
    Terminal13SevenElevenNineNinth.caps_low11_phase13_seven_eleven_nine_ninth_profile
      width rows hc base hb k11 hentry hfifth hsixth hcut heighth
  have retained : Terminal13SevenElevenNineNinth.ActualProfile rows base k11 := prior
  have ninth14 : (rows.getD (base+13) []).getD 8 0=14 := by
    obtain ⟨_z,_a,_b,_c,_d,_e,zv,_ac,_bc,_cc,_dc,_ec,
      _q13,_q14,_q15,_q16,_q17,selected,_link,_noBoth⟩ := prior.2
    exact zv.symm.trans selected.1
  obtain ⟨j,i,p,q,r,s,t,b,c,d,e,f,q12ten,pv,qv,rv,sv,tv,
    bc,cc,dc,ec,fc,pp,qq,rr,ss,cut9,_q13nine,value9,_upper9⟩ := prior.1.2
  have tt : t.val=7+9*e.val :=
    incoming_fourteen_source t d e f cut9 (value9.symm.trans ninth14)
  have hw11 : 11≤width := by
    by_cases hh : 11≤width
    · exact hh
    · have eq10 : width=10 := width_ten width hw10 hh
      subst width
      have tail12 := caps_scalar_tail 10 rows hc (base+12) (phase_lt base 12 hb (by decide))
      change (rows.getD (base+12) []).getD 9 0=scalar (base+12) at tail12
      exact False.elim (scalar12_ne_source base hb e (tail12.symm.trans (tv.symm.trans tt)))
  have ports12 := edge_ports width (base+12) _ _
    (actual_edge width rows hc (base+12) (phase_lt base 12 hb (by decide)))
  let zv := (rows.getD (base+12) []).getD 10 0
  have q12eleven0 : (rows.getD (base+12) []).take 11=
      source12eleven k11 j i p.val q.val r.val s.val t.val zv := by
    rw [take_succ_getD _ 10
      (by rw [ports12.1]; exact Nat.lt_of_lt_of_le (by decide : 10<11) hw11),q12ten]
    rfl
  have zb : zv≤18 := ports12.2.2.1 zv
    (List.mem_of_mem_take (by rw [q12eleven0]; simp [source12eleven]))
  let Z : Fin 19 := ⟨zv,Nat.lt_succ_of_le zb⟩
  have zactual : Z.val=(rows.getD (base+12) []).getD 10 0 := rfl
  have q12eleven : (rows.getD (base+12) []).take 11=
      source12eleven k11 j i p.val q.val r.val s.val t.val Z.val := q12eleven0
  obtain ⟨g,gg,forward12⟩ := caps_forward_prefix width rows hc base hb
    12 (by decide) 11 (by decide) hw11 10 (by decide)
  have gc : g.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 11 := gg
  have q13ten : (rows.getD (base+13) []).take 10=
      image13ten k11 j i p.val q.val r.val s.val t.val Z.val g.val := by
    change (rows.getD (base+13) []).take 10=
      (step 12 ((rows.getD (base+12) []).take 11) g.val).take 10 at forward12
    simpa only [q12eleven,image13ten] using forward12
  have rec10 : highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 10=
      ((rows.getD (base+12) []).getD 10 0+
        highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 11)/10 :=
    highCarryAt_eq _ _ 10
      (by rw [ports12.1]; exact Nat.lt_of_lt_of_le (by decide : 10<11) hw11)
  have cut10 : f.val=(Z.val+g.val)/10 := by
    simpa only [←zactual,←fc,←gc] using rec10
  have value13ten : (rows.getD (base+13) []).getD 9 0=
      (Z.val+e.val)%10+(7+9*e.val+f.val)%10 :=
    (take_value _ (image13ten k11 j i p.val q.val r.val s.val t.val Z.val g.val)
      10 9 (by decide) q13ten).trans
      (tenth_carry_value k11 j i p q r s t Z b c d e f g pp qq rr ss tt cut10)
  have lower : 6≤(rows.getD (base+13) []).getD 9 0 := by
    rw [value13ten]
    exact tenth_lower Z.val e f
  exact ⟨hw11,retained,j,i,p,q,r,s,t,Z,b,c,d,e,f,g,q12eleven,pv,qv,rv,sv,tv,zactual,
    bc,cc,dc,ec,fc,gc,pp,qq,rr,ss,tt,cut10,q13ten,value13ten,lower⟩

private theorem phases14 (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+14)-1=base+13 ∧ (base+13+1)%240=base+14 ∧
    (base+14+1)%240=base+15 ∧ base+13<240 ∧ base+14<240 ∧
    clock ((base+14)-1)=0 ∧ advance ((base+14)-1)≠1 ∧
    clock (base+14)=1 ∧ advance (base+14)≠1 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem shifted14_no_low
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 10≤width)
    (q13 : (rows.getD (base+13) []).take 10=[8,6,6,8,7,11,9,9,14,9])
    (q14 : (rows.getD (base+14) []).take 10=[17,12,12,16,15,3,0,0,9,9])
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 10=0)
    (cut14 : highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 10=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10=0) :
    False := by
  obtain ⟨prev,nextA,nextB,ltA,ltB,clockA,advanceA,clockB,advanceB⟩ := phases14 base hb
  have edgeA0 := actual_edge width rows hc (base+13) ltA
  have edgeB0 := actual_edge width rows hc (base+14) ltB
  have ports14 := edge_ports width (base+14) _ _ edgeB0
  have edgeA : edgeB width ((base+14)-1) (rows.getD (base+13) [])
      (rows.getD (base+14) [])=true := by
    simpa only [prev,nextA] using edgeA0
  have edgeB' : edgeB width (base+14) (rows.getD (base+14) [])
      (rows.getD (base+15) [])=true := by
    simpa only [nextB] using edgeB0
  have loA : lowCarryAt (rows.getD (base+13) [])
      (leftLow ((base+14)-1) (cut ((base+14)-1))) 10=1 := by
    change (norm ((rows.getD (base+13) []).take 10)
      (leftLow ((base+14)-1) (cut ((base+14)-1)))).2=1
    rw [q13]
    exact low_source _ (leftLow_le_one _ _)
  have hiA : highCarryAt (rows.getD (base+13) [])
      (scalarCarry ((base+14)-1)) 10=0 := by
    simpa only [prev] using cut13
  have loB : lowCarryAt (rows.getD (base+14) [])
      (leftLow (base+14) (cut (base+14))) 10=0 := by
    change (norm ((rows.getD (base+14) []).take 10)
      (leftLow (base+14) (cut (base+14)))).2=0
    rw [q14]
    exact low_middle _ (leftLow_le_one _ _)
  have value14 : (rows.getD (base+14) []).getD 9 0=9 :=
    take_value _ _ 10 9 (by decide) q14
  have digitB : highDigitAt (rows.getD (base+14) []) (scalarCarry (base+14)) 9=9 := by
    rw [highDigitAt_eq _ _ 9
      (by rw [ports14.1]; exact Nat.lt_of_lt_of_le (by decide : 9<10) hw)]
    change ((rows.getD (base+14) []).getD 9 0+
      highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 10)%10=9
    rw [value14,cut14]
  have hiC : highCarryAt (rows.getD (base+15) [])
      (scalarCarry ((base+14+1)%240)) 10=0 := by
    simpa only [nextB] using cut15
  exact ShiftedColumnDeadEnds.shifted_no_low_dead_end width (base+14)
    (rows.getD (base+13) []) (rows.getD (base+14) []) (rows.getD (base+15) [])
    edgeA edgeB' clockA advanceA clockB advanceB 10 (by decide) hw
    loA hiA loB cut14 hiC digitB

def ActualProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop :=
  IncomingTenthProfile rows base k11 ∧
  ∃ a b c d e : Fin 2,
    a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 10 ∧
    b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 10 ∧
    c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10 ∧
    d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 10 ∧
    e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 9 ∧
    a.val=0 ∧ b.val=0 ∧ c.val=1 ∧
    highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 9=1 ∧
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8=0 ∧
    (rows.getD (base+13) []).take 10=[8,6,6,8,7,11,9,9,14,9] ∧
    (rows.getD (base+14) []).take 10=[17,12,12,16,15,3,0,0,9,9] ∧
    (rows.getD (base+15) []).take 10=[8,11,6,10,13,9,3,0,9,18] ∧
    (rows.getD (base+16) []).take 10=[17,2,14,1,7,9,7,1,9,17] ∧
    (rows.getD (base+17) []).take 9=[10,7,6,8,16,16,8,11,7]

private theorem incoming_lower (rows : List (List Nat)) (base : Nat) (k11 : Fin 2)
    (p : IncomingTenthProfile rows base k11) :
    6≤(rows.getD (base+13) []).getD 9 0 := by
  obtain ⟨_j,_i,_p,_q,_r,_s,_t,_z,_b,_c,_d,_e,_f,_g,
    _q12,_pv,_qv,_rv,_sv,_tv,_zv,_bc,_cc,_dc,_ec,_fc,_gc,
    _pp,_qq,_rr,_ss,_tt,_cut10,_q13,_value,lower⟩ := p.2
  exact lower

private theorem seventeen_quotient (d : Fin 2) : (17+d.val)/10=1 := by
  have bound : d.val≤1 := Nat.le_of_lt_succ d.isLt
  omega

theorem caps_low11_phase13_seven_eleven_nine_tenth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=9) :
    11≤width ∧ ActualProfile rows base k11 := by
  obtain ⟨hw11,incoming⟩ := caps_low11_phase13_seven_eleven_nine_tenth_incoming_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth
  have retained : IncomingTenthProfile rows base k11 := incoming
  have lower := incoming_lower rows base k11 incoming
  obtain ⟨z9,a9,b9,c9,d9,e8,z9v,a9cut,b9cut,_c9cut,d9cut,e8cut,
    q13nine,_q14nine,_q15nine,_q16nine,_q17eight,selected,_link16,noBoth⟩ := incoming.1.2
  obtain ⟨z14,a9zero,b9zero,_c9one,_r14,_r15,_r16,_r17⟩ := selected
  have high13nine : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9=0 :=
    a9cut.symm.trans a9zero
  have high14nine : highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 9=0 :=
    b9cut.symm.trans b9zero
  have q13ninefixed : (rows.getD (base+13) []).take 9=[8,6,6,8,7,11,9,9,14] := by
    simpa only [z14] using q13nine
  have hw10 : 10≤width := Nat.le_trans (by decide : 10≤11) hw11
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (phase_lt base 13 hb (by decide)))
  let u := (rows.getD (base+13) []).getD 9 0
  have q13 : (rows.getD (base+13) []).take 10=[8,6,6,8,7,11,9,9,14,u] := by
    rw [take_succ_getD _ 9
      (by rw [ports13.1]; exact Nat.lt_of_lt_of_le (by decide : 9<10) hw10),q13ninefixed]
    rfl
  obtain ⟨a,aa,forward13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 10 (by decide) hw10 10 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 10 := aa
  have q14 : (rows.getD (base+14) []).take 10=row14 u a := by
    change (rows.getD (base+14) []).take 10=
      (step 13 ((rows.getD (base+13) []).take 10) a.val).take 10 at forward13
    simpa only [q13,row14] using forward13
  obtain ⟨b,bb,forward14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 10 (by decide) hw10 10 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 10 := bb
  have q15 : (rows.getD (base+15) []).take 10=row15 u a b := by
    change (rows.getD (base+15) []).take 10=
      (step 14 ((rows.getD (base+14) []).take 10) b.val).take 10 at forward14
    simpa only [q14,row15] using forward14
  obtain ⟨c,cc,forward15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 10 (by decide) hw10 10 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10 := cc
  have q16 : (rows.getD (base+16) []).take 10=row16 u a b c := by
    change (rows.getD (base+16) []).take 10=
      (step 15 ((rows.getD (base+15) []).take 10) c.val).take 10 at forward15
    simpa only [q15,row16] using forward15
  obtain ⟨d,dd,forward16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 10 (by decide) hw10 9 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 10 := dd
  have q17 : (rows.getD (base+17) []).take 9=row17 u a b c d := by
    change (rows.getD (base+17) []).take 9=
      (step 16 ((rows.getD (base+16) []).take 10) d.val).take 9 at forward16
    simpa only [q16,row17] using forward16
  have rec13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9=
      ((rows.getD (base+13) []).getD 9 0+
        highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 10)/10 :=
    highCarryAt_eq _ _ 9
      (by rw [ports13.1]; exact Nat.lt_of_lt_of_le (by decide : 9<10) hw10)
  have gate13 : (u+a.val)/10=0 := by
    rw [high13nine,←acut] at rec13
    exact rec13.symm
  have upper : u≤9 := low_quotient_upper u a.val gate13
  have ports14 := edge_ports width (base+14) _ _
    (actual_edge width rows hc (base+14) (phase_lt base 14 hb (by decide)))
  have value14 : (rows.getD (base+14) []).getD 9 0=(row14 u a).getD 9 0 :=
    take_value _ (row14 u a) 10 9 (by decide) q14
  have rec14 : highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 9=
      ((rows.getD (base+14) []).getD 9 0+
        highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 10)/10 :=
    highCarryAt_eq _ _ 9
      (by rw [ports14.1]; exact Nat.lt_of_lt_of_le (by decide : 9<10) hw10)
  have gate14 : ((row14 u a).getD 9 0+b.val)/10=0 := by
    rw [high14nine,value14,←bcut] at rec14
    exact rec14.symm
  obtain ⟨u9,a0,b0,q14pure⟩ := input_selected u a b lower upper gate13 gate14
  have af : a=(0 : Fin 2) := Fin.ext a0
  have bf : b=(0 : Fin 2) := Fin.ext b0
  have q13fixed : (rows.getD (base+13) []).take 10=[8,6,6,8,7,11,9,9,14,9] := by
    simpa only [u9] using q13
  have q14fixed : (rows.getD (base+14) []).take 10=[17,12,12,16,15,3,0,0,9,9] :=
    q14.trans q14pure
  have q15zero : (rows.getD (base+15) []).take 10=row15 9 0 0 := by
    simpa only [u9,af,bf] using q15
  have q15fixed : (rows.getD (base+15) []).take 10=[8,11,6,10,13,9,3,0,9,18] :=
    q15zero.trans row15_fixed
  have c1 : c.val=1 := by
    apply one_from_not_zero c
    intro c0
    exact shifted14_no_low width rows hc base hb hw10 q13fixed q14fixed
      (acut.symm.trans a0) (bcut.symm.trans b0) (ccut.symm.trans c0)
  have cf : c=(1 : Fin 2) := Fin.ext c1
  have q16one : (rows.getD (base+16) []).take 10=row16 9 0 0 1 := by
    simpa only [u9,af,bf,cf] using q16
  have q16fixed : (rows.getD (base+16) []).take 10=[17,2,14,1,7,9,7,1,9,17] :=
    q16one.trans row16_fixed
  have q17one : (rows.getD (base+17) []).take 9=row17 9 0 0 1 d := by
    simpa only [u9,af,bf,cf] using q17
  have q17fixed : (rows.getD (base+17) []).take 9=[10,7,6,8,16,16,8,11,7] :=
    q17one.trans (row17_fixed d)
  have ports16 := edge_ports width (base+16) _ _
    (actual_edge width rows hc (base+16) (phase_lt base 16 hb (by decide)))
  have value16 : (rows.getD (base+16) []).getD 9 0=17 :=
    take_value _ _ 10 9 (by decide) q16fixed
  have rec16 : highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 9=
      ((rows.getD (base+16) []).getD 9 0+
        highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 10)/10 :=
    highCarryAt_eq _ _ 9
      (by rw [ports16.1]; exact Nat.lt_of_lt_of_le (by decide : 9<10) hw10)
  have high16nine : highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 9=1 := by
    rw [value16,←dcut,seventeen_quotient d] at rec16
    exact rec16
  have d9one : d9.val=1 := d9cut.trans high16nine
  have high17eight : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8=0 :=
    e8cut.symm.trans (noBoth d9one)
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 9,
    Nat.lt_succ_of_le (ports17.2.2.2.2.1 9)⟩
  have ecut : e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 9 := rfl
  exact ⟨hw11,retained,a,b,c,d,e,acut,bcut,ccut,dcut,ecut,a0,b0,c1,
    high16nine,high17eight,q13fixed,q14fixed,q15fixed,q16fixed,q17fixed⟩

theorem caps_low11_phase13_seven_eleven_nine_tenth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=9) :
    (rows.getD (base+13) []).getD 9 0=9 ∧
    highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 10=0 ∧
    highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 10=0 ∧
    highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10=1 := by
  obtain ⟨_hw,p⟩ := caps_low11_phase13_seven_eleven_nine_tenth_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth
  obtain ⟨a,b,c,_d,_e,acut,bcut,ccut,_dcut,_ecut,a0,b0,c1,
    _high16,_high17,q13,_q14,_q15,_q16,_q17⟩ := p.2
  exact ⟨take_value _ _ 10 9 (by decide) q13,
    acut.symm.trans a0,bcut.symm.trans b0,ccut.symm.trans c1⟩

theorem caps_low11_phase13_seven_eleven_nine_return_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=9) :
    11≤width ∧
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8=0 ∧
    (rows.getD (base+17) []).take 9=[10,7,6,8,16,16,8,11,7] := by
  obtain ⟨hw,p⟩ := caps_low11_phase13_seven_eleven_nine_tenth_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth
  obtain ⟨_a,_b,_c,_d,_e,_acut,_bcut,_ccut,_dcut,_ecut,_a0,_b0,_c1,
    _high16,high17,_q13,_q14,_q15,_q16,q17⟩ := p.2
  exact ⟨hw,high17,q17⟩

#print axioms caps_low11_phase13_seven_eleven_nine_tenth_incoming_profile
#print axioms caps_low11_phase13_seven_eleven_nine_tenth_profile
#print axioms caps_low11_phase13_seven_eleven_nine_tenth_values
#print axioms caps_low11_phase13_seven_eleven_nine_return_nine
end W20ScalarT240.Terminal13SevenElevenNineTenth
