import P196.W20ScalarT240.Terminal13SevenElevenIncomingAlgebra
import P196.W20ScalarT240.Terminal13SevenElevenHighSeventh
import P196.W20ScalarT240.MovingColumnTrap

namespace W20ScalarT240.Terminal13SevenElevenIncoming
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

private theorem scalar13_ne_nine (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) : scalar (base+13)≠9 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem boundary_eight (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (c : Fin 2)
    (h12 : scalar (base+12)=2+9*c.val)
    (h13 : (scalar (base+13)+scalarCarry (base+13))/10=1) : False := by
  rcases hb with rfl | rfl | rfl
  · change 8=2+9*c.val at h12
    omega
  · change 14=2+9*c.val at h12
    omega
  · change 0=1 at h13
    cases h13

private theorem extend_six (q : List Nat) (k j i : Fin 2) (p : Nat)
    (hw : 8≤q.length)
    (h : q.take 6=Terminal13SevenSixthResidual.source6 k j i p) :
    q.take 8=Terminal13SevenNineIncoming.source12 k j i p (q.getD 6 0) (q.getD 7 0) := by
  rw [take_succ_getD q 7 (by omega),take_succ_getD q 6 (by omega),h]
  rfl

def IncomingProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop :=
  Terminal13SevenElevenHighSeventh.ActualProfile rows base ∧
  ∃ j i : Fin 2, ∃ p q r : Fin 19, ∃ b c d : Fin 2,
    (rows.getD (base+12) []).take 8=
      Terminal13SevenNineIncoming.source12 k11 j i p.val q.val r.val ∧
    p.val=(rows.getD (base+12) []).getD 5 0 ∧
    q.val=(rows.getD (base+12) []).getD 6 0 ∧
    r.val=(rows.getD (base+12) []).getD 7 0 ∧
    b.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 6 ∧
    c.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 7 ∧
    d.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 8 ∧
    (p.val=4 ∨ p.val=13) ∧ q.val=7+9*b.val ∧ r.val=2+9*c.val

private theorem incoming_at_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (prior : Terminal13SevenElevenHighSeventh.ActualProfile rows base) :
    IncomingProfile rows base k11 := by
  obtain ⟨J,I,P,B,q12six,pval,bcut,pp⟩ :=
    Terminal13SevenSixthResidual.caps_low11_phase13_seven_incoming
      width rows hc base hb k11 hentry hfifth
  have ports := edge_ports width (base+12) _ _
    (actual_edge width rows hc (base+12) (phase_lt base 12 hb (by decide)))
  let q0 := (rows.getD (base+12) []).getD 6 0
  let r0 := (rows.getD (base+12) []).getD 7 0
  have q12eight0 : (rows.getD (base+12) []).take 8=
      Terminal13SevenNineIncoming.source12 k11 J I P.val q0 r0 :=
    extend_six _ k11 J I P.val (by rw [ports.1]; exact hw) q12six
  have qb : q0≤18 := ports.2.2.1 q0
    (List.mem_of_mem_take (by rw [q12eight0]; simp [Terminal13SevenNineIncoming.source12]))
  have rb : r0≤18 := ports.2.2.1 r0
    (List.mem_of_mem_take (by rw [q12eight0]; simp [Terminal13SevenNineIncoming.source12]))
  let Q : Fin 19 := ⟨q0,Nat.lt_succ_of_le qb⟩
  let R : Fin 19 := ⟨r0,Nat.lt_succ_of_le rb⟩
  have q12eight : (rows.getD (base+12) []).take 8=
      Terminal13SevenNineIncoming.source12 k11 J I P.val Q.val R.val := q12eight0
  let C : Fin 2 := ⟨highCarryAt (rows.getD (base+12) [])
      (scalarCarry (base+12)) 7,Nat.lt_succ_of_le (ports.2.2.2.2.1 7)⟩
  have ccut : C.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 7 := rfl
  obtain ⟨D,dd,forward12⟩ := caps_forward_prefix width rows hc base hb
    12 (by decide) 8 (by decide) hw 7 (by decide)
  have dcut : D.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 8 := dd
  have q13seven : (rows.getD (base+13) []).take 7=
      Terminal13SevenNineIncoming.image13 k11 J I P.val Q.val R.val D.val := by
    change (rows.getD (base+13) []).take 7=
      (step 12 ((rows.getD (base+12) []).take 8) D.val).take 7 at forward12
    simpa only [q12eight,Terminal13SevenNineIncoming.image13] using forward12
  have value6 : (rows.getD (base+12) []).getD 6 0=Q.val := rfl
  have value7 : (rows.getD (base+12) []).getD 7 0=R.val := rfl
  have rec6 : highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 6=
      ((rows.getD (base+12) []).getD 6 0+
        highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 7)/10 :=
    highCarryAt_eq _ _ 6
      (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide : 6<8) hw)
  have rec7 : highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 7=
      ((rows.getD (base+12) []).getD 7 0+
        highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 8)/10 :=
    highCarryAt_eq _ _ 7
      (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide : 7<8) hw)
  rw [value6,←bcut,←ccut] at rec6
  rw [value7,←ccut,←dcut] at rec7
  have six : (Terminal13SevenNineIncoming.image13 k11 J I P.val Q.val R.val D.val).getD 5 0=11 :=
    (take_value _ _ 7 5 (by decide) q13seven).symm.trans hsixth
  have hseven : (rows.getD (base+13) []).getD 6 0=9 := by
    obtain ⟨_b,_d,_a7,_b7,_b6,_c7,_d7,q13,_q14,_q15,_q16,_q17⟩ := prior.2
    exact take_value _ [8,6,6,8,7,11,9] 7 6 (by decide) q13
  have seven : (Terminal13SevenNineIncoming.image13 k11 J I P.val Q.val R.val D.val).getD 6 0=9 :=
    (take_value _ _ 7 6 (by decide) q13seven).symm.trans hseven
  rw [(Terminal13SevenNineIncoming.image_values k11 J I P.val Q.val R.val D.val).2.1,
    ←rec7,←rec6] at six
  rw [(Terminal13SevenNineIncoming.image_values k11 J I P.val Q.val R.val D.val).2.2,
    ←rec7] at seven
  have qq := eleven_source_seventh I P Q B C pp rec6 six
  have rr := nine_source_eighth I P Q R B C D pp qq rec7 seven
  exact ⟨prior,J,I,P,Q,R,B,C,D,q12eight,pval,rfl,rfl,bcut,ccut,dcut,pp,qq,rr⟩

theorem caps_low11_phase13_seven_eleven_high_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1) :
    9≤width ∧ IncomingProfile rows base k11 := by
  have prior := Terminal13SevenElevenHighSeventh.caps_low11_phase13_seven_eleven_high_seventh_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut
  have hw7 := Terminal13SevenSixthResidual.caps_low11_phase13_seven_width_seven
    width rows hc base hb k11 hentry hfifth
  have hseven : (rows.getD (base+13) []).getD 6 0=9 := by
    obtain ⟨_b,_d,_a7,_b7,_b6,_c7,_d7,q13,_q14,_q15,_q16,_q17⟩ := prior.2
    exact take_value _ [8,6,6,8,7,11,9] 7 6 (by decide) q13
  have a7 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 7=1 := by
    obtain ⟨_b,_d,a7,_rest⟩ := prior.2
    exact a7
  have hw8 : 8≤width := by
    by_cases hh : 8≤width
    · exact hh
    · have eq7 : width=7 := by omega
      subst width
      have tail := caps_scalar_tail 7 rows hc (base+13) (phase_lt base 13 hb (by decide))
      change (rows.getD (base+13) []).getD 6 0=scalar (base+13) at tail
      exact False.elim (scalar13_ne_nine base hb (tail.symm.trans hseven))
  have incoming := incoming_at_eight width rows hc base hb hw8 k11
    hentry hfifth hsixth prior
  have hw9 : 9≤width := by
    by_cases hh : 9≤width
    · exact hh
    · have eq8 : width=8 := by omega
      subst width
      obtain ⟨_j,_i,_p,_q,r,_b,c,_d,_q12,_pv,_qv,rv,_bc,_cc,_dc,_pp,_qq,rr⟩ := incoming.2
      have tail12 := caps_scalar_tail 8 rows hc (base+12) (phase_lt base 12 hb (by decide))
      change (rows.getD (base+12) []).getD 7 0=scalar (base+12) at tail12
      have physical12 : scalar (base+12)=2+9*c.val :=
        tail12.symm.trans (rv.symm.trans rr)
      have ports13 := edge_ports 8 (base+13) _ _
        (actual_edge 8 rows hc (base+13) (phase_lt base 13 hb (by decide)))
      have tail13 := caps_scalar_tail 8 rows hc (base+13) (phase_lt base 13 hb (by decide))
      change (rows.getD (base+13) []).getD 7 0=scalar (base+13) at tail13
      have end13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 8=
          scalarCarry (base+13) := by
        simpa only [ports13.1] using
          (highCarryAt_length (rows.getD (base+13) []) (scalarCarry (base+13)))
      have rec13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 7=
          ((rows.getD (base+13) []).getD 7 0+
            highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 8)/10 :=
        highCarryAt_eq _ _ 7 (by rw [ports13.1]; decide)
      rw [tail13,end13,a7] at rec13
      exact False.elim (boundary_eight base hb c physical12 rec13.symm)
  exact ⟨hw9,incoming⟩

def EighthProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop :=
  IncomingProfile rows base k11 ∧
  ∃ j i : Fin 2, ∃ p q r s : Fin 19, ∃ b c d e : Fin 2,
    (rows.getD (base+12) []).take 9=
      source12nine k11 j i p.val q.val r.val s.val ∧
    p.val=(rows.getD (base+12) []).getD 5 0 ∧
    q.val=(rows.getD (base+12) []).getD 6 0 ∧
    r.val=(rows.getD (base+12) []).getD 7 0 ∧
    s.val=(rows.getD (base+12) []).getD 8 0 ∧
    b.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 6 ∧
    c.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 7 ∧
    d.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 8 ∧
    e.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 9 ∧
    (p.val=4 ∨ p.val=13) ∧ q.val=7+9*b.val ∧ r.val=2+9*c.val ∧
    d.val=(s.val+e.val)/10 ∧
    (rows.getD (base+13) []).take 8=
      image13eight k11 j i p.val q.val r.val s.val e.val ∧
    (rows.getD (base+13) []).getD 7 0=
      (s.val+c.val)%10+(2+9*c.val+d.val)%10 ∧
    (rows.getD (base+13) []).getD 7 0≤12

theorem caps_low11_phase13_seven_eleven_high_eighth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1) :
    9≤width ∧ EighthProfile rows base k11 := by
  obtain ⟨hw,prior⟩ := caps_low11_phase13_seven_eleven_high_incoming_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut
  have retained : IncomingProfile rows base k11 := prior
  obtain ⟨j,i,p,q,r,b,c,d,q12eight,pv,qv,rv,bc,cc,dc,pp,qq,rr⟩ := prior.2
  have ports := edge_ports width (base+12) _ _
    (actual_edge width rows hc (base+12) (phase_lt base 12 hb (by decide)))
  let s0 := (rows.getD (base+12) []).getD 8 0
  have q12nine0 : (rows.getD (base+12) []).take 9=
      source12nine k11 j i p.val q.val r.val s0 := by
    rw [take_succ_getD _ 8
      (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide : 8<9) hw),q12eight]
    rfl
  have sb : s0≤18 := ports.2.2.1 s0
    (List.mem_of_mem_take (by rw [q12nine0]; simp [source12nine]))
  let S : Fin 19 := ⟨s0,Nat.lt_succ_of_le sb⟩
  have sv : S.val=(rows.getD (base+12) []).getD 8 0 := rfl
  have q12nine : (rows.getD (base+12) []).take 9=
      source12nine k11 j i p.val q.val r.val S.val := q12nine0
  obtain ⟨e,ee,forward12⟩ := caps_forward_prefix width rows hc base hb
    12 (by decide) 9 (by decide) hw 8 (by decide)
  have ec : e.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 9 := ee
  have q13eight : (rows.getD (base+13) []).take 8=
      image13eight k11 j i p.val q.val r.val S.val e.val := by
    change (rows.getD (base+13) []).take 8=
      (step 12 ((rows.getD (base+12) []).take 9) e.val).take 8 at forward12
    simpa only [q12nine,image13eight] using forward12
  have rec8 : highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 8=
      ((rows.getD (base+12) []).getD 8 0+
        highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 9)/10 :=
    highCarryAt_eq _ _ 8
      (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide : 8<9) hw)
  have cut8 : d.val=(S.val+e.val)/10 := by
    simpa only [←sv,←dc,←ec] using rec8
  have value13 : (rows.getD (base+13) []).getD 7 0=
      (S.val+c.val)%10+(2+9*c.val+d.val)%10 :=
    (take_value _ _ 8 7 (by decide) q13eight).trans
      (eighth_carry_value k11 j i p q r S b c d e pp qq rr cut8)
  have upper : (rows.getD (base+13) []).getD 7 0≤12 := by
    rw [value13]
    exact eighth_bound S.val c d
  exact ⟨hw,retained,j,i,p,q,r,S,b,c,d,e,q12nine,pv,qv,rv,sv,bc,cc,dc,ec,
    pp,qq,rr,cut8,q13eight,value13,upper⟩

private theorem reset_two (l : Nat) (hl : l≤1) : (2+l)/10=0 := by omega

theorem caps_low11_phase13_seven_eleven_high_eighth_twelve_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hhigh : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 8=1) :
    False := by
  obtain ⟨hw,result⟩ := caps_low11_phase13_seven_eleven_high_eighth_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut
  obtain ⟨_j,_i,_p,_q,r,s,_b,c,d,e,_q12,_pv,_qv,rv,sv,_bc,_cc,_dc,ec,
      _pp,_qq,rr,cut8,_q13,value13,_upper⟩ := result.2
  obtain ⟨c0,_d1,s9,e1⟩ :=
    eighth_twelve_select s c d e cut8 (value13.symm.trans heighth)
  have r2 : r.val=2 := by
    simpa only [c0,Nat.mul_zero,Nat.add_zero] using rr
  have value7 : (rows.getD (base+12) []).getD 7 0=2 := rv.symm.trans r2
  have value8 : (rows.getD (base+12) []).getD 8 0=9 := sv.symm.trans s9
  have high9 : highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 9=1 :=
    ec.symm.trans e1
  have ports := edge_ports width (base+12) _ _
    (actual_edge width rows hc (base+12) (phase_lt base 12 hb (by decide)))
  have rec7 : lowCarryAt (rows.getD (base+12) []) (leftLow (base+12) (cut (base+12))) 8=
      ((rows.getD (base+12) []).getD 7 0+
        lowCarryAt (rows.getD (base+12) []) (leftLow (base+12) (cut (base+12))) 7)/10 :=
    lowCarryAt_succ _ _ 7
      (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide : 7<9) hw)
  have low8 : lowCarryAt (rows.getD (base+12) []) (leftLow (base+12) (cut (base+12))) 8=0 := by
    rw [value7,reset_two _ (ports.2.2.2.1 7)] at rec7
    exact rec7
  have rec8 : lowCarryAt (rows.getD (base+12) []) (leftLow (base+12) (cut (base+12))) 9=
      ((rows.getD (base+12) []).getD 8 0+
        lowCarryAt (rows.getD (base+12) []) (leftLow (base+12) (cut (base+12))) 8)/10 :=
    lowCarryAt_succ _ _ 8
      (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide : 8<9) hw)
  have low9 : lowCarryAt (rows.getD (base+12) []) (leftLow (base+12) (cut (base+12))) 9=0 := by
    simpa only [value8,low8] using rec8
  have previous : highDigitAt (rows.getD (base+12) []) (scalarCarry (base+12)) 8=0 := by
    have digit := highDigitAt_eq (rows.getD (base+12) []) (scalarCarry (base+12)) 8
      (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide : 8<9) hw)
    simpa only [value8,high9] using digit
  rcases hb with rfl | rfl | rfl
  · exact MovingColumnTrap.moving_no_trap width 12
      (rows.getD 11 []) (rows.getD 12 []) (rows.getD 13 [])
      (actual_edge width rows hc 11 (by decide)) (actual_edge width rows hc 12 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      9 (by decide) hw low9 high9 hhigh previous
  · exact MovingColumnTrap.moving_no_trap width 92
      (rows.getD 91 []) (rows.getD 92 []) (rows.getD 93 [])
      (actual_edge width rows hc 91 (by decide)) (actual_edge width rows hc 92 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      9 (by decide) hw low9 high9 hhigh previous
  · exact MovingColumnTrap.moving_no_trap width 172
      (rows.getD 171 []) (rows.getD 172 []) (rows.getD 173 [])
      (actual_edge width rows hc 171 (by decide)) (actual_edge width rows hc 172 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      9 (by decide) hw low9 high9 hhigh previous

#print axioms caps_low11_phase13_seven_eleven_high_incoming_profile
#print axioms caps_low11_phase13_seven_eleven_high_eighth_profile
#print axioms caps_low11_phase13_seven_eleven_high_eighth_twelve_excluded
end W20ScalarT240.Terminal13SevenElevenIncoming
