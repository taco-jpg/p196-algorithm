import P196.W20ScalarT240.Terminal13SevenElevenNineNinthAlgebra
import P196.W20ScalarT240.Terminal13SevenElevenEighthActual
import P196.W20ScalarT240.MovingColumnTrap

namespace W20ScalarT240.Terminal13SevenElevenNineNinth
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

private theorem width_nine (width : Nat) (hw : 9≤width) (hn : ¬10≤width) :
    width=9 := by omega

private theorem prior_nine (x a b c d e : Nat) (q14 q15 q16 q17 : List Nat)
    (p : Terminal13SevenElevenEighth.Profile x a b c d e q14 q15 q16 q17)
    (hx : x=9) : a=1 ∧ c=1 ∧ e=1 := by
  rcases p with h | h | h | h
  · exact ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩
  · have impossible : (10 : Nat)=9 := h.1.symm.trans hx
    cases impossible
  · have impossible : (11 : Nat)=9 := h.1.symm.trans hx
    cases impossible
  · have impossible : (12 : Nat)=9 := h.1.symm.trans hx
    cases impossible

def IncomingNinthProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop :=
  Terminal13SevenElevenEighth.ActualProfile rows base k11 ∧
  ∃ j i : Fin 2, ∃ p q r s t : Fin 19, ∃ b c d e f : Fin 2,
    (rows.getD (base+12) []).take 10=source12ten k11 j i p.val q.val r.val s.val t.val ∧
    p.val=(rows.getD (base+12) []).getD 5 0 ∧
    q.val=(rows.getD (base+12) []).getD 6 0 ∧
    r.val=(rows.getD (base+12) []).getD 7 0 ∧
    s.val=(rows.getD (base+12) []).getD 8 0 ∧
    t.val=(rows.getD (base+12) []).getD 9 0 ∧
    b.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 6 ∧
    c.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 7 ∧
    d.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 8 ∧
    e.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 9 ∧
    f.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 10 ∧
    (p.val=4 ∨ p.val=13) ∧ q.val=7+9*b.val ∧ r.val=2+9*c.val ∧ s.val=7+9*d.val ∧
    e.val=(t.val+f.val)/10 ∧
    (rows.getD (base+13) []).take 9=image13nine k11 j i p.val q.val r.val s.val t.val f.val ∧
    (rows.getD (base+13) []).getD 8 0=(t.val+d.val)%10+(7+9*d.val+e.val)%10 ∧
    (rows.getD (base+13) []).getD 8 0≤17

private theorem getD_bound (q : List Nat) :
    (∀ x ∈ q,x≤18) → ∀ i,q.getD i 0≤18 := by
  induction q with
  | nil => intro _ i; simp
  | cons x xs ih =>
      intro bound i
      cases i with
      | zero => exact bound x (by simp)
      | succ i => exact ih (fun y hy => bound y (by simp [hy])) i

private theorem incoming_suffix
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw10 : 10≤width)
    (k11 j i : Fin 2) (p q r s T : Fin 19) (b c d e : Fin 2)
    (q12ten : (rows.getD (base+12) []).take 10=
      source12ten k11 j i p.val q.val r.val s.val T.val)
    (tvactual : T.val=(rows.getD (base+12) []).getD 9 0)
    (ec : e.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 9)
    (pp : p.val=4 ∨ p.val=13) (qq : q.val=7+9*b.val)
    (rr : r.val=2+9*c.val) (ss : s.val=7+9*d.val) :
    ∃ f : Fin 2,
      f.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 10 ∧
      e.val=(T.val+f.val)/10 ∧
      (rows.getD (base+13) []).take 9=image13nine k11 j i p.val q.val r.val s.val T.val f.val ∧
      (rows.getD (base+13) []).getD 8 0=(T.val+d.val)%10+(7+9*d.val+e.val)%10 ∧
      (rows.getD (base+13) []).getD 8 0≤17 := by
  have ports12 := edge_ports width (base+12) _ _
    (actual_edge width rows hc (base+12) (phase_lt base 12 hb (by decide)))
  obtain ⟨f,ff,forward12⟩ := caps_forward_prefix width rows hc base hb
    12 (by decide) 10 (by decide) hw10 9 (by decide)
  have fc : f.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 10 := ff
  have q13nine : (rows.getD (base+13) []).take 9=
      image13nine k11 j i p.val q.val r.val s.val T.val f.val := by
    change (rows.getD (base+13) []).take 9=
      (step 12 ((rows.getD (base+12) []).take 10) f.val).take 9 at forward12
    unfold image13nine
    rw [q12ten] at forward12
    exact forward12
  have rec9 : highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 9=
      ((rows.getD (base+12) []).getD 9 0+
        highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 10)/10 :=
    highCarryAt_eq _ _ 9
      (by rw [ports12.1]; exact Nat.lt_of_lt_of_le (by decide : 9<10) hw10)
  have cut9 : e.val=(T.val+f.val)/10 := by
    rw [←tvactual,←ec,←fc] at rec9
    exact rec9
  have value13nine : (rows.getD (base+13) []).getD 8 0=
      (T.val+d.val)%10+(7+9*d.val+e.val)%10 :=
    (take_value _ (image13nine k11 j i p.val q.val r.val s.val T.val f.val)
      9 8 (by decide) q13nine).trans
      (ninth_carry_value k11 j i p q r s T b c d e f pp qq rr ss cut9)
  have upper : (rows.getD (base+13) []).getD 8 0≤17 := by
    rw [value13nine]
    exact ninth_upper T.val d e
  exact ⟨f,fc,cut9,q13nine,value13nine,upper⟩

theorem caps_low11_phase13_seven_eleven_nine_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=9) :
    10≤width ∧ IncomingNinthProfile rows base k11 := by
  obtain ⟨hw9,prior⟩ :=
    Terminal13SevenElevenEighth.caps_low11_phase13_seven_eleven_high_eighth_profile
      width rows hc base hb k11 hentry hfifth hsixth hcut
  have retained : Terminal13SevenElevenEighth.ActualProfile rows base k11 := prior
  obtain ⟨j,i,p,q,r,s,b,c,d,e,q12nine,pv,qv,rv,sv,bc,cc,dc,ec,
    pp,qq,rr,cut8,_q13eight,value13,_upper13⟩ := prior.1.2
  have ss : s.val=7+9*d.val :=
    incoming_nine_source s c d e cut8 (value13.symm.trans heighth)
  have hw10 : 10≤width := by
    by_cases hh : 10≤width
    · exact hh
    · have eq9 : width=9 := width_nine width hw9 hh
      subst width
      have tail12 := caps_scalar_tail 9 rows hc (base+12) (phase_lt base 12 hb (by decide))
      change (rows.getD (base+12) []).getD 8 0=scalar (base+12) at tail12
      exact False.elim (scalar12_ne_source base hb d (tail12.symm.trans (sv.symm.trans ss)))
  have ports12 := edge_ports width (base+12) _ _
    (actual_edge width rows hc (base+12) (phase_lt base 12 hb (by decide)))
  let tv := (rows.getD (base+12) []).getD 9 0
  have q12ten0 : (rows.getD (base+12) []).take 10=
      source12ten k11 j i p.val q.val r.val s.val tv := by
    rw [take_succ_getD _ 9
      (by rw [ports12.1]; exact Nat.lt_of_lt_of_le (by decide : 9<10) hw10),q12nine]
    rfl
  have tb : tv≤18 := getD_bound _ ports12.2.2.1 9
  let T : Fin 19 := ⟨tv,Nat.lt_succ_of_le tb⟩
  have tvactual : T.val=(rows.getD (base+12) []).getD 9 0 := rfl
  have q12ten : (rows.getD (base+12) []).take 10=
      source12ten k11 j i p.val q.val r.val s.val T.val := q12ten0
  obtain ⟨f,fc,cut9,q13nine,value13nine,upper⟩ :=
    incoming_suffix width rows hc base hb hw10 k11 j i p q r s T b c d e
      q12ten tvactual ec pp qq rr ss
  exact ⟨hw10,retained,j,i,p,q,r,s,T,b,c,d,e,f,q12ten,pv,qv,rv,sv,tvactual,
    bc,cc,dc,ec,fc,pp,qq,rr,ss,cut9,q13nine,value13nine,upper⟩

def ActualProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop :=
  IncomingNinthProfile rows base k11 ∧
  ∃ z : Fin 18, ∃ a b c d e : Fin 2,
    z.val=(rows.getD (base+13) []).getD 8 0 ∧
    a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9 ∧
    b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 9 ∧
    c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 9 ∧
    d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 9 ∧
    e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8 ∧
    (rows.getD (base+13) []).take 9=[8,6,6,8,7,11,9,9,z.val] ∧
    (rows.getD (base+14) []).take 9=row14 z.val a ∧
    (rows.getD (base+15) []).take 9=row15 z.val a b ∧
    (rows.getD (base+16) []).take 9=row16 z.val a b c ∧
    (rows.getD (base+17) []).take 8=row17 z.val a b c d ∧
    Profile z.val a.val b.val c.val d.val e.val
      ((rows.getD (base+14) []).take 9) ((rows.getD (base+15) []).take 9)
      ((rows.getD (base+16) []).take 9) ((rows.getD (base+17) []).take 8) ∧
    highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 8=d.val ∧
    (d.val=1 → e.val=0)

private theorem reset_one (l : Nat) (hl : l≤1) : (1+l)/10=0 := by omega

private theorem nine_quotient (d : Nat) (hd : d≤1) : (9+d)/10=d := by omega

private theorem moving16_no_both
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 9≤width)
    (q16 : (rows.getD (base+16) []).take 9=[17,2,14,1,7,9,7,1,9])
    (hd : highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 9=1)
    (he : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8=1) : False := by
  have ports16 := edge_ports width (base+16) _ _
    (actual_edge width rows hc (base+16) (phase_lt base 16 hb (by decide)))
  have value7 : (rows.getD (base+16) []).getD 7 0=1 :=
    take_value _ [17,2,14,1,7,9,7,1,9] 9 7 (by decide) q16
  have value8 : (rows.getD (base+16) []).getD 8 0=9 :=
    take_value _ [17,2,14,1,7,9,7,1,9] 9 8 (by decide) q16
  have rec7 : lowCarryAt (rows.getD (base+16) []) (leftLow (base+16) (cut (base+16))) 8=
      ((rows.getD (base+16) []).getD 7 0+
        lowCarryAt (rows.getD (base+16) []) (leftLow (base+16) (cut (base+16))) 7)/10 :=
    lowCarryAt_succ _ _ 7
      (by rw [ports16.1]; exact Nat.lt_of_lt_of_le (by decide : 7<9) hw)
  have low8 : lowCarryAt (rows.getD (base+16) []) (leftLow (base+16) (cut (base+16))) 8=0 := by
    rw [value7,reset_one _ (ports16.2.2.2.1 7)] at rec7
    exact rec7
  have rec8 : lowCarryAt (rows.getD (base+16) []) (leftLow (base+16) (cut (base+16))) 9=
      ((rows.getD (base+16) []).getD 8 0+
        lowCarryAt (rows.getD (base+16) []) (leftLow (base+16) (cut (base+16))) 8)/10 :=
    lowCarryAt_succ _ _ 8
      (by rw [ports16.1]; exact Nat.lt_of_lt_of_le (by decide : 8<9) hw)
  have low9 : lowCarryAt (rows.getD (base+16) []) (leftLow (base+16) (cut (base+16))) 9=0 := by
    simpa only [value8,low8] using rec8
  have previous : highDigitAt (rows.getD (base+16) []) (scalarCarry (base+16)) 8=0 := by
    have digit := highDigitAt_eq (rows.getD (base+16) []) (scalarCarry (base+16)) 8
      (by rw [ports16.1]; exact Nat.lt_of_lt_of_le (by decide : 8<9) hw)
    simpa only [value8,hd] using digit
  rcases hb with rfl | rfl | rfl
  · exact MovingColumnTrap.moving_no_trap width 16
      (rows.getD 15 []) (rows.getD 16 []) (rows.getD 17 [])
      (actual_edge width rows hc 15 (by decide)) (actual_edge width rows hc 16 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      9 (by decide) hw low9 hd he previous
  · exact MovingColumnTrap.moving_no_trap width 96
      (rows.getD 95 []) (rows.getD 96 []) (rows.getD 97 [])
      (actual_edge width rows hc 95 (by decide)) (actual_edge width rows hc 96 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      9 (by decide) hw low9 hd he previous
  · exact MovingColumnTrap.moving_no_trap width 176
      (rows.getD 175 []) (rows.getD 176 []) (rows.getD 177 [])
      (actual_edge width rows hc 175 (by decide)) (actual_edge width rows hc 176 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      9 (by decide) hw low9 hd he previous

private theorem incoming_ports (rows : List (List Nat)) (base : Nat) (k11 : Fin 2)
    (incoming : IncomingNinthProfile rows base k11)
    (heighth : (rows.getD (base+13) []).getD 7 0=9) :
    (rows.getD (base+13) []).getD 8 0≤17 ∧
    (rows.getD (base+13) []).take 8=[8,6,6,8,7,11,9,9] ∧
    highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 8=1 ∧
    highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 8=1 ∧
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7=1 := by
  have upper : (rows.getD (base+13) []).getD 8 0≤17 := by
    obtain ⟨_j,_i,_p,_q,_r,_s,_t,_b,_c,_d,_e,_f,_q12,_pv,_qv,_rv,_sv,_tv,
      _bc,_cc,_dc,_ec,_fc,_pp,_qq,_rr,_ss,_cut9,_q13,_value,upper⟩ := incoming.2
    exact upper
  obtain ⟨x0,a0,b0,c0,d0,e0,xval,a8,_b8,c8,_d8,e7,
    q13eight,_q14eight,_q15eight,_q16eight,_q17seven,priorSelected⟩ := incoming.1.2.2
  have hx0 : x0.val=9 := xval.trans heighth
  obtain ⟨aone,cone,eone⟩ := prior_nine _ _ _ _ _ _ _ _ _ _ priorSelected hx0
  have q13eightfixed : (rows.getD (base+13) []).take 8=[8,6,6,8,7,11,9,9] := by
    rw [q13eight,hx0]
  exact ⟨upper,q13eightfixed,a8.symm.trans aone,c8.symm.trans cone,e7.symm.trans eone⟩

private theorem actual_cut_gate
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (i : Nat) (hi : i<width)
    (x a h : Nat)
    (value : (rows.getD t []).getD i 0=x)
    (nextCut : highCarryAt (rows.getD t []) (scalarCarry t) (i+1)=a)
    (thisCut : highCarryAt (rows.getD t []) (scalarCarry t) i=h) :
    (x+a)/10=h := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have rec := highCarryAt_eq (rows.getD t []) (scalarCarry t) i
    (by rw [ports.1]; exact hi)
  rw [value,nextCut,thisCut] at rec
  exact rec.symm

private theorem ninth_forwards
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw9 : 9≤width)
    (z : Fin 18)
    (q13 : (rows.getD (base+13) []).take 9=[8,6,6,8,7,11,9,9,z.val]) :
    ∃ a b c d e : Fin 2,
      a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9 ∧
      b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 9 ∧
      c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 9 ∧
      d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 9 ∧
      e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8 ∧
      (rows.getD (base+14) []).take 9=row14 z.val a ∧
      (rows.getD (base+15) []).take 9=row15 z.val a b ∧
      (rows.getD (base+16) []).take 9=row16 z.val a b c ∧
      (rows.getD (base+17) []).take 8=row17 z.val a b c d := by
  obtain ⟨a,aa,forward13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 9 (by decide) hw9 9 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9 := aa
  have q14 : (rows.getD (base+14) []).take 9=row14 z.val a := by
    change (rows.getD (base+14) []).take 9=
      (step 13 ((rows.getD (base+13) []).take 9) a.val).take 9 at forward13
    unfold row14
    rw [q13] at forward13
    exact forward13
  obtain ⟨b,bb,forward14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 9 (by decide) hw9 9 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 9 := bb
  have q15 : (rows.getD (base+15) []).take 9=row15 z.val a b := by
    change (rows.getD (base+15) []).take 9=
      (step 14 ((rows.getD (base+14) []).take 9) b.val).take 9 at forward14
    unfold row15
    rw [q14] at forward14
    exact forward14
  obtain ⟨c,cc,forward15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 9 (by decide) hw9 9 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 9 := cc
  have q16 : (rows.getD (base+16) []).take 9=row16 z.val a b c := by
    change (rows.getD (base+16) []).take 9=
      (step 15 ((rows.getD (base+15) []).take 9) c.val).take 9 at forward15
    unfold row16
    rw [q15] at forward15
    exact forward15
  obtain ⟨d,dd,forward16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 9 (by decide) hw9 8 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 9 := dd
  have q17 : (rows.getD (base+17) []).take 8=row17 z.val a b c d := by
    change (rows.getD (base+17) []).take 8=
      (step 16 ((rows.getD (base+16) []).take 9) d.val).take 8 at forward16
    unfold row17
    rw [q16] at forward16
    exact forward16
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8,
    Nat.lt_succ_of_le (ports17.2.2.2.2.1 8)⟩
  have ecut : e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8 := rfl
  exact ⟨a,b,c,d,e,acut,bcut,ccut,dcut,ecut,q14,q15,q16,q17⟩

private theorem profile_transport (z : Nat) (a b c d e : Fin 2)
    (q14 q15 q16 q17 : List Nat)
    (h14 : q14=row14 z a) (h15 : q15=row15 z a b)
    (h16 : q16=row16 z a b c) (h17 : q17=row17 z a b c d)
    (selected : Profile z a.val b.val c.val d.val e.val
      (row14 z a) (row15 z a b) (row16 z a b c) (row17 z a b c d)) :
    Profile z a.val b.val c.val d.val e.val q14 q15 q16 q17 := by
  rw [h14,h15,h16,h17]
  exact selected

private theorem cut16_of_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw9 : 9≤width)
    (d : Fin 2)
    (q16 : (rows.getD (base+16) []).take 9=[17,2,14,1,7,9,7,1,9])
    (dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 9) :
    highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 8=d.val := by
  have value16 : (rows.getD (base+16) []).getD 8 0=9 :=
    take_value _ [17,2,14,1,7,9,7,1,9] 9 8 (by decide) q16
  have relation := actual_cut_gate width rows hc (base+16) (phase_lt base 16 hb (by decide))
    8 (Nat.lt_of_lt_of_le (by decide : 8<9) hw9) 9 d.val
    (highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 8)
    value16 dcut.symm rfl
  rw [nine_quotient d.val (Nat.le_of_lt_succ d.isLt)] at relation
  exact relation.symm

theorem caps_low11_phase13_seven_eleven_nine_ninth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=9) :
    10≤width ∧ ActualProfile rows base k11 := by
  obtain ⟨hw10,incoming⟩ := caps_low11_phase13_seven_eleven_nine_incoming_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth
  have retained : IncomingNinthProfile rows base k11 := incoming
  obtain ⟨upper,q13eightfixed,high13eight,high15eight,high17seven⟩ :=
    incoming_ports rows base k11 incoming heighth
  have hw9 : 9≤width := Nat.le_trans (by decide : 9≤10) hw10
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (phase_lt base 13 hb (by decide)))
  let z : Fin 18 := ⟨(rows.getD (base+13) []).getD 8 0,Nat.lt_succ_of_le upper⟩
  have zval : z.val=(rows.getD (base+13) []).getD 8 0 := rfl
  have q13 : (rows.getD (base+13) []).take 9=[8,6,6,8,7,11,9,9,z.val] := by
    rw [take_succ_getD _ 8
      (by rw [ports13.1]; exact Nat.lt_of_lt_of_le (by decide : 8<9) hw9),q13eightfixed]
    rfl
  obtain ⟨a,b,c,d,e,acut,bcut,ccut,dcut,ecut,q14,q15,q16,q17⟩ :=
    ninth_forwards width rows hc base hb hw9 z q13
  have gate13 : (z.val+a.val)/10=1 :=
    actual_cut_gate width rows hc (base+13) (phase_lt base 13 hb (by decide))
      8 (Nat.lt_of_lt_of_le (by decide : 8<9) hw9) z.val a.val 1
      zval.symm acut.symm high13eight
  have value15 : (rows.getD (base+15) []).getD 8 0=(row15 z.val a b).getD 8 0 :=
    take_value _ (row15 z.val a b) 9 8 (by decide) q15
  have gate15 : ((row15 z.val a b).getD 8 0+c.val)/10=1 :=
    actual_cut_gate width rows hc (base+15) (phase_lt base 15 hb (by decide))
      8 (Nat.lt_of_lt_of_le (by decide : 8<9) hw9) ((row15 z.val a b).getD 8 0) c.val 1
      value15 ccut.symm high15eight
  have value17 : (rows.getD (base+17) []).getD 7 0=(row17 z.val a b c d).getD 7 0 :=
    take_value _ (row17 z.val a b c d) 8 7 (by decide) q17
  have gate17 : ((row17 z.val a b c d).getD 7 0+e.val)/10=1 :=
    actual_cut_gate width rows hc (base+17) (phase_lt base 17 hb (by decide))
      7 (Nat.lt_of_lt_of_le (by decide : 7<9) hw9) ((row17 z.val a b c d).getD 7 0) e.val 1
      value17 ecut.symm high17seven
  have selected := certificate z.val a b c d e
    (quotient_lower z.val a gate13) upper gate13 gate15 gate17
  have actualSelected : Profile z.val a.val b.val c.val d.val e.val
      ((rows.getD (base+14) []).take 9) ((rows.getD (base+15) []).take 9)
      ((rows.getD (base+16) []).take 9) ((rows.getD (base+17) []).take 8) :=
    profile_transport z.val a b c d e _ _ _ _ q14 q15 q16 q17 selected
  have q16fixed : (rows.getD (base+16) []).take 9=[17,2,14,1,7,9,7,1,9] := by
    obtain ⟨_z14,_a0,_b0,_c1,_q14,_q15,q16fixed,_q17⟩ := actualSelected
    exact q16fixed
  have cut16link : highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 8=d.val :=
    cut16_of_nine width rows hc base hb hw9 d q16fixed dcut
  have noBoth : d.val=1 → e.val=0 := by
    intro hd
    apply bit_zero_of_not_one e
    intro he
    exact moving16_no_both width rows hc base hb hw9 q16fixed
      (dcut.symm.trans hd) (ecut.symm.trans he)
  exact ⟨hw10,retained,z,a,b,c,d,e,zval,acut,bcut,ccut,dcut,ecut,
    q13,q14,q15,q16,q17,actualSelected,cut16link,noBoth⟩

theorem caps_low11_phase13_seven_eleven_nine_ninth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=9) :
    (rows.getD (base+13) []).getD 8 0=14 ∧
    highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9=0 ∧
    highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 9=0 ∧
    highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 9=1 := by
  obtain ⟨_hw,p⟩ := caps_low11_phase13_seven_eleven_nine_ninth_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth
  obtain ⟨_z,_a,_b,_c,_d,_e,zval,acut,bcut,ccut,_dcut,_ecut,
    _q13,_q14,_q15,_q16,_q17,selected,_link,_noBoth⟩ := p.2
  exact ⟨zval.symm.trans selected.1,acut.symm.trans selected.2.1,
    bcut.symm.trans selected.2.2.1,ccut.symm.trans selected.2.2.2.1⟩

theorem caps_low11_phase13_seven_eleven_nine_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=9) :
    ∃ d e : Fin 2,
      highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 8=d.val ∧
      highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 9=d.val ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8=e.val ∧
      (rows.getD (base+17) []).take 8=[10,7,6,8,16,16,8,10+d.val] ∧
      (d.val=1 → e.val=0) := by
  obtain ⟨_hw,p⟩ := caps_low11_phase13_seven_eleven_nine_ninth_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth
  obtain ⟨_z,_a,_b,_c,d,e,_zval,_acut,_bcut,_ccut,dcut,ecut,
    _q13,_q14,_q15,_q16,_q17,selected,link,noBoth⟩ := p.2
  obtain ⟨_z14,_a0,_b0,_c1,_r14,_r15,_r16,r17⟩ := selected
  exact ⟨d,e,link,dcut.symm,ecut.symm,r17,noBoth⟩

#print axioms caps_low11_phase13_seven_eleven_nine_incoming_profile
#print axioms caps_low11_phase13_seven_eleven_nine_ninth_profile
#print axioms caps_low11_phase13_seven_eleven_nine_ninth_values
#print axioms caps_low11_phase13_seven_eleven_nine_return
end W20ScalarT240.Terminal13SevenElevenNineNinth
