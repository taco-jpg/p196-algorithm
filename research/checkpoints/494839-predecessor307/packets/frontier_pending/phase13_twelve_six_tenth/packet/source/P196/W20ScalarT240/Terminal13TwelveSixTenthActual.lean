import P196.W20ScalarT240.Terminal13TwelveSixTenthAlgebra
import P196.W20ScalarT240.Terminal13SevenElevenTwelveNinthActual
import P196.W20ScalarT240.MovingColumnDualTrap

namespace W20ScalarT240.Terminal13TwelveSixTenth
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

private theorem quotient_at (q p : List Nat) (s n i c r : Nat)
    (hi : i<n) (hn : i<q.length) (hq : q.take n=p)
    (hnext : highCarryAt q s (i+1)=c) (hhere : highCarryAt q s i=r) :
    (p.getD i 0+c)/10=r := by
  have value := take_value q p n i hi hq
  have recurrence : highCarryAt q s i=(q.getD i 0+highCarryAt q s (i+1))/10 :=
    highCarryAt_eq q s i hn
  rw [value,hnext,hhere] at recurrence
  exact recurrence.symm

private theorem width_eq (n width : Nat) (hw : n≤width) (hn : ¬n+1≤width) :
    width=n := by omega

private theorem scalar12_ne_nine (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) : scalar (base+12)≠9 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem scalar12_ne_sixteen (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) : scalar (base+12)≠16 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem image_lower (y f : Nat) : 6≤(y+1)%10+6+f := by omega

def IncomingTenthProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop :=
  Terminal13SevenElevenTwelveNinth.ActualProfile rows base k11 ∧
  ∃ j i : Fin 2, ∃ p y : Fin 19, ∃ b f g : Fin 2,
    (rows.getD (base+12) []).take 11=source12eleven k11 j i p.val b y.val ∧
    p.val=(rows.getD (base+12) []).getD 5 0 ∧
    y.val=(rows.getD (base+12) []).getD 10 0 ∧
    b.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 6 ∧
    highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 7=0 ∧
    highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 8=1 ∧
    highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 9=1 ∧
    f.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 10 ∧
    g.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 11 ∧
    (p.val=4 ∨ p.val=13) ∧ f.val=(y.val+g.val)/10 ∧
    (rows.getD (base+13) []).take 10=image13ten k11 j i p.val b y.val g.val ∧
    (rows.getD (base+13) []).getD 9 0=(y.val+1)%10+6+f.val ∧
    6≤(rows.getD (base+13) []).getD 9 0

/-- The physical phase12 endpoint rules out both widths9 and10.
All later suffixes remain the actual suffixes of this same row. -/
theorem caps_low11_phase13_twelve_six_tenth_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6) :
    11≤width ∧ IncomingTenthProfile rows base k11 := by
  obtain ⟨hw9,prior⟩ :=
    Terminal13SevenElevenTwelveNinth.caps_low11_phase13_seven_eleven_twelve_ninth_profile
      width rows hc base hb k11 hentry hfifth hsixth hcut heighth
  have retained : Terminal13SevenElevenTwelveNinth.ActualProfile rows base k11 := prior
  obtain ⟨j,i,p,q,r,s,b,c,d,e,q12nine,pv,_qv,_rv,sv,bc,cc,dc,ec,
    pp,qq,rr,cut8,_q13eight,value13,_upper⟩ := prior.1.1.2
  obtain ⟨cZero,dOne,sNine,eOne⟩ :=
    Terminal13SevenElevenIncoming.eighth_twelve_select s c d e cut8
      (value13.symm.trans heighth)
  have high12seven : highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 7=0 :=
    cc.symm.trans cZero
  have high12eight : highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 8=1 :=
    dc.symm.trans dOne
  have high12nine : highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 9=1 :=
    ec.symm.trans eOne
  have value12nine : (rows.getD (base+12) []).getD 8 0=9 := sv.symm.trans sNine
  have q12fixed : (rows.getD (base+12) []).take 9=
      [3,14,1+9*k11.val,5+9*j.val,3+9*i.val,p.val,7+9*b.val,2,9] := by
    simpa only [Terminal13SevenElevenIncoming.source12nine,qq,rr,cZero,sNine,
      Nat.mul_zero,Nat.add_zero] using q12nine
  have hw10 : 10≤width := by
    by_cases hh : 10≤width
    · exact hh
    · have equal : width=9 := width_eq 9 width hw9 hh
      subst width
      have tail := caps_scalar_tail 9 rows hc (base+12) (phase_lt base 12 hb (by decide))
      change (rows.getD (base+12) []).getD 8 0=scalar (base+12) at tail
      exact False.elim (scalar12_ne_nine base hb (tail.symm.trans value12nine))
  have ports12 := edge_ports width (base+12) _ _
    (actual_edge width rows hc (base+12) (phase_lt base 12 hb (by decide)))
  let t0 := (rows.getD (base+12) []).getD 9 0
  have q12ten0 : (rows.getD (base+12) []).take 10=source12ten k11 j i p.val b t0 := by
    rw [take_succ_getD _ 9
      (by rw [ports12.1]; exact Nat.lt_of_lt_of_le (by decide : 9<10) hw10),q12fixed]
    rfl
  have tb : t0≤18 := ports12.2.2.1 t0
    (List.mem_of_mem_take (by rw [q12ten0]; simp [source12ten]))
  let T : Fin 19 := ⟨t0,Nat.lt_succ_of_le tb⟩
  have tv : T.val=(rows.getD (base+12) []).getD 9 0 := rfl
  have q12ten : (rows.getD (base+12) []).take 10=source12ten k11 j i p.val b T.val := q12ten0
  obtain ⟨f,ff,forwardTen⟩ := caps_forward_prefix width rows hc base hb
    12 (by decide) 10 (by decide) hw10 9 (by decide)
  have fc : f.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 10 := ff
  have gate12 : (T.val+f.val)/10=1 :=
    quotient_at _ (source12ten k11 j i p.val b T.val) _ 10 9 _ _ (by decide)
      (by rw [ports12.1]; exact Nat.lt_of_lt_of_le (by decide : 9<10) hw10)
      q12ten fc.symm high12nine
  have q13imageNine : (rows.getD (base+13) []).take 9=
      image13nine k11 j i p.val b T.val f.val := by
    change (rows.getD (base+13) []).take 9=
      (step 12 ((rows.getD (base+12) []).take 10) f.val).take 9 at forwardTen
    simpa only [q12ten,image13nine] using forwardTen
  have imageNine : (rows.getD (base+13) []).getD 8 0=T.val%10 :=
    (take_value _ (image13nine k11 j i p.val b T.val f.val) 9 8 (by decide) q13imageNine).trans
      (ninth_image_value k11 j i p.val b T.val f.val pp gate12)
  have tSixteen : T.val=16 := source_ten_sixteen T f gate12 (imageNine.symm.trans hninth)
  have value12ten : (rows.getD (base+12) []).getD 9 0=16 := tv.symm.trans tSixteen
  have hw11 : 11≤width := by
    by_cases hh : 11≤width
    · exact hh
    · have equal : width=10 := width_eq 10 width hw10 hh
      subst width
      have tail := caps_scalar_tail 10 rows hc (base+12) (phase_lt base 12 hb (by decide))
      change (rows.getD (base+12) []).getD 9 0=scalar (base+12) at tail
      exact False.elim (scalar12_ne_sixteen base hb (tail.symm.trans value12ten))
  let y0 := (rows.getD (base+12) []).getD 10 0
  have q12eleven0 : (rows.getD (base+12) []).take 11=
      source12eleven k11 j i p.val b y0 := by
    rw [take_succ_getD _ 10
      (by rw [ports12.1]; exact Nat.lt_of_lt_of_le (by decide : 10<11) hw11),q12ten,tSixteen]
    rfl
  have yb : y0≤18 := ports12.2.2.1 y0
    (List.mem_of_mem_take (by rw [q12eleven0]; simp [source12eleven,source12ten]))
  let Y : Fin 19 := ⟨y0,Nat.lt_succ_of_le yb⟩
  have yv : Y.val=(rows.getD (base+12) []).getD 10 0 := rfl
  have q12eleven : (rows.getD (base+12) []).take 11=
      source12eleven k11 j i p.val b Y.val := q12eleven0
  obtain ⟨g,gg,forwardEleven⟩ := caps_forward_prefix width rows hc base hb
    12 (by decide) 11 (by decide) hw11 10 (by decide)
  have gc : g.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 11 := gg
  have rec10 : highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 10=
      ((rows.getD (base+12) []).getD 10 0+
        highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 11)/10 :=
    highCarryAt_eq _ _ 10
      (by rw [ports12.1]; exact Nat.lt_of_lt_of_le (by decide : 10<11) hw11)
  have link : f.val=(Y.val+g.val)/10 := by
    simpa only [←yv,←fc,←gc] using rec10
  have q13imageTen : (rows.getD (base+13) []).take 10=
      image13ten k11 j i p.val b Y.val g.val := by
    change (rows.getD (base+13) []).take 10=
      (step 12 ((rows.getD (base+12) []).take 11) g.val).take 10 at forwardEleven
    simpa only [q12eleven,image13ten] using forwardEleven
  have value13ten : (rows.getD (base+13) []).getD 9 0=(Y.val+1)%10+6+f.val :=
    (take_value _ (image13ten k11 j i p.val b Y.val g.val) 10 9 (by decide) q13imageTen).trans
      (tenth_carry_value k11 j i p.val b Y.val f g pp link)
  have lower : 6≤(rows.getD (base+13) []).getD 9 0 := by
    rw [value13ten]
    exact image_lower Y.val f.val
  exact ⟨hw11,retained,j,i,p,Y,b,f,g,q12eleven,pv,yv,bc,
    high12seven,high12eight,high12nine,fc,gc,pp,link,q13imageTen,value13ten,lower⟩

private theorem phases12 (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+12)-1=base+11 ∧ (base+11+1)%240=base+12 ∧
    (base+12+1)%240=base+13 ∧
    clock ((base+12)-1)=0 ∧ advance ((base+12)-1)≠1 ∧
    clock (base+12)=1 ∧ advance (base+12)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide

/-- The omitted incoming suffix belongs to the original phase12 word;
its zero inlet cannot be replaced by an independent outgoing bit. -/
theorem caps_phase12_sixteen_nine_dual_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 11≤width)
    (k j i : Fin 2) (p : Nat) (b : Fin 2) (hp : p=4 ∨ p=13)
    (q12 : (rows.getD (base+12) []).take 11=source12eleven k j i p b 9)
    (h12 : highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 11=0)
    (h13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 10=0) :
    False := by
  obtain ⟨previous,nextA,nextB,clockA,advanceA,clockB,advanceB⟩ := phases12 base hb
  have edgeA0 := actual_edge width rows hc (base+11) (phase_lt base 11 hb (by decide))
  have edgeB0 := actual_edge width rows hc (base+12) (phase_lt base 12 hb (by decide))
  have edgeA : edgeB width ((base+12)-1) (rows.getD (base+11) [])
      (rows.getD (base+12) [])=true := by
    simpa only [previous,nextA] using edgeA0
  have edgeB' : edgeB width (base+12) (rows.getD (base+12) [])
      (rows.getD (base+13) [])=true := by
    simpa only [nextB] using edgeB0
  have ports12 := edge_ports width (base+12) _ _ edgeB'
  have leftBound : leftLow (base+12) (cut (base+12))≤1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  let l : Fin 2 := ⟨leftLow (base+12) (cut (base+12)),Nat.lt_succ_of_le leftBound⟩
  have low12 : lowCarryAt (rows.getD (base+12) [])
      (leftLow (base+12) (cut (base+12))) 11=1 := by
    unfold lowCarryAt
    rw [q12]
    exact source_low_eleven k j i p b l hp
  have value12 : (rows.getD (base+12) []).getD 10 0=9 :=
    take_value _ (source12eleven k j i p b 9) 11 10 (by decide) q12
  have digit12 : highDigitAt (rows.getD (base+12) []) (scalarCarry (base+12)) 10=9 := by
    rw [highDigitAt_eq _ _ 10
      (by rw [ports12.1]; exact Nat.lt_of_lt_of_le (by decide : 10<11) hw)]
    change ((rows.getD (base+12) []).getD 10 0+
      highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 11)%10=9
    rw [value12,h12]
  exact MovingColumnDualTrap.moving_no_dual_trap width (base+12)
    (rows.getD (base+11) []) (rows.getD (base+12) []) (rows.getD (base+13) [])
    edgeA edgeB' clockA advanceA clockB advanceB 11 (by decide) hw low12 h12
    (by simpa only [nextB] using h13) digit12

def ActualProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop :=
  IncomingTenthProfile rows base k11 ∧
  ∃ x : Fin 19, ∃ a b c d e : Fin 2,
    x.val=(rows.getD (base+13) []).getD 9 0 ∧
    a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 10 ∧
    b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 10 ∧
    c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10 ∧
    d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 10 ∧
    e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 9 ∧
    (rows.getD (base+13) []).take 10=[8,6,6,8,7,11,9,12,6,x.val] ∧
    (rows.getD (base+14) []).take 10=row14 x.val a ∧
    (rows.getD (base+15) []).take 10=row15 x.val a b ∧
    (rows.getD (base+16) []).take 10=row16 x.val a b c ∧
    (rows.getD (base+17) []).take 9=row17 x.val a b c d ∧
    ReducedProfile x.val a.val c.val
      ((rows.getD (base+14) []).take 10) ((rows.getD (base+15) []).take 10)
      ((rows.getD (base+16) []).take 10) ((rows.getD (base+17) []).take 9) ∧
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8=1

theorem caps_low11_phase13_twelve_six_tenth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6) :
    11≤width ∧ ActualProfile rows base k11 := by
  obtain ⟨hw11,incoming⟩ := caps_low11_phase13_twelve_six_tenth_incoming_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  have retained : IncomingTenthProfile rows base k11 := incoming
  have old := Terminal13SevenElevenTwelveNinth.caps_low11_phase13_seven_eleven_twelve_ninth_refined
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth
  have oldPorts := prior_six_ports _ _ _ _ _ _ _ old.2.2 hninth
  have high13nine : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 9=0 :=
    oldPorts.1
  have high15nine : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 9=0 :=
    oldPorts.2
  have q13nine : (rows.getD (base+13) []).take 9=[8,6,6,8,7,11,9,12,6] := by
    obtain ⟨z,_a,_b,_c,_d,_e,zv,_ac,_bc,_cc,_dc,_ec,q13,_rest⟩ := incoming.1.2
    have zSix := zv.trans hninth
    simpa only [zSix] using q13
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (phase_lt base 13 hb (by decide)))
  have ports15 := edge_ports width (base+15) _ _
    (actual_edge width rows hc (base+15) (phase_lt base 15 hb (by decide)))
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  let x0 := (rows.getD (base+13) []).getD 9 0
  have q13ten0 : (rows.getD (base+13) []).take 10=[8,6,6,8,7,11,9,12,6,x0] := by
    rw [take_succ_getD _ 9
      (by rw [ports13.1]; exact Nat.lt_of_lt_of_le (by decide : 9<11) hw11),q13nine]
    rfl
  have xb : x0≤18 := ports13.2.2.1 x0 (List.mem_of_mem_take (by rw [q13ten0]; simp))
  let X : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have xv : X.val=(rows.getD (base+13) []).getD 9 0 := rfl
  have q13ten : (rows.getD (base+13) []).take 10=[8,6,6,8,7,11,9,12,6,X.val] := q13ten0
  have hw10 : 10≤width := Nat.le_trans (by decide : 10≤11) hw11
  obtain ⟨a,aa,forward13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 10 (by decide) hw10 10 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 10 := aa
  have q14 : (rows.getD (base+14) []).take 10=row14 X.val a := by
    change (rows.getD (base+14) []).take 10=
      (step 13 ((rows.getD (base+13) []).take 10) a.val).take 10 at forward13
    simpa only [q13ten,row14] using forward13
  obtain ⟨b,bb,forward14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 10 (by decide) hw10 10 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 10 := bb
  have q15 : (rows.getD (base+15) []).take 10=row15 X.val a b := by
    change (rows.getD (base+15) []).take 10=
      (step 14 ((rows.getD (base+14) []).take 10) b.val).take 10 at forward14
    simpa only [q14,row15] using forward14
  obtain ⟨c,cc,forward15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 10 (by decide) hw10 10 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10 := cc
  have q16 : (rows.getD (base+16) []).take 10=row16 X.val a b c := by
    change (rows.getD (base+16) []).take 10=
      (step 15 ((rows.getD (base+15) []).take 10) c.val).take 10 at forward15
    simpa only [q15,row16] using forward15
  obtain ⟨d,dd,forward16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 10 (by decide) hw10 9 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 10 := dd
  have q17 : (rows.getD (base+17) []).take 9=row17 X.val a b c d := by
    change (rows.getD (base+17) []).take 9=
      (step 16 ((rows.getD (base+16) []).take 10) d.val).take 9 at forward16
    simpa only [q16,row17] using forward16
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 9,
    Nat.lt_succ_of_le (ports17.2.2.2.2.1 9)⟩
  have ecut : e.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 9 := rfl
  obtain ⟨j,i,p,y,b12,f,g,q12,_pv,_yv,_bc,_cut7,_cut8,_cut9,_fc,gc,
    pp,link,_q13image,value13,lower⟩ := incoming.2
  have xLower : 6≤X.val := by simpa only [xv] using lower
  have gate13 : (X.val+a.val)/10=0 :=
    quotient_at _ [8,6,6,8,7,11,9,12,6,X.val] _ 10 9 _ _ (by decide)
      (by rw [ports13.1]; exact Nat.lt_of_lt_of_le (by decide : 9<11) hw11)
      q13ten acut.symm high13nine
  have gate15 : ((row15 X.val a b).getD 9 0+c.val)/10=0 :=
    quotient_at _ (row15 X.val a b) _ 10 9 _ _ (by decide)
      (by rw [ports15.1]; exact Nat.lt_of_lt_of_le (by decide : 9<11) hw11)
      q15 ccut.symm high15nine
  have selected := certificate X.val a b c d xLower gate13 gate15
  have excluded : ¬(X.val=6 ∧ a.val=0) := by
    intro bad
    have valueSix : (y.val+1)%10+6+f.val=6 := value13.symm.trans (xv.symm.trans bad.1)
    obtain ⟨yNine,_fZero,gZero⟩ := incoming_six_source y f g link valueSix
    have source12 : (rows.getD (base+12) []).take 11=source12eleven k11 j i p.val b12 9 := by
      simpa only [yNine] using q12
    have high12 : highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 11=0 :=
      gc.symm.trans gZero
    have high13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 10=0 :=
      acut.symm.trans bad.2
    exact caps_phase12_sixteen_nine_dual_excluded width rows hc base hb hw11
      k11 j i p.val b12 pp source12 high12 high13
  have reduced := profile_reduce _ _ _ _ _ _ _ _ _ selected excluded
  have imageHigh := reduced_high17 X.val a.val c e _ _ _ _ reduced
  have rec17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8=
      ((rows.getD (base+17) []).getD 8 0+
        highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 9)/10 :=
    highCarryAt_eq _ _ 8
      (by rw [ports17.1]; exact Nat.lt_of_lt_of_le (by decide : 8<11) hw11)
  have value17 : (rows.getD (base+17) []).getD 8 0=(row17 X.val a b c d).getD 8 0 :=
    take_value _ (row17 X.val a b c d) 9 8 (by decide) q17
  have high17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8=1 := by
    rw [value17,←ecut] at rec17
    exact rec17.trans imageHigh
  have actualReduced : ReducedProfile X.val a.val c.val
      ((rows.getD (base+14) []).take 10) ((rows.getD (base+15) []).take 10)
      ((rows.getD (base+16) []).take 10) ((rows.getD (base+17) []).take 9) := by
    simpa only [q14,q15,q16,q17] using reduced
  exact ⟨hw11,retained,X,a,b,c,d,e,xv,acut,bcut,ccut,dcut,ecut,
    q13ten,q14,q15,q16,q17,actualReduced,high17⟩

theorem caps_low11_phase13_twelve_six_tenth_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6) :
    11≤width ∧
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8=1 ∧
    (((rows.getD (base+13) []).getD 9 0=6 ∧
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 10=1) ∨
     ((rows.getD (base+13) []).getD 9 0=7 ∧
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 10=0 ∧
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 10=0)) := by
  obtain ⟨hw,profile⟩ := caps_low11_phase13_twelve_six_tenth_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  obtain ⟨x,a,_b,c,_d,_e,xv,ac,_bc,cc,_dc,_ec,
    _q13,_q14,_q15,_q16,_q17,reduced,high17⟩ := profile.2
  refine ⟨hw,high17,?_⟩
  rcases reduced with arm | arm
  · exact Or.inl ⟨xv.symm.trans arm.1,ac.symm.trans arm.2.1⟩
  · exact Or.inr ⟨xv.symm.trans arm.1,ac.symm.trans arm.2.1,cc.symm.trans arm.2.2.1⟩

#print axioms caps_low11_phase13_twelve_six_tenth_incoming_profile
#print axioms caps_phase12_sixteen_nine_dual_excluded
#print axioms caps_low11_phase13_twelve_six_tenth_profile
#print axioms caps_low11_phase13_twelve_six_tenth_cover
end W20ScalarT240.Terminal13TwelveSixTenth
