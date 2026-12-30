import P196.W20ScalarT240.Terminal13SevenTenThirteenNineHighSixthAlgebra
import P196.W20ScalarT240.Terminal29ThirteenSixteenFifthActual
import P196.W20ScalarT240.MovingColumnTrap

namespace W20ScalarT240.Terminal13SevenTenThirteenNineHighSixth
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤37) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [take_getD q n i hi] using value

private theorem take_succ_getD (q : List Nat) (n : Nat) (hn : n<q.length) :
    q.take (n+1)=q.take n ++ [q.getD n 0] := by
  induction q generalizing n with
  | nil => simp at hn
  | cons z zs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      exact congrArg (fun p : List Nat => z::p)
        (ih n (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn))

private theorem phases_twenty_four (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+24)-1=base+23 ∧
    ((base+23)+1)%240=base+24 ∧ ((base+24)+1)%240=base+25 ∧
    clock ((base+24)-1)=0 ∧ advance ((base+24)-1)≠1 ∧
    clock (base+24)=1 ∧ advance (base+24)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide +kernel

private theorem low_twenty_four (l : Nat) (hl : l≤1) :
    (norm [14,3,18,5,8,1,9] l).2=0 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with rfl | rfl <;> rfl

structure ExitProfile (rows : List (List Nat)) (base : Nat)
    (w : Fin 19) (d : Fin 2) : Prop where
  wval : w.val=(rows.getD (base+24) []).getD 6 0
  dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 7
  q24 : (rows.getD (base+24) []).take 7=[14,3,18,5,8,1,w.val]
  q25 : (rows.getD (base+25) []).take 6=image25 w.val d.val
  image : (rows.getD (base+25) []).getD 5 0=w.val%10+1+(w.val+d.val)/10
  upper : (rows.getD (base+25) []).getD 5 0≤11
  high_bound : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6=1 →
    (rows.getD (base+25) []).getD 5 0≤10

theorem caps_phase24_one_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (entry24 : (rows.getD (base+24) []).take 6=[14,3,18,5,8,1]) :
    ∃ w : Fin 19, ∃ d : Fin 2, ExitProfile rows base w d := by
  have p24:=edge_ports width (base+24) _ _
    (actual_edge width rows hc (base+24) (phase_lt base 24 hb (by decide)))
  let w0 := (rows.getD (base+24) []).getD 6 0
  have q24raw : (rows.getD (base+24) []).take 7=[14,3,18,5,8,1,w0] := by
    calc
      _ = (rows.getD (base+24) []).take 6 ++ [w0] :=
        take_succ_getD _ 6 (by rw [p24.1]; omega)
      _ = [14,3,18,5,8,1,w0] := congrArg (fun q : List Nat => q ++ [w0]) entry24
  have wb : w0≤18 := p24.2.2.1 w0 (List.mem_of_mem_take (by rw [q24raw]; simp))
  let w : Fin 19 := ⟨w0,Nat.lt_succ_of_le wb⟩
  have wval : w.val=(rows.getD (base+24) []).getD 6 0 := rfl
  have q24 : (rows.getD (base+24) []).take 7=[14,3,18,5,8,1,w.val] := q24raw
  obtain ⟨d,dd,e24⟩:=caps_forward_prefix width rows hc base hb
    24 (by decide) 7 (by decide) hw 6 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 7 := dd
  have q25 : (rows.getD (base+25) []).take 6=image25 w.val d.val := by
    change (rows.getD (base+25) []).take 6=
      (step 24 ((rows.getD (base+24) []).take 7) d.val).take 6 at e24
    simpa only [q24,image25] using e24
  have value25:=take_value _ _ 6 5 (by decide) q25
  have cert:=image_certificate w d
  have image : (rows.getD (base+25) []).getD 5 0=w.val%10+1+(w.val+d.val)/10 :=
    value25.trans cert.1
  have upper11 : (rows.getD (base+25) []).getD 5 0≤11 := by
    rw [value25]
    exact cert.2.1
  have high_bound : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6=1 →
      (rows.getD (base+25) []).getD 5 0≤10 := by
    intro cut25
    by_cases small : (rows.getD (base+25) []).getD 5 0≤10
    · exact small
    · have eleven : (rows.getD (base+25) []).getD 5 0=11 := by omega
      have selected:=cert.2.2 (value25.symm.trans eleven)
      have q24nine : (rows.getD (base+24) []).take 7=[14,3,18,5,8,1,9] := by
        simpa only [selected.1] using q24
      have high24 : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 7=1 :=
        dcut.symm.trans selected.2
      have low24 : lowCarryAt (rows.getD (base+24) []) (leftLow (base+24) (cut (base+24))) 7=0 := by
        change (norm ((rows.getD (base+24) []).take 7) _).2=0
        rw [q24nine]
        exact low_twenty_four _ (leftLow_le_one _ _)
      have value24 : (rows.getD (base+24) []).getD 6 0=9 :=
        wval.symm.trans selected.1
      have previous : highDigitAt (rows.getD (base+24) []) (scalarCarry (base+24)) 6=0 := by
        calc
          _ = (9+1)%10 := by
            rw [highDigitAt_eq _ _ 6 (by rw [p24.1]; omega),value24,high24]
          _ = 0 := rfl
      rcases phases_twenty_four base hb with ⟨prev,next23,next24,cl23,ad23,cl24,ad24⟩
      have ea:=actual_edge width rows hc (base+23) (phase_lt base 23 hb (by decide))
      have eb:=actual_edge width rows hc (base+24) (phase_lt base 24 hb (by decide))
      rw [next23] at ea
      rw [next24] at eb
      have ea' : edgeB width ((base+24)-1) (rows.getD (base+23) []) (rows.getD (base+24) [])=true := by
        simpa only [prev] using ea
      exact False.elim (MovingColumnTrap.moving_no_trap width (base+24)
        (rows.getD (base+23) []) (rows.getD (base+24) []) (rows.getD (base+25) [])
        ea' eb cl23 ad23 cl24 ad24 7 (by decide) hw low24 high24
        (by simpa only [next24] using cut25) previous)
  exact ⟨w,d,{
    wval:=wval, dcut:=dcut, q24:=q24, q25:=q25
    image:=image, upper:=upper11, high_bound:=high_bound }⟩

theorem caps_phase24_one_high_sixth_bound
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (entry24 : (rows.getD (base+24) []).take 6=[14,3,18,5,8,1])
    (cut25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6=1) :
    (rows.getD (base+25) []).getD 5 0≤10 := by
  obtain ⟨w,d,p⟩:=caps_phase24_one_sixth_profile width rows hc base hb hw entry24
  exact p.high_bound cut25

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal29ThirteenSixteenFifth.OriginalProfile width rows base k11
  nine_high : (rows.getD (base+25) []).getD 4 0=9 →
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=1 →
    ∃ z : Fin 19, ∃ a b c d : Fin 2,
      Terminal29ThirteenSixteenFifth.TailProfile rows base z a b c d ∧
      (∃ w : Fin 19, ∃ D : Fin 2, ExitProfile rows base w D) ∧
      z.val=9 ∧ a.val=1 ∧ c.val=0 ∧ (rows.getD (base+29) []).getD 4 0=7

theorem caps_low11_phase13_seven_ten_thirteen_nine_high_nine_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13) :
    OriginalProfile width rows base k11 := by
  have prior:=Terminal29ThirteenSixteenFifth.caps_low11_phase13_seven_ten_thirteen_seventeen_nine_high_sixth_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  refine { prior:=prior, nine_high:=?_ }
  intro fifth25 cut25
  obtain ⟨z,a,b,c,d,tail⟩:=prior.nine_high fifth25 cut25
  have old:=prior.prior.prior.prior
  have hw : 7≤width := Nat.le_trans (by decide) old.width_ten
  obtain ⟨g,seed,early,rest⟩:=old.joint
  obtain ⟨i,j,c0,d0,p0,a0,b0,z0,middle,retained⟩:=rest
  have value25 : (rows.getD (base+25) []).getD 4 0=
      Terminal13SevenTenThirteenSeventeen.fifth25 g.val i.val c0.val :=
    take_value _ _ 5 4 (by decide) retained.q25
  have vv : Terminal13SevenTenThirteenSeventeen.fifth25 g.val i.val c0.val=9 :=
    value25.symm.trans fifth25
  change 9+4*g.val+2*i.val+c0.val=9 at vv
  have zero : g.val=0 ∧ i.val=0 ∧ c0.val=0 := by omega
  have entry24 : (rows.getD (base+24) []).take 6=[14,3,18,5,8,1] := by
    have q24:=middle.q24.trans middle.trace.2.2.1
    simpa only [zero.1,zero.2.1,zero.2.2,Nat.mul_zero,Nat.add_zero] using q24
  obtain ⟨w,D,exit⟩:=caps_phase24_one_sixth_profile width rows hc base hb hw entry24
  have upper11 : z.val≤11 := by
    rw [tail.zval]
    exact exit.upper
  have one : a.val=1 := by
    rcases tail.selected with h | h
    · exact h.2.1
    · rcases h.1 with h0 | h0
      · exact h0.2
      · have bad:=h0.1
        omega
  have cut25six : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6=1 :=
    tail.acut.symm.trans one
  have upper10 : z.val≤10 := by
    rw [tail.zval]
    exact exit.high_bound cut25six
  have forced:=tail_upper_nine _ _ _ _ _ tail.selected upper10
  exact ⟨z,a,b,c,d,tail,⟨w,D,exit⟩,forced⟩

theorem caps_low11_phase13_seven_ten_thirteen_nine_high_nine_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13)
    (fifth25 : (rows.getD (base+25) []).getD 4 0=9)
    (cut25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=1) :
    10≤width ∧
    (rows.getD (base+25) []).take 6=[8,12,14,13,9,9] ∧
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6=1 ∧
    highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 6=0 ∧
    (rows.getD (base+29) []).take 5=[17,11,13,16,7] ∧
    highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5=0 ∧
    ((rows.getD (base+33) []).getD 3 0=7 ∨ (rows.getD (base+33) []).getD 3 0=8) := by
  have p:=caps_low11_phase13_seven_ten_thirteen_nine_high_nine_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  obtain ⟨z,a,b,c,d,tail,exit,forced⟩:=p.nine_high fifth25 cut25
  have q25 : (rows.getD (base+25) []).take 6=[8,12,14,13,9,9] := by
    simpa only [forced.1] using tail.q25
  obtain ⟨y,A,B,C,D,inc⟩:=tail.later.incoming
  have yy : y.val=7 := inc.yval.trans forced.2.2.2
  have q29 : (rows.getD (base+29) []).take 5=[17,11,13,16,7] := by
    simpa only [yy] using inc.q29
  have incoming:=incoming_seven_ports _ _ _ _ tail.later.incoming_selected forced.2.2.2
  have fourth : (rows.getD (base+33) []).getD 3 0=7 ∨
      (rows.getD (base+33) []).getD 3 0=8 := by
    rcases tail.later.fourth33 with h | h | h
    · have lower:=incoming.2
      omega
    · exact Or.inl h
    · exact Or.inr h
  exact ⟨p.prior.prior.prior.prior.width_ten,q25,
    tail.acut.symm.trans forced.2.1,tail.ccut.symm.trans forced.2.2.1,
    q29,incoming.1,fourth⟩

#print axioms caps_phase24_one_sixth_profile
#print axioms caps_phase24_one_high_sixth_bound
#print axioms caps_low11_phase13_seven_ten_thirteen_nine_high_nine_profile
#print axioms caps_low11_phase13_seven_ten_thirteen_nine_high_nine_ports
end W20ScalarT240.Terminal13SevenTenThirteenNineHighSixth
