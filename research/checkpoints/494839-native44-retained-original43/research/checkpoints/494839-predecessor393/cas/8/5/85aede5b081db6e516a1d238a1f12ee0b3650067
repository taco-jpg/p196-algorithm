import P196.W20ScalarT240.Terminal13SevenTenThirteenNoFiveAlgebra
import P196.W20ScalarT240.Terminal13SevenTenThirteenIncomingActual

namespace W20ScalarT240.Terminal13SevenTenThirteenNoFive
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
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

private theorem phase21_sixth_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (q21 : (rows.getD (base+21) []).take 6=[9,5,13,7,8,5])
    (cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=1) :
    highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6=1 ∧
    highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 6=1 := by
  obtain ⟨a,aa,e21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 6 (by decide) hw 6 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6 := aa
  have q22 : (rows.getD (base+22) []).take 6=six22 a.val := by
    change (rows.getD (base+22) []).take 6=
      (step 21 ((rows.getD (base+21) []).take 6) a.val).take 6 at e21
    simpa only [q21,six22] using e21
  obtain ⟨b,ba,e22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 6 (by decide) hw 6 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 6 := ba
  have q23 : (rows.getD (base+23) []).take 6=six23 a.val b.val := by
    change (rows.getD (base+23) []).take 6=
      (step 22 ((rows.getD (base+22) []).take 6) b.val).take 6 at e22
    simpa only [q22,six23] using e22
  have ports23 := edge_ports width (base+23) _ _
    (actual_edge width rows hc (base+23) (phase_lt base 23 hb (by decide)))
  let c : Fin 2 := ⟨highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 6,
    Nat.lt_succ_of_le (ports23.2.2.2.2.1 6)⟩
  have ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 6 := rfl
  have value23 := take_value _ _ 6 5 (by decide) q23
  have rec23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=
      ((rows.getD (base+23) []).getD 5 0+
        highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 6)/10 :=
    highCarryAt_eq _ _ 5 (by rw [ports23.1]; omega)
  have gate23 : ((six23 a.val b.val).getD 5 0+c.val)/10=1 := by
    rw [value23,←ccut] at rec23
    exact rec23.symm.trans cut23
  have selected := sixth_ports a b c gate23
  exact ⟨acut.symm.trans selected.1,ccut.symm.trans selected.2⟩

theorem caps_phase21_seven_eight_five_small_next_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (q21 : (rows.getD (base+21) []).take 6=[9,5,13,7,8,5])
    (cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=1)
    (upper : (rows.getD (base+21) []).getD 6 0≤9) : False := by
  have high := phase21_sixth_ports width rows hc base hb
    (Nat.le_trans (by decide) hw) q21 cut23
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  let w := (rows.getD (base+21) []).getD 6 0
  have q21seven0 : (rows.getD (base+21) []).take 7=[9,5,13,7,8,5,w] := by
    rw [take_succ_getD _ 6 (by rw [ports21.1]; omega),q21]
    rfl
  obtain ⟨a,aa,e21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 7 (by decide) hw 7 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 7 := aa
  have rec21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6=
      (w+highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 7)/10 :=
    highCarryAt_eq _ _ 6 (by rw [ports21.1]; omega)
  rw [high.1,←acut] at rec21
  have ab : a.val≤1 := Nat.le_of_lt_succ a.isLt
  have small : w≤9 := upper
  have one : a.val=1 := by omega
  have nine : w=9 := by omega
  have q21seven : (rows.getD (base+21) []).take 7=[9,5,13,7,8,5,9] := by
    simpa only [nine] using q21seven0
  have q22 : (rows.getD (base+22) []).take 7=seven22 1 := by
    change (rows.getD (base+22) []).take 7=
      (step 21 ((rows.getD (base+21) []).take 7) a.val).take 7 at e21
    simpa only [q21seven,one,seven22] using e21
  obtain ⟨b,ba,e22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 7 (by decide) hw 7 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 7 := ba
  have q23 : (rows.getD (base+23) []).take 7=seven23 1 b.val := by
    change (rows.getD (base+23) []).take 7=
      (step 22 ((rows.getD (base+22) []).take 7) b.val).take 7 at e22
    simpa only [q22,seven23] using e22
  have value23 := take_value _ _ 7 6 (by decide) q23
  have tiny := seventh_nine_upper b
  have ports23 := edge_ports width (base+23) _ _
    (actual_edge width rows hc (base+23) (phase_lt base 23 hb (by decide)))
  have bound23 := ports23.2.2.2.2.1 7
  have rec23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 6=
      ((rows.getD (base+23) []).getD 6 0+
        highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 7)/10 :=
    highCarryAt_eq _ _ 6 (by rw [ports23.1]; omega)
  rw [high.2,value23] at rec23
  omega

theorem caps_phase17_thirteen_seventeen_low_next_upper
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (q17 : (rows.getD (base+17) []).take 7=[10,7,6,8,11,13,17])
    (cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7=0)
    (cut19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7=1) :
    (rows.getD (base+21) []).getD 6 0≤9 := by
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  let t0 := (rows.getD (base+17) []).getD 7 0
  have q17eight0 : (rows.getD (base+17) []).take 8=[10,7,6,8,11,13,17,t0] := by
    rw [take_succ_getD _ 7 (by rw [ports17.1]; omega),q17]
    rfl
  have tb : t0≤18 := ports17.2.2.1 t0
    (List.mem_of_mem_take (by rw [q17eight0]; simp))
  let t : Fin 19 := ⟨t0,Nat.lt_succ_of_le tb⟩
  have tval : t.val=(rows.getD (base+17) []).getD 7 0 := rfl
  have q17eight : (rows.getD (base+17) []).take 8=[10,7,6,8,11,13,17,t.val] := q17eight0
  obtain ⟨a,aa,e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 8 (by decide) hw 8 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8 := aa
  have q18 : (rows.getD (base+18) []).take 8=late18 t.val a.val := by
    change (rows.getD (base+18) []).take 8=
      (step 17 ((rows.getD (base+17) []).take 8) a.val).take 8 at e17
    simpa only [q17eight,late18] using e17
  obtain ⟨b,ba,e18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 8 (by decide) hw 8 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 8 := ba
  have q19 : (rows.getD (base+19) []).take 8=late19 t.val a.val b.val := by
    change (rows.getD (base+19) []).take 8=
      (step 18 ((rows.getD (base+18) []).take 8) b.val).take 8 at e18
    simpa only [q18,late19] using e18
  obtain ⟨c,ca,e19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 8 (by decide) hw 8 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 8 := ca
  have q20 : (rows.getD (base+20) []).take 8=late20 t.val a.val b.val c.val := by
    change (rows.getD (base+20) []).take 8=
      (step 19 ((rows.getD (base+19) []).take 8) c.val).take 8 at e19
    simpa only [q19,late20] using e19
  obtain ⟨d,da,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 8 (by decide) hw 7 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 8 := da
  have q21 : (rows.getD (base+21) []).take 7=late21 t.val a.val b.val c.val d.val := by
    change (rows.getD (base+21) []).take 7=
      (step 20 ((rows.getD (base+20) []).take 8) d.val).take 7 at e20
    simpa only [q20,late21] using e20
  have rec17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7=
      ((rows.getD (base+17) []).getD 7 0+
        highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8)/10 :=
    highCarryAt_eq _ _ 7 (by rw [ports17.1]; omega)
  have gate17 : (t.val+a.val)/10=0 := by
    rw [←tval,←acut] at rec17
    exact rec17.symm.trans cut17
  have ports19 := edge_ports width (base+19) _ _
    (actual_edge width rows hc (base+19) (phase_lt base 19 hb (by decide)))
  have value19 := take_value _ _ 8 7 (by decide) q19
  have rec19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7=
      ((rows.getD (base+19) []).getD 7 0+
        highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 8)/10 :=
    highCarryAt_eq _ _ 7 (by rw [ports19.1]; omega)
  have gate19 : ((late19 t.val a.val b.val).getD 7 0+c.val)/10=1 := by
    rw [value19,←ccut] at rec19
    exact rec19.symm.trans cut19
  have value21 := take_value _ _ 7 6 (by decide) q21
  rw [value21]
  exact late_exit_upper t a b c d gate17 gate19

private theorem prior_no_five
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (k : Fin 2) (x : Fin 19) (af bf cf df ef zf ff gf hf ifin : Fin 2)
    (prior : Terminal13SevenTenThirteenNext.ActualProfile
      width rows base k x af bf cf df ef zf ff gf hf ifin) :
    (rows.getD (base+21) []).getD 5 0≠5 := by
  intro five
  have value21 : (rows.getD (base+21) []).getD 5 0=
      Terminal13SevenTenThirteenNext.value21 zf.val ef.val gf.val hf.val :=
    take_value _ _ 6 5 (by decide) (prior.late.q21.trans prior.late.trace.2.2.2)
  have fixed : zf.val=0 ∧ ef.val=0 ∧ gf.val=1 := by
    have selected := prior.late.selected
    rcases selected with selected | selected | selected | selected | selected <;> omega
  have q17 : (rows.getD (base+17) []).take 7=[10,7,6,8,11,13,17] := by
    simpa only [fixed.1,Nat.add_zero] using prior.late.q17
  have q21 : (rows.getD (base+21) []).take 6=[9,5,13,7,8,5] := by
    have five0 : Terminal13SevenTenThirteenNext.value21 zf.val ef.val gf.val hf.val=5 :=
      value21.symm.trans five
    simpa only [five0] using prior.late.q21.trans prior.late.trace.2.2.2
  have upper := caps_phase17_thirteen_seventeen_low_next_upper
    width rows hc base hb prior.width_eight q17
    (prior.late.ecut.symm.trans fixed.2.1)
    (prior.late.gcut.symm.trans fixed.2.2)
  obtain ⟨y0,a0,b0,c0,d0,e0,f0,g0,h0,t0,i0,j0,k0,l0,old,tail⟩ := prior.prior
  have cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=1 :=
    tail.tail.kcut.symm.trans tail.k_one
  exact caps_phase21_seven_eight_five_small_next_excluded
    width rows hc base hb (Nat.le_trans (by decide) prior.width_eight) q21 cut23 upper

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (k j i : Fin 2) (p q r s t x y : Fin 19) (b c d a l u : Fin 2) : Prop where
  prior : Terminal13SevenTenThirteenIncoming.ActualProfile
    width rows base k j i p q r s t x y b c d a l u
  no_five : (rows.getD (base+21) []).getD 5 0≠5
  values : (rows.getD (base+21) []).getD 5 0=6 ∨
    (rows.getD (base+21) []).getD 5 0=7 ∨
    (rows.getD (base+21) []).getD 5 0=8 ∨
    (rows.getD (base+21) []).getD 5 0=9
  seventh_ports :
    ((rows.getD (base+17) []).getD 6 0=17 ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7=1) ∨
    ((rows.getD (base+17) []).getD 6 0=18 ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7=0)

theorem caps_low11_phase13_seven_ten_thirteen_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13) :
    ∃ j i : Fin 2, ∃ p q r s t x y : Fin 19, ∃ b c d a l u : Fin 2,
      ActualProfile width rows base k11 j i p q r s t x y b c d a l u := by
  obtain ⟨j,i,p,q,r,s,t,x,y,b,c,d,a,l,u,record⟩ :=
    Terminal13SevenTenThirteenIncoming.caps_low11_phase13_seven_ten_thirteen_incoming_profile
      width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  obtain ⟨af,bf,cf,df,ef,zf,ff,gf,hf,ifin,future⟩ := record.prior.prior
  have no5 := prior_no_five width rows hc base hb
    k11 x af bf cf df ef zf ff gf hf ifin future
  have value21 : (rows.getD (base+21) []).getD 5 0=
      Terminal13SevenTenThirteenNext.value21 zf.val ef.val gf.val hf.val :=
    take_value _ _ 6 5 (by decide) (future.late.q21.trans future.late.trace.2.2.2)
  have selected := next_without_five _ _ _ _ _ future.late.selected
    (by intro five; exact no5 (value21.trans five))
  have values : (rows.getD (base+21) []).getD 5 0=6 ∨
      (rows.getD (base+21) []).getD 5 0=7 ∨
      (rows.getD (base+21) []).getD 5 0=8 ∨
      (rows.getD (base+21) []).getD 5 0=9 := by
    simpa only [value21] using selected.1
  have value17 : (rows.getD (base+17) []).getD 6 0=17+zf.val :=
    take_value _ _ 7 6 (by decide) future.late.q17
  have zb : zf.val≤1 := Nat.le_of_lt_succ zf.isLt
  have zs : zf.val=0 ∨ zf.val=1 := by omega
  have ports :
      ((rows.getD (base+17) []).getD 6 0=17 ∧
        highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7=1) ∨
      ((rows.getD (base+17) []).getD 6 0=18 ∧
        highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7=0) := by
    rcases zs with zero | one
    · have eone : ef.val=1 := by omega
      exact Or.inl ⟨by omega,future.late.ecut.symm.trans eone⟩
    · have ezero : ef.val=0 := by omega
      exact Or.inr ⟨by omega,future.late.ecut.symm.trans ezero⟩
  exact ⟨j,i,p,q,r,s,t,x,y,b,c,d,a,l,u,record,no5,values,ports⟩

theorem caps_low11_phase13_seven_ten_thirteen_phase21_five_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13)
    (five : (rows.getD (base+21) []).getD 5 0=5) : False := by
  obtain ⟨j,i,p,q,r,s,t,x,y,b,c,d,a,l,u,record⟩ :=
    caps_low11_phase13_seven_ten_thirteen_refined_profile width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  exact record.no_five five

theorem caps_low11_phase13_seven_ten_thirteen_refined_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13) :
    ((rows.getD (base+21) []).getD 5 0=6 ∨
      (rows.getD (base+21) []).getD 5 0=7 ∨
      (rows.getD (base+21) []).getD 5 0=8 ∨
      (rows.getD (base+21) []).getD 5 0=9) ∧
    (((rows.getD (base+17) []).getD 6 0=17 ∧
        highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7=1) ∨
      ((rows.getD (base+17) []).getD 6 0=18 ∧
        highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7=0)) := by
  obtain ⟨j,i,p,q,r,s,t,x,y,b,c,d,a,l,u,record⟩ :=
    caps_low11_phase13_seven_ten_thirteen_refined_profile width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17
  exact ⟨record.values,record.seventh_ports⟩

#print axioms caps_phase21_seven_eight_five_small_next_excluded
#print axioms caps_phase17_thirteen_seventeen_low_next_upper
#print axioms caps_low11_phase13_seven_ten_thirteen_refined_profile
#print axioms caps_low11_phase13_seven_ten_thirteen_phase21_five_excluded
#print axioms caps_low11_phase13_seven_ten_thirteen_refined_ports
end W20ScalarT240.Terminal13SevenTenThirteenNoFive
