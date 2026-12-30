import P196.W20ScalarT240.Terminal13SevenFourteen
import P196.W20ScalarT240.Terminal21FifteenFourteen

namespace W20ScalarT240.Terminal13SevenTwelveFourteen
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row14 (j a : Fin 2) : List Nat :=
  (step 13 [8,6,6,8,7,12+2*j.val] a.val).take 6
def row15 (j a b : Fin 2) : List Nat :=
  (step 14 (row14 j a) b.val).take 6
def row16 (j a b c : Fin 2) : List Nat :=
  (step 15 (row15 j a b) c.val).take 6
def row17 (j a b c d : Fin 2) : List Nat :=
  (step 16 (row16 j a b c) d.val).take 5

def TraceProfile (j a c : Nat) (q14 q15 q16 q17 : List Nat) : Prop :=
  a=0 ∧ c=j ∧
  q14=[17,12,12,16,15,4+4*j] ∧
  q15=[8,11,6,10,13,10+4*j] ∧
  q16=[17,2,14,1,8,1+9*j] ∧
  q17=[10,7,6,9,9]

private instance (j a c : Nat) (q14 q15 q16 q17 : List Nat) :
    Decidable (TraceProfile j a c q14 q15 q16 q17) := by
  unfold TraceProfile
  infer_instance

def TraceGate (j a b c d : Fin 2) : Prop :=
  (j.val=1 → a.val=0) →
  (row17 j a b c d).take 4=[10,7,6,9] ∧
  ((row17 j a b c d).getD 4 0≤9 →
    TraceProfile j.val a.val c.val
      (row14 j a) (row15 j a b) (row16 j a b c) (row17 j a b c d))

private instance (j a b c d : Fin 2) : Decidable (TraceGate j a b c d) := by
  unfold TraceGate
  infer_instance

theorem trace_certificate : ∀ j a b c d : Fin 2, TraceGate j a b c d := by
  decide +kernel

def late18 : List Nat := (step 17 [10,7,6,9,9] 0).take 5
def late19 (b : Fin 2) : List Nat := (step 18 late18 b.val).take 5
def late20 (b c : Fin 2) : List Nat := (step 19 (late19 b) c.val).take 5
def late21 (b c d : Fin 2) : List Nat := (step 20 (late20 b c) d.val).take 4

theorem late_trace : ∀ b c d : Fin 2,
    late18=[1,15,12,18,18] ∧
    late19 b=[6,7,9,12,18] ∧
    late20 b c=[12,15,9,5,17+c.val] ∧
    late21 b c d=[9,5,15,13+c.val] := by
  decide +kernel

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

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

private theorem zero_quotient_upper (x a : Nat) (h : (x+a)/10=0) : x≤9 := by omega

private theorem nine_zero_cut (a : Nat) (ha : a≤1) (h : (9+a)/10=0) : a=0 := by omega

private theorem cover_thirteen (c e : Nat) (hc : c≤1)
    (p : Terminal21FifteenFourth.FourthCover (13+c) e) : c=1 := by
  unfold Terminal21FifteenFourth.FourthCover at p
  omega

private theorem prior_seven (k a b c d e : Nat) (q14 q15 q16 q17 : List Nat)
    (p : Terminal13LowFifth.Profile k 7 a b c d e q14 q15 q16 q17) :
    q17=[10,7,6,8] ∨ (q17=[10,7,6,9] ∧ e=0) := by
  rcases p with p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · obtain ⟨_,_,_,_,_,_,_,h17⟩ := p
    exact Or.inl h17
  · obtain ⟨_,_,_,_,e0,_,_,_,h17⟩ := p
    exact Or.inr ⟨h17,e0⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

def ActualProfile (rows : List (List Nat)) (base : Nat) (j : Fin 2) : Prop :=
  ∃ a b c d : Fin 2,
    a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6 ∧
    b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 6 ∧
    c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6 ∧
    d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 6 ∧
    TraceProfile j.val a.val c.val
      ((rows.getD (base+14) []).take 6) ((rows.getD (base+15) []).take 6)
      ((rows.getD (base+16) []).take 6) ((rows.getD (base+17) []).take 5) ∧
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=0 ∧
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5=0

theorem caps_low11_phase13_seven_twelve_fourteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 j : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=12+2*j.val) :
    ActualProfile rows base j := by
  have hw7 := Terminal13SevenSixthResidual.caps_low11_phase13_seven_width_seven
    width rows hc base hb k11 hentry hfifth
  have hw : 6≤width := Nat.le_trans (by decide) hw7
  obtain ⟨k,v,a5,b5,c5,d5,e4,_ka,vv,_aa,_ba,_ca,_da,ea,q13,p⟩ :=
    Terminal13LowFifth.caps_phase13_low_fifth_profile width rows hc base hb
      (Nat.le_trans (by decide) hw) k11 hentry
  have v7 : v.val=7 := vv.trans hfifth
  rw [v7] at p
  have prior := prior_seven k.val a5.val b5.val c5.val d5.val e4.val _ _ _ _ p
  have q13five : (rows.getD (base+13) []).take 5=[8,6,6,8,7] := by
    simpa only [v7] using q13
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (by omega))
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (by omega))
  have q13six : (rows.getD (base+13) []).take 6=[8,6,6,8,7,12+2*j.val] := by
    rw [take_succ_getD _ 5 (by rw [ports13.1]; omega),q13five,hsixth]
    rfl
  obtain ⟨a,aa,e13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 6 (by decide) hw 6 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+13) [])
      (scalarCarry (base+13)) 6 := aa
  have q14 : (rows.getD (base+14) []).take 6=row14 j a := by
    change (rows.getD (base+14) []).take 6=
      (step 13 ((rows.getD (base+13) []).take 6) a.val).take 6 at e13
    simpa only [q13six,row14] using e13
  obtain ⟨b,ba,e14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 6 (by decide) hw 6 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+14) [])
      (scalarCarry (base+14)) 6 := ba
  have q15 : (rows.getD (base+15) []).take 6=row15 j a b := by
    change (rows.getD (base+15) []).take 6=
      (step 14 ((rows.getD (base+14) []).take 6) b.val).take 6 at e14
    simpa only [q14,row15] using e14
  obtain ⟨c,ca,e15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 6 (by decide) hw 6 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+15) [])
      (scalarCarry (base+15)) 6 := ca
  have q16 : (rows.getD (base+16) []).take 6=row16 j a b c := by
    change (rows.getD (base+16) []).take 6=
      (step 15 ((rows.getD (base+15) []).take 6) c.val).take 6 at e15
    simpa only [q15,row16] using e15
  obtain ⟨d,da,e16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 6 (by decide) hw 5 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+16) [])
      (scalarCarry (base+16)) 6 := da
  have q17 : (rows.getD (base+17) []).take 5=row17 j a b c d := by
    change (rows.getD (base+17) []).take 5=
      (step 16 ((rows.getD (base+16) []).take 6) d.val).take 5 at e16
    simpa only [q16,row17] using e16
  have restriction : j.val=1 → a.val=0 := by
    intro hj
    have h14 : (rows.getD (base+13) []).getD 5 0=14 := by
      simpa only [hj] using hsixth
    exact acut.trans (Terminal13SevenFourteen.caps_low11_phase13_seven_fourteen_cut_zero
      width rows hc base hb k11 hentry hfifth h14).2
  have checked := trace_certificate j a b c d restriction
  have q17four : (rows.getD (base+17) []).take 4=[10,7,6,9] := by
    have h := congrArg (fun q : List Nat => q.take 4) q17
    simpa only [List.take_take] using h.trans checked.1
  have e0 : e4.val=0 := by
    rcases prior with bad | good
    · have h := bad.symm.trans q17four
      simp at h
    · exact good.2
  have cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=0 :=
    ea.symm.trans e0
  have rec17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=
      ((rows.getD (base+17) []).getD 4 0+
        highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5)/10 :=
    highCarryAt_eq _ _ 4 (by rw [ports17.1]; omega)
  have upper := zero_quotient_upper _ _ (rec17.symm.trans cut17)
  have value17 := take_value (rows.getD (base+17) []) (row17 j a b c d)
    5 4 (by decide) q17
  rw [value17] at upper
  have selected := checked.2 upper
  have fixed17 : (rows.getD (base+17) []).take 5=[10,7,6,9,9] :=
    q17.trans selected.2.2.2.2.2
  have nine : (rows.getD (base+17) []).getD 4 0=9 :=
    take_value _ _ 5 4 (by decide) fixed17
  rw [nine] at rec17
  have cut5 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5=0 :=
    nine_zero_cut _ (ports17.2.2.2.2.1 5) (rec17.symm.trans cut17)
  refine ⟨a,b,c,d,acut,bcut,ccut,dcut,?_,cut17,cut5⟩
  simpa only [q14,q15,q16,q17] using selected

/-- A shared actual phase17 obstruction, independent of the earlier source family. -/
theorem caps_phase17_107699_cut_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (hentry : (rows.getD (base+17) []).take 5=[10,7,6,9,9])
    (hcut : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5=0) :
    False := by
  obtain ⟨a,aa,e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 5 (by decide) hw 5 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5 := aa
  have a0 : a.val=0 := acut.trans hcut
  have q18 : (rows.getD (base+18) []).take 5=late18 := by
    change (rows.getD (base+18) []).take 5=
      (step 17 ((rows.getD (base+17) []).take 5) a.val).take 5 at e17
    simpa only [hentry,a0,late18] using e17
  obtain ⟨b,ba,e18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 5 (by decide) hw 5 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+18) [])
      (scalarCarry (base+18)) 5 := ba
  have q19 : (rows.getD (base+19) []).take 5=late19 b := by
    change (rows.getD (base+19) []).take 5=
      (step 18 ((rows.getD (base+18) []).take 5) b.val).take 5 at e18
    simpa only [q18,late19] using e18
  obtain ⟨c,ca,e19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 5 (by decide) hw 5 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+19) [])
      (scalarCarry (base+19)) 5 := ca
  have q20 : (rows.getD (base+20) []).take 5=late20 b c := by
    change (rows.getD (base+20) []).take 5=
      (step 19 ((rows.getD (base+19) []).take 5) c.val).take 5 at e19
    simpa only [q19,late20] using e19
  obtain ⟨d,da,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 5 (by decide) hw 4 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+20) [])
      (scalarCarry (base+20)) 5 := da
  have q21 : (rows.getD (base+21) []).take 4=late21 b c d := by
    change (rows.getD (base+21) []).take 4=
      (step 20 ((rows.getD (base+20) []).take 5) d.val).take 4 at e20
    simpa only [q20,late21] using e20
  have returned : (rows.getD (base+21) []).take 4=[9,5,15,13+c.val] :=
    q21.trans (late_trace b c d).2.2.2
  have three21 : (rows.getD (base+21) []).take 3=[9,5,15] := by
    have h := congrArg (fun q : List Nat => q.take 3) returned
    simpa only [List.take_take] using h
  have cover := Terminal21FifteenFourth.caps_phase21_fifteen_fourth_cover
    width rows hc base hb (Nat.le_trans (by decide) hw) three21
  have value21 : (rows.getD (base+21) []).getD 3 0=13+c.val :=
    take_value _ _ 4 3 (by decide) returned
  rw [value21] at cover
  have c1 := cover_thirteen c.val _ (Nat.le_of_lt_succ c.isLt) cover
  have fixed21 : (rows.getD (base+21) []).take 4=[9,5,15,14] := by
    simpa only [c1] using returned
  exact Terminal21FifteenFourteen.caps_phase21_951514_excluded width rows hc base hb hw fixed21

theorem caps_low11_phase13_seven_twelve_fourteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 j : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=12+2*j.val) : False := by
  have hw7 := Terminal13SevenSixthResidual.caps_low11_phase13_seven_width_seven
    width rows hc base hb k11 hentry hfifth
  obtain ⟨a,b,c,d,_acut,_bcut,_ccut,_dcut,p,_cut4,cut5⟩ :=
    caps_low11_phase13_seven_twelve_fourteen_profile width rows hc base hb k11 j hentry hfifth hsixth
  exact caps_phase17_107699_cut_zero_excluded width rows hc base hb
    (Nat.le_trans (by decide) hw7) p.2.2.2.2.2 cut5

theorem caps_low11_phase13_seven_sixth_two_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7) :
    7≤width ∧
    highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 5=1 ∧
    ((rows.getD (base+13) []).getD 5 0=10 ∨
     (rows.getD (base+13) []).getD 5 0=11) := by
  obtain ⟨hw,one,cover⟩ :=
    Terminal13SevenSixthResidual.caps_low11_phase13_seven_sixth_cover
      width rows hc base hb k11 hentry hfifth
  refine ⟨hw,one,?_⟩
  rcases cover with ten | eleven | twelve | fourteen
  · exact Or.inl ten
  · exact Or.inr eleven
  · exact False.elim (caps_low11_phase13_seven_twelve_fourteen_excluded
      width rows hc base hb k11 0 hentry hfifth twelve)
  · exact False.elim (caps_low11_phase13_seven_twelve_fourteen_excluded
      width rows hc base hb k11 1 hentry hfifth fourteen)

#print axioms trace_certificate
#print axioms late_trace
#print axioms caps_low11_phase13_seven_twelve_fourteen_profile
#print axioms caps_phase17_107699_cut_zero_excluded
#print axioms caps_low11_phase13_seven_twelve_fourteen_excluded
#print axioms caps_low11_phase13_seven_sixth_two_cover
end W20ScalarT240.Terminal13SevenTwelveFourteen
