import P196.W20ScalarT240.Terminal17SixEightElevenClosed
import P196.W20ScalarT240.Terminal17SixEightSelected
import P196.W20ScalarT240.Terminal13LowFifthActual
import P196.W20ScalarT240.Terminal11LowWidthBoundary

namespace W20ScalarT240.Terminal17SixEightFifteenExcluded
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row18 (a : Fin 2) : List Nat := (step 17 [10,7,6,8,15] a.val).take 5
def row19 (a b : Fin 2) : List Nat := (step 18 (row18 a) b.val).take 5
def row20 (a b c : Fin 2) : List Nat := (step 19 (row19 a b) c.val).take 5
def row21 (a b c d : Fin 2) : List Nat := (step 20 (row20 a b c) d.val).take 4

def ReturnCases (a c d : Nat) (q20 q21 : List Nat) : Prop :=
  (a=0 ∧ c=0 ∧ q20=[12,15,9,2,9] ∧ q21=[9,5,12,11+(9+d)/10]) ∨
  (a=0 ∧ c=1 ∧ q20=[12,15,9,3,0] ∧ q21=[9,5,13,3]) ∨
  (a=1 ∧ c=0 ∧ q20=[12,15,9,3,1] ∧ q21=[9,5,13,4]) ∨
  (a=1 ∧ c=1 ∧ q20=[12,15,9,3,2] ∧ q21=[9,5,13,5])

private instance (a c d : Nat) (q20 q21 : List Nat) :
    Decidable (ReturnCases a c d q20 q21) := by
  unfold ReturnCases
  infer_instance

theorem trace_certificate : ∀ a b c d : Fin 2,
    row18 a=[1,15,12,17,10+a.val] ∧
    row19 a b=[6,7,9,11,9+a.val] ∧
    ReturnCases a.val c.val d.val (row20 a b c) (row21 a b c d) := by
  decide +kernel

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤25) : base+t<240 := by omega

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

private theorem five_quotient_zero (a : Nat) (ha : a≤1) : (5+a)/10=0 := by omega
private theorem five_cover_impossible (e : Nat)
    (h : Terminal21ThirteenLowFourth.FourthCover 5 e) : False := by
  unfold Terminal21ThirteenLowFourth.FourthCover at h
  omega
private theorem entry_twelve_impossible (e : Nat)
    (h : Terminal21TripleFuture.Entry 12 e) : False := by
  unfold Terminal21TripleFuture.Entry at h
  omega
private theorem positive_zero_impossible (x : Nat) (hz : x=0) (hp : 1≤x) : False := by
  omega
private theorem bit_cases (a : Nat) (ha : a≤1) : a=0 ∨ a=1 := by omega

private theorem caps_phase21_thirteen_five_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (q21 : (rows.getD (base+21) []).take 4=[9,5,13,5]) : False := by
  have ports := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  have value21 : (rows.getD (base+21) []).getD 3 0=5 :=
    take_value _ _ 4 3 (by decide) q21
  have triple : (rows.getD (base+21) []).take 3=[9,5,13] := by
    have h := congrArg (fun q : List Nat => q.take 3) q21
    simpa only [List.take_take] using h
  have rec21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3=
      ((rows.getD (base+21) []).getD 3 0+
        highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4)/10 :=
    highCarryAt_eq _ _ 3 (by rw [ports.1]; omega)
  rw [value21] at rec21
  have cut3 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3=0 :=
    rec21.trans (five_quotient_zero _ (ports.2.2.2.2.1 4))
  have cover := Terminal21ThirteenLowFourth.caps_phase21_thirteen_low_fourth_cover
    width rows hc base hb hw triple cut3
  rw [value21] at cover
  exact five_cover_impossible _ cover

def ActualProfile (rows : List (List Nat)) (base : Nat) : Prop :=
  ∃ a b c d : Fin 2,
    a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5 ∧
    b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 5 ∧
    c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 5 ∧
    d.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 5 ∧
    (rows.getD (base+18) []).take 5=[1,15,12,17,10+a.val] ∧
    (rows.getD (base+19) []).take 5=[6,7,9,11,9+a.val] ∧
    ReturnCases a.val c.val d.val
      ((rows.getD (base+20) []).take 5) ((rows.getD (base+21) []).take 4)

theorem caps_phase17_six_eight_fifteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (q17 : (rows.getD (base+17) []).take 5=[10,7,6,8,15]) :
    ActualProfile rows base := by
  obtain ⟨a,aa,e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 5 (by decide) hw 5 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) [])
      (scalarCarry (base+17)) 5 := aa
  have q18 : (rows.getD (base+18) []).take 5=row18 a := by
    change (rows.getD (base+18) []).take 5=
      (step 17 ((rows.getD (base+17) []).take 5) a.val).take 5 at e17
    simpa only [q17,row18] using e17
  obtain ⟨b,ba,e18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 5 (by decide) hw 5 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+18) [])
      (scalarCarry (base+18)) 5 := ba
  have q19 : (rows.getD (base+19) []).take 5=row19 a b := by
    change (rows.getD (base+19) []).take 5=
      (step 18 ((rows.getD (base+18) []).take 5) b.val).take 5 at e18
    simpa only [q18,row19] using e18
  obtain ⟨c,ca,e19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 5 (by decide) hw 5 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+19) [])
      (scalarCarry (base+19)) 5 := ca
  have q20 : (rows.getD (base+20) []).take 5=row20 a b c := by
    change (rows.getD (base+20) []).take 5=
      (step 19 ((rows.getD (base+19) []).take 5) c.val).take 5 at e19
    simpa only [q19,row20] using e19
  obtain ⟨d,da,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 5 (by decide) hw 4 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+20) [])
      (scalarCarry (base+20)) 5 := da
  have q21 : (rows.getD (base+21) []).take 4=row21 a b c d := by
    change (rows.getD (base+21) []).take 4=
      (step 20 ((rows.getD (base+20) []).take 5) d.val).take 4 at e20
    simpa only [q20,row21] using e20
  have result := trace_certificate a b c d
  refine ⟨a,b,c,d,acut,bcut,ccut,dcut,q18.trans result.1,q19.trans result.2.1,?_⟩
  simpa only [q20,q21] using result.2.2

theorem caps_phase17_six_eight_fifteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (q17 : (rows.getD (base+17) []).take 5=[10,7,6,8,15]) : False := by
  have hw5 : 5≤width := Nat.le_trans (by decide) hw
  obtain ⟨a,b,c,d,_aa,_ba,_ca,_da,_q18,_q19,p⟩ :=
    caps_phase17_six_eight_fifteen_profile width rows hc base hb hw5 q17
  rcases p with p | p | p | p
  · obtain ⟨_a0,_c0,_q20,q21⟩ := p
    have prior := Terminal21TripleFuture.caps_phase21_triple_profile width rows hc base hb
    have selected : Terminal21TripleFuture.Entry
        ((rows.getD (base+21) []).getD 2 0)
        (highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3) :=
      prior.2.1
    have value21 : (rows.getD (base+21) []).getD 2 0=12 :=
      take_value _ _ 4 2 (by decide) q21
    rw [value21] at selected
    exact entry_twelve_impossible _ selected
  · obtain ⟨_a0,_c1,_q20,q21⟩ := p
    exact Terminal17SixEightSelected.caps_phase21_thirteen_three_excluded
      width rows hc base hb q21
  · obtain ⟨_a1,_c0,q20,q21⟩ := p
    have zero := (Terminal21FourZeroFifth.caps_phase21_four_fifth_zero
      width rows hc base hb hw5 q21).1
    have positive := Terminal21FourZeroFifth.caps_phase20_one_fifth_positive
      width rows hc base hb hw q20
    exact positive_zero_impossible _ zero positive
  · obtain ⟨_a1,_c1,_q20,q21⟩ := p
    exact caps_phase21_thirteen_five_excluded
      width rows hc base hb (Nat.le_trans (by decide) hw) q21

def low14 : List Nat := (step 13 [8,6,6,8,7,11] 0).take 6
def low15 (b : Fin 2) : List Nat := (step 14 low14 b.val).take 6
def low16 (b c : Fin 2) : List Nat := (step 15 (low15 b) c.val).take 6
def low17 (b c d : Fin 2) : List Nat := (step 16 (low16 b c) d.val).take 5

theorem low_trace : ∀ b c d : Fin 2,
    low14=[17,12,12,16,15,2] ∧
    low15 b=[8,11,6,10,13,8] ∧
    low16 b c=[17,2,14,1,7,17+c.val] ∧
    low17 b c d=[10,7,6,8,15+c.val] := by
  decide +kernel

def LowElevenProfile (rows : List (List Nat)) (base : Nat) : Prop :=
  ∃ b d : Fin 2,
    b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 6 ∧
    d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 6 ∧
    highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=1 ∧
    (rows.getD (base+14) []).take 6=[17,12,12,16,15,2] ∧
    (rows.getD (base+15) []).take 6=[8,11,6,10,13,8] ∧
    (rows.getD (base+16) []).take 6=[17,2,14,1,7,18] ∧
    (rows.getD (base+17) []).take 5=[10,7,6,8,16]

theorem caps_low11_phase13_seven_eleven_low_cut_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0) :
    LowElevenProfile rows base := by
  have hw := Terminal11LowWidthBoundary.caps_low11_width_six
    width rows hc base hb k11 hentry
  obtain ⟨_k,v,_a5,_b5,_c5,_d5,_e4,_ka,vv,_aa5,_ba5,_ca5,_da5,_ea4,q13,_prior⟩ :=
    Terminal13LowFifth.caps_phase13_low_fifth_profile
      width rows hc base hb (Nat.le_trans (by decide) hw) k11 hentry
  have v7 : v.val=7 := vv.trans hfifth
  have q13five : (rows.getD (base+13) []).take 5=[8,6,6,8,7] := by
    simpa only [v7] using q13
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (phase_lt base 13 hb (by decide)))
  have q13six : (rows.getD (base+13) []).take 6=[8,6,6,8,7,11] := by
    rw [take_succ_getD _ 5
      (by rw [ports13.1]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw),
      q13five,hsixth]
    rfl
  obtain ⟨a,aa,e13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 6 (by decide) hw 6 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+13) [])
      (scalarCarry (base+13)) 6 := aa
  have a0 : a.val=0 := acut.trans hcut
  have q14 : (rows.getD (base+14) []).take 6=low14 := by
    change (rows.getD (base+14) []).take 6=
      (step 13 ((rows.getD (base+13) []).take 6) a.val).take 6 at e13
    simpa only [q13six,a0,low14] using e13
  obtain ⟨b,ba,e14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 6 (by decide) hw 6 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+14) [])
      (scalarCarry (base+14)) 6 := ba
  have q15 : (rows.getD (base+15) []).take 6=low15 b := by
    change (rows.getD (base+15) []).take 6=
      (step 14 ((rows.getD (base+14) []).take 6) b.val).take 6 at e14
    simpa only [q14,low15] using e14
  obtain ⟨c,ca,e15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 6 (by decide) hw 6 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+15) [])
      (scalarCarry (base+15)) 6 := ca
  have q16 : (rows.getD (base+16) []).take 6=low16 b c := by
    change (rows.getD (base+16) []).take 6=
      (step 15 ((rows.getD (base+15) []).take 6) c.val).take 6 at e15
    simpa only [q15,low16] using e15
  obtain ⟨d,da,e16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 6 (by decide) hw 5 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+16) [])
      (scalarCarry (base+16)) 6 := da
  have q17 : (rows.getD (base+17) []).take 5=low17 b c d := by
    change (rows.getD (base+17) []).take 5=
      (step 16 ((rows.getD (base+16) []).take 6) d.val).take 5 at e16
    simpa only [q16,low17] using e16
  have result := low_trace b c d
  have returned : (rows.getD (base+17) []).take 5=[10,7,6,8,15+c.val] :=
    q17.trans result.2.2.2
  have c1 : c.val=1 := by
    rcases bit_cases c.val (Nat.le_of_lt_succ c.isLt) with zero | one
    · have bad : (rows.getD (base+17) []).take 5=[10,7,6,8,15] := by
        simpa only [zero] using returned
      exact False.elim (caps_phase17_six_eight_fifteen_excluded
        width rows hc base hb hw bad)
    · exact one
  refine ⟨b,d,bcut,dcut,ccut.symm.trans c1,q14.trans result.1,q15.trans result.2.1,?_,?_⟩
  · simpa only [c1] using q16.trans result.2.2.1
  · simpa only [c1] using returned

#print axioms trace_certificate
#print axioms caps_phase17_six_eight_fifteen_profile
#print axioms caps_phase17_six_eight_fifteen_excluded
#print axioms low_trace
#print axioms caps_low11_phase13_seven_eleven_low_cut_profile
end W20ScalarT240.Terminal17SixEightFifteenExcluded
