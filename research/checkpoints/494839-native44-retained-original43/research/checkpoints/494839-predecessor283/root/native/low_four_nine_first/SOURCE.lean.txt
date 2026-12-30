import P196.W20ScalarT240.Terminal21ThirteenNineExcluded
import P196.W20ScalarT240.Terminal13LowFourthThreeExcluded

/-! Same-row low13 fifth4/sixth9 cannot reach an admissible phase21 prefix. -/
namespace W20ScalarT240.Terminal13LowFourNine
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base phase : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hp : phase≤21) :
    base+phase<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_six_from_five (q : List Nat) (hq : 6≤q.length) :
    q.take 6=q.take 5 ++ [q.getD 5 0] := by
  cases q with
  | nil => simp at hq
  | cons a q =>
    cases q with
    | nil => simp at hq
    | cons b q =>
      cases q with
      | nil => simp at hq
      | cons c q =>
        cases q with
        | nil => simp at hq
        | cons d q =>
          cases q with
          | nil => simp at hq
          | cons e q =>
            cases q with
            | nil => simp at hq
            | cons f q => rfl

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [take_getD q n i hi] using value

private theorem nine_zero (a : Nat) (ha : a≤1) (h : (9+a)/10=0) : a=0 := by
  omega

private theorem zero_upper (x a : Nat) (h : (x+a)/10=0) : x≤9 := by
  omega

private theorem ten_high (a : Nat) (ha : a≤1) : (10+a)/10=1 := by
  omega

private theorem two_cases (a : Fin 2) : a=0 ∨ a=1 := by
  have choices : a.val=0 ∨ a.val=1 := by omega
  rcases choices with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

private theorem four_cut (k a : Nat)
    (p : Terminal13LowFifthSeven.SevenCover k 4 a) : a=0 := by
  rcases p with ⟨_,low⟩ | ⟨_,bad,_⟩
  · rcases low with h2 | h3 | h4 | h6 | h7 | h8
    · cases h2.1
    · cases h3.1
    · exact h4.2
    · cases h6.1
    · cases h7.1
    · cases h8.1
  · cases bad

def later18 : List Nat := (step 17 [10,7,6,4,9] 0).take 5
def later19 (b : Fin 2) : List Nat := (step 18 later18 b.val).take 5
def later20 (b c : Fin 2) : List Nat := (step 19 (later19 b) c.val).take 5
def later21 (b c d : Fin 2) : List Nat := (step 20 (later20 b c) d.val).take 4

theorem later_trace : ∀ b c d : Fin 2,
    later21 b c d=[9,5,13,9+c.val] := by
  decide +kernel

def early14 (a : Fin 2) : List Nat := (step 13 [8,6,6,8,4,9] a.val).take 6
def early15 (a b : Fin 2) : List Nat := (step 14 (early14 a) b.val).take 6
def early16 (a b c : Fin 2) : List Nat := (step 15 (early15 a b) c.val).take 6
def early17 (a b c d : Fin 2) : List Nat := (step 16 (early16 a b c) d.val).take 5

theorem four_nine_return : ∀ a b c d : Fin 2,
    (9+a.val)/10=0 →
    (early17 a b c d).getD 4 0≤9 →
    early17 a b c d=[10,7,6,4,9] := by
  decide +kernel

theorem caps_phase17_107649_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (q17 : (rows.getD (base+17) []).take 5=[10,7,6,4,9])
    (cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=0) :
    False := by
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  have value17 : (rows.getD (base+17) []).getD 4 0=9 :=
    take_value _ _ 5 4 (by decide) q17
  obtain ⟨a,aa,e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 5 (by decide) hw 5 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5 := aa
  have rec17 := highCarryAt_eq (rows.getD (base+17) []) (scalarCarry (base+17)) 4
    (by rw [ports17.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
  change highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=
    ((rows.getD (base+17) []).getD 4 0+
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5)/10 at rec17
  rw [value17,←acut] at rec17
  have azero : a.val=0 :=
    nine_zero _ (Nat.le_of_lt_succ a.isLt) (rec17.symm.trans cut17)
  change (rows.getD (base+18) []).take 5=
    (step 17 ((rows.getD (base+17) []).take 5) a.val).take 5 at e17
  rw [q17,azero] at e17
  change (rows.getD (base+18) []).take 5=later18 at e17
  obtain ⟨b,_ba,e18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 5 (by decide) hw 5 (by decide)
  change (rows.getD (base+19) []).take 5=
    (step 18 ((rows.getD (base+18) []).take 5) b.val).take 5 at e18
  rw [e17] at e18
  change (rows.getD (base+19) []).take 5=later19 b at e18
  obtain ⟨c,_ca,e19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 5 (by decide) hw 5 (by decide)
  change (rows.getD (base+20) []).take 5=
    (step 19 ((rows.getD (base+19) []).take 5) c.val).take 5 at e19
  rw [e18] at e19
  change (rows.getD (base+20) []).take 5=later20 b c at e19
  obtain ⟨d,_da,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 5 (by decide) hw 4 (by decide)
  change (rows.getD (base+21) []).take 4=
    (step 20 ((rows.getD (base+20) []).take 5) d.val).take 4 at e20
  rw [e19] at e20
  change (rows.getD (base+21) []).take 4=later21 b c d at e20
  have q21four : (rows.getD (base+21) []).take 4=[9,5,13,9+c.val] :=
    e20.trans (later_trace b c d)
  rcases two_cases c with rfl | rfl
  · exact Terminal21ThirteenNine.caps_phase21_95139_excluded
      width rows hc base hb (Nat.le_trans (by decide) hw) q21four
  · have triple : (rows.getD (base+21) []).take 3=[9,5,13] := by
      have h : ((rows.getD (base+21) []).take 4).take 3=[9,5,13] :=
        congrArg (List.take 3) q21four
      simpa only [List.take_take] using h
    have value21 : (rows.getD (base+21) []).getD 3 0=10 :=
      take_value _ _ 4 3 (by decide) q21four
    have ports21 := edge_ports width (base+21) _ _
      (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
    have rec21 := highCarryAt_eq (rows.getD (base+21) []) (scalarCarry (base+21)) 3
      (by rw [ports21.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
    change highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3=
      ((rows.getD (base+21) []).getD 3 0+
        highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4)/10 at rec21
    rw [value21] at rec21
    have high21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3=1 :=
      rec21.trans (ten_high _ (ports21.2.2.2.2.1 4))
    exact Terminal21ThirteenHigh.caps_phase21_thirteen_high_excluded
      width rows hc base hb (Nat.le_trans (by decide) hw) triple high21

theorem caps_low11_low13_four_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=4)
    (hsixth : (rows.getD (base+13) []).getD 5 0=9) : False := by
  have hw := Terminal11LowWidthBoundary.caps_low11_width_six
    width rows hc base hb k11 hentry
  have seven := Terminal13LowFifthSeven.caps_low11_phase13_seven_cover
    width rows hc base hb k11 hentry
  have cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 5=0 := by
    apply four_cut (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4)
    simpa only [hfifth] using seven
  have cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=0 :=
    (Terminal13LowFourthThree.caps_low11_four_eight_return
      width rows hc base hb k11 hentry (Or.inl hfifth)).2.1
  obtain ⟨k,v,a0,b0,c0,d0,e0,_ka,vv,_aa,_ba,_ca,_da,_ea,q13,_p⟩ :=
    Terminal13LowFifth.caps_phase13_low_fifth_profile
      width rows hc base hb (Nat.le_trans (by decide) hw) k11 hentry
  have vv4 : v.val=4 := vv.trans hfifth
  have q13five : (rows.getD (base+13) []).take 5=[8,6,6,8,4] := by
    simpa only [vv4] using q13
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (phase_lt base 13 hb (by decide)))
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  have q13six : (rows.getD (base+13) []).take 6=[8,6,6,8,4,9] := by
    rw [take_six_from_five _ (by rw [ports13.1]; exact hw),q13five,hsixth]
    rfl
  obtain ⟨a,aa,e13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 6 (by decide) hw 6 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6 := aa
  have rec13 := highCarryAt_eq (rows.getD (base+13) []) (scalarCarry (base+13)) 5
    (by rw [ports13.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
  change highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 5=
    ((rows.getD (base+13) []).getD 5 0+
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6)/10 at rec13
  rw [hsixth,←acut] at rec13
  have gate13 : (9+a.val)/10=0 := rec13.symm.trans cut13
  change (rows.getD (base+14) []).take 6=
    (step 13 ((rows.getD (base+13) []).take 6) a.val).take 6 at e13
  rw [q13six] at e13
  change (rows.getD (base+14) []).take 6=early14 a at e13
  obtain ⟨b,_ba6,e14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 6 (by decide) hw 6 (by decide)
  change (rows.getD (base+15) []).take 6=
    (step 14 ((rows.getD (base+14) []).take 6) b.val).take 6 at e14
  rw [e13] at e14
  change (rows.getD (base+15) []).take 6=early15 a b at e14
  obtain ⟨c,_ca6,e15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 6 (by decide) hw 6 (by decide)
  change (rows.getD (base+16) []).take 6=
    (step 15 ((rows.getD (base+15) []).take 6) c.val).take 6 at e15
  rw [e14] at e15
  change (rows.getD (base+16) []).take 6=early16 a b c at e15
  obtain ⟨d,_da6,e16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 6 (by decide) hw 5 (by decide)
  change (rows.getD (base+17) []).take 5=
    (step 16 ((rows.getD (base+16) []).take 6) d.val).take 5 at e16
  rw [e15] at e16
  change (rows.getD (base+17) []).take 5=early17 a b c d at e16
  have rec17 := highCarryAt_eq (rows.getD (base+17) []) (scalarCarry (base+17)) 4
    (by rw [ports17.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
  change highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=
    ((rows.getD (base+17) []).getD 4 0+
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5)/10 at rec17
  have upper17 : (rows.getD (base+17) []).getD 4 0≤9 :=
    zero_upper _ _ (rec17.symm.trans cut17)
  have value17 : (rows.getD (base+17) []).getD 4 0=(early17 a b c d).getD 4 0 :=
    take_value _ _ 5 4 (by decide) e16
  have limit17 : (early17 a b c d).getD 4 0≤9 := by
    rw [←value17]
    exact upper17
  have q17five : (rows.getD (base+17) []).take 5=[10,7,6,4,9] :=
    e16.trans (four_nine_return a b c d gate13 limit17)
  exact caps_phase17_107649_zero_excluded width rows hc base hb
    (Nat.le_trans (by decide) hw) q17five cut17

#print axioms later_trace
#print axioms four_nine_return
#print axioms caps_phase17_107649_zero_excluded
#print axioms caps_low11_low13_four_nine_excluded
end W20ScalarT240.Terminal13LowFourNine
