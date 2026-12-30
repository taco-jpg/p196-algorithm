import P196.W20ScalarT240.Terminal17NineLowClosed
import P196.W20ScalarT240.Terminal17SixEightFifteenExcluded
import P196.W20ScalarT240.Terminal20TenFourExcluded

namespace W20ScalarT240.Terminal13SevenElevenReturn
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def high14 : List Nat := (step 13 [8,6,6,8,7,11] 1).take 6
def high15 (b : Fin 2) : List Nat := (step 14 high14 b.val).take 6
def high16 (b : Fin 2) : List Nat := (step 15 (high15 b) 0).take 6
def high17 (b d : Fin 2) : List Nat := (step 16 (high16 b) d.val).take 5

theorem high_trace : ∀ b d : Fin 2,
    high14=[17,12,12,16,15,3] ∧
    high15 b=[8,11,6,10,13,9] ∧
    high16 b=[17,2,14,1,7,9] ∧
    high17 b d=[10,7,6,8,16+d.val] := by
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

private theorem bit_cases (a : Nat) (ha : a≤1) : a=0 ∨ a=1 := by omega

private theorem nine_zero (c : Nat) (hc : c≤1) (h : (9+c)/10=0) : c=0 := by
  rcases bit_cases c hc with zero | one
  · exact zero
  · have impossible : (1 : Nat)=0 := by simpa only [one] using h
    omega

def HighElevenProfile (rows : List (List Nat)) (base : Nat) : Prop :=
  ∃ b : Fin 2,
    highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1 ∧
    b.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 6 ∧
    highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0 ∧
    highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 6=0 ∧
    (rows.getD (base+14) []).take 6=[17,12,12,16,15,3] ∧
    (rows.getD (base+15) []).take 6=[8,11,6,10,13,9] ∧
    (rows.getD (base+16) []).take 6=[17,2,14,1,7,9] ∧
    (rows.getD (base+17) []).take 5=[10,7,6,8,16]

theorem caps_low11_phase13_seven_eleven_high_cut_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1) :
    HighElevenProfile rows base := by
  have hw := Terminal11LowWidthBoundary.caps_low11_width_six
    width rows hc base hb k11 hentry
  have prior := Terminal17NineLowClosed.caps_low11_phase13_three_seven_low_profile
    width rows hc base hb k11 hentry (Or.inr hfifth)
  have cut15five : highCarryAt (rows.getD (base+15) [])
      (scalarCarry (base+15)) 5=0 := prior.2.1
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
  have a1 : a.val=1 := acut.trans hcut
  have q14 : (rows.getD (base+14) []).take 6=high14 := by
    change (rows.getD (base+14) []).take 6=
      (step 13 ((rows.getD (base+13) []).take 6) a.val).take 6 at e13
    simpa only [q13six,a1,high14] using e13
  obtain ⟨b,ba,e14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 6 (by decide) hw 6 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+14) [])
      (scalarCarry (base+14)) 6 := ba
  have q15 : (rows.getD (base+15) []).take 6=high15 b := by
    change (rows.getD (base+15) []).take 6=
      (step 14 ((rows.getD (base+14) []).take 6) b.val).take 6 at e14
    simpa only [q14,high15] using e14
  obtain ⟨c,ca,e15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 6 (by decide) hw 6 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+15) [])
      (scalarCarry (base+15)) 6 := ca
  have q15literal : (rows.getD (base+15) []).take 6=[8,11,6,10,13,9] :=
    q15.trans (high_trace b 0).2.1
  have value15 : (rows.getD (base+15) []).getD 5 0=9 :=
    take_value _ [8,11,6,10,13,9] 6 5 (by decide) q15literal
  have ports15 := edge_ports width (base+15) _ _
    (actual_edge width rows hc (base+15) (phase_lt base 15 hb (by decide)))
  have rec15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 5 =
      ((rows.getD (base+15) []).getD 5 0+
        highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6)/10 :=
    highCarryAt_eq _ _ 5
      (by rw [ports15.1]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw)
  have c0 : c.val=0 := nine_zero _ (Nat.le_of_lt_succ c.isLt) (by
    simpa only [cut15five,value15,←ccut] using rec15.symm)
  have q16 : (rows.getD (base+16) []).take 6=high16 b := by
    change (rows.getD (base+16) []).take 6=
      (step 15 ((rows.getD (base+15) []).take 6) c.val).take 6 at e15
    simpa only [q15,c0,high16] using e15
  obtain ⟨d,da,e16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 6 (by decide) hw 5 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+16) [])
      (scalarCarry (base+16)) 6 := da
  have q17 : (rows.getD (base+17) []).take 5=high17 b d := by
    change (rows.getD (base+17) []).take 5=
      (step 16 ((rows.getD (base+16) []).take 6) d.val).take 5 at e16
    simpa only [q16,high17] using e16
  have result := high_trace b d
  have returned : (rows.getD (base+17) []).take 5=[10,7,6,8,16+d.val] :=
    q17.trans result.2.2.2
  have d0 : d.val=0 := by
    rcases bit_cases d.val (Nat.le_of_lt_succ d.isLt) with zero | one
    · exact zero
    · have bad : (rows.getD (base+17) []).take 5=[10,7,6,8,17] := by
        simpa only [one] using returned
      exact False.elim (Terminal20TenFourExcluded.caps_phase17_six_eight_seventeen_excluded
        width rows hc base hb hw bad)
  refine ⟨b,hcut,bcut,ccut.symm.trans c0,dcut.symm.trans d0,
    q14.trans result.1,q15literal,q16.trans result.2.2.1,?_⟩
  simpa only [d0] using returned

def ElevenProfile (rows : List (List Nat)) (base : Nat) : Prop :=
  (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0 ∧
    Terminal17SixEightFifteenExcluded.LowElevenProfile rows base) ∨
  HighElevenProfile rows base

theorem caps_low11_phase13_seven_eleven_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11) :
    ElevenProfile rows base := by
  have ports := edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (phase_lt base 13 hb (by decide)))
  rcases bit_cases _ (ports.2.2.2.2.1 6) with zero | one
  · exact Or.inl ⟨zero,
      Terminal17SixEightFifteenExcluded.caps_low11_phase13_seven_eleven_low_cut_profile
        width rows hc base hb k11 hentry hfifth hsixth zero⟩
  · exact Or.inr (caps_low11_phase13_seven_eleven_high_cut_profile
      width rows hc base hb k11 hentry hfifth hsixth one)

theorem caps_low11_phase13_seven_eleven_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11) :
    (rows.getD (base+17) []).take 5=[10,7,6,8,16] := by
  rcases caps_low11_phase13_seven_eleven_profile
    width rows hc base hb k11 hentry hfifth hsixth with low | high
  · obtain ⟨_b,_d,_ba,_da,_c1,_q14,_q15,_q16,q17⟩ := low.2
    exact q17
  · obtain ⟨_b,_a1,_ba,_c0,_d0,_q14,_q15,_q16,q17⟩ := high
    exact q17

#print axioms high_trace
#print axioms caps_low11_phase13_seven_eleven_high_cut_profile
#print axioms caps_low11_phase13_seven_eleven_profile
#print axioms caps_low11_phase13_seven_eleven_return
end W20ScalarT240.Terminal13SevenElevenReturn
