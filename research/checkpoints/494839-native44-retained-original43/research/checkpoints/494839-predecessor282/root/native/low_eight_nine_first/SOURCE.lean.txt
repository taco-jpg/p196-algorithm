import P196.W20ScalarT240.Terminal13LowFourthThreeExcluded

/-! Same-row low13 fifth8/sixth9 exclusion using accepted suppliers only. -/
namespace W20ScalarT240.Terminal13LowEightNine
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base phase : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hp : phase≤15) :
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

private theorem eight_cut (k a : Nat)
    (p : Terminal13LowFifthSeven.SevenCover k 8 a) : a=1 := by
  rcases p with ⟨_,low⟩ | ⟨_,bad,_⟩
  · rcases low with h2 | h3 | h4 | h6 | h7 | h8
    · cases h2.1
    · cases h3.1
    · cases h4.1
    · cases h6.1
    · cases h7.1
    · exact h8.2
  · cases bad

private theorem small_quotient (b c : Nat) (hb : b≤1) (hc : c≤1) :
    (7+b+c)/10=0 := by omega

theorem eight_nine_trace : ∀ a b : Fin 2,
    (9+a.val)/10=1 →
    (step 14 ((step 13 [8,6,6,8,8,9] a.val).take 6) b.val).take 6 =
      [8,11,6,10,15,7+b.val] := by
  decide +kernel

theorem caps_low11_low13_eight_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=8)
    (hsixth : (rows.getD (base+13) []).getD 5 0=9) : False := by
  have hw := Terminal11LowWidthBoundary.caps_low11_width_six
    width rows hc base hb k11 hentry
  have seven := Terminal13LowFifthSeven.caps_low11_phase13_seven_cover
    width rows hc base hb k11 hentry
  have cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 5=1 := by
    apply eight_cut (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4)
    simpa only [hfifth] using seven
  have cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 5=1 :=
    (Terminal13LowFourthThree.caps_low11_four_eight_return
      width rows hc base hb k11 hentry (Or.inr hfifth)).1
  obtain ⟨k,v,a0,b0,c0,d0,e0,_ka,vv,_aa,_ba,_ca,_da,_ea,q13,_p⟩ :=
    Terminal13LowFifth.caps_phase13_low_fifth_profile
      width rows hc base hb (Nat.le_trans (by decide) hw) k11 hentry
  have vv8 : v.val=8 := vv.trans hfifth
  have q13five : (rows.getD (base+13) []).take 5=[8,6,6,8,8] := by
    simpa only [vv8] using q13
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (phase_lt base 13 hb (by decide)))
  have ports15 := edge_ports width (base+15) _ _
    (actual_edge width rows hc (base+15) (phase_lt base 15 hb (by decide)))
  have q13six : (rows.getD (base+13) []).take 6=[8,6,6,8,8,9] := by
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
  have gate13 : (9+a.val)/10=1 := rec13.symm.trans cut13
  change (rows.getD (base+14) []).take 6=
    (step 13 ((rows.getD (base+13) []).take 6) a.val).take 6 at e13
  rw [q13six] at e13
  obtain ⟨b,_ba6,e14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 6 (by decide) hw 6 (by decide)
  change (rows.getD (base+15) []).take 6=
    (step 14 ((rows.getD (base+14) []).take 6) b.val).take 6 at e14
  rw [e13] at e14
  have q15six : (rows.getD (base+15) []).take 6=[8,11,6,10,15,7+b.val] :=
    e14.trans (eight_nine_trace a b gate13)
  have value15 : (rows.getD (base+15) []).getD 5 0=7+b.val := by
    have h : ((rows.getD (base+15) []).take 6).getD 5 0=
        ([8,11,6,10,15,7+b.val] : List Nat).getD 5 0 :=
      congrArg (fun q : List Nat => q.getD 5 0) q15six
    rw [take_getD _ 6 5 (by decide)] at h
    exact h
  have rec15 := highCarryAt_eq (rows.getD (base+15) []) (scalarCarry (base+15)) 5
    (by rw [ports15.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
  change highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 5=
    ((rows.getD (base+15) []).getD 5 0+
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6)/10 at rec15
  rw [value15] at rec15
  have gate15 : (7+b.val+
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6)/10=1 :=
    rec15.symm.trans cut15
  have zero := small_quotient b.val
    (highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6)
    (Nat.le_of_lt_succ b.isLt) (ports15.2.2.2.2.1 6)
  have impossible : (0 : Nat)=1 := zero.symm.trans gate15
  cases impossible

#print axioms eight_nine_trace
#print axioms caps_low11_low13_eight_nine_excluded
end W20ScalarT240.Terminal13LowEightNine
