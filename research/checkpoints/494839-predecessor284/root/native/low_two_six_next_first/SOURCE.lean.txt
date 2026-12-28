import P196.W20ScalarT240.Terminal13LowFourNineExcluded

/-! New same-word two/six source exclusions from the accepted phase17 nine obstruction. -/
namespace W20ScalarT240.Terminal13LowTwoSixNext
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base phase : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hp : phase≤17) :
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

private theorem zero_upper (x a : Nat) (h : (x+a)/10=0) : x≤9 := by
  omega

private theorem two_cases (a : Fin 2) : a=0 ∨ a=1 := by
  have choices : a.val=0 ∨ a.val=1 := by omega
  rcases choices with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

private theorem bit_zero (a : Nat) (ha : a≤1) (hne : a≠1) : a=0 := by omega

private theorem two_six_cut (j : Fin 2) (k a : Nat)
    (p : Terminal13LowFifthSeven.SevenCover k (2+4*j.val) a) : a=j.val := by
  rcases two_cases j with rfl | rfl
  · rcases p with ⟨_,low⟩ | ⟨_,bad,_⟩
    · rcases low with h2 | h3 | h4 | h6 | h7 | h8
      · exact h2.2
      · cases h3.1
      · cases h4.1
      · cases h6.1
      · cases h7.1
      · cases h8.1
    · cases bad
  · rcases p with ⟨_,low⟩ | ⟨_,bad,_⟩
    · rcases low with h2 | h3 | h4 | h6 | h7 | h8
      · cases h2.1
      · cases h3.1
      · cases h4.1
      · exact h6.2
      · cases h7.1
      · cases h8.1
    · cases bad

private theorem selected_profile (j : Fin 2) (k b c d e : Nat)
    (q14 q15 q16 q17 : List Nat)
    (p : Terminal13LowFifth.Profile k (2+4*j.val) j.val b c d e q14 q15 q16 q17) :
    e=0 ∧ q17=[10,7,6,4] := by
  rcases two_cases j with rfl | rfl
  · rcases p with p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p
    · cases p.2.1
    · obtain ⟨_k,_v,_a,_c,ee,_q14,_q15,_q16,qq⟩ := p
      exact ⟨ee,qq⟩
    · cases p.2.1
    · cases p.2.1
    · cases p.2.1
    · cases p.2.1
    · cases p.2.1
    · cases p.2.1
    · cases p.2.1
    · cases p.2.1
    · cases p.2.1
    · cases p.2.1
    · cases p.2.1
    · cases p.2.1
    · cases p.2.1
    · cases p.2.1
  · rcases p with p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p
    · cases p.2.1
    · cases p.2.1
    · cases p.2.1
    · cases p.2.1
    · cases p.2.1
    · cases p.2.1
    · cases p.2.2.1
    · obtain ⟨_k,_v,_a,_c,ee,_q14,_q15,_q16,qq⟩ := p
      exact ⟨ee,qq⟩
    · cases p.2.1
    · cases p.2.1
    · cases p.2.1
    · cases p.2.1
    · cases p.2.1
    · cases p.2.1
    · cases p.2.1
    · cases p.2.1

def sourceSixth (j r : Fin 2) : Nat :=
  if r.val=0 then 1+10*j.val else 6+10*j.val

def next14 (j r a : Fin 2) : List Nat :=
  (step 13 [8,6,6,8,2+4*j.val,sourceSixth j r] a.val).take 6
def next15 (j r a b : Fin 2) : List Nat :=
  (step 14 (next14 j r a) b.val).take 6
def next16 (j r a b c : Fin 2) : List Nat :=
  (step 15 (next15 j r a b) c.val).take 6
def next17 (j r a b c d : Fin 2) : List Nat :=
  (step 16 (next16 j r a b c) d.val).take 5

theorem selected_trace : ∀ j r a b c d : Fin 2,
    (r.val=0 → a.val=1) →
    (next17 j r a b c d).getD 4 0≤9 →
    next17 j r a b c d=[10,7,6,4,9] := by
  decide +kernel

theorem caps_low11_two_six_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 j : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=2+4*j.val) :
    highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 5=j.val ∧
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=0 ∧
    (rows.getD (base+13) []).take 5=[8,6,6,8,2+4*j.val] ∧
    (rows.getD (base+17) []).take 4=[10,7,6,4] := by
  have hw := Terminal11LowWidthBoundary.caps_low11_width_six
    width rows hc base hb k11 hentry
  have seven := Terminal13LowFifthSeven.caps_low11_phase13_seven_cover
    width rows hc base hb k11 hentry
  have cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 5=j.val := by
    apply two_six_cut j (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4)
    simpa only [hfifth] using seven
  obtain ⟨k,v,a,b,c,d,e,_ka,vv,aa,_ba,_ca,_da,ea,q13,p⟩ :=
    Terminal13LowFifth.caps_phase13_low_fifth_profile
      width rows hc base hb (Nat.le_trans (by decide) hw) k11 hentry
  have vval : v.val=2+4*j.val := vv.trans hfifth
  have aval : a.val=j.val := aa.trans cut13
  have q13five : (rows.getD (base+13) []).take 5=[8,6,6,8,2+4*j.val] := by
    simpa only [vval] using q13
  rw [vval,aval] at p
  have selected := selected_profile j k.val b.val c.val d.val e.val _ _ _ _ p
  exact ⟨cut13,ea.symm.trans selected.1,q13five,selected.2⟩

private theorem caps_selected_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 j r : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=2+4*j.val)
    (hsixth : (rows.getD (base+13) []).getD 5 0=sourceSixth j r)
    (hinlet : r.val=0 →
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1) : False := by
  have hw := Terminal11LowWidthBoundary.caps_low11_width_six
    width rows hc base hb k11 hentry
  have retained := caps_low11_two_six_return width rows hc base hb k11 j hentry hfifth
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (phase_lt base 13 hb (by decide)))
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  have q13six : (rows.getD (base+13) []).take 6=[8,6,6,8,2+4*j.val,sourceSixth j r] := by
    rw [take_six_from_five _ (by rw [ports13.1]; exact hw),retained.2.2.1,hsixth]
    rfl
  obtain ⟨a,aa,e13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 6 (by decide) hw 6 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6 := aa
  have condition : r.val=0 → a.val=1 := fun rr => acut.trans (hinlet rr)
  change (rows.getD (base+14) []).take 6=
    (step 13 ((rows.getD (base+13) []).take 6) a.val).take 6 at e13
  rw [q13six] at e13
  change (rows.getD (base+14) []).take 6=next14 j r a at e13
  obtain ⟨b,_ba,e14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 6 (by decide) hw 6 (by decide)
  change (rows.getD (base+15) []).take 6=
    (step 14 ((rows.getD (base+14) []).take 6) b.val).take 6 at e14
  rw [e13] at e14
  change (rows.getD (base+15) []).take 6=next15 j r a b at e14
  obtain ⟨c,_ca,e15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 6 (by decide) hw 6 (by decide)
  change (rows.getD (base+16) []).take 6=
    (step 15 ((rows.getD (base+15) []).take 6) c.val).take 6 at e15
  rw [e14] at e15
  change (rows.getD (base+16) []).take 6=next16 j r a b c at e15
  obtain ⟨d,_da,e16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 6 (by decide) hw 5 (by decide)
  change (rows.getD (base+17) []).take 5=
    (step 16 ((rows.getD (base+16) []).take 6) d.val).take 5 at e16
  rw [e15] at e16
  change (rows.getD (base+17) []).take 5=next17 j r a b c d at e16
  have rec17 := highCarryAt_eq (rows.getD (base+17) []) (scalarCarry (base+17)) 4
    (by rw [ports17.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
  change highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=
    ((rows.getD (base+17) []).getD 4 0+
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5)/10 at rec17
  have upper : (rows.getD (base+17) []).getD 4 0≤9 :=
    zero_upper _ _ (rec17.symm.trans retained.2.1)
  have value : (rows.getD (base+17) []).getD 4 0=(next17 j r a b c d).getD 4 0 :=
    take_value _ _ 5 4 (by decide) e16
  have upper' : (next17 j r a b c d).getD 4 0≤9 := by
    rw [←value]
    exact upper
  have q17five : (rows.getD (base+17) []).take 5=[10,7,6,4,9] :=
    e16.trans (selected_trace j r a b c d condition upper')
  exact Terminal13LowFourNine.caps_phase17_107649_zero_excluded
    width rows hc base hb (Nat.le_trans (by decide) hw) q17five retained.2.1

theorem caps_low11_two_six_large_sixth_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 j : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=2+4*j.val)
    (hsixth : (rows.getD (base+13) []).getD 5 0=6+10*j.val) : False := by
  exact caps_selected_excluded width rows hc base hb k11 j 1 hentry hfifth hsixth
    (by intro impossible; cases impossible)

theorem caps_low11_two_six_small_sixth_inlet_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 j : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=2+4*j.val)
    (hsixth : (rows.getD (base+13) []).getD 5 0=1+10*j.val) :
    highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0 := by
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (phase_lt base 13 hb (by decide)))
  apply bit_zero _ (ports13.2.2.2.2.1 6)
  intro one
  exact caps_selected_excluded width rows hc base hb k11 j 0 hentry hfifth hsixth
    (fun _ => one)

#print axioms selected_trace
#print axioms caps_low11_two_six_return
#print axioms caps_low11_two_six_large_sixth_excluded
#print axioms caps_low11_two_six_small_sixth_inlet_zero
end W20ScalarT240.Terminal13LowTwoSixNext
