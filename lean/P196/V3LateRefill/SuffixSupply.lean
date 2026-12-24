import P196.V3LateRefill.PacketFourteen

/-! A finite source suffix supplies all linked phase14 carries uniformly in
the entire earlier bounded prefix. The carries are derived, not assigned. -/
namespace V3LateRefill.SuffixSupply
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel
open V3LateRefill.PacketFourteen
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem low_le (t : Nat) (P : List Nat)
    (hP : ∀ z ∈ P,z≤18) : lowCarry t P≤1 :=
  norm_carry_le_one 10 (by decide) P _ hP (background_hyp t P hP).cU_le

private theorem odd_bound (t d : Nat) (P : List Nat) :
    ∀ z ∈ leftOdd t P d,z≤18 := by
  apply Agent2Exterior.zip_digit_bound
  · intro z hz
    have h := norm_digit_lt 10 (by decide) P _ z hz
    omega
  · intro z hz
    have h := norm_digit_lt 10 (by decide) P.reverse d z (List.mem_reverse.mp hz)
    omega

private theorem neutral_odd (t : Nat) (A : List Nat) (hc : lowCarry t A=1) :
    leftOdd t (A++[9,9]) 1=leftOdd t A 1++[0,0] := by
  have hz := List.zipWith_append (f:=fun a b : Nat => a+b)
    (l₁:=(norm 10 A (mwcU 10 (B t) (U t))).1)
    (l₂:=(norm 10 A.reverse 1).1.reverse)
    (l₁':=[0,0]) (l₂':=[0,0]) (by simp [norm_length])
  change (norm 10 A (mwcU 10 (B t) (U t))).2=1 at hc
  simpa [leftOdd,norm_append,norm_cons,norm_nil,List.reverse_append,
    List.reverse_cons,hc] using hz

private theorem zero_even (t : Nat) (A : List Nat) (hA : ∀ z ∈ A,z≤18) :
    Recharge.leftPrefix t (A++[0,0]) 6=Recharge.leftPrefix t A 0++[0,6] := by
  have hc := low_le t A hA
  have hlen :
      ((norm 10 A (mwcU 10 (B t) (U t))).1++[lowCarry t A]).length=
      ((norm 10 (U t).reverse (norm 10 A.reverse 0).2).1.headD 0::
        (norm 10 A.reverse 0).1.reverse).length := by simp [norm_length,Nat.add_comm]
  have hz := List.zipWith_append (f:=fun a b : Nat => a+b)
    (l₁':=[0,6]) (l₂':=[0,0]) hlen
  rcases (show lowCarry t A=0 ∨ lowCarry t A=1 by omega) with h | h
  all_goals
    change (norm 10 A (mwcU 10 (B t) (U t))).2=_ at h
    simpa [Recharge.leftPrefix,lowCarry,norm_append,norm_cons,norm_nil,
      List.reverse_append,List.reverse_cons,List.append_assoc,h] using hz

private theorem zero_six_odd (t : Nat) (A : List Nat) (hA : ∀ z ∈ A,z≤18) :
    leftOdd t (A++[0,6]) 1=leftOdd t A 0++[lowCarry t A,13] := by
  have hc := low_le t A hA
  have hz := List.zipWith_append (f:=fun a b : Nat => a+b)
    (l₁:=(norm 10 A (mwcU 10 (B t) (U t))).1)
    (l₂:=(norm 10 A.reverse 0).1.reverse)
    (l₁':=[lowCarry t A,6]) (l₂':=[0,7]) (by simp [norm_length])
  rcases (show lowCarry t A=0 ∨ lowCarry t A=1 by omega) with h | h
  all_goals
    change (norm 10 A (mwcU 10 (B t) (U t))).2=_ at h
    simpa [leftOdd,lowCarry,norm_append,norm_cons,norm_nil,
      List.reverse_append,List.reverse_cons,h] using hz

private theorem thirteen_even (t b : Nat) (A : List Nat)
    (hb : b≤1) (hA : ∀ z ∈ A,z≤18) :
    Recharge.leftPrefix t (A++[b,13]) 9=
      Recharge.leftPrefix t A b++[4+b,3] := by
  have hc := low_le t A hA
  have hlen :
      ((norm 10 A (mwcU 10 (B t) (U t))).1++[b+lowCarry t A]).length=
      ((norm 10 (U t).reverse (norm 10 A.reverse 0).2).1.headD 0::
        (norm 10 A.reverse 0).1.reverse).length := by simp [norm_length,Nat.add_comm]
  have hz := List.zipWith_append (f:=fun a b : Nat => a+b)
    (l₁':=[3,0]) (l₂':=[b+1,3]) hlen
  rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
  all_goals
    rcases (show lowCarry t A=0 ∨ lowCarry t A=1 by omega) with h | h
    all_goals
      change (norm 10 A (mwcU 10 (B t) (U t))).2=_ at h
      simpa [Recharge.leftPrefix,lowCarry,norm_append,norm_cons,norm_nil,
        List.reverse_append,List.reverse_cons,List.append_assoc,h] using hz

/-- Two terminal neutral coefficients with their actual inlet one supply
all four linked phase14 carry requirements, for every bounded earlier word. -/
theorem neutral_pair_supplies_linked_carries (u : Nat) (A : List Nat)
    (hA : ∀ z ∈ A,z≤18) (hc : lowCarry u A=1) :
    LinkedCarries u (A++[9,9]) := by
  let M := leftOdd u A 1
  let Q := Recharge.leftPrefix (u+1) M 0
  let R := leftOdd (u+2) Q 0
  let b := lowCarry (u+2) Q
  have hM : ∀ z ∈ M,z≤18 := odd_bound _ _ _
  have hQ : ∀ z ∈ Q,z≤18 := Recharge.leftPrefix_bounded _ _ _
  have hR : ∀ z ∈ R,z≤18 := odd_bound _ _ _
  have hb : b≤1 := low_le _ _ hQ
  have hs11 : stem11 u (A++[9,9])=Q++[0,6] := by
    unfold stem11
    rw [neutral_odd u A hc]
    exact zero_even (u+1) M hM
  have hs12 : stem12 u (A++[9,9])=R++[b,13] := by
    unfold stem12
    rw [hs11]
    exact zero_six_odd (u+2) Q hQ
  have hs13 : stem13 u (A++[9,9])=
      Recharge.leftPrefix (u+3) R b++[4+b,3] := by
    unfold stem13
    rw [hs12]
    exact thirteen_even (u+3) b R hb hR
  refine ⟨?_,?_,?_,?_⟩
  · change (norm 10 (A++[9,9]) (mwcU 10 (B u) (U u))).2=1
    change (norm 10 A (mwcU 10 (B u) (U u))).2=1 at hc
    simp [norm_append,norm_cons,norm_nil,hc]
  · rw [hs11]
    have hq := low_le (u+2) Q hQ
    simp only [lowCarry,norm_append,norm_cons,norm_nil]
    change (6+(0+lowCarry (u+2) Q)/10)/10=0
    omega
  · rw [hs12]
    have hr := low_le (u+3) R hR
    simp only [lowCarry,norm_append,norm_cons,norm_nil]
    change (13+(b+lowCarry (u+3) R)/10)/10=1
    omega
  · rw [hs13]
    have he := low_le (u+4) (Recharge.leftPrefix (u+3) R b)
      (Recharge.leftPrefix_bounded _ _ _)
    simp only [lowCarry,norm_append,norm_cons,norm_nil]
    change (3+(4+b+lowCarry (u+4) (Recharge.leftPrefix (u+3) R b))/10)/10=0
    omega

/-- A three-coefficient suffix alone is sufficient: its first coefficient
resets the actual inlet before the two neutral cells. No inlet assumptions
on the earlier bounded finite word are needed. -/
theorem three_symbol_supply (u x : Nat) (A : List Nat)
    (hA : ∀ z ∈ A,z≤18) (hx0 : 10≤x) (hx1 : x≤18) :
    LinkedCarries u (A++[x,9,9]) := by
  have hAx : ∀ z ∈ A++[x],z≤18 := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hA z hz
    · simp only [List.mem_singleton] at hz
      omega
  have ha := low_le u A hA
  have he : lowCarry u (A++[x])=1 := by
    simp only [lowCarry,norm_append,norm_cons,norm_nil]
    change (x+lowCarry u A)/10=1
    omega
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using
    neutral_pair_supplies_linked_carries u (A++[x]) hAx he

#print axioms neutral_pair_supplies_linked_carries
#print axioms three_symbol_supply

private theorem four_three_odd (t b : Nat) (A : List Nat)
    (hb : b≤1) (hA : ∀ z ∈ A,z≤18) :
    leftOdd t (A++[4+b,3]) 1=
      leftOdd t A 0++[8+2*b+lowCarry t A,7] := by
  have hc := low_le t A hA
  have hz := List.zipWith_append (f:=fun a b : Nat => a+b)
    (l₁:=(norm 10 A (mwcU 10 (B t) (U t))).1)
    (l₂:=(norm 10 A.reverse 0).1.reverse)
    (l₁':=[4+b+lowCarry t A,3]) (l₂':=[4+b,4]) (by simp [norm_length])
  rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
  all_goals
    rcases (show lowCarry t A=0 ∨ lowCarry t A=1 by omega) with h | h
    all_goals
      change (norm 10 A (mwcU 10 (B t) (U t))).2=_ at h
      simpa [leftOdd,lowCarry,norm_append,norm_cons,norm_nil,
        List.reverse_append,List.reverse_cons,h] using hz

private theorem seven_even (t : Nat) (A : List Nat) (hA : ∀ z ∈ A,z≤18) :
    Recharge.leftPrefix t (A++[7]) 17=Recharge.leftPrefix t A 7++[15] := by
  have hc := low_le t A hA
  have hlen :
      ((norm 10 A (mwcU 10 (B t) (U t))).1++[7+lowCarry t A]).length=
      ((norm 10 (U t).reverse (norm 10 A.reverse 0).2).1.headD 0::
        (norm 10 A.reverse 0).1.reverse).length := by simp [norm_length,Nat.add_comm]
  have hz := List.zipWith_append (f:=fun a b : Nat => a+b)
    (l₁':=[7]) (l₂':=[8]) hlen
  rcases (show lowCarry t A=0 ∨ lowCarry t A=1 by omega) with h | h
  all_goals
    change (norm 10 A (mwcU 10 (B t) (U t))).2=_ at h
    simpa [Recharge.leftPrefix,lowCarry,norm_append,norm_cons,norm_nil,
      List.reverse_append,List.reverse_cons,List.append_assoc,h] using hz

private theorem neutral_final_terminal (u : Nat) (A : List Nat)
    (hA : ∀ z ∈ A,z≤18) (hc : lowCarry u A=1) :
    ∃ Q : List Nat,finalStem u (A++[9,9])=Q++[15] ∧ ∀ z ∈ Q,z≤18 := by
  let M := leftOdd u A 1
  let Q := Recharge.leftPrefix (u+1) M 0
  let R := leftOdd (u+2) Q 0
  let b := lowCarry (u+2) Q
  let E := Recharge.leftPrefix (u+3) R b
  have hM : ∀ z ∈ M,z≤18 := odd_bound _ _ _
  have hQ : ∀ z ∈ Q,z≤18 := Recharge.leftPrefix_bounded _ _ _
  have hR : ∀ z ∈ R,z≤18 := odd_bound _ _ _
  have hb : b≤1 := low_le _ _ hQ
  have hE : ∀ z ∈ E,z≤18 := Recharge.leftPrefix_bounded _ _ _
  have hs11 : stem11 u (A++[9,9])=Q++[0,6] := by
    unfold stem11
    rw [neutral_odd u A hc]
    exact zero_even (u+1) M hM
  have hs12 : stem12 u (A++[9,9])=R++[b,13] := by
    unfold stem12
    rw [hs11]
    exact zero_six_odd (u+2) Q hQ
  have hs13 : stem13 u (A++[9,9])=E++[4+b,3] := by
    unfold stem13
    rw [hs12]
    exact thirteen_even (u+3) b R hb hR
  let Z := leftOdd (u+4) E 0++[8+2*b+lowCarry (u+4) E]
  have he := low_le (u+4) E hE
  have hZ : ∀ z ∈ Z,z≤18 := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact odd_bound _ _ _ z hz
    · simp only [List.mem_singleton] at hz
      omega
  have hs14 : stem14 u (A++[9,9])=Z++[7] := by
    unfold stem14
    rw [hs13,four_three_odd (u+4) b E hb hE]
    simp only [Z,List.append_assoc,List.cons_append,List.nil_append]
  refine ⟨Recharge.leftPrefix (u+5) Z 7,?_,Recharge.leftPrefix_bounded _ _ _⟩
  rw [finalStem,hs14,seven_even (u+5) Z hZ]

/-- The actual prefix remaining after phase14 ends15 throughout the
uniform three-symbol guard family. Its preceding finite word is bounded. -/
theorem source_final_terminal (u x : Nat) (A : List Nat)
    (hA : ∀ z ∈ A,z≤18) (hx0 : 10≤x) (hx1 : x≤18) :
    ∃ Q : List Nat,finalStem u (A++[x,9,9])=Q++[15] ∧ ∀ z ∈ Q,z≤18 := by
  have hAx : ∀ z ∈ A++[x],z≤18 := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hA z hz
    · simp only [List.mem_singleton] at hz
      omega
  have ha := low_le u A hA
  have he : lowCarry u (A++[x])=1 := by
    simp only [lowCarry,norm_append,norm_cons,norm_nil]
    change (x+lowCarry u A)/10=1
    omega
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using
    neutral_final_terminal u (A++[x]) hAx he

/-- The final actual outside prefix supplies low exit one at the next
phase, independently of the rest of the earlier finite word. -/
theorem source_final_exit (u v x : Nat) (A : List Nat)
    (hA : ∀ z ∈ A,z≤18) (hx0 : 10≤x) (hx1 : x≤18) :
    lowCarry v (finalStem u (A++[x,9,9]))=1 := by
  obtain ⟨Q,hQ,hB⟩ := source_final_terminal u x A hA hx0 hx1
  have hc := low_le v Q hB
  rw [hQ]
  simp only [lowCarry,norm_append,norm_cons,norm_nil]
  change (15+lowCarry v Q)/10=1
  omega

/-- This literal source frame has not yet been restored: terminal15
cannot be the terminal14 of a word ending14,14. This says nothing about
a different later cut, cap reframe, or all-time return mechanism. -/
theorem source_no_fourteen_suffix (u x : Nat) (A : List Nat)
    (hA : ∀ z ∈ A,z≤18) (hx0 : 10≤x) (hx1 : x≤18) :
    ∀ Q : List Nat,finalStem u (A++[x,9,9])≠Q++[14,14] := by
  obtain ⟨R,hR,_⟩ := source_final_terminal u x A hA hx0 hx1
  intro Q hQ
  rw [hR] at hQ
  have h := congrArg (fun L : List Nat => L.reverse.headD 0) hQ
  simpa [List.reverse_append,List.reverse_cons] using h

#print axioms source_final_terminal
#print axioms source_final_exit
#print axioms source_no_fourteen_suffix

end V3LateRefill.SuffixSupply
