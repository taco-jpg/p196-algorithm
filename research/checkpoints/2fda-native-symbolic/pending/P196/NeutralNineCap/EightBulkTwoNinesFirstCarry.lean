import P196.NeutralNineCap.EightBulkTwoNinesEntry

/-! The fixed two-nine entry has an additional correlated opening carry.
The actual prefix before7 at phase1 has exit0; the actual prefix before10
at phase3 has exit1. Every later condition is reused from the original
returned family, including the first moving crop. -/
namespace NeutralNineCap.EightBulkTwoNinesFirstCarry
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingTwoNinesFirstPhaseThree" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTwoNinesEntry
    `NeutralNineCap.EightBulkTwoNinesEntry.phase_three_prefix_options))

private theorem first_image (b c : Nat) (hb : b≤18) (hc : c≤1) :
    evenTail [b,0,7,9,9,5,5,1,4] c 1 0=
      [(b+c)/10+b%10,7,16,18,14,10,6,5,5] := by
  have hq : (b+c)/10≤1 := by omega
  have hd : ((b+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : ((b+c)/10)%10=(b+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem second_image (s c : Nat) (hs : s≤10) (hc : c≤1) :
    oddTail [s,7,16,18,14,10,6,5] c 5=
      [(s+c)%10+s%10,15+(s+c)/10,13,18,10,1,13,10,10] := by
  have hq : (s+c)/10≤1 := by omega
  have hd : (7+(s+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (7+(s+c)/10)%10=7+(s+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm] <;> omega

private theorem third_image (z f c : Nat)
    (hz : z≤18) (hf : f≤1) (hc : c≤1) :
    evenTail [z,15+f,13,18,10,1,13,10] c 1 0=
      [5+f+(z+c)/10+(z+1)%10,10+f,13,10,2,5,5,2] := by
  have hq : (z+c)/10≤1 := by omega
  have hd : (15+f+(z+c)/10)/10=1 := by omega
  have hm : (15+f+(z+c)/10)%10=5+f+(z+c)/10 := by omega
  have hdr : (15+f+1)/10=1 := by omega
  have hmr : (15+f+1)%10=6+f := by omega
  simp [evenTail,digits,exitCarry,hd,hm,hdr,hmr] <;> omega

private theorem first_carry_zero
    (s f z d c1 c2 c3 : Nat)
    (hs : s≤10) (hc1 : c1≤1) (hc2 : c2≤1) (hc3 : c3≤1)
    (hf : f=(s+c1)/10)
    (hz : z=(s+c1)%10+s%10)
    (hd : d=5+f+(z+c2)/10+(z+1)%10)
    (hcarry : (d+c3)/10=1) : f=0 := by
  have hfb : f≤1 := by omega
  by_cases hf0 : f=0
  · exact hf0
  · have hf1 : f=1 := by omega
    have hs9 : s=9 ∨ s=10 := by omega
    rcases hs9 with hs9|hs10
    · have hc11 : c1=1 := by omega
      have hz9 : z=9 := by
        simpa only [hs9,hc11,Nat.reduceAdd,Nat.reduceMod] using hz
      have hq : (z+c2)/10≤1 := by omega
      have hzm : (z+1)%10=0 := by simp only [hz9,Nat.reduceAdd,Nat.reduceMod]
      omega
    · have hm : (10+c1)%10=c1 := by omega
      have hzc : z=c1 := by
        simpa only [hs10,hm,Nat.reduceMod,Nat.add_zero] using hz
      have hzb : z≤1 := by omega
      have hq : (z+c2)/10=0 := Nat.div_eq_of_lt (by omega)
      have hzm : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
      omega

/-- A returned root ending0,7,9,9,5,5,1,4 has these two actual opening
prefixes. The same source family supplies every reused later edge. -/
theorem returning_full_zero_seven_first_carry
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat)
    (hroot : word 0++R 0=P0++[0,7,9,9,5,5,1,4]) :
    ∃ P1 P3,
      word 1++R 1=P1++[7,16,18,14,10,6,5] ∧ exitCarry P1 0=0 ∧
      word 3++R 3=P3++[10,13,10,2,5,5] ∧ exitCarry P3 0=1 := by
  have hs : word 0++R 0=(P0++[0])++[7,9,9,5,5,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  obtain ⟨_hz,P3old,P5,P6,hP3old,hcP3,hP5,hcP5,hP6,hcP6⟩ :=
    EightBulkTwoNinesFiveFive.returning_full_two_nines_corridor
      k R hk h (P0++[0]) 7 hs
  have hne : P0≠[] := by
    intro hn
    have hbulk : (word 0).length=8 := by rfl
    have hl := congrArg List.length hroot
    simp only [hn,List.nil_append,List.length_append,hbulk,
      List.length_cons,List.length_nil] at hl
    have hlen : (R 0).length=0 := by omega
    have hRn : R 0=[] := List.length_eq_zero_iff.mp hlen
    have hh := hroot
    simp only [hn,hRn,List.append_nil,List.nil_append] at hh
    have hx := congrArg (fun A : List Nat => A.getD 1 0) hh
    change 16=7 at hx
    omega
  rcases List.eq_nil_or_concat P0 with hn|⟨P,b,hP0⟩
  · exact False.elim (hne hn)
  · rw [List.concat_eq_append] at hP0
    let X : Nat → List Nat := fun t => word t++R t
    let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
    have hW : OpeningWindows X C (fun _ => 9) :=
      existingSevenTailOpeningWindows k R hk h
    have h0 : X 0=P++[b,0,7,9,9,5,5,1,4] := by
      simpa only [hP0,List.append_assoc,List.singleton_append] using hroot
    have hb : b≤18 := hW.source_bounded 0 (by decide) b (by rw [h0]; simp)
    let c0 := exitCarry P (C 0)
    have hc0 : c0≤1 :=
      existingTwoNinesEntryPrefixBound X C _ hW 0 (by decide) P _ h0
    let s := (b+c0)/10+b%10
    have hs10 : s≤10 := by
      have hq : (b+c0)/10≤1 := by omega
      have hm : b%10<10 := Nat.mod_lt _ (by decide)
      dsimp only [s]
      omega
    obtain ⟨Q1,hw0⟩ := even_window_split P [0,7,9,9,5,5,1,4] b (C 0) 1 0 9
    have h1 : X 1=Q1++[s,7,16,18,14,10,6,5] := by
      have he := hw0.symm.trans (by simpa only [h0,Nat.zero_add] using hW.window0)
      change Q1++evenTail [b,0,7,9,9,5,5,1,4] c0 1 0=X 1++[5] at he
      rw [first_image b c0 hb hc0] at he
      have hh : (Q1++[s,7,16,18,14,10,6,5])++[5]=X 1++[5] := by
        simpa only [s,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    let c1 := exitCarry Q1 (C 1)
    have hc1 : c1≤1 :=
      existingTwoNinesEntryPrefixBound X C _ hW 1 (by decide) Q1 _ h1
    let f := (s+c1)/10
    let z := (s+c1)%10+s%10
    have hfb : f≤1 := by dsimp only [f]; omega
    obtain ⟨Q2,hw1⟩ := odd_window_split Q1 [s,7,16,18,14,10,6,5] (C 1) 5
    have h2 : X 2=Q2++[z,15+f,13,18,10,1,13,10] := by
      have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
      change Q2++oddTail [s,7,16,18,14,10,6,5] c1 5=X 2++[10] at he
      rw [second_image s c1 hs10 hc1] at he
      have hh : (Q2++[z,15+f,13,18,10,1,13,10])++[10]=X 2++[10] := by
        simpa only [z,f,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hz18 : z≤18 := hW.source_bounded 2 (by decide) z (by rw [h2]; simp)
    let c2 := exitCarry Q2 (C 2)
    have hc2 : c2≤1 :=
      existingTwoNinesEntryPrefixBound X C _ hW 2 (by decide) Q2 _ h2
    let d := 5+f+(z+c2)/10+(z+1)%10
    obtain ⟨Q3,hw2⟩ := even_window_split Q2 [15+f,13,18,10,1,13,10] z (C 2) 1 0 9
    have h3 : X 3=Q3++[d,10+f,13,10,2,5,5] := by
      have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
      change Q3++evenTail [z,15+f,13,18,10,1,13,10] c2 1 0=X 3++[2] at he
      rw [third_image z f c2 hz18 hfb hc2] at he
      have hh : (Q3++[d,10+f,13,10,2,5,5])++[2]=X 3++[2] := by
        simpa only [d,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hprefix : P3old=(Q3++[d])++[10+f] := by
      have hh : P3old++[13,10,2,5,5]=((Q3++[d])++[10+f])++[13,10,2,5,5] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using
          hP3old.symm.trans h3
      exact List.append_cancel_right hh
    have h3T : word 3++R 3=(Q3++[d])++[10+f,13,10,2,5,5] := by
      simpa only [List.append_assoc,List.singleton_append] using h3
    have hcWhole : exitCarry ((Q3++[d])++[10+f]) 0=1 := by
      simpa only [hprefix] using hcP3
    have hT := existingTwoNinesFirstPhaseThree k R hk h
      (Q3++[d]) P5 P6 (10+f) h3T hcWhole hP5 hcP5 hP6 hcP6
    have hcBefore : exitCarry (Q3++[d]) 0=1 := by
      rcases hT with h10|h11|h15|h16
      · exact h10.2
      · exact h11.2
      · omega
      · omega
    let c3 := exitCarry Q3 (C 3)
    have hc3 : c3≤1 :=
      existingTwoNinesEntryPrefixBound X C _ hW 3 (by decide) Q3 _ h3
    have hcarry := hcBefore
    rw [exit_append] at hcarry
    change (d+c3)/10=1 at hcarry
    have hf0 := first_carry_zero s f z d c1 c2 c3
      hs10 hc1 hc2 hc3 rfl rfl rfl hcarry
    have hs1 : word 1++R 1=(Q1++[s])++[7,16,18,14,10,6,5] := by
      simpa only [List.append_assoc,List.singleton_append] using h1
    have hq1 : exitCarry (Q1++[s]) 0=0 := by
      rw [exit_append]
      change (s+c1)/10=0
      exact hf0
    have hs3 : word 3++R 3=(Q3++[d])++[10,13,10,2,5,5] := by
      simpa only [hf0,Nat.add_zero,List.append_assoc,List.singleton_append] using h3
    exact ⟨Q1++[s],Q3++[d],hs1,hq1,hs3,hcBefore⟩

/-- The earlier Entry theorem supplies the fixed0,7 suffix inside the
complete root prefix, without any assumption on free-cap width. -/
theorem returning_full_two_nines_first_carry
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (hroot : word 0++R 0=P0++[9,9,5,5,1,4]) :
    ∃ P1 P3,
      word 1++R 1=P1++[7,16,18,14,10,6,5] ∧ exitCarry P1 0=0 ∧
      word 3++R 3=P3++[10,13,10,2,5,5] ∧ exitCarry P3 0=1 := by
  obtain ⟨P,hP⟩ :=
    EightBulkTwoNinesEntry.returning_full_two_nines_preceded_by_zero_seven
      k R hk h P0 hroot
  apply returning_full_zero_seven_first_carry k R hk h P
  simpa only [hP,List.append_assoc,List.cons_append,List.nil_append] using hroot

theorem returning_cap_two_nines_first_carry
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (hroot : R 0=P0++[9,9,5,5,1,4]) :
    ∃ P1 P3,
      word 1++R 1=P1++[7,16,18,14,10,6,5] ∧ exitCarry P1 0=0 ∧
      word 3++R 3=P3++[10,13,10,2,5,5] ∧ exitCarry P3 0=1 := by
  apply returning_full_two_nines_first_carry k R hk h (word 0++P0)
  simp only [hroot,List.append_assoc]

#print axioms returning_full_zero_seven_first_carry
#print axioms returning_full_two_nines_first_carry
#print axioms returning_cap_two_nines_first_carry
end NeutralNineCap.EightBulkTwoNinesFirstCarry
