import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyNineSeventyFiveCollar

/-! The SAME phase63 prefix8 and the complete Returning collar share
one future predecessor restriction, independently of the phase61 head.
All original61--75 maps are retained through their existing records.
The nine correlated rows preserve the actual reflected tail outlets.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixtyFiveTwelveForced
open PhaseSixtyNineSeventyFiveCollar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixtyThreeEightFutureRows



private theorem first66_six_rows
    (a v g q b : Nat) (ha : a≤18) (hv : v≤1)
    (hg : g≤18) (hq : q≤1)
    (hA : (a+v)/10=1)
    (hG : g=(a+1)%10+(a+v)%10)
    (hB : g%10+5+(g+q)/10=b)
    (hb : b=6 ∨ b=8 ∨ b=9) :
    (a=10 ∧ v=0 ∧ b=6) ∨
    (a=11 ∧ v=0 ∧ b=8) ∨
    (a=11 ∧ v=1 ∧ b=9) ∨
    (a=14 ∧ v=1 ∧ b=6) ∨
    (a=15 ∧ v=1 ∧ b=8) ∨
    (a=16 ∧ v=0 ∧ b=9) := by
  have ha9 : 9≤a := by omega
  by_cases hNine : a=9
  · have hv1 : v=1 := by omega
    subst a
    subst v
    simp only [Nat.reduceAdd,Nat.reduceMod] at hG
    have hg0 : g=0 := by omega
    rw [hg0] at hB
    have hDiv : (0+q)/10=0 := by omega
    rw [hDiv] at hB
    simp only [Nat.reduceAdd,Nat.reduceMod] at hB
    omega
  · have ha10 : 10≤a := by omega
    have hm1 : (a+1)%10=a+1-10 := by omega
    have hm2 : (a+v)%10=a+v-10 := by omega
    rw [hm1,hm2] at hG
    by_cases hl : g<10
    · rw [Nat.mod_eq_of_lt hl] at hB
      have hg4 : g≤4 := by omega
      have hDiv : (g+q)/10=0 := by omega
      rw [hDiv] at hB
      rcases hb with hSix|hEight|hNine
      · exact Or.inl ⟨by omega,by omega,hSix⟩
      · exact Or.inr (Or.inl ⟨by omega,by omega,hEight⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,hNine⟩))
    · have hMod : g%10=g-10 := by omega
      have hDiv : (g+q)/10=1 := by omega
      rw [hMod,hDiv] at hB
      rcases hb with hSix|hEight|hNine
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,hSix⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,hEight⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,by omega,hNine⟩))))

private theorem first64_two_linear_relations
    (r u g q a : Nat) (hr : r≤16) (hu : u≤1) (hq : q≤1)
    (hR : (r+u)/10=1)
    (hG : g=r%10+(r+u)%10)
    (hA : (g+1)%10+8+(g+q)/10=a)
    (ha : 10≤a) :
    10≤r ∧ (a+11=2*r+u ∨ a+20=2*r+u) := by
  have hr9 : 9≤r := by omega
  by_cases hNine : r=9
  · have hu1 : u=1 := by omega
    subst r
    subst u
    simp only [Nat.reduceAdd,Nat.reduceMod] at hG
    have hg9 : g=9 := by omega
    rw [hg9] at hA
    simp only [Nat.reduceAdd,Nat.reduceMod] at hA
    have hDiv : (9+q)/10≤1 := by omega
    omega
  · have hr10 : 10≤r := by omega
    have hm1 : r%10=r-10 := by omega
    have hm2 : (r+u)%10=r+u-10 := by omega
    rw [hm1,hm2] at hG
    have hg13 : g≤13 := by omega
    by_cases hl : g≤8
    · have hMod : (g+1)%10=g+1 := Nat.mod_eq_of_lt (by omega)
      have hDiv : (g+q)/10=0 := by omega
      rw [hMod,hDiv] at hA
      exact ⟨hr10,Or.inl (by omega)⟩
    · by_cases hNine : g=9
      · have hA9 : 8+(9+q)/10=a := by
          simpa only [hNine,Nat.reduceAdd,Nat.reduceMod] using hA
        have hDiv : (9+q)/10≤1 := by omega
        omega
      · have hMod : (g+1)%10=g+1-10 := by omega
        have hDiv : (g+q)/10=1 := by omega
        rw [hMod,hDiv] at hA
        exact ⟨hr10,Or.inr (by omega)⟩


structure SixtyThreeEightFutureData
    (Q : Nat → List Nat) (R A B : List Nat) : Prop where
  returning : ReturningLeftCap 0 Q
  frames61_64 : SixtyOneSixtyFourReturningData Q
  later65_69 : SixtyFiveTwelveSixtyNineData Q A B
  following65_75 : SixtySevenFutureTailData Q A B
  word63 : Q 63=8::R
  word64 : Q 64=18::aligned R 0 1
  canonical63 : R=(Q 63).tail
  bounded63_tail : bounded R
  bounded63_image : bounded (aligned R 0 1)
  nonempty63_tail : R≠[]
  reverse63_tail : exitCarry R.reverse 1=1
  forward63_tail : exitCarry R 0=1
  state63_tail : Terminal16State (R++[16,16]) 6
  residual64 : paddedScan (aligned R 0 1) 1 1
    (8+exitCarry (aligned R 0 1).reverse 1) 4=A++[10]
  rows63_65_67 :
    (R.headD 0=10 ∧ exitCarry R.tail.reverse 1=1 ∧
      A.headD 0=10 ∧ exitCarry A.tail.reverse 1=0 ∧ B.headD 0=6) ∨
    (R.headD 0=11 ∧ exitCarry R.tail.reverse 1=0 ∧
      A.headD 0=11 ∧ exitCarry A.tail.reverse 1=0 ∧ B.headD 0=8) ∨
    (R.headD 0=11 ∧ exitCarry R.tail.reverse 1=0 ∧
      A.headD 0=11 ∧ exitCarry A.tail.reverse 1=1 ∧ B.headD 0=9) ∨
    (R.headD 0=12 ∧ exitCarry R.tail.reverse 1=1 ∧
      A.headD 0=14 ∧ exitCarry A.tail.reverse 1=1 ∧ B.headD 0=6) ∨
    (R.headD 0=13 ∧ exitCarry R.tail.reverse 1=0 ∧
      A.headD 0=15 ∧ exitCarry A.tail.reverse 1=1 ∧ B.headD 0=8) ∨
    (R.headD 0=13 ∧ exitCarry R.tail.reverse 1=1 ∧
      A.headD 0=16 ∧ exitCarry A.tail.reverse 1=0 ∧ B.headD 0=9) ∨
    (R.headD 0=15 ∧ exitCarry R.tail.reverse 1=0 ∧
      A.headD 0=10 ∧ exitCarry A.tail.reverse 1=0 ∧ B.headD 0=6) ∨
    (R.headD 0=15 ∧ exitCarry R.tail.reverse 1=1 ∧
      A.headD 0=11 ∧ exitCarry A.tail.reverse 1=0 ∧ B.headD 0=8) ∨
    (R.headD 0=15 ∧ exitCarry R.tail.reverse 1=1 ∧
      A.headD 0=11 ∧ exitCarry A.tail.reverse 1=1 ∧ B.headD 0=9)


theorem phase63_eight_existing_future_rows
    (Q : Nat → List Nat) (R A B : List Nat)
    (hLater : SixtyFiveTwelveSixtyNineData Q A B)
    (h63 : Q 63=8::R) :
    SixtyThreeEightFutureData Q R A B := by
  have hFrames := phase61_phase64_returning_trace Q hLater.returning
  have hFuture := phase65_phase75_tail_restriction Q A B hLater
  have hR : bounded R := fun x hx => hFrames.bounded63 x
    (by rw [h63]; exact List.mem_cons_of_mem 8 hx)
  let c := exitCarry R.reverse 1
  have hc : c≤1 := exit_bound R.reverse 1 (by decide)
    (fun x hx => hR x (List.mem_reverse.mp hx))
  let I := aligned R 0 1
  have h64Raw : Q 64=(17+c)::I := by
    have hh := hFrames.full63
    rw [h63,aligned_cons] at hh
    have hMod : (8+c)%10=8+c := Nat.mod_eq_of_lt (by omega)
    have hCoeff : (8+1)%10+(8+c)%10=17+c := by
      rw [hMod]
      simp only [Nat.reduceAdd,Nat.reduceMod]
      omega
    change Q 64=((8+1)%10+(8+c)%10)::I at hh
    rw [hCoeff] at hh
    exact hh
  have hI : bounded I := fun x hx => hFrames.bounded64 x
    (by rw [h64Raw]; exact List.mem_cons_of_mem (17+c) hx)
  let j := exitCarry I.reverse 1
  have hj : j≤1 := exit_bound I.reverse 1 (by decide)
    (fun x hx => hI x (List.mem_reverse.mp hx))
  have h64Reverse : exitCarry (Q 64).reverse 1=1 := by
    rw [h64Raw,List.reverse_cons,exit_append]
    change (17+c+j)/10=1
    omega
  have hc1 : c=1 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hLater.full64
    rw [h64Reverse,h64Raw,padded_scan_cons] at hh
    have hMod : (17+c)%10=7+c := by omega
    simp only [hLater.word65,List.cons_append,List.headD_cons,
      Nat.add_zero,Nat.reduceAdd,hMod] at hh
    omega
  have h64 : Q 64=18::I := by
    simpa only [hc1,Nat.reduceAdd] using h64Raw
  have hForward : exitCarry R 0=1 := by
    simpa only [h63,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hFrames.forward63
  have hRne : R≠[] := by
    intro hn
    simp only [hn,exitCarry] at hForward <;> omega
  have hEmbed := padded_terminal16_state (Q 62) (Q 63++[16])
    1 0 (1+exitCarry (Q 62).reverse 0) 8 2 hFrames.bounded62
    (by decide) (by decide) (by decide) (by omega) hFrames.full62.symm
  have hState63 : Terminal16State (8::(R++[16,16])) 2 := by
    simpa only [h63,Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append]
      using hEmbed
  have hStateR : Terminal16State (R++[16,16]) 6 :=
    terminal16_normal_step (R++[16,16]) 2 8 hState63 (by decide) (by decide)
  have hResidual64 : paddedScan I 1 1 (8+j) 4=A++[10] := by
    have hh := hLater.full64
    rw [h64Reverse,h64,padded_scan_cons,hLater.word65,List.cons_append] at hh
    have hMod : (18+j)%10=8+j := by omega
    change 12::paddedScan I 1 1 ((18+j)%10) 4=12::(A++[10]) at hh
    have ht := (List.cons.inj hh).2
    simpa only [hMod] using ht
  obtain ⟨r,X,hRWord⟩ := List.exists_cons_of_ne_nil hRne
  have hr16 : r≤16 := by
    have hh := (terminal16_head_bounds (R++[16,16]) 6 hStateR).2
    simpa only [hRWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have hX : bounded X := fun x hx => hR x
    (by rw [hRWord]; exact List.mem_cons_of_mem r hx)
  let u := exitCarry X.reverse 1
  have hu : u≤1 := exit_bound X.reverse 1 (by decide)
    (fun x hx => hX x (List.mem_reverse.mp hx))
  have hRq : (r+u)/10=1 := by
    have hReverse : exitCarry R.reverse 1=1 := hc1
    simpa only [hRWord,List.reverse_cons,exit_append,exitCarry,u] using hReverse
  let gR := r%10+(r+u)%10
  let IR := aligned X (r/10) 1
  have hIRWord : I=gR::IR := by
    simp only [I,hRWord,aligned_cons,Nat.add_zero,gR,IR,u]
  have hIR : bounded IR := fun x hx => hI x
    (by rw [hIRWord]; exact List.mem_cons_of_mem gR hx)
  let qR := exitCarry IR.reverse 1
  have hqR : qR≤1 := exit_bound IR.reverse 1 (by decide)
    (fun x hx => hIR x (List.mem_reverse.mp hx))
  obtain ⟨a,Y,hAWord⟩ := List.exists_cons_of_ne_nil hLater.nonempty65_tail
  have ha18 : a≤18 := hLater.bounded65_tail a
    (by rw [hAWord]; exact List.mem_cons_self)
  have hY : bounded Y := fun x hx => hLater.bounded65_tail x
    (by rw [hAWord]; exact List.mem_cons_of_mem a hx)
  let v := exitCarry Y.reverse 1
  have hv : v≤1 := exit_bound Y.reverse 1 (by decide)
    (fun x hx => hY x (List.mem_reverse.mp hx))
  have hAq : (a+v)/10=1 := by
    simpa only [hAWord,List.reverse_cons,exit_append,exitCarry,v] using hLater.reverse65_tail
  have hHead64 : (gR+1)%10+8+(gR+qR)/10=a := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hResidual64
    change (paddedScan I 1 1 (8+exitCarry I.reverse 1) 4).headD 0=
      (A++[10]).headD 0 at hh
    rw [hIRWord,padded_scan_cons] at hh
    simpa only [hAWord,List.cons_append,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,qR,Nat.add_assoc] using hh
  let gA := (a+1)%10+(a+v)%10
  let IA := aligned Y ((a+1)/10) 1
  have hIAWord : aligned A 1 1=gA::IA := by
    simp only [hAWord,aligned_cons,gA,IA,v]
  have hgA : gA≤18 := hLater.bounded65_image gA
    (by rw [hIAWord]; exact List.mem_cons_self)
  have hIA : bounded IA := fun x hx => hLater.bounded65_image x
    (by rw [hIAWord]; exact List.mem_cons_of_mem gA hx)
  let qA := exitCarry IA.reverse 0
  have hqA : qA≤1 := exit_bound IA.reverse 0 (by decide)
    (fun x hx => hIA x (List.mem_reverse.mp hx))
  obtain ⟨b,Z,hBWord⟩ := List.exists_cons_of_ne_nil hLater.nonempty67_tail
  have hb : b=6 ∨ b=8 ∨ b=9 := by
    rcases hFuture.tail67_rows with hSix|hEight|hNine
    · exact Or.inl (by simpa only [hBWord,List.headD_cons] using hSix)
    · exact Or.inr (Or.inl (by simpa only [hBWord,List.headD_cons] using hEight.1))
    · exact Or.inr (Or.inr (by simpa only [hBWord,List.headD_cons] using hNine.1))
  have hHead66 : gA%10+5+(gA+qA)/10=b := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hLater.residual66
    rw [hIAWord,padded_scan_cons] at hh
    simpa only [hBWord,List.cons_append,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,qA,Nat.add_zero,Nat.add_assoc] using hh
  have hARows := first66_six_rows a v gA qA b ha18 hv hgA hqA hAq rfl hHead66 hb
  have ha10 : 10≤a := by
    rcases hARows with h1|h2|h3|h4|h5|h6 <;> omega
  have hLinear := first64_two_linear_relations r u gR qR a
    hr16 hu hqR hRq rfl hHead64 ha10
  refine
    { returning := hLater.returning
      frames61_64 := hFrames
      later65_69 := hLater
      following65_75 := hFuture
      word63 := h63
      word64 := h64
      canonical63 := by simp only [h63,List.tail_cons]
      bounded63_tail := hR
      bounded63_image := hI
      nonempty63_tail := hRne
      reverse63_tail := hc1
      forward63_tail := hForward
      state63_tail := hStateR
      residual64 := hResidual64
      rows63_65_67 := ?_ }
  simp only [hRWord,hAWord,hBWord,List.headD_cons,List.tail_cons]
  change
    (r=10 ∧ u=1 ∧ a=10 ∧ v=0 ∧ b=6) ∨
    (r=11 ∧ u=0 ∧ a=11 ∧ v=0 ∧ b=8) ∨
    (r=11 ∧ u=0 ∧ a=11 ∧ v=1 ∧ b=9) ∨
    (r=12 ∧ u=1 ∧ a=14 ∧ v=1 ∧ b=6) ∨
    (r=13 ∧ u=0 ∧ a=15 ∧ v=1 ∧ b=8) ∨
    (r=13 ∧ u=1 ∧ a=16 ∧ v=0 ∧ b=9) ∨
    (r=15 ∧ u=0 ∧ a=10 ∧ v=0 ∧ b=6) ∨
    (r=15 ∧ u=1 ∧ a=11 ∧ v=0 ∧ b=8) ∨
    (r=15 ∧ u=1 ∧ a=11 ∧ v=1 ∧ b=9)


  rcases hLinear.2 with hLow|hHigh
  · rcases hARows with h1|h2|h3|h4|h5|h6
    · exact Or.inl ⟨by omega,by omega,h1.1,h1.2.1,h1.2.2⟩
    · exact Or.inr (Or.inl ⟨by omega,by omega,h2.1,h2.2.1,h2.2.2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,h3.1,h3.2.1,h3.2.2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,h4.1,h4.2.1,h4.2.2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,h5.1,h5.2.1,h5.2.2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,h6.1,h6.2.1,h6.2.2⟩)))))
  · rcases hARows with h1|h2|h3|h4|h5|h6
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,h1.1,h1.2.1,h1.2.2⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,h2.1,h2.2.1,h2.2.2⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega,by omega,h3.1,h3.2.1,h3.2.2⟩))))))))
    · omega
    · omega
    · omega

theorem phase63_eight_future_rows
    (Q : Nat → List Nat) (R : List Nat)
    (hReturn : ReturningLeftCap 0 Q) (h63 : Q 63=8::R) :
    ∃ A B, SixtyThreeEightFutureData Q R A B := by
  obtain ⟨A,B,hLater⟩ := phase64_phase68_forced_twelve Q hReturn
  exact ⟨A,B,phase63_eight_existing_future_rows Q R A B hLater h63⟩

#print axioms phase63_eight_existing_future_rows
#print axioms phase63_eight_future_rows

end PhaseSixtyThreeEightFutureRows
end UniformCapLeftTailDynamics
