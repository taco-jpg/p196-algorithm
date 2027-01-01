import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoPrefix
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightPhysical
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFourteenEnds

/-! Pull terminal coefficients through the SAME phase30 and phase32 words.
Complete terminal equations exclude empty sources. All preceding carries
retain their original forward inlet; no new digit inverse is proved. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open OpeningThirdInternal PhaseThirtyTwoPrefix PhaseTwentyEightPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

/-- The full terminal16, rather than a head restriction, excludes A=[].
The final paired carry is the actual preceding forward-inlet0 exit. -/
theorem phase32_sixteen_terminal_pullback
    (A U Z : List Nat) (hA : bounded A) (hU : bounded U)
    (hcA : exitCarry A 0=0)
    (hUword : U=N152CarrySeparation.NeutralRunInverse.aligned A 0 0)
    (hmap : phase32Prefix U=Z++[16]) :
    A≠[] ∧
      ((A.getLastD 0=4 ∧ exitCarry A.dropLast 0=0) ∨
       (A.getLastD 0=8 ∧ exitCarry A.dropLast 0=1)) := by
  have hAne : A≠[] := by
    intro hz
    have he := congrArg (fun L : List Nat => L.getLastD 0) hmap
    simp [hUword,hz,N152CarrySeparation.NeutralRunInverse.aligned,
      phase32Prefix,digits,exitCarry,List.getLastD_concat] at he
  have hUne : U≠[] := by
    intro hz
    cases ha : A with
    | nil => exact False.elim (hAne ha)
    | cons a T =>
      simp only [hUword,ha,aligned_cons,List.cons_ne_nil] at hz
  have hUl := phase14_last_bound U hU hUne
  have hUb := exit_bound U.dropLast 1 (by decide)
    (phase14_drop_bound U hU hUne)
  have hUq : exitCarry U 1=(U.getLastD 0+exitCarry U.dropLast 1)/10 := by
    have he := congrArg (fun L : List Nat => exitCarry L 1)
      (opening_split_last U hUne)
    simpa only [exit_append,exitCarry] using he
  have heU := phase14_shifted_last U 1 0 (8+exitCarry U 1)
    (3+exitCarry U.reverse 0) hUne
  change (phase32Prefix U).getLastD 0=
    8+exitCarry U 1+U.getLastD 0%10 at heU
  have hm := congrArg (fun L : List Nat => L.getLastD 0) hmap
  change (phase32Prefix U).getLastD 0=(Z++[16]).getLastD 0 at hm
  rw [heU,List.getLastD_concat,hUq] at hm
  have hUlast : U.getLastD 0=8 ∨ U.getLastD 0=17 :=
    phase30_digit_preimage (U.getLastD 0) (exitCarry U.dropLast 1) 8
      hUl hUb (by decide) (Or.inl (by omega))
  have hAb := exit_bound A.dropLast 0 (by decide)
    (phase14_drop_bound A hA hAne)
  have hAq : (A.getLastD 0+exitCarry A.dropLast 0)/10=0 := by
    have he := congrArg (fun L : List Nat => exitCarry L 0)
      (opening_split_last A hAne)
    have hq : exitCarry A 0=(A.getLastD 0+exitCarry A.dropLast 0)/10 := by
      simpa only [exit_append,exitCarry] using he
    exact hq.symm.trans hcA
  have hm0 : A.getLastD 0%10=A.getLastD 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hm1 : (A.getLastD 0+exitCarry A.dropLast 0)%10=
      A.getLastD 0+exitCarry A.dropLast 0 :=
    Nat.mod_eq_of_lt (by omega)
  have heA : U.getLastD 0=(A.getLastD 0+exitCarry A.dropLast 0)%10+
      A.getLastD 0%10 := by
    rw [hUword]
    simpa only [Nat.add_zero] using phase14_aligned_last A 0 0 hAne
  rw [hm1,hm0] at heA
  refine ⟨hAne,?_⟩
  rcases hUlast with h8|h17 <;> omega

abbrev PhaseTwentyNineTerminalState (a b z : Nat) : Prop :=
  (a=10 ∧ b=1 ∧ z=4) ∨
  (a=12 ∧ b=1 ∧ z=8) ∨
  (a=15 ∧ b=0 ∧ z=4) ∨
  (a=17 ∧ b=0 ∧ z=8)

/-- The consumed head6 is retained in the full image. Nonempty Z lets
its actual last coefficient be transported without dropping that head.
The source forward inlet is0, while the shifted image scan uses inlet1. -/
theorem phase30_four_eight_terminal_pullback
    (A D Z : List Nat) (hA : bounded A) (hD : bounded D)
    (hcA : exitCarry A 0=1)
    (hDword : D=N152CarrySeparation.NeutralRunInverse.aligned A 0 1)
    (hmap : phase30Prefix D=6::Z)
    (hZne : Z≠[]) (hZlast : Z.getLastD 0=4 ∨ Z.getLastD 0=8) :
    A≠[] ∧ PhaseTwentyNineTerminalState (A.getLastD 0)
      (exitCarry A.dropLast 0) (Z.getLastD 0) := by
  have hAne : A≠[] := by
    intro hz
    have he := congrArg (fun L : List Nat => L.headD 0) hmap
    simp [hDword,hz,N152CarrySeparation.NeutralRunInverse.aligned,
      phase30Prefix,digits,exitCarry] at he
  have hDne : D≠[] := by
    intro hz
    cases ha : A with
    | nil => exact False.elim (hAne ha)
    | cons a T =>
      simp only [hDword,ha,aligned_cons,List.cons_ne_nil] at hz
  have hDl := phase14_last_bound D hD hDne
  have hDb := exit_bound D.dropLast 1 (by decide)
    (phase14_drop_bound D hD hDne)
  have hDq : exitCarry D 1=(D.getLastD 0+exitCarry D.dropLast 1)/10 := by
    have he := congrArg (fun L : List Nat => exitCarry L 1)
      (opening_split_last D hDne)
    simpa only [exit_append,exitCarry] using he
  have heD := phase14_shifted_last D 1 0 (2+exitCarry D 1)
    (5+exitCarry D.reverse 0) hDne
  change (phase30Prefix D).getLastD 0=
    2+exitCarry D 1+D.getLastD 0%10 at heD
  have hright : (6::Z).getLastD 0=Z.getLastD 0 := by
    have hz := congrArg (fun L : List Nat => 6::L)
      (opening_split_last Z hZne)
    change 6::Z=(6::Z.dropLast)++[Z.getLastD 0] at hz
    rw [hz,List.getLastD_concat]
  have hm := congrArg (fun L : List Nat => L.getLastD 0) hmap
  change (phase30Prefix D).getLastD 0=(6::Z).getLastD 0 at hm
  rw [heD,hright,hDq] at hm
  have hAl := phase14_last_bound A hA hAne
  have hAb := exit_bound A.dropLast 0 (by decide)
    (phase14_drop_bound A hA hAne)
  have hAq : (A.getLastD 0+exitCarry A.dropLast 0)/10=1 := by
    have he := congrArg (fun L : List Nat => exitCarry L 0)
      (opening_split_last A hAne)
    have hq : exitCarry A 0=(A.getLastD 0+exitCarry A.dropLast 0)/10 := by
      simpa only [exit_append,exitCarry] using he
    exact hq.symm.trans hcA
  have heA : D.getLastD 0=(A.getLastD 0+exitCarry A.dropLast 0)%10+
      (A.getLastD 0+1)%10 := by
    rw [hDword]
    exact phase14_aligned_last A 0 1 hAne
  have ha10 : 10≤A.getLastD 0 := by
    have ha9 : 9≤A.getLastD 0 := by omega
    by_cases h9 : A.getLastD 0=9
    · have hb1 : exitCarry A.dropLast 0=1 := by omega
      have hzero : D.getLastD 0=0 := by
        simpa only [h9,hb1,Nat.reduceAdd,Nat.reduceMod] using heA
      have hm0 := hm
      simp only [hzero,Nat.zero_mod,Nat.zero_add] at hm0
      rcases hZlast with h4|h8 <;> omega
    · omega
  have hm0 : (A.getLastD 0+exitCarry A.dropLast 0)%10=
      A.getLastD 0+exitCarry A.dropLast 0-10 := by omega
  have hm1 : (A.getLastD 0+1)%10=A.getLastD 0-9 := by omega
  rw [hm0,hm1] at heA
  have hlin : D.getLastD 0+19=2*A.getLastD 0+exitCarry A.dropLast 0 := by
    omega
  refine ⟨hAne,?_⟩
  change (A.getLastD 0=10 ∧ exitCarry A.dropLast 0=1 ∧ Z.getLastD 0=4) ∨
    (A.getLastD 0=12 ∧ exitCarry A.dropLast 0=1 ∧ Z.getLastD 0=8) ∨
    (A.getLastD 0=15 ∧ exitCarry A.dropLast 0=0 ∧ Z.getLastD 0=4) ∨
    (A.getLastD 0=17 ∧ exitCarry A.dropLast 0=0 ∧ Z.getLastD 0=8)
  rcases hZlast with h4|h8
  · have hp : D.getLastD 0=2 ∨ D.getLastD 0=11 :=
      phase30_digit_preimage (D.getLastD 0) (exitCarry D.dropLast 1) 2
        hDl hDb (by decide) (Or.inl (by rw [h4] at hm; omega))
    rcases hp with h2|h11
    · exact Or.inl ⟨by omega,by omega,h4⟩
    · exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,h4⟩))
  · have hp : D.getLastD 0=6 ∨ D.getLastD 0=15 :=
      phase30_digit_preimage (D.getLastD 0) (exitCarry D.dropLast 1) 6
        hDl hDb (by decide) (Or.inl (by rw [h8] at hm; omega))
    rcases hp with h6|h15
    · exact Or.inr (Or.inl ⟨by omega,by omega,h8⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega,h8⟩))

#print axioms phase32_sixteen_terminal_pullback
#print axioms phase30_four_eight_terminal_pullback
end UniformCapLeftTailDynamics
