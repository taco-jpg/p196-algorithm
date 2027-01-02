import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyInterior
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyEightPhysical
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightPhysical
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFourteenEnds
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.DomainCertificate
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFourteenPenultimate
import Lean.PrivateName

/-! Pair the existing phase33/34 last-cell domains with the actual preceding
carry, then pull that pair through the same phase32 interior word. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting UniformCapLeftTailDomains
open OpeningThirdInternal PhaseThirtyInterior
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

macro "phase33_aligned_previous_inverse" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFourteenPenultimate
    `UniformCapLeftTailDynamics.PhaseFourteenPenultimate.aligned_previous_inverse))

abbrev PhaseThirtyThreeTerminalPair (a b : Nat) : Prop :=
  (a=12 ∧ b=0) ∨ (a=16 ∧ b=1)

abbrev PhaseThirtyOneInteriorEndState (c x e a b : Nat) : Prop :=
  (a=12 ∧ b=0 ∧
    ((x=2+10*c ∧ e=0) ∨ (x=6+10*c ∧ e=1))) ∨
  (a=16 ∧ b=1 ∧
    ((x=4+10*c ∧ e=0) ∨ (x=8+10*c ∧ e=1)))

/-- Both coordinates refer to the same nonempty source word. -/
theorem phase33_aligned_terminal_pair
    (A : List Nat) (hA : bounded A) (hne : A≠[])
    (ha : A.getLastD 0=12 ∨ A.getLastD 0=16)
    (hd : (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).getLastD 0=5 ∨
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).getLastD 0=14) :
    PhaseThirtyThreeTerminalPair (A.getLastD 0) (exitCarry A.dropLast 0) := by
  have hb := exit_bound A.dropLast 0 (by decide) (phase14_drop_bound A hA hne)
  have he := phase14_aligned_last A 0 1 hne
  rcases ha with h12|h16
  · have hm : (12+exitCarry A.dropLast 0)%10=2+exitCarry A.dropLast 0 := by omega
    rw [h12,hm] at he
    have hv : (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).getLastD 0=
        5+exitCarry A.dropLast 0 := by omega
    exact Or.inl ⟨h12,by rcases hd with h5|h14 <;> omega⟩
  · have hm : (16+exitCarry A.dropLast 0)%10=6+exitCarry A.dropLast 0 := by omega
    rw [h16,hm] at he
    have hv : (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).getLastD 0=
        13+exitCarry A.dropLast 0 := by omega
    exact Or.inr ⟨h16,by rcases hd with h5|h14 <;> omega⟩

/-- Reuse the accepted domains at33 and34; the carry is obtained from the
actual aligned row, not from an independently chosen scalar port. -/
theorem returning_phase33_terminal_pair
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtyThreeTerminalPair ((Q 33).getLastD 0)
        (exitCarry (Q 33).dropLast 0) := by
  have ht := returning_phase31_thirty_eight_trace Q h
  have ht' := ht
  rcases ht' with ⟨_,_,_,_,_,_,h33,hrow34,hc33,_⟩
  have hne : Q 33≠[] := by
    intro hz
    simp [hz,exitCarry] at hc33
  have hd33 := returning_left_domain (0 : Fin 2) Q h (33 : Fin 228)
  have hd34 := returning_left_domain (0 : Fin 2) Q h (34 : Fin 228)
  change (Q 33).getLastD 0∈admissibleLast 0 33 at hd33
  change (Q 34).getLastD 0∈admissibleLast 0 34 at hd34
  have hdom33 : admissibleLast 0 33=[12,16] := by decide
  have hdom34 : admissibleLast 0 34=[5,14] := by decide
  rw [hdom33] at hd33
  rw [hdom34] at hd34
  have ha : (Q 33).getLastD 0=12 ∨ (Q 33).getLastD 0=16 := by
    simpa only [List.mem_cons,List.mem_singleton,List.mem_nil_iff,or_false] using hd33
  have hd : (N152CarrySeparation.NeutralRunInverse.aligned (Q 33) 0 1).getLastD 0=5 ∨
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 33) 0 1).getLastD 0=14 := by
    rw [hrow34] at hd34
    simpa only [List.mem_cons,List.mem_singleton,List.mem_nil_iff,or_false] using hd34
  exact ⟨ht,phase33_aligned_terminal_pair (Q 33) h33 hne ha hd⟩

private theorem interior_last_preimage
    (y g c a : Nat) (hy : y≤18) (hg : g≤1) (hc : c≤1)
    (he : a=8-c+(y+g)/10+(y+c)%10) (ha : a=12 ∨ a=16) :
    (a=12 ∧ (y=4 ∨ y=13)) ∨ (a=16 ∧ (y=8 ∨ y=17)) := by
  rcases ha with rfl|rfl
  · refine Or.inl ⟨rfl,?_⟩
    by_cases h0 : c=0
    · rw [h0] at he
      exact phase30_digit_preimage y g 4 hy hg (by decide) (Or.inl (by omega))
    · have h1 : c=1 := by omega
      rw [h1] at he
      exact phase30_digit_preimage y g 4 hy hg (by decide) (Or.inr (by omega))
  · refine Or.inr ⟨rfl,?_⟩
    by_cases h0 : c=0
    · rw [h0] at he
      exact phase30_digit_preimage y g 8 hy hg (by decide) (Or.inl (by omega))
    · have h1 : c=1 := by omega
      rw [h1] at he
      exact phase30_digit_preimage y g 8 hy hg (by decide) (Or.inr (by omega))

/-- The terminal of the same X and its true preceding inlet0 carry stay
paired with the actual terminal and preceding carry of the phase33 word. -/
theorem phase32_interior_terminal_pullback
    (X Y A : List Nat) (c : Nat)
    (hX : bounded X) (hne : X≠[]) (hY : bounded Y) (hc : c≤1)
    (hcX : exitCarry X 0=c)
    (hYword : Y=N152CarrySeparation.NeutralRunInverse.aligned X 0 0)
    (hAword : A=phase32Interior Y c)
    (hpair : PhaseThirtyThreeTerminalPair (A.getLastD 0) (exitCarry A.dropLast 0)) :
    PhaseThirtyOneInteriorEndState c (X.getLastD 0) (exitCarry X.dropLast 0)
      (A.getLastD 0) (exitCarry A.dropLast 0) := by
  have hYne : Y≠[] := by
    intro hz
    have he := congrArg List.length hz
    have hx0 : X.length=0 := by
      simpa [hYword,N152CarrySeparation.NeutralRunInverse.aligned,digits_length] using he
    exact hne (List.length_eq_zero_iff.mp hx0)
  have hx := phase14_last_bound X hX hne
  have hb := exit_bound X.dropLast 0 (by decide) (phase14_drop_bound X hX hne)
  have hy := phase14_last_bound Y hY hYne
  have hg := exit_bound Y.dropLast 1 (by decide) (phase14_drop_bound Y hY hYne)
  have hXq : (X.getLastD 0+exitCarry X.dropLast 0)/10=c := by
    have he := congrArg (fun L : List Nat => exitCarry L 0) (opening_split_last X hne)
    have he' : exitCarry X 0=(X.getLastD 0+exitCarry X.dropLast 0)/10 := by
      simpa only [exit_append,exitCarry] using he
    exact he'.symm.trans hcX
  have hYq : exitCarry Y 1=(Y.getLastD 0+exitCarry Y.dropLast 1)/10 := by
    have he := congrArg (fun L : List Nat => exitCarry L 1) (opening_split_last Y hYne)
    simpa only [exit_append,exitCarry] using he
  have halign := phase14_aligned_last X 0 0 hne
  change (N152CarrySeparation.NeutralRunInverse.aligned X 0 0).getLastD 0=
    (X.getLastD 0+exitCarry X.dropLast 0)%10+X.getLastD 0%10 at halign
  rw [←hYword] at halign
  have hlast := phase14_shifted_last Y 1 c
    (8-c+exitCarry Y 1) (3+exitCarry Y.reverse c) hYne
  change (phase32Interior Y c).getLastD 0=
    8-c+exitCarry Y 1+(Y.getLastD 0+c)%10 at hlast
  rw [←hAword,hYq] at hlast
  have ha : A.getLastD 0=12 ∨ A.getLastD 0=16 := by
    rcases hpair with h12|h16
    · exact Or.inl h12.1
    · exact Or.inr h16.1
  have hpre := interior_last_preimage (Y.getLastD 0) (exitCarry Y.dropLast 1)
    c (A.getLastD 0) hy hg hc hlast ha
  have hc01 : c=0 ∨ c=1 := by omega
  rcases hpair with ⟨ha12,hb0⟩|⟨ha16,hb1⟩
  · have hys : Y.getLastD 0=4 ∨ Y.getLastD 0=13 := by
      rcases hpre with ⟨_,hs⟩|⟨ha16,_⟩
      · exact hs
      · omega
    have hv : (X.getLastD 0+exitCarry X.dropLast 0)%10+X.getLastD 0%10=4 ∨
        (X.getLastD 0+exitCarry X.dropLast 0)%10+X.getLastD 0%10=4+9 := by
      rcases hys with h4|h13
      · exact Or.inl (halign.symm.trans h4)
      · exact Or.inr (halign.symm.trans h13)
    have hi := phase33_aligned_previous_inverse (X.getLastD 0)
      (exitCarry X.dropLast 0) c 4 hx hb hc01 (Or.inl rfl) hXq hv
    refine Or.inl ⟨ha12,hb0,?_⟩
    simpa only [Nat.reduceDiv,Nat.reduceAdd] using hi
  · have hys : Y.getLastD 0=8 ∨ Y.getLastD 0=17 := by
      rcases hpre with ⟨ha12,_⟩|⟨_,hs⟩
      · omega
      · exact hs
    have hv : (X.getLastD 0+exitCarry X.dropLast 0)%10+X.getLastD 0%10=8 ∨
        (X.getLastD 0+exitCarry X.dropLast 0)%10+X.getLastD 0%10=8+9 := by
      rcases hys with h8|h17
      · exact Or.inl (halign.symm.trans h8)
      · exact Or.inr (halign.symm.trans h17)
    have hi := phase33_aligned_previous_inverse (X.getLastD 0)
      (exitCarry X.dropLast 0) c 8 hx hb hc01 (Or.inr rfl) hXq hv
    refine Or.inr ⟨ha16,hb1,?_⟩
    simpa only [Nat.reduceDiv,Nat.reduceAdd] using hi

#print axioms phase33_aligned_terminal_pair
#print axioms returning_phase33_terminal_pair
#print axioms phase32_interior_terminal_pullback
end UniformCapLeftTailDynamics
