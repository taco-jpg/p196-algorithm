import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseSixteenPrefix
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFourteenEnds
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.DomainCertificate

/-! Continue the SAME physical phase15 tail through phases16--18.
The original last-cell domains fix its forward carry and the paired
last coefficient; no independent cap or freely chosen inlet is used. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open OpeningThirdInternal PhaseTwelvePrefix PhaseFourteenPrefix PhaseSixteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private theorem phase16_last_six (x b : Nat) (hx : x≤18) (hb : b≤1)
    (he : (x+b)/10+(x+1)%10=6) : x=5 ∨ x=14 := by
  by_cases h : x<10
  · by_cases h9 : x=9
    · rw [h9] at he
      have hq : (9+b)/10≤1 := by omega
      change (9+b)/10+0=6 at he
      omega
    · have hx8 : x≤8 := by omega
      have hq : (x+b)/10=0 := Nat.div_eq_of_lt (by omega)
      have hm : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
      rw [hq,hm] at he
      omega
  · have hq : (x+b)/10=1 := by omega
    have hm : (x+1)%10=x-9 := by omega
    rw [hq,hm] at he
    omega

private theorem phase16_source_last
    (B D : List Nat) (hB : bounded B) (hD : bounded D)
    (hDform : D=N152CarrySeparation.NeutralRunInverse.aligned B 1 1)
    (hcB : exitCarry B 1=1)
    (hlast : (phase16Prefix D).getLastD 0=10) :
    B≠[] ∧
      ((B.getLastD 0=12 ∧ exitCarry B.dropLast 1=0) ∨
       (B.getLastD 0=16 ∧ exitCarry B.dropLast 1=1)) := by
  have hDne : D≠[] := by
    intro hz
    simp [hz,phase16Prefix,digits,exitCarry] at hlast
  have hBne : B≠[] := by
    intro hz
    have hdnil : D=[] := by
      simpa [hz,N152CarrySeparation.NeutralRunInverse.aligned,digits] using hDform
    exact hDne hdnil
  have hDl := phase14_last_bound D hD hDne
  have hDb := exit_bound D.dropLast 0 (by decide)
    (phase14_drop_bound D hD hDne)
  have hDq : exitCarry D 0=(D.getLastD 0+exitCarry D.dropLast 0)/10 := by
    have he := congrArg (fun A : List Nat => exitCarry A 0)
      (opening_split_last D hDne)
    simpa only [exit_append,exitCarry] using he
  have heD := phase14_shifted_last D 0 1 (4+exitCarry D 0)
    (3+exitCarry D.reverse 1) hDne
  change (phase16Prefix D).getLastD 0=
    4+exitCarry D 0+(D.getLastD 0+1)%10 at heD
  have hsum : (D.getLastD 0+exitCarry D.dropLast 0)/10+
      (D.getLastD 0+1)%10=6 := by
    rw [← hDq]
    omega
  have hDlast := phase16_last_six (D.getLastD 0)
    (exitCarry D.dropLast 0) hDl hDb hsum
  have hBl := phase14_last_bound B hB hBne
  have hBb := exit_bound B.dropLast 1 (by decide)
    (phase14_drop_bound B hB hBne)
  have hBq : (B.getLastD 0+exitCarry B.dropLast 1)/10=1 := by
    have he := congrArg (fun A : List Nat => exitCarry A 1)
      (opening_split_last B hBne)
    have hq : exitCarry B 1=(B.getLastD 0+exitCarry B.dropLast 1)/10 := by
      simpa only [exit_append,exitCarry] using he
    exact hq.symm.trans hcB
  have heB := phase14_aligned_last B 1 1 hBne
  rw [← hDform] at heB
  refine ⟨hBne,?_⟩
  rcases hDlast with hd5|hd14
  · have hcell : (B.getLastD 0+1)%10+
        (B.getLastD 0+exitCarry B.dropLast 1)%10=5 := by omega
    obtain ⟨hx,hb⟩ := nonnine_cell_unique (B.getLastD 0) 12 1
      (exitCarry B.dropLast 1) 0 hBl (by decide) (by decide) hBb (by decide)
      (by simpa using hBq) (by simpa using hcell)
      (by rw [hcell]; decide)
    exact Or.inl ⟨hx,hb⟩
  · have hcell : (B.getLastD 0+1)%10+
        (B.getLastD 0+exitCarry B.dropLast 1)%10=14 := by omega
    obtain ⟨hx,hb⟩ := nonnine_cell_unique (B.getLastD 0) 16 1
      (exitCarry B.dropLast 1) 1 hBl (by decide) (by decide) hBb (by decide)
      (by simpa using hBq) (by simpa using hcell)
      (by rw [hcell]; decide)
    exact Or.inr ⟨hx,hb⟩

abbrev PhaseSixteenEighteenTrace (Q : Nat → List Nat) (B : List Nat) : Prop :=
  let D := N152CarrySeparation.NeutralRunInverse.aligned B 1 1
  let E := phase16Prefix D
  bounded B ∧ B≠[] ∧ Q 15=11::B ∧
    exitCarry B 1=1 ∧ exitCarry B.reverse 1=1 ∧
    bounded D ∧ Q 16=D++[14] ∧ Q 17=E ∧ bounded E ∧
    Q 18=N152CarrySeparation.NeutralRunInverse.aligned E 1 1 ∧
    exitCarry E 1=1 ∧ exitCarry E.reverse 1=0 ∧ E.getLastD 0=10 ∧
    exitCarry E.dropLast 1=1 ∧
    ((B.getLastD 0=12 ∧ exitCarry B.dropLast 1=0) ∨
     (B.getLastD 0=16 ∧ exitCarry B.dropLast 1=1))

theorem returning_phase15_ends_eighteen_trace
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (V : List Nat) (hends : PhaseFourteenEnds Q V) :
    ∃ B, PhaseSixteenEighteenTrace Q B := by
  rcases hends with ⟨_,_,_,_,hmap15,B,hrow15,hBr⟩
  have h15 := h 15 (by decide)
  have hB : bounded B := by
    intro x hx
    have hm : x∈Q 15 := by rw [hrow15]; simp [hx]
    exact h15.1 x (List.mem_append_left _ hm)
  let D := N152CarrySeparation.NeutralRunInverse.aligned B 1 1
  let E := phase16Prefix D
  have hraw16 : 3::(D++[13+exitCarry B 1])=3::Q 16 := by
    simpa only [hrow15,aligned_cons,hBr,exitCarry,Nat.reduceAdd,
      Nat.reduceMod,Nat.reduceDiv,List.cons_append] using hmap15
  have hrow16raw : Q 16=D++[13+exitCarry B 1] :=
    (List.cons.inj hraw16).2.symm
  have hd16 := UniformCapLeftTailDomains.returning_left_domain
    (0 : Fin 2) Q h (⟨16,by decide⟩ : Fin 228)
  have hD16 : UniformCapLeftTailDomains.admissibleLast 0 16=[14] := by
    decide +kernel
  change (Q 16).getLastD 0∈UniformCapLeftTailDomains.admissibleLast 0 16 at hd16
  rw [hD16] at hd16
  simp only [List.mem_singleton] at hd16
  change (Q 16).getLastD 0=14 at hd16
  have hlast16 : (Q 16).getLastD 0=13+exitCarry B 1 := by
    rw [hrow16raw,List.getLastD_concat]
  have hcB : exitCarry B 1=1 := by omega
  have hrow16 : Q 16=D++[14] := by
    simpa only [hcB,Nat.reduceAdd] using hrow16raw
  have h16 := h 16 (by decide)
  change Accept (leftFrame (tableFrame 16) 1 5 10)
    (Q 16++[14,14]) (Q 17++[10,10]) at h16
  rw [hrow16] at h16
  have h16cap : Accept (leftFrame (tableFrame 16) 1 5 10)
      (D++[14,14,14]) (Q 17++[10,10]) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h16
  have hDb : bounded D := by
    intro x hx
    exact h16cap.1 x (List.mem_append_left _ hx)
  have hrow17 : Q 17=E := phase16_fourteen_prefix D (Q 17) h16cap
  have h17 := h 17 (by decide)
  change Accept (leftFrame (tableFrame 17) 1 1 2)
    (Q 17++[10,10]) (Q 18++[2,2]) at h17
  rw [hrow17] at h17
  have hEb : bounded E := by
    intro x hx
    exact h17.1 x (List.mem_append_left _ hx)
  obtain ⟨hrow18,hcE,hrE⟩ := phase17_ten_prefix E (Q 18) h17
  have hd17 := UniformCapLeftTailDomains.returning_left_domain
    (0 : Fin 2) Q h (⟨17,by decide⟩ : Fin 228)
  have hD17 : UniformCapLeftTailDomains.admissibleLast 0 17=[10] := by
    decide +kernel
  change (Q 17).getLastD 0∈UniformCapLeftTailDomains.admissibleLast 0 17 at hd17
  rw [hD17] at hd17
  simp only [List.mem_singleton] at hd17
  have hElast : E.getLastD 0=10 := by rw [← hrow17]; exact hd17
  have hEne : E≠[] := by
    intro hz
    simp [hz] at hElast
  have hpre := phase16_source_last B D hB hDb rfl hcB hElast
  have heBound := exit_bound E.dropLast 1 (by decide)
    (phase14_drop_bound E hEb hEne)
  have hd18 := UniformCapLeftTailDomains.returning_left_domain
    (0 : Fin 2) Q h (⟨18,by decide⟩ : Fin 228)
  have hD18 : UniformCapLeftTailDomains.admissibleLast 0 18=[2] := by
    decide +kernel
  change (Q 18).getLastD 0∈UniformCapLeftTailDomains.admissibleLast 0 18 at hd18
  rw [hD18] at hd18
  simp only [List.mem_singleton] at hd18
  have hlast18 :
      (N152CarrySeparation.NeutralRunInverse.aligned E 1 1).getLastD 0=2 := by
    rw [← hrow18]
    exact hd18
  have heLast := phase14_aligned_last E 1 1 hEne
  have hcell : (E.getLastD 0+exitCarry E.dropLast 1)%10+
      (E.getLastD 0+1)%10=2 := heLast.symm.trans hlast18
  have hm : (10+exitCarry E.dropLast 1)%10=exitCarry E.dropLast 1 := by omega
  rw [hElast,hm] at hcell
  change exitCarry E.dropLast 1+1=2 at hcell
  have heOne : exitCarry E.dropLast 1=1 := by omega
  exact ⟨B,hB,hpre.1,hrow15,hcB,hBr,hDb,hrow16,hrow17,hEb,
    hrow18,hcE,hrE,hElast,heOne,hpre.2⟩

theorem returning_phase12_two_eighteen_trace
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (U : List Nat) (hrow12 : Q 12=U++[2]) :
    let V := phase12Prefix U
    PhaseFourteenEnds Q V ∧ ∃ B, PhaseSixteenEighteenTrace Q B := by
  have he := returning_phase12_two_phase15_ends Q h U hrow12
  rcases he with ⟨_,_,_,_,_,_,hends⟩
  exact ⟨hends,returning_phase15_ends_eighteen_trace Q h (phase12Prefix U) hends⟩

#print axioms returning_phase15_ends_eighteen_trace
#print axioms returning_phase12_two_eighteen_trace
end UniformCapLeftTailDynamics
