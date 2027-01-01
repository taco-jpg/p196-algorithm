import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseSixteenPrefix

/-! Pull the actual phase17 head support back to the SAME phase15 tail.
The reverse carry belongs to B.tail, and the second reverse carry belongs
to the actual aligned tail of D. The (14,1) wrap is retained.
The finite implication is source-only until the ordinary proof gate. -/
namespace UniformCapLeftTailDynamics.PhaseFifteenHead
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseSixteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev PhaseFifteenHeadState (x c : Nat) : Prop :=
  (x,c) ∈ ([(9,1),(10,0),(11,1),(12,0),(12,1),(14,1),
    (16,0),(16,1),(17,0)] : List (Nat × Nat))

private theorem finite_head_preimages :
    ∀ (x : Fin 19) (c q : Fin 2),
      (x.val+c.val)/10=1 →
      (let d := (x.val+1)%10+(x.val+c.val)%10
       d%10+(3+(d+q.val)/10)) ∈ ([3,4,7,8,9] : List Nat) →
      PhaseFifteenHeadState x.val c.val := by
  intro x c q
  have hxCases : x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 ∨ x.val=6 ∨ x.val=7 ∨ x.val=8 ∨ x.val=9 ∨ x.val=10 ∨ x.val=11 ∨ x.val=12 ∨ x.val=13 ∨ x.val=14 ∨ x.val=15 ∨ x.val=16 ∨ x.val=17 ∨ x.val=18 := by
    have hh := x.isLt
    omega
  have hcCases : c.val=0 ∨ c.val=1 := by
    have hh := c.isLt
    omega
  have hqCases : q.val=0 ∨ q.val=1 := by
    have hh := q.isLt
    omega
  rcases hxCases with hx|hx|hx|hx|hx|hx|hx|hx|hx|hx|hx|hx|hx|hx|hx|hx|hx|hx|hx <;>
  rcases hcCases with hc|hc <;>
  rcases hqCases with hq|hq <;>
  simp_all [PhaseFifteenHeadState]

/-- Nonemptiness is explicit: B=[] would give phase16Prefix []=[8].
Both supplied guards and every word remain the original ones. -/
theorem phase16_support_head_predecessor
    (B D E : List Nat) (hB : bounded B) (hBne : B≠[])
    (hD : bounded D) (hE : bounded E)
    (hBrev : exitCarry B.reverse 1=1)
    (hDform : D=N152CarrySeparation.NeutralRunInverse.aligned B 1 1)
    (hEform : E=phase16Prefix D)
    (hErev : exitCarry E.reverse 1=0)
    (hhead : E.headD 0∈[3,4,7,8,9]) :
    PhaseFifteenHeadState (B.headD 0) (exitCarry B.tail.reverse 1) := by
  have _boundedE := hE
  have _reverseExitE := hErev
  cases B with
  | nil => exact False.elim (hBne rfl)
  | cons x P =>
    have hx : x≤18 := hB x (by simp)
    have hP : bounded P := by
      intro y hy
      exact hB y (List.mem_cons_of_mem x hy)
    let c := exitCarry P.reverse 1
    have hc : c≤1 :=
      exit_bound P.reverse 1 (by decide) (by simpa [bounded] using hP)
    have hcarry : (x+c)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hBrev
    have hxlo : 9≤x := by omega
    have hforward : (x+1)/10=1 := by omega
    let d := (x+1)%10+(x+c)%10
    let R := N152CarrySeparation.NeutralRunInverse.aligned P 1 1
    have hDword : D=d::R := by
      simpa only [aligned_cons,hforward] using hDform
    have hR : bounded R := by
      intro y hy
      apply hD y
      rw [hDword]
      exact List.mem_cons_of_mem d hy
    let q := exitCarry R.reverse 1
    have hq : q≤1 :=
      exit_bound R.reverse 1 (by decide) (by simpa [bounded] using hR)
    have hDreverse : exitCarry (d::R).reverse 1=(d+q)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry,q]
    have he := congrArg (fun L : List Nat => L.headD 0) hEform
    rw [hDword] at he
    change E.headD 0=d%10+(3+exitCarry (d::R).reverse 1) at he
    rw [hDreverse] at he
    have hsupport : d%10+(3+(d+q)/10)∈[3,4,7,8,9] := by
      rw [← he]
      exact hhead
    exact finite_head_preimages
      (⟨x,by omega⟩ : Fin 19) (⟨c,by omega⟩ : Fin 2)
      (⟨q,by omega⟩ : Fin 2) hcarry hsupport

/-- A local word control for the retained wrap case. It asserts neither
PhaseSixteenEighteenTrace nor a physical cap or returning trajectory. -/
theorem fourteen_one_word_control :
    let B : List Nat := [14,10]
    let D := N152CarrySeparation.NeutralRunInverse.aligned B 1 1
    let E := phase16Prefix D
    D=[10,2] ∧ E=[4,3,7] ∧ bounded B ∧ bounded D ∧ bounded E ∧
      exitCarry B.reverse 1=1 ∧ exitCarry E.reverse 1=0 ∧
      B.headD 0=14 ∧ exitCarry B.tail.reverse 1=1 ∧ E.headD 0=4 := by
  simp [N152CarrySeparation.NeutralRunInverse.aligned,phase16Prefix,
    bounded,digits,exitCarry]

#print axioms phase16_support_head_predecessor
#print axioms fourteen_one_word_control
end UniformCapLeftTailDynamics.PhaseFifteenHead
