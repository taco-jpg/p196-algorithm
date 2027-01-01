import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFourteenPrefix
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwelvePhysical
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighEighth
import Lean.PrivateName

/-! Necessary endpoints of the same physical phase13 word. The last-cell
condition comes from the phase14 right border, and the head condition
comes from the actual phase15 consumed head and reverse guard. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open OpeningThirdInternal PhaseTwelvePrefix PhaseFourteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

macro "phase14_drop_bound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighEighth
    `UniformCapLeftTailDynamics.drop_bound))
macro "phase14_last_bound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighEighth
    `UniformCapLeftTailDynamics.last_bound))
macro "phase14_shifted_last" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighEighth
    `UniformCapLeftTailDynamics.shifted_last))
macro "phase14_aligned_last" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighEighth
    `UniformCapLeftTailDynamics.aligned_last))

private theorem seam_eight (x b : Nat) (hx : x≤18) (hb : b≤1)
    (he : x%10+(x+b)/10=8) : x=8 ∨ x=17 := by
  by_cases h : x<10
  · have hm : x%10=x := Nat.mod_eq_of_lt h
    have hq : (x+b)/10≤1 := by omega
    have hx8 : x≤8 := by rw [hm] at he; omega
    have hq0 : (x+b)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hm,hq0] at he
    omega
  · have hm : x%10=x-10 := by omega
    have hq : (x+b)/10=1 := by omega
    rw [hm,hq] at he
    omega

private theorem seam_four (x b : Nat) (hx : x≤18) (hb : b≤1)
    (he : x%10+(x+b)/10=4) : x=4 ∨ x=13 := by
  by_cases h : x<10
  · have hm : x%10=x := Nat.mod_eq_of_lt h
    have hq : (x+b)/10≤1 := by omega
    have hx4 : x≤4 := by rw [hm] at he; omega
    have hq0 : (x+b)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hm,hq0] at he
    omega
  · have hm : x%10=x-10 := by omega
    have hq : (x+b)/10=1 := by omega
    rw [hm,hq] at he
    omega

private theorem zero_aligned_ends (V A : List Nat)
    (hV : bounded V)
    (hU : bounded (N152CarrySeparation.NeutralRunInverse.aligned V 0 0))
    (hcV : exitCarry V 0=0) (hrV : exitCarry V.reverse 0=0)
    (hmap : phase14Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 0)=A++[16])
    (hAhead : A.headD 0=11) :
    V≠[] ∧
      ((V.headD 0=2 ∧ exitCarry V.tail.reverse 0=0) ∨
       (V.headD 0=6 ∧ exitCarry V.tail.reverse 0=1)) ∧
      ((V.getLastD 0=4 ∧ exitCarry V.dropLast 0=0) ∨
       (V.getLastD 0=8 ∧ exitCarry V.dropLast 0=1)) := by
  let U := N152CarrySeparation.NeutralRunInverse.aligned V 0 0
  have hVne : V≠[] := by
    intro hz
    have he := congrArg (fun L : List Nat => L.getLastD 0) hmap
    simp [hz,phase14Prefix,N152CarrySeparation.NeutralRunInverse.aligned,
      digits,exitCarry,List.getLastD_concat] at he
  have hUne : U≠[] := by
    intro hz
    have he := congrArg List.length hz
    have hv : V.length=0 := by
      simpa [U,N152CarrySeparation.NeutralRunInverse.aligned,digits_length] using he
    exact hVne (List.length_eq_zero_iff.mp hv)
  have hUl := phase14_last_bound U hU hUne
  have hUb := exit_bound U.dropLast 0 (by decide)
    (phase14_drop_bound U hU hUne)
  have hUq : exitCarry U 0=(U.getLastD 0+exitCarry U.dropLast 0)/10 := by
    have he := congrArg (fun L : List Nat => exitCarry L 0)
      (opening_split_last U hUne)
    simpa only [exit_append,exitCarry] using he
  have heU := phase14_shifted_last U 0 0 (8+exitCarry U 0)
    (7+exitCarry U.reverse 0) hUne
  change (phase14Prefix U).getLastD 0=
    8+exitCarry U 0+U.getLastD 0%10 at heU
  have hlastmap := congrArg (fun L : List Nat => L.getLastD 0) hmap
  change (phase14Prefix U).getLastD 0=(A++[16]).getLastD 0 at hlastmap
  rw [heU,List.getLastD_concat,hUq] at hlastmap
  have hUlast : U.getLastD 0=8 ∨ U.getLastD 0=17 :=
    seam_eight (U.getLastD 0) (exitCarry U.dropLast 0) hUl hUb (by omega)
  have hVb := exit_bound V.dropLast 0 (by decide)
    (phase14_drop_bound V hV hVne)
  have hVq : (V.getLastD 0+exitCarry V.dropLast 0)/10=0 := by
    have he := congrArg (fun L : List Nat => exitCarry L 0)
      (opening_split_last V hVne)
    have hq : exitCarry V 0=(V.getLastD 0+exitCarry V.dropLast 0)/10 := by
      simpa only [exit_append,exitCarry] using he
    exact hq.symm.trans hcV
  have hVm : V.getLastD 0%10=V.getLastD 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hVmb : (V.getLastD 0+exitCarry V.dropLast 0)%10=
      V.getLastD 0+exitCarry V.dropLast 0 :=
    Nat.mod_eq_of_lt (by omega)
  have heV := phase14_aligned_last V 0 0 hVne
  change U.getLastD 0=(V.getLastD 0+exitCarry V.dropLast 0)%10+
    V.getLastD 0%10 at heV
  rw [hVmb,hVm] at heV
  have hlast :
      (V.getLastD 0=4 ∧ exitCarry V.dropLast 0=0) ∨
      (V.getLastD 0=8 ∧ exitCarry V.dropLast 0=1) := by
    rcases hUlast with h8|h17 <;> omega
  have hprefixhead : (phase14Prefix U).headD 0=11 := by
    rw [hmap]
    cases A with
    | nil => simp at hAhead
    | cons a B =>
      simpa only [List.cons_append,List.headD_cons] using hAhead
  have hUhead : U.headD 0=4 ∨ U.headD 0=13 := by
    cases hs : U with
    | nil => exact False.elim (hUne hs)
    | cons u B =>
      have hu : u≤18 := hU u (by change u∈U; rw [hs]; simp)
      have hB : bounded B := by
        intro x hx
        exact hU x (by change x∈U; rw [hs]; simp [hx])
      have hb : exitCarry B.reverse 0≤1 :=
        exit_bound B.reverse 0 (by decide) (by simpa [bounded] using hB)
      have hrU : exitCarry U.reverse 0=(u+exitCarry B.reverse 0)/10 := by
        simp only [hs,List.reverse_cons,exit_append,exitCarry]
      have he : (phase14Prefix U).headD 0=
          u%10+(7+exitCarry U.reverse 0) := by
        simp only [phase14Prefix,hs,digits,List.cons_append,
          List.zipWith_cons_cons,List.headD_cons,Nat.add_zero]
      rw [he,hrU] at hprefixhead
      simpa only [hs,List.headD_cons] using
        seam_four u (exitCarry B.reverse 0) hu hb (by omega)
  have hhead :
      (V.headD 0=2 ∧ exitCarry V.tail.reverse 0=0) ∨
      (V.headD 0=6 ∧ exitCarry V.tail.reverse 0=1) := by
    cases hs : V with
    | nil => exact False.elim (hVne hs)
    | cons v B =>
      have hB : bounded B := by
        intro x hx
        exact hV x (by rw [hs]; simp [hx])
      have hb : exitCarry B.reverse 0≤1 :=
        exit_bound B.reverse 0 (by decide) (by simpa [bounded] using hB)
      have hq : (v+exitCarry B.reverse 0)/10=0 := by
        simpa only [hs,List.reverse_cons,exit_append,exitCarry] using hrV
      have hvm : v%10=v := Nat.mod_eq_of_lt (by omega)
      have hvmb : (v+exitCarry B.reverse 0)%10=v+exitCarry B.reverse 0 :=
        Nat.mod_eq_of_lt (by omega)
      have he : U.headD 0=v+(v+exitCarry B.reverse 0) := by
        change (N152CarrySeparation.NeutralRunInverse.aligned V 0 0).headD 0=_
        rw [hs,aligned_cons]
        change (v+0)%10+(v+exitCarry B.reverse 0)%10=_
        rw [Nat.add_zero,hvm,hvmb]
      have hp : (v=2 ∧ exitCarry B.reverse 0=0) ∨
          (v=6 ∧ exitCarry B.reverse 0=1) := by
        rcases hUhead with h4|h13 <;> omega
      simpa only [hs,List.headD_cons,List.tail_cons] using hp
  exact ⟨hVne,hhead,hlast⟩

abbrev PhaseFourteenEnds (Q : Nat → List Nat) (V : List Nat) : Prop :=
  V≠[] ∧
    ((V.headD 0=2 ∧ exitCarry V.tail.reverse 0=0) ∨
     (V.headD 0=6 ∧ exitCarry V.tail.reverse 0=1)) ∧
    ((V.getLastD 0=4 ∧ exitCarry V.dropLast 0=0) ∨
     (V.getLastD 0=8 ∧ exitCarry V.dropLast 0=1)) ∧
    phase14Prefix (N152CarrySeparation.NeutralRunInverse.aligned V 0 0)=
      Q 15++[16] ∧
    N152CarrySeparation.NeutralRunInverse.aligned (Q 15) 0 1++
      [13+exitCarry (Q 15) 0]=3::Q 16 ∧
    ∃ B, Q 15=11::B ∧ exitCarry B.reverse 1=1

theorem returning_phase13_zero_phase15_ends
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (V : List Nat) (hrow13 : Q 13=V)
    (hc : exitCarry V 0=0) (hr : exitCarry V.reverse 0=0)
    (hrow14 : Q 14=N152CarrySeparation.NeutralRunInverse.aligned V 0 0) :
    PhaseFourteenEnds Q V := by
  have h13 := h 13 (by decide)
  change Accept (leftFrame (tableFrame 13) 0 4 8)
    (Q 13++[4,4]) (Q 14++[8,8]) at h13
  have hV : bounded V := by
    intro x hx
    apply h13.1 x
    rw [hrow13]
    exact List.mem_append_left _ hx
  have h14 := h 14 (by decide)
  change Accept (leftFrame (tableFrame 14) 0 8 16)
    (Q 14++[8,8]) (Q 15++[16,16]) at h14
  rw [hrow14] at h14
  have hU : bounded (N152CarrySeparation.NeutralRunInverse.aligned V 0 0) := by
    intro x hx
    exact h14.1 x (List.mem_append_left _ hx)
  have hm14 := phase14_eight_prefix
    (N152CarrySeparation.NeutralRunInverse.aligned V 0 0) (Q 15) h14
  have h15 := h 15 (by decide)
  change Accept (leftFrame (tableFrame 15) 1 7 14)
    (Q 15++[16,16]) (Q 16++[14,14]) at h15
  obtain ⟨hm15,B,hB,hrB⟩ := phase15_sixteen_prefix (Q 15) (Q 16) h15
  have hh : (Q 15).headD 0=11 := by simp only [hB,List.headD_cons]
  obtain ⟨hne,hhead,hlast⟩ := zero_aligned_ends V (Q 15) hV hU hc hr hm14 hh
  exact ⟨hne,hhead,hlast,hm14,hm15,B,hB,hrB⟩

theorem returning_phase12_two_phase15_ends
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (U : List Nat) (hrow12 : Q 12=U++[2]) :
    let V := phase12Prefix U
    bounded U ∧ Q 13=V ∧ bounded V ∧
      exitCarry V 0=0 ∧ exitCarry V.reverse 0=0 ∧
      Q 14=N152CarrySeparation.NeutralRunInverse.aligned V 0 0 ∧
      PhaseFourteenEnds Q V := by
  obtain ⟨hU,h13,hV,hc,hr,h14⟩ :=
    returning_phase12_two_fourteen_prefix Q h U hrow12
  exact ⟨hU,h13,hV,hc,hr,h14,
    returning_phase13_zero_phase15_ends Q h (phase12Prefix U) h13 hc hr h14⟩

#print axioms returning_phase13_zero_phase15_ends
#print axioms returning_phase12_two_phase15_ends
end UniformCapLeftTailDynamics
