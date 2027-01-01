import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenFourRowRecurrence

/-! The remaining full-word seventeen recurrence has a positive second
reflected carry. Complete56/58 maps and the literal states eliminate
eps=0 once the independently proved third carry is zero. The complete
carrier remains, with phase61 head13 or17. SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseFiftyThreeSeventeenFollowingPositive PhaseFiftyThreeSeventeenLateRecurrence
open PhaseFiftyThreeSeventeenFourRowRecurrence
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyThreeSeventeenSecondPositive

private theorem zero_first_head_lower (d t j e : Nat)
    (hd0 : 5≤d) (hd1 : d≤9) (ht : t≤1) (hj : j≤1)
    (hReverse : (d+t)/10=0)
    (hHead : (d%10+(d+t)%10+1)%10+7+
      (d%10+(d+t)%10+j)/10=e) : 9≤e := by
  have hdMod : d%10=d := Nat.mod_eq_of_lt (by omega)
  have hdtMod : (d+t)%10=d+t := Nat.mod_eq_of_lt (by omega)
  rw [hdMod,hdtMod] at hHead
  have hq : (d+(d+t)+j)/10=1 := by omega
  have hm : (d+(d+t)+1)%10+10=d+(d+t)+1 := by omega
  omega

private theorem zero_second_head_contradiction
    (delta e u q f v : Nat)
    (hDelta : delta≤1) (he : e≤9)
    (hu : u≤1) (hq : q≤1) (hv : v≤1)
    (hZeroLower : delta=0 → 9≤e)
    (hOneLower : delta=1 → 8≤e)
    (hEReverse : (e+u)/10=0)
    (hHead : ((e+1)%10+(e+u)%10)%10+(2+2*delta)+
      ((e+1)%10+(e+u)%10+q)/10=f)
    (hFReverse : (f+v)/10=0) : False := by
  by_cases hZero : delta=0
  · have he9 : e=9 := by have hh := hZeroLower hZero; omega
    have hu0 : u=0 := by omega
    subst delta
    subst e
    subst u
    simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceMod] at hHead
    omega
  · have hOne : delta=1 := by omega
    have he8 : 8≤e := hOneLower hOne
    by_cases heEight : e=8
    · subst delta
      subst e
      have huMod : (8+u)%10=8+u := Nat.mod_eq_of_lt (by omega)
      have hg : (8+1)%10+(8+u)%10=17+u := by
        rw [huMod]
        simp only [Nat.reduceAdd,Nat.reduceMod]
        omega
      have hgMod : (17+u)%10=7+u := by omega
      have hqOne : (17+u+q)/10=1 := by omega
      rw [hg,hgMod,hqOne] at hHead
      simp only [Nat.reduceMul,Nat.reduceAdd] at hHead
      omega
    · have he9 : e=9 := by omega
      have hu0 : u=0 := by omega
      subst delta
      subst e
      subst u
      simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceMod] at hHead
      omega

private theorem zero_second_impossible
    (Q : Nat → List Nat) (C D E F K : List Nat) (delta : Nat)
    (h : SeventeenLateRecurrenceData Q C D E F K delta 0 0) : False := by
  have hDelta := h.first_bit
  have hEReverse : exitCarry E.reverse 1=0 := h.second_port.symm
  have hFReverse : exitCarry F.reverse 1=0 := h.third_port.symm
  have hEne : E≠[] := by
    intro hn
    have hh := hEReverse
    simp only [hn,List.reverse_nil,exitCarry] at hh
    omega
  have hFne : F≠[] := by
    intro hn
    have hh := hFReverse
    simp only [hn,List.reverse_nil,exitCarry] at hh
    omega
  obtain ⟨e,A,hEWord⟩ := List.exists_cons_of_ne_nil hEne
  have hA : bounded A := fun x hx => h.second_bounded x
    (by rw [hEWord]; exact List.mem_cons_of_mem e hx)
  let u := exitCarry A.reverse 1
  have hu : u≤1 := exit_bound A.reverse 1 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hEq : (e+u)/10=0 := by
    simpa only [hEWord,List.reverse_cons,exit_append,exitCarry,u] using hEReverse
  have he : e≤9 := by omega
  have hOneLower : delta=1 → 8≤e := by
    intro hOne
    have hh := (terminal16_head_bounds (E++[16,16]) (8+delta) h.second_state).1
    simp only [hEWord,List.cons_append,List.headD_cons] at hh
    omega
  have hZeroLower : delta=0 → 9≤e := by
    intro hZero
    have hDReverse : exitCarry D.reverse 0=0 := by
      simpa only [hZero] using h.first_port.symm
    have hDne : D≠[] := by
      intro hn
      have hh := congrArg List.length h.residual56
      simp only [padded_scan_length,
        PhaseFourteenThirtySmallOnePrefixInverse.aligned_length,hn,
        List.length_nil,List.length_append,List.length_cons] at hh
      have hLength : E.length=0 := by omega
      exact hEne (List.eq_nil_of_length_eq_zero hLength)
    obtain ⟨d,B,hDWord⟩ := List.exists_cons_of_ne_nil hDne
    have hB : bounded B := fun x hx => h.first_bounded x
      (by rw [hDWord]; exact List.mem_cons_of_mem d hx)
    let t := exitCarry B.reverse 0
    have ht : t≤1 := exit_bound B.reverse 0 (by decide)
      (fun x hx => hB x (List.mem_reverse.mp hx))
    have hDq : (d+t)/10=0 := by
      simpa only [hDWord,List.reverse_cons,exit_append,exitCarry,t] using hDReverse
    have hd1 : d≤9 := by omega
    have hd0 : 5≤d := by
      have hh := (terminal16_head_bounds (D++[10]) 6 h.first_state).1
      simp only [hDWord,List.cons_append,List.headD_cons] at hh
      omega
    let g := d%10+(d+t)%10
    let I := aligned B (d/10) 0
    have hImage : aligned D 0 0=g::I := by
      simp only [hDWord,aligned_cons,Nat.add_zero,g,I,t]
    have hI : bounded I := fun x hx => h.image56_bounded x
      (by rw [hImage]; exact List.mem_cons_of_mem g hx)
    let j := exitCarry I.reverse 0
    have hj : j≤1 := exit_bound I.reverse 0 (by decide)
      (fun x hx => hI x (List.mem_reverse.mp hx))
    have hHead : (d%10+(d+t)%10+1)%10+7+
        (d%10+(d+t)%10+j)/10=e := by
      have hh := congrArg (fun W : List Nat => W.headD 0) h.residual56
      rw [hImage,padded_scan_cons] at hh
      simp only [hZero,hEWord,List.cons_append,List.headD_cons,
        List.reverse_cons,exit_append,exitCarry,Nat.add_zero] at hh
      change (g+1)%10+(7+(g+j)/10)=e at hh
      simpa only [g,Nat.add_assoc] using hh
    exact zero_first_head_lower d t j e hd0 hd1 ht hj hDq hHead
  let g := (e+1)%10+(e+u)%10
  let I := aligned A ((e+1)/10) 1
  have hImage : aligned E 1 1=g::I := by
    simp only [hEWord,aligned_cons,g,I,u]
  have hI : bounded I := fun x hx => h.image58_bounded x
    (by rw [hImage]; exact List.mem_cons_of_mem g hx)
  let q := exitCarry I.reverse 1
  have hq : q≤1 := exit_bound I.reverse 1 (by decide)
    (fun x hx => hI x (List.mem_reverse.mp hx))
  obtain ⟨f,B,hFWord⟩ := List.exists_cons_of_ne_nil hFne
  have hB : bounded B := fun x hx => h.third_bounded x
    (by rw [hFWord]; exact List.mem_cons_of_mem f hx)
  let v := exitCarry B.reverse 1
  have hv : v≤1 := exit_bound B.reverse 1 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hFq : (f+v)/10=0 := by
    simpa only [hFWord,List.reverse_cons,exit_append,exitCarry,v] using hFReverse
  have hHead : ((e+1)%10+(e+u)%10)%10+(2+2*delta)+
      ((e+1)%10+(e+u)%10+q)/10=f := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h.residual58
    rw [hImage,padded_scan_cons] at hh
    simp only [hFWord,List.cons_append,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,Nat.add_zero] at hh
    change g%10+((2+2*delta)+(g+q)/10)=f at hh
    simpa only [g,Nat.add_assoc] using hh
  exact zero_second_head_contradiction delta e u q f v
    hDelta he hu hq hv hZeroLower hOneLower hEq hHead hFq

theorem phase53_seventeen_recurrence_second_positive
    (Q : Nat → List Nat) (C D E F K : List Nat)
    (delta eps rho : Nat)
    (h : SeventeenLateRecurrenceData Q C D E F K delta eps rho) :
    eps=1 := by
  have hRho := phase53_seventeen_recurrence_third_zero Q C D E F K delta eps rho h
  subst rho
  by_cases hZero : eps=0
  · subst eps
    exact False.elim (zero_second_impossible Q C D E F K delta h)
  · have hEps := h.second_bit
    omega

#print axioms phase53_seventeen_recurrence_second_positive

theorem phase53_seventeen_two_row_recurrence
    (Q : Nat → List Nat) (C : List Nat)
    (h : SeventeenFollowingPositiveData Q C) :
    ∃ D E F K delta,
      SeventeenLateRecurrenceData Q C D E F K delta 1 0 ∧
      ((Q 61).headD 0=13 ∨ (Q 61).headD 0=17) := by
  obtain ⟨D,E,F,K,delta,eps,hLate,hFour⟩ :=
    phase53_seventeen_four_row_recurrence Q C h
  have hOne := phase53_seventeen_recurrence_second_positive Q C D E F K delta eps 0 hLate
  subst eps
  have hDelta := hLate.first_bit
  have hHead : (Q 61).headD 0=13+4*delta := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hLate.phase61
    simp only [List.headD_cons,Nat.reduceMul,Nat.add_zero] at hh
    omega
  refine ⟨D,E,F,K,delta,hLate,?_⟩
  omega

#print axioms phase53_seventeen_two_row_recurrence
end PhaseFiftyThreeSeventeenSecondPositive
end UniformCapLeftTailDynamics
