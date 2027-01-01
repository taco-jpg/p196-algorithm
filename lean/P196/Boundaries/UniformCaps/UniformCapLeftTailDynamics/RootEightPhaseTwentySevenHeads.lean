import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyFiveHeadExclusion

/-! Correlated phase25/27/29 head states from the complete SAME-word maps. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwelvePrefix PhaseSixteenPrefix PhaseTwentyFourPrefix PhaseTwentyEightPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

abbrev PhaseTwentySevenHeadState (a c z : Nat) : Prop :=
  (a,c,z)∈([(0,1,9),(1,0,10),(3,0,14),(5,0,9),(5,1,10),(7,1,14)] :
    List (Nat × Nat × Nat))

private theorem phase28_head_state_scalar
    (a c q u z : Nat) (ha : a≤8) (hc : c≤1) (hq : q≤1)
    (hu : u=2*a+1+c) (he : z=u%10+7+(u+q)/10)
    (hs : z=9 ∨ z=10 ∨ z=14) :
    PhaseTwentySevenHeadState a c z := by
  have hu18 : u≤18 := by omega
  rcases hs with rfl|rfl|rfl
  · have hp : u=2 ∨ u=11 := phase30_digit_preimage u q 2 hu18 hq
      (by decide) (Or.inl (by omega))
    rcases hp with h2|h11
    · have ha0 : a=0 := by omega
      have hc1 : c=1 := by omega
      simp [PhaseTwentySevenHeadState,ha0,hc1]
    · have ha5 : a=5 := by omega
      have hc0 : c=0 := by omega
      simp [PhaseTwentySevenHeadState,ha5,hc0]
  · have hp : u=3 ∨ u=12 := phase30_digit_preimage u q 3 hu18 hq
      (by decide) (Or.inl (by omega))
    rcases hp with h3|h12
    · have ha1 : a=1 := by omega
      have hc0 : c=0 := by omega
      simp [PhaseTwentySevenHeadState,ha1,hc0]
    · have ha5 : a=5 := by omega
      have hc1 : c=1 := by omega
      simp [PhaseTwentySevenHeadState,ha5,hc1]
  · have hp : u=7 ∨ u=16 := phase30_digit_preimage u q 7 hu18 hq
      (by decide) (Or.inl (by omega))
    rcases hp with h7|h16
    · have ha3 : a=3 := by omega
      have hc0 : c=0 := by omega
      simp [PhaseTwentySevenHeadState,ha3,hc0]
    · have ha7 : a=7 := by omega
      have hc1 : c=1 := by omega
      simp [PhaseTwentySevenHeadState,ha7,hc1]

theorem phase28_head_states
    (P D A : List Nat) (hP : bounded P) (hD : bounded D)
    (hr : exitCarry P.reverse 1=0)
    (hDform : D=N152CarrySeparation.NeutralRunInverse.aligned P 1 1)
    (hmap : phase28Prefix D=A++[10])
    (hne : A≠[]) (hs : A.headD 0=9 ∨ A.headD 0=10 ∨ A.headD 0=14) :
    PhaseTwentySevenHeadState (P.headD 0) (exitCarry P.tail.reverse 1) (A.headD 0) := by
  have hnine := phase28_previous_head_ne_nine P D A hr hDform hmap hne hs
  cases P with
  | nil => simp [exitCarry] at hr
  | cons a T =>
    have hT : bounded T := by
      intro x hx
      exact hP x (List.mem_cons_of_mem a hx)
    let c := exitCarry T.reverse 1
    have hc : c≤1 := exit_bound T.reverse 1 (by decide)
      (by simpa [bounded] using hT)
    have hzero : (a+c)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hr
    change a≠9 at hnine
    have ha8 : a≤8 := by omega
    have hm0 : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
    have hm1 : (a+c)%10=a+c := Nat.mod_eq_of_lt (by omega)
    let u := (a+1)%10+(a+c)%10
    let R := N152CarrySeparation.NeutralRunInverse.aligned T ((a+1)/10) 1
    let q := exitCarry R.reverse 1
    have hu : u=2*a+1+c := by
      dsimp only [u]
      rw [hm0,hm1]
      omega
    have hDword : D=u::R := by simpa only [aligned_cons] using hDform
    have hR : bounded R := by
      intro x hx
      apply hD x
      rw [hDword]
      exact List.mem_cons_of_mem u hx
    have hq : q≤1 := exit_bound R.reverse 1 (by decide)
      (by simpa [bounded] using hR)
    have hDr : exitCarry (u::R).reverse 1=(u+q)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry,q]
    cases A with
    | nil => exact False.elim (hne rfl)
    | cons z S =>
      have hh := congrArg (fun L : List Nat => L.headD 0) hmap
      rw [hDword] at hh
      change u%10+(7+exitCarry (u::R).reverse 1)=z at hh
      rw [hDr] at hh
      have he : z=u%10+7+(u+q)/10 := by omega
      change z=9 ∨ z=10 ∨ z=14 at hs
      exact phase28_head_state_scalar a c q u z ha8 hc hq hu he hs

abbrev PhaseTwentyFiveHeadState (b c a k z : Nat) : Prop :=
  (b,c,a,k,z)∈([(5,0,0,1,9),(5,1,1,0,10),(6,1,3,0,14),
    (7,1,5,0,9),(7,1,5,1,10),(8,1,7,1,14)] :
      List (Nat × Nat × Nat × Nat × Nat))

private theorem phase26_head_state_scalar
    (b c a k z : Nat) (hlo : 5≤b) (hhi : b≤9) (hc : c≤1)
    (hzero : (b+c)/10=0) (ha : a=(2*b+c)%10)
    (hs : PhaseTwentySevenHeadState a k z) :
    PhaseTwentyFiveHeadState b c a k z := by
  have hsum : a+10=2*b+c := by omega
  simp only [PhaseTwentySevenHeadState,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at hs
  rcases hs with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    simp [PhaseTwentyFiveHeadState] <;> omega

theorem phase26_head_states
    (V D P : List Nat) (z : Nat) (hV : bounded V) (hVne : V≠[])
    (hlo : 5≤V.headD 0) (hhi : V.headD 0≤9)
    (hrV : exitCarry V.reverse 0=0)
    (hDform : D=N152CarrySeparation.NeutralRunInverse.aligned V 0 0)
    (hmap : phase26Prefix D=P++[16]) (hPne : P≠[])
    (hs : PhaseTwentySevenHeadState (P.headD 0) (exitCarry P.tail.reverse 1) z) :
    PhaseTwentyFiveHeadState (V.headD 0) (exitCarry V.tail.reverse 0)
      (P.headD 0) (exitCarry P.tail.reverse 1) z := by
  cases V with
  | nil => exact False.elim (hVne rfl)
  | cons b T =>
    change 5≤b at hlo
    change b≤9 at hhi
    have hT : bounded T := by
      intro x hx
      exact hV x (List.mem_cons_of_mem b hx)
    let c := exitCarry T.reverse 0
    have hc : c≤1 := exit_bound T.reverse 0 (by decide)
      (by simpa [bounded] using hT)
    have hzero : (b+c)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hrV
    have hm0 : b%10=b := Nat.mod_eq_of_lt (by omega)
    have hm1 : (b+c)%10=b+c := Nat.mod_eq_of_lt (by omega)
    let u := b%10+(b+c)%10
    let R := N152CarrySeparation.NeutralRunInverse.aligned T (b/10) 0
    have hu : u=2*b+c := by
      dsimp only [u]
      rw [hm0,hm1]
      omega
    have hDword : D=u::R := by
      simpa only [aligned_cons,Nat.add_zero] using hDform
    cases P with
    | nil => exact False.elim (hPne rfl)
    | cons a S =>
      have hh := congrArg (fun L : List Nat => L.headD 0) hmap
      rw [hDword] at hh
      change u%10=a at hh
      rw [hu] at hh
      exact phase26_head_state_scalar b c a (exitCarry S.reverse 1) z
        hlo hhi hc hzero hh.symm hs

theorem phase25_twenty_nine_head_states
    (Q : Nat → List Nat)
    (h23 : PhaseTwentyThreeTwentySevenTrace Q (Q 23))
    (h27 : PhaseTwentySevenThirtyOneTrace Q (Q 27)) :
    PhaseTwentyFiveHeadState ((Q 25).headD 0) (exitCarry (Q 25).tail.reverse 0)
      ((Q 27).headD 0) (exitCarry (Q 27).tail.reverse 1) ((Q 29).headD 0) := by
  have hb := phase25_head_boundary_exclusion Q h23 h27
  rcases h23 with ⟨_,_,_,_,_,_,_,_,hV,_,hrV,h26,_,_,hm26,
    hVne,_,_,_⟩
  rcases h27 with ⟨hP,_,_,hrP,h28,hW,hm28,_,_,_,_,_,_,hAne,hcases⟩
  have hs : (Q 29).headD 0=9 ∨ (Q 29).headD 0=10 ∨ (Q 29).headD 0=14 := by
    rcases hcases with ⟨h9,_,_⟩|⟨h10,_⟩|⟨h14,_,_⟩
    · exact Or.inl h9
    · exact Or.inr (Or.inl h10)
    · exact Or.inr (Or.inr h14)
  have hp := phase28_head_states (Q 27) (Q 28) (Q 29)
    hP hW hrP h28 hm28 hAne hs
  have hPne : Q 27≠[] := by
    intro hz
    simp [hz,exitCarry] at hrP
  exact phase26_head_states (Q 25) (Q 26) (Q 27) ((Q 29).headD 0)
    hV hVne hb.1 hb.2.1 hrV h26 hm26 hPne hp

theorem returning_phase12_two_phase25_head_states
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (U : List Nat) (hrow12 : Q 12=U++[2]) :
    let V := phase12Prefix U
    PhaseFourteenEnds Q V ∧
      ∃ B, PhaseSixteenEighteenTrace Q B ∧
        PhaseNineteenHeadTrace Q
          (N152CarrySeparation.NeutralRunInverse.aligned
            (phase16Prefix
              (N152CarrySeparation.NeutralRunInverse.aligned B 1 1)) 1 1) ∧
        PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
        PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
        PhaseTwentyFiveHeadState ((Q 25).headD 0) (exitCarry (Q 25).tail.reverse 0)
          ((Q 27).headD 0) (exitCarry (Q 27).tail.reverse 1) ((Q 29).headD 0) := by
  obtain ⟨hends,B,h16,h19,h23,h27⟩ := returning_phase12_two_thirty_one_trace Q h U hrow12
  exact ⟨hends,B,h16,h19,h23,h27,phase25_twenty_nine_head_states Q h23 h27⟩

#print axioms phase28_head_states
#print axioms phase26_head_states
#print axioms phase25_twenty_nine_head_states
#print axioms returning_phase12_two_phase25_head_states
end UniformCapLeftTailDynamics
