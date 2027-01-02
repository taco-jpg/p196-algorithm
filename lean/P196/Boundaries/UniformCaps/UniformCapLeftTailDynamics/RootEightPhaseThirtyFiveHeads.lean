import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoPrefix
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightPhysical

/-! Correlated actual heads forced by complete phase31--38 words. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseThirtyTwoPrefix PhaseEighteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem phase32_prefix_head_le_thirteen (U : List Nat) (hU : bounded U) :
    (phase32Prefix U).headD 0≤13 := by
  cases U with
  | nil => simp [phase32Prefix,digits,exitCarry]
  | cons u R =>
    have hr := exit_bound (u::R).reverse 0 (by decide)
      (fun x hx => hU x (List.mem_reverse.mp hx))
    have hm : (u+1)%10≤9 := by omega
    have he : (phase32Prefix (u::R)).headD 0=
        (u+1)%10+(3+exitCarry (u::R).reverse 0) := by
      simp only [phase32Prefix,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons]
    rw [he]
    omega

theorem phase36_head_eight_pullback
    (E U A : List Nat) (hE : bounded E) (hU : bounded U)
    (hrE : exitCarry E.reverse 1=0)
    (hUword : U=N152CarrySeparation.NeutralRunInverse.aligned E 0 1)
    (hmap : phase18Prefix U=A++[4]) (hAne : A≠[])
    (hA8 : A.headD 0=8) :
    (E.headD 0=2 ∧ exitCarry E.tail.reverse 1=1) ∨
      (E.headD 0=7 ∧ exitCarry E.tail.reverse 1=0) := by
  cases E with
  | nil => simp [exitCarry] at hrE
  | cons e T =>
    have hT : bounded T := by
      intro x hx
      exact hE x (List.mem_cons_of_mem e hx)
    have hc := exit_bound T.reverse 1 (by decide)
      (by simpa [bounded] using hT)
    let c := exitCarry T.reverse 1
    let u := e%10+(e+c)%10
    let R := N152CarrySeparation.NeutralRunInverse.aligned T (e/10) 1
    have hUf : U=u::R := by
      rw [hUword,aligned_cons]
      simp only [Nat.add_zero,u,c,R]
    have hR : bounded R := by
      intro x hx
      exact hU x (by rw [hUf]; exact List.mem_cons_of_mem u hx)
    have hu18 : u≤18 := hU u (by rw [hUf]; exact List.mem_cons_self)
    have hd := exit_bound R.reverse 0 (by decide)
      (by simpa [bounded] using hR)
    have hq : (e+c)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,c] using hrE
    have he10 : e<10 := by omega
    have hec10 : e+c<10 := by omega
    have hulin : u=2*e+c := by
      dsimp only [u]
      rw [Nat.mod_eq_of_lt he10,Nat.mod_eq_of_lt hec10]
      omega
    have hhead : (A++[4]).headD 0=8 := by
      cases A with
      | nil => exact False.elim (hAne rfl)
      | cons a S => simpa only [List.cons_append,List.headD_cons] using hA8
    have hh := congrArg (fun L : List Nat => L.headD 0) hmap
    change (phase18Prefix U).headD 0=(A++[4]).headD 0 at hh
    rw [hhead] at hh
    have he : u%10+(3+(u+exitCarry R.reverse 0)/10)=8 := by
      simpa only [hUf,phase18Prefix,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
        exit_append,exitCarry,Nat.add_zero] using hh
    have hpre : (u+exitCarry R.reverse 0)/10+u%10=5 := by omega
    have huCases : u=5 ∨ u=14 :=
      phase30_digit_preimage u (exitCarry R.reverse 0) 5
        hu18 hd (by decide) (Or.inl hpre)
    have hc1 : c≤1 := hc
    rcases huCases with h5|h14
    · left
      have he2 : e=2 := by omega
      have hcOne : c=1 := by omega
      exact ⟨he2,hcOne⟩
    · right
      have he7 : e=7 := by omega
      have hcZero : c=0 := by omega
      exact ⟨he7,hcZero⟩

private theorem phase34_head_scalar (a c q e : Nat)
    (ha : a≤13) (hc : c≤1) (hq : q≤1)
    (hout : (a+c)/10=1)
    (hs : e=2 ∨ e=7)
    (he : ((a%10+(a+c)%10)+1)%10+1+
      ((a%10+(a+c)%10)+q)/10=e) :
    (a=9 ∧ c=1 ∧ q=1 ∧ e=2) ∨
      (a=10 ∧ c=0 ∧ e=2) ∨ (a=12 ∧ c=1 ∧ e=7) := by
  have ha9 : 9≤a := by omega
  by_cases h9 : a=9
  · have hc1 : c=1 := by omega
    rw [h9,hc1] at he
    simp only [Nat.reduceAdd,Nat.reduceMod] at he
    have hq1 : q=1 := by rcases hs with h2|h7 <;> omega
    have he2 : e=2 := by omega
    exact Or.inl ⟨h9,hc1,hq1,he2⟩
  · have ha10 : 10≤a := by omega
    have hm0 : a%10=a-10 := by omega
    have hm1 : (a+c)%10=a+c-10 := by omega
    have hw : a-10+(a+c-10)≤7 := by omega
    have hm : (a-10+(a+c-10)+1)%10=a-10+(a+c-10)+1 :=
      Nat.mod_eq_of_lt (by omega)
    have hd : (a-10+(a+c-10)+q)/10=0 :=
      Nat.div_eq_of_lt (by omega)
    rw [hm0,hm1,hm,hd] at he
    rcases hs with h2|h7
    · exact Or.inr (Or.inl ⟨by omega,by omega,h2⟩)
    · exact Or.inr (Or.inr ⟨by omega,by omega,h7⟩)

theorem phase34_head_two_seven_pullback
    (A D E : List Nat) (hA : bounded A) (hD : bounded D)
    (ha : A.headD 0≤13) (hrA : exitCarry A.reverse 1=1)
    (hDword : D=N152CarrySeparation.NeutralRunInverse.aligned A 0 1)
    (hmap : phase34Prefix D=E++[10])
    (hs : E.headD 0=2 ∨ E.headD 0=7) :
    (A.headD 0=9 ∧ exitCarry A.tail.reverse 1=1 ∧
      exitCarry D.tail.reverse 1=1 ∧ E.headD 0=2) ∨
    (A.headD 0=10 ∧ exitCarry A.tail.reverse 1=0 ∧ E.headD 0=2) ∨
    (A.headD 0=12 ∧ exitCarry A.tail.reverse 1=1 ∧ E.headD 0=7) := by
  cases A with
  | nil =>
    have hl := congrArg (fun L : List Nat => L.getLastD 0) hmap
    rw [hDword] at hl
    simp [N152CarrySeparation.NeutralRunInverse.aligned,
      phase34Prefix,digits,exitCarry,List.getLastD_concat] at hl
  | cons a T =>
    have hT : bounded T := by
      intro x hx
      exact hA x (List.mem_cons_of_mem a hx)
    have hc := exit_bound T.reverse 1 (by decide)
      (by simpa [bounded] using hT)
    have hout : (a+exitCarry T.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hrA
    let u := a%10+(a+exitCarry T.reverse 1)%10
    let R := N152CarrySeparation.NeutralRunInverse.aligned T (a/10) 1
    have hDf : D=u::R := by
      rw [hDword,aligned_cons]
      simp only [Nat.add_zero,u,R]
    have hR : bounded R := by
      intro x hx
      exact hD x (by rw [hDf]; exact List.mem_cons_of_mem u hx)
    have hq := exit_bound R.reverse 1 (by decide)
      (by simpa [bounded] using hR)
    have hhead : (E++[10]).headD 0=E.headD 0 := by
      cases E with
      | nil => simp at hs
      | cons e S => rfl
    have hh := congrArg (fun L : List Nat => L.headD 0) hmap
    change (phase34Prefix D).headD 0=(E++[10]).headD 0 at hh
    rw [hhead] at hh
    have he : (u+1)%10+1+(u+exitCarry R.reverse 1)/10=E.headD 0 := by
      simpa only [hDf,phase34Prefix,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
        exit_append,exitCarry,Nat.add_assoc] using hh
    have hp := phase34_head_scalar a (exitCarry T.reverse 1)
      (exitCarry R.reverse 1) (E.headD 0) ha hc hq hout hs he
    simpa only [hDf,List.headD_cons,List.tail_cons] using hp

abbrev PhaseThirtyThreeHeadState (a c e k : Nat) : Prop :=
  (a=9 ∧ c=1 ∧ e=2 ∧ k=1) ∨
  (a=10 ∧ c=0 ∧ e=2 ∧ k=1) ∨
  (a=12 ∧ c=1 ∧ e=7 ∧ k=0)

theorem phase34_thirty_six_head_states
    (A D E U Z : List Nat)
    (hA : bounded A) (hD : bounded D) (hE : bounded E) (hU : bounded U)
    (ha : A.headD 0≤13) (hrA : exitCarry A.reverse 1=1)
    (hrE : exitCarry E.reverse 1=0)
    (hDword : D=N152CarrySeparation.NeutralRunInverse.aligned A 0 1)
    (hUword : U=N152CarrySeparation.NeutralRunInverse.aligned E 0 1)
    (hmap34 : phase34Prefix D=E++[10])
    (hmap36 : phase18Prefix U=Z++[4])
    (hZne : Z≠[]) (hZ8 : Z.headD 0=8) :
    PhaseThirtyThreeHeadState (A.headD 0) (exitCarry A.tail.reverse 1)
      (E.headD 0) (exitCarry E.tail.reverse 1) ∧
    (A.headD 0=9 → exitCarry D.tail.reverse 1=1) := by
  have h35 := phase36_head_eight_pullback E U Z hE hU hrE hUword hmap36 hZne hZ8
  have heCases : E.headD 0=2 ∨ E.headD 0=7 := by
    rcases h35 with ⟨he2,_⟩|⟨he7,_⟩
    · exact Or.inl he2
    · exact Or.inr he7
  have h33 := phase34_head_two_seven_pullback A D E hA hD ha hrA hDword hmap34 heCases
  rcases h33 with ⟨ha9,hc1,hq1,he2⟩|⟨ha10,hc0,he2⟩|⟨ha12,hc1,he7⟩
  · have hk1 : exitCarry E.tail.reverse 1=1 := by
      rcases h35 with ⟨_,hk⟩|⟨he7,_⟩
      · exact hk
      · omega
    exact ⟨Or.inl ⟨ha9,hc1,he2,hk1⟩,fun _ => hq1⟩
  · have hk1 : exitCarry E.tail.reverse 1=1 := by
      rcases h35 with ⟨_,hk⟩|⟨he7,_⟩
      · exact hk
      · omega
    refine ⟨Or.inr (Or.inl ⟨ha10,hc0,he2,hk1⟩),?_⟩
    intro ha9
    omega
  · have hk0 : exitCarry E.tail.reverse 1=0 := by
      rcases h35 with ⟨he2,_⟩|⟨_,hk⟩
      · omega
      · exact hk
    refine ⟨Or.inr (Or.inr ⟨ha12,hc1,he7,hk0⟩),?_⟩
    intro ha9
    omega


#print axioms phase32_prefix_head_le_thirteen
#print axioms phase36_head_eight_pullback
#print axioms phase34_head_two_seven_pullback
#print axioms phase34_thirty_six_head_states
end UniformCapLeftTailDynamics
