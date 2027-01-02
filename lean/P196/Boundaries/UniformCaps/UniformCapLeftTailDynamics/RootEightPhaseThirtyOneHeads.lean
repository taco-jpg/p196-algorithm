import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoPrefix
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightPhysical

/-! Pull the actual phase33 head through the same phase31/32 words.
The reverse-tail carry is retained in each of the six alternatives. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseThirtyTwoPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

abbrev PhaseThirtyOneHeadState (a c s : Nat) : Prop :=
  (a,c,s)∈([(2,1,9),(7,0,9),(3,0,10),(7,1,10),(4,0,12),(8,1,12)] :
    List (Nat × Nat × Nat))

private theorem phase32_head_state_scalar
    (a c q u s : Nat) (hc : c≤1) (hq : q≤1) (hu18 : u≤18)
    (hu : u=2*a+c)
    (he : (u+1)%10+3+(u+q)/10=s)
    (hs : s=9 ∨ s=10 ∨ s=12) :
    PhaseThirtyOneHeadState a c s := by
  rcases hs with rfl|rfl|rfl
  · have hp : u=5 ∨ u=14 := phase30_digit_preimage u q 5 hu18 hq
      (by decide) (Or.inr (by omega))
    rcases hp with h5|h14
    · have ha2 : a=2 := by omega
      have hc1 : c=1 := by omega
      simp [PhaseThirtyOneHeadState,ha2,hc1]
    · have ha7 : a=7 := by omega
      have hc0 : c=0 := by omega
      simp [PhaseThirtyOneHeadState,ha7,hc0]
  · have hp : u=6 ∨ u=15 := phase30_digit_preimage u q 6 hu18 hq
      (by decide) (Or.inr (by omega))
    rcases hp with h6|h15
    · have ha3 : a=3 := by omega
      have hc0 : c=0 := by omega
      simp [PhaseThirtyOneHeadState,ha3,hc0]
    · have ha7 : a=7 := by omega
      have hc1 : c=1 := by omega
      simp [PhaseThirtyOneHeadState,ha7,hc1]
  · have hp : u=8 ∨ u=17 := phase30_digit_preimage u q 8 hu18 hq
      (by decide) (Or.inr (by omega))
    rcases hp with h8|h17
    · have ha4 : a=4 := by omega
      have hc0 : c=0 := by omega
      simp [PhaseThirtyOneHeadState,ha4,hc0]
    · have ha8 : a=8 := by omega
      have hc1 : c=1 := by omega
      simp [PhaseThirtyOneHeadState,ha8,hc1]

theorem phase32_nine_ten_twelve_head_pullback
    (A U B : List Nat) (hA : bounded A) (hU : bounded U)
    (hrA : exitCarry A.reverse 0=0)
    (hUword : U=N152CarrySeparation.NeutralRunInverse.aligned A 0 0)
    (hmap : phase32Prefix U=B++[16])
    (hs : B.headD 0=9 ∨ B.headD 0=10 ∨ B.headD 0=12) :
    A≠[] ∧ PhaseThirtyOneHeadState (A.headD 0)
      (exitCarry A.tail.reverse 0) (B.headD 0) := by
  cases A with
  | nil =>
    have hl := congrArg (fun L : List Nat => L.getLastD 0) hmap
    change (phase32Prefix U).getLastD 0=(B++[16]).getLastD 0 at hl
    rw [hUword] at hl
    simp [N152CarrySeparation.NeutralRunInverse.aligned,
      phase32Prefix,digits,exitCarry,List.getLastD_concat] at hl
  | cons a T =>
    have hT : bounded T := by
      intro x hx
      exact hA x (List.mem_cons_of_mem a hx)
    let c := exitCarry T.reverse 0
    have hc : c≤1 := exit_bound T.reverse 0 (by decide)
      (by simpa [bounded] using hT)
    have hzero : (a+c)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,c] using hrA
    have ha10 : a<10 := by omega
    have hac10 : a+c<10 := by omega
    let u := a%10+(a+c)%10
    let R := N152CarrySeparation.NeutralRunInverse.aligned T (a/10) 0
    have hu : u=2*a+c := by
      dsimp only [u]
      rw [Nat.mod_eq_of_lt ha10,Nat.mod_eq_of_lt hac10]
      omega
    have hUf : U=u::R := by
      simpa only [aligned_cons,Nat.add_zero,u,c,R] using hUword
    have hR : bounded R := by
      intro x hx
      exact hU x (by rw [hUf]; exact List.mem_cons_of_mem u hx)
    have hu18 : u≤18 := hU u (by rw [hUf]; exact List.mem_cons_self)
    have hq := exit_bound R.reverse 0 (by decide)
      (by simpa [bounded] using hR)
    have hhead : (B++[16]).headD 0=B.headD 0 := by
      cases B with
      | nil => simp at hs
      | cons b S => rfl
    have hh := congrArg (fun L : List Nat => L.headD 0) hmap
    change (phase32Prefix U).headD 0=(B++[16]).headD 0 at hh
    rw [hhead] at hh
    have he : (u+1)%10+3+(u+exitCarry R.reverse 0)/10=B.headD 0 := by
      simpa only [hUf,phase32Prefix,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
        exit_append,exitCarry,Nat.add_zero,Nat.add_assoc] using hh
    have hp := phase32_head_state_scalar a c (exitCarry R.reverse 0)
      u (B.headD 0) hc hq hu18 hu he hs
    exact ⟨List.cons_ne_nil _ _,by
      simpa only [List.headD_cons,List.tail_cons,c] using hp⟩

#print axioms phase32_nine_ten_twelve_head_pullback
end UniformCapLeftTailDynamics
