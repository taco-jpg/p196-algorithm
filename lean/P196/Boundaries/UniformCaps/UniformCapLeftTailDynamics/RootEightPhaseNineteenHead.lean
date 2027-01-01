import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseEighteenPrefix
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyPrefix

/-! Coupled phase19 head pullback. Each carry belongs to the same original
word or its actual aligned image. -/
namespace UniformCapLeftTailDynamics.PhaseNineteenHead
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseEighteenPrefix PhaseTwentyPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem phase18_prefix_head_le_thirteen (U : List Nat) (hU : bounded U) :
    (phase18Prefix U).headD 0≤13 := by
  cases U with
  | nil => simp [phase18Prefix,digits,exitCarry]
  | cons u B =>
    have hb := exit_bound (u::B).reverse 0 (by decide)
      (by
        intro x hx
        exact hU x (by simpa only [List.mem_reverse] using hx))
    have hm : u%10≤9 := by omega
    have he : (phase18Prefix (u::B)).headD 0=
        u%10+(3+exitCarry (u::B).reverse 0) := by
      simp only [phase18Prefix,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,Nat.add_zero]
    rw [he]
    omega

private theorem head_scalar (a c d s : Nat)
    (ha : a≤13) (hc : c≤1) (hd : d≤1) (hq : (a+c)/10=1)
    (hs : s=3 ∨ s=7)
    (he : ((a+1)%10+(a+c)%10)%10+
      (((a+1)%10+(a+c)%10)+d)/10=s) :
    (a=11 ∧ c=0 ∧ s=3) ∨ (a=13 ∧ c=0 ∧ s=7) := by
  have ha9 : 9≤a := by omega
  by_cases h9 : a=9
  · subst a
    have hc1 : c=1 := by omega
    subst c
    have hd0 : d/10=0 := Nat.div_eq_of_lt (by omega)
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.zero_add,hd0] at he
    rcases hs with h3|h7 <;> omega
  · have ha10 : 10≤a := by omega
    have hm1 : (a+1)%10=a-9 := by omega
    have hm2 : (a+c)%10=a+c-10 := by omega
    have hw : (a-9)+(a+c-10)≤8 := by omega
    have hwm : ((a-9)+(a+c-10))%10=(a-9)+(a+c-10) :=
      Nat.mod_eq_of_lt (by omega)
    have hwq : ((a-9)+(a+c-10)+d)/10=0 :=
      Nat.div_eq_of_lt (by omega)
    rw [hm1,hm2,hwm,hwq,Nat.add_zero] at he
    rcases hs with h3|h7
    · left
      omega
    · right
      omega

theorem phase20_head_predecessor (A S : List Nat)
    (hA : bounded A)
    (hW : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 0))
    (ha : A.headD 0≤13) (hr : exitCarry A.reverse 0=1)
    (hmap : phase20Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned A 1 0)=S++[16])
    (hs : S.headD 0=3 ∨ S.headD 0=7) :
    (A.headD 0=11 ∧ exitCarry A.tail.reverse 0=0 ∧ S.headD 0=3) ∨
    (A.headD 0=13 ∧ exitCarry A.tail.reverse 0=0 ∧ S.headD 0=7) := by
  cases A with
  | nil => simp [exitCarry] at hr
  | cons a B =>
    have hB : bounded B := by
      intro x hx
      exact hA x (by simp [hx])
    have hc := exit_bound B.reverse 0 (by decide)
      (by simpa [bounded] using hB)
    have hq : (a+exitCarry B.reverse 0)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hr
    have hab : a≤13 := by simpa only [List.headD_cons] using ha
    let w := (a+1)%10+(a+exitCarry B.reverse 0)%10
    let R := N152CarrySeparation.NeutralRunInverse.aligned B ((a+1)/10) 0
    have hWform :
        N152CarrySeparation.NeutralRunInverse.aligned (a::B) 1 0=w::R := by
      exact aligned_cons a B 1 0
    have hR : bounded R := by
      intro x hx
      exact hW x (by rw [hWform]; simp [hx])
    have hd := exit_bound R.reverse 0 (by decide)
      (by simpa [bounded] using hR)
    have hhead : (S++[16]).headD 0=S.headD 0 := by
      cases S with
      | nil => simp at hs
      | cons s T => rfl
    have hh := congrArg (fun L : List Nat => L.headD 0) hmap
    change (phase20Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned (a::B) 1 0)).headD 0=
        (S++[16]).headD 0 at hh
    rw [hhead] at hh
    have he : w%10+(w+exitCarry R.reverse 0)/10=S.headD 0 := by
      simpa only [hWform,phase20Prefix,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
        exit_append,exitCarry,Nat.add_zero,Nat.zero_add] using hh
    have hp := head_scalar a (exitCarry B.reverse 0)
      (exitCarry R.reverse 0) (S.headD 0) hab hc hd hq hs he
    simpa only [List.headD_cons,List.tail_cons] using hp

#print axioms phase18_prefix_head_le_thirteen
#print axioms phase20_head_predecessor
end UniformCapLeftTailDynamics.PhaseNineteenHead
