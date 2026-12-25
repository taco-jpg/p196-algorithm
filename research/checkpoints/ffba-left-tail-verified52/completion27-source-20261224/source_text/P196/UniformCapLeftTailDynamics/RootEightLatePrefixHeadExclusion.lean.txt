import P196.UniformCapLeftTailDynamics.RootEightPhaseEightReverseHead
import P196.UniformCapLeftTailDynamics.RootEightPhaseTenFourteenPhysical

/-! The same prefix chain through phases eight, nine, ten and eleven
excludes two additional source heads. Every intermediate carry is taken
from the corresponding actual word; no carry bit is chosen independently. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseEightSixteenPrefix PhaseTenFourteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace LatePrefixHeadExclusion

private theorem tail_bounded (A : List Nat) (hA : bounded A) :
    bounded A.tail := by
  cases A with
  | nil => exact hA
  | cons a A =>
    intro x hx
    exact hA x (List.mem_cons_of_mem _ hx)

private theorem reverse_head_exit (A : List Nat) (c : Nat) (hne : A≠[]) :
    exitCarry A.reverse c=(A.headD 0+exitCarry A.tail.reverse c)/10 := by
  cases A with
  | nil => exact False.elim (hne rfl)
  | cons a A =>
    simp only [List.reverse_cons,exit_append,exitCarry,List.headD_cons,
      List.tail_cons]

private theorem aligned_nonempty (A : List Nat) (l r : Nat) (hne : A≠[]) :
    N152CarrySeparation.NeutralRunInverse.aligned A l r≠[] := by
  cases A with
  | nil => exact False.elim (hne rfl)
  | cons a A =>
    rw [aligned_cons]
    exact List.cons_ne_nil _ _

private theorem aligned_head_value (A : List Nat) (l r : Nat) (hne : A≠[]) :
    (N152CarrySeparation.NeutralRunInverse.aligned A l r).headD 0=
      (A.headD 0+l)%10+(A.headD 0+exitCarry A.tail.reverse r)%10 := by
  cases A with
  | nil => exact False.elim (hne rfl)
  | cons a A =>
    simp only [aligned_cons,List.headD_cons,List.tail_cons]

private theorem phase8_nonempty (W : List Nat) (w : Nat) (hne : W≠[]) :
    phase8Prefix W w≠[] := by
  cases W with
  | nil => exact False.elim (hne rfl)
  | cons a W =>
    simp only [phase8Prefix,digits,List.cons_append,List.zipWith_cons_cons,
      List.cons_ne_nil]
    exact List.cons_ne_nil _ _

private theorem phase8_head_value (W : List Nat) (w : Nat) (hne : W≠[]) :
    (phase8Prefix W w).headD 0=
      (W.headD 0+1)%10+(7+exitCarry W.reverse 0) := by
  cases W with
  | nil => exact False.elim (hne rfl)
  | cons a W =>
    simp only [phase8Prefix,digits,List.cons_append,List.zipWith_cons_cons,
      List.headD_cons]

private theorem phase10_nonempty (R : List Nat) (z : Nat) (hne : R≠[]) :
    phase10Prefix R z≠[] := by
  cases R with
  | nil => exact False.elim (hne rfl)
  | cons a R =>
    simp only [phase10Prefix,digits,List.cons_append,List.zipWith_cons_cons,
      List.cons_ne_nil]
    exact List.cons_ne_nil _ _

private theorem phase10_head_value (R : List Nat) (z : Nat) (hne : R≠[]) :
    (phase10Prefix R z).headD 0=
      R.headD 0%10+(6+exitCarry R.reverse ((z+1)/10)) := by
  cases R with
  | nil => exact False.elim (hne rfl)
  | cons a R =>
    simp only [phase10Prefix,digits,List.cons_append,List.zipWith_cons_cons,
      List.headD_cons,Nat.add_zero]

private theorem two_heads_force_small_target
    (t a b d e w l r s : Nat)
    (ha : a≤1) (hb : b≤1) (hd : d≤1) (he : e≤1)
    (ht : t=10 ∨ t=15)
    (hw : w=t%10+(t+a)%10)
    (hl : l=(w+1)%10+7+(w+b)/10)
    (hguard : (l+d)/10=1)
    (hr : r=(l+1)%10+(l+d)%10)
    (hs : s=r%10+6+(r+e)/10) : s≤8 := by
  rcases ht with ht|ht
  · subst t
    have hm : (10+a)%10=a := by omega
    have hw' : w=a := by
      simpa only [Nat.reduceMod,hm,Nat.zero_add] using hw
    have hq : (w+b)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm' : (w+1)%10=w+1 := Nat.mod_eq_of_lt (by omega)
    rw [hq,hm'] at hl
    have hl9 : l=9 := by omega
    have hd1 : d=1 := by omega
    rw [hl9,hd1] at hr
    change r=0 at hr
    rw [hr] at hs
    have heq : e/10=0 := Nat.div_eq_of_lt (by omega)
    simp only [Nat.reduceMod,Nat.zero_add,heq,Nat.add_zero] at hs
    omega
  · subst t
    have hm : (15+a)%10=5+a := by omega
    rw [hm] at hw
    simp only [Nat.reduceMod] at hw
    have hw' : w=10+a := by omega
    have hq : (w+b)/10=1 := by omega
    have hm' : (w+1)%10=1+a := by omega
    rw [hq,hm'] at hl
    have hl' : l=9+a := by omega
    have hrbound : r≤2 := by
      by_cases ha0 : a=0
      · have hl9 : l=9 := by omega
        have hd1 : d=1 := by omega
        rw [hl9,hd1] at hr
        change r=0 at hr
        omega
      · have ha1 : a=1 := by omega
        have hl10 : l=10 := by omega
        have hmd : (10+d)%10=d := by omega
        rw [hl10,hmd] at hr
        change r=1+d at hr
        omega
    have hrm : r%10=r := Nat.mod_eq_of_lt (by omega)
    have hrq : (r+e)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hrm,hrq] at hs
    omega

/-- The two reverse guards are carried by the same complete prefix chain. -/
theorem shared_reverse_guards_head_exclusions
    (T : List Nat) (w z : Nat) (hz : (z+1)/10≤1)
    (hT : bounded T) (hTr : exitCarry T.reverse 0=1)
    (hW : bounded (aligned T 0 0))
    (hL : bounded (phase8Prefix (aligned T 0 0) w))
    (hLr : exitCarry (phase8Prefix (aligned T 0 0) w).reverse 1=1)
    (hR : bounded (aligned (phase8Prefix (aligned T 0 0) w) 1 1))
    (hS : bounded (phase10Prefix
      (aligned (phase8Prefix (aligned T 0 0) w) 1 1) z))
    (hSr : exitCarry (phase10Prefix
      (aligned (phase8Prefix (aligned T 0 0) w) 1 1) z).reverse 1=1) :
    T≠[] ∧ 10≤T.headD 0 ∧ T.headD 0≠10 ∧ T.headD 0≠15 := by
  have ht := phase8_reverse_one_head_at_least_ten T w hT hTr hW hL hLr
  let W := aligned T 0 0
  let L := phase8Prefix W w
  let R := aligned L 1 1
  let S := phase10Prefix R z
  change bounded W at hW
  change bounded L at hL
  change exitCarry L.reverse 1=1 at hLr
  change bounded R at hR
  change bounded S at hS
  change exitCarry S.reverse 1=1 at hSr
  have hWne : W≠[] := aligned_nonempty T 0 0 ht.1
  have hLne : L≠[] := phase8_nonempty W w hWne
  have hRne : R≠[] := aligned_nonempty L 1 1 hLne
  have hSne : S≠[] := phase10_nonempty R z hRne
  let a := exitCarry T.tail.reverse 0
  let b := exitCarry W.tail.reverse 0
  let d := exitCarry L.tail.reverse 1
  let e := exitCarry R.tail.reverse ((z+1)/10)
  let f := exitCarry S.tail.reverse 1
  have ha : a≤1 :=
    exit_bound T.tail.reverse 0 (by decide)
      (by simpa [bounded] using tail_bounded T hT)
  have hb : b≤1 :=
    exit_bound W.tail.reverse 0 (by decide)
      (by simpa [bounded] using tail_bounded W hW)
  have hd : d≤1 :=
    exit_bound L.tail.reverse 1 (by decide)
      (by simpa [bounded] using tail_bounded L hL)
  have he : e≤1 :=
    exit_bound R.tail.reverse ((z+1)/10) hz
      (by simpa [bounded] using tail_bounded R hR)
  have hf : f≤1 :=
    exit_bound S.tail.reverse 1 (by decide)
      (by simpa [bounded] using tail_bounded S hS)
  have hw : W.headD 0=T.headD 0%10+(T.headD 0+a)%10 := by
    simpa only [Nat.add_zero] using aligned_head_value T 0 0 ht.1
  have hl : L.headD 0=(W.headD 0+1)%10+7+(W.headD 0+b)/10 := by
    have hx := phase8_head_value W w hWne
    rw [reverse_head_exit W 0 hWne] at hx
    change L.headD 0=(W.headD 0+1)%10+(7+(W.headD 0+b)/10) at hx
    simpa only [Nat.add_assoc] using hx
  have hguard : (L.headD 0+d)/10=1 := by
    rw [reverse_head_exit L 1 hLne] at hLr
    exact hLr
  have hr : R.headD 0=(L.headD 0+1)%10+(L.headD 0+d)%10 :=
    aligned_head_value L 1 1 hLne
  have hs : S.headD 0=R.headD 0%10+6+(R.headD 0+e)/10 := by
    have hx := phase10_head_value R z hRne
    rw [reverse_head_exit R ((z+1)/10) hRne] at hx
    change S.headD 0=R.headD 0%10+(6+(R.headD 0+e)/10) at hx
    simpa only [Nat.add_assoc] using hx
  have hfinal : (S.headD 0+f)/10=1 := by
    rw [reverse_head_exit S 1 hSne] at hSr
    exact hSr
  have hno : ¬ (T.headD 0=10 ∨ T.headD 0=15) := by
    intro hbad
    have hsbound := two_heads_force_small_target
      (T.headD 0) a b d e (W.headD 0) (L.headD 0) (R.headD 0) (S.headD 0)
      ha hb hd he hbad hw hl hguard hr hs
    omega
  exact ⟨ht.1,ht.2,(fun hx => hno (Or.inl hx)),(fun hx => hno (Or.inr hx))⟩

end LatePrefixHeadExclusion

/-- The phase-ten source and the following reverse guard belong to the
same returning family. Both terminal alternatives retain their actual inlet. -/
theorem returning_phase10_shared_prefix_head_exclusions
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (T : List Nat) (w z : Nat) (hz : z=5 ∨ z=14)
    (hT : bounded T) (hTr : exitCarry T.reverse 0=1)
    (hW : bounded (aligned T 0 0))
    (hL : bounded (phase8Prefix (aligned T 0 0) w))
    (hLr : exitCarry (phase8Prefix (aligned T 0 0) w).reverse 1=1)
    (hrow10 : Q 10=aligned (phase8Prefix (aligned T 0 0) w) 1 1++[z,14]) :
    T≠[] ∧ 10≤T.headD 0 ∧ T.headD 0≠10 ∧ T.headD 0≠15 := by
  let R := aligned (phase8Prefix (aligned T 0 0) w) 1 1
  have hnext := returning_phase10_five_or_fourteen_prefix Q h R z hz hrow10
  rcases hnext with ⟨hR,_,hS,hSr,_⟩
  have hzbit : (z+1)/10≤1 := by
    rcases hz with rfl|rfl <;> decide
  exact LatePrefixHeadExclusion.shared_reverse_guards_head_exclusions
    T w z hzbit hT hTr hW hL hLr hR hS hSr

#print axioms LatePrefixHeadExclusion.shared_reverse_guards_head_exclusions
#print axioms returning_phase10_shared_prefix_head_exclusions
end UniformCapLeftTailDynamics
