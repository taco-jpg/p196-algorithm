import P196.Boundaries.UniformCaps.UniformCapGluing.Core
import P196.Boundaries.UniformCaps.NeutralNineCap.Arithmetic
import P196.Boundaries.UniformCaps.NeutralNineCap.CarryFlipArithmetic

/-! Exact neutral-nine head, actual-carry, and original-phase laws.
This canonical module combines the reviewed proof components so the
entire result is compiled and kernel-replayed together. -/

/- Component: Head -/

/-! Nonresetting neutral-nine collars for the original literal frame interface.
The two directional carries are forced to be complementary; they are not the
equal reset carry used by the nonneutral uniform-cap family. -/
namespace NeutralNineCap
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- A complete accepted neutral-collar edge forces the ACTUAL inward high
carry to oppose the low inlet, and gives the exact emitted head. -/
theorem accepted_head_equations (f : CapFrame) (H m : Bool)
    (c x y : Nat) (T Z : List Nat)
    (hc : c≤1) (hh : f.highIn≤1)
    (hH : f.highLeft0.length=if H then 1 else 0)
    (hm : f.targetLeft.length=if m then 1 else 0)
    (ha : Accept (rightFrame f c (9*c) 9)
      (9::9::x::T) (9::9::y::Z)) :
    c+(x+exitCarry T.reverse f.highIn)/10=1 ∧
    (if m then 9 else y)=(x+c)%10+
      (if H then 9*c else (x+exitCarry T.reverse f.highIn)%10) := by
  let b := exitCarry T.reverse f.highIn
  let h := (x+b)/10
  have hx : x≤18 := ha.1 x (by simp)
  have ht : bounded T.reverse := by
    intro a ham
    exact ha.1 a (by simp [List.mem_reverse.mp ham])
  have hb : b≤1 := exit_bound T.reverse f.highIn hh ht
  have hhb : h≤1 := by dsimp [h]; omega
  have hnc := nine_carry c hc
  have hnh := nine_carry h hhb
  have hlo : digits (9::9::x::T) c =
      (9+c)%10::(9+c)%10::(x+c)%10::digits T ((x+c)/10) := by
    simp only [digits,hnc]
  have hhi : (digits (9::9::x::T).reverse f.highIn).reverse =
      (9+h)%10::(9+h)%10::(x+b)%10::(digits T.reverse f.highIn).reverse := by
    simp only [List.reverse_cons,digits_append,exit_append,digits,exitCarry,
      List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.singleton_append,hnh,b,h]
  have hp1 := congrArg (fun A : List Nat => A.getD 1 0) ha.2.2.1
  have hp2 := congrArg (fun A : List Nat => A.getD 2 0) ha.2.2.1
  have hpair : (9+c)%10+(9+h)%10=9 ∧
      (if m then 9 else y)=(x+c)%10+
        (if H then (9+h)%10 else (x+b)%10) := by
    cases H <;> cases m <;>
      simp only [frameWindow,rightFrame,window,ite_self,hlo,hhi,hH,hm,
        Bool.false_eq_true,↓reduceIte,List.replicate_zero,List.replicate_succ,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.getD_cons_succ,List.getD_cons_zero] at hp1 hp2 ⊢
    all_goals exact ⟨hp1,hp2.symm⟩
  have hopp : c+h=1 := by
    have hp := hpair.1
    have hc' : c=0 ∨ c=1 := by omega
    have hh' : h=0 ∨ h=1 := by omega
    rcases hc' with hc0|hc1 <;> rcases hh' with hh0|hh1 <;> omega
  have hd : (9+h)%10=9*c := by
    have hc' : c=0 ∨ c=1 := by omega
    rcases hc' with rfl|rfl <;> omega
  refine ⟨hopp,?_⟩
  simpa only [hd] using hpair.2

theorem moving_shifted_head_is_nine (f : CapFrame) (c x y : Nat) (T Z : List Nat)
    (hc : c≤1) (hh : f.highIn≤1)
    (hH : f.highLeft0.length=1) (hm : f.targetLeft.length=1)
    (ha : Accept (rightFrame f c (9*c) 9) (9::9::x::T) (9::9::y::Z)) : x=9 := by
  have he := accepted_head_equations f true true c x y T Z hc hh hH hm ha
  have hx : x≤18 := ha.1 x (by simp)
  have ht : bounded T.reverse := by
    intro a ham
    exact ha.1 a (by simp [List.mem_reverse.mp ham])
  have hb := exit_bound T.reverse f.highIn hh ht
  exact ((shifted_head_iff x c _ hx hc hb he.1).1).mp he.2.symm

theorem moving_unshifted_head_options (f : CapFrame) (c x y : Nat) (T Z : List Nat)
    (hc : c≤1) (hh : f.highIn≤1)
    (hH : f.highLeft0.length=0) (hm : f.targetLeft.length=1)
    (ha : Accept (rightFrame f c (9*c) 9) (9::9::x::T) (9::9::y::Z)) :
    x=9 ∨ (x=4 ∧ exitCarry T.reverse f.highIn=0) ∨
      (x=14 ∧ exitCarry T.reverse f.highIn=1) := by
  have he := accepted_head_equations f false true c x y T Z hc hh hH hm ha
  have hx : x≤18 := ha.1 x (by simp)
  have ht : bounded T.reverse := by
    intro a ham
    exact ha.1 a (by simp [List.mem_reverse.mp ham])
  have hb := exit_bound T.reverse f.highIn hh ht
  exact ((shifted_head_iff x c _ hx hc hb he.1).2).mp he.2.symm

#print axioms accepted_head_equations
#print axioms moving_shifted_head_is_nine
#print axioms moving_unshifted_head_options
end NeutralNineCap

/- Component: CarryFlip -/

namespace NeutralNineCap
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private theorem neutral_prefix_window (f : CapFrame) (c : Nat) (Q : List Nat)
    (hc : c≤1) (hH : f.highLeft0.length=1)
    (hopp : c+exitCarry Q.reverse f.highIn=1) :
    frameWindow (rightFrame f c (9*c) 9) (9::Q) =
      9::frameWindow (rightFrame f c (9*c) 9) Q := by
  let h := exitCarry Q.reverse f.highIn
  have hh : h≤1 := by dsimp [h]; omega
  have hnc := nine_carry c hc
  have hnh := nine_carry h hh
  have hd : (9+h)%10=9*c := by
    have hcv : c=0 ∨ c=1 := by omega
    rcases hcv with rfl|rfl <;> dsimp [h] at * <;> omega
  have hs : (9+c)%10+9*c=9 := by
    have hcv : c=0 ∨ c=1 := by omega
    rcases hcv with rfl|rfl <;> decide
  have hhi : (digits (9::Q).reverse f.highIn).reverse =
      (9+h)%10 :: (digits Q.reverse f.highIn).reverse := by
    simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,h]
  have hlo : exitCarry (9::Q) c=exitCarry Q c := by
    simp only [exitCarry,hnc]
  simp only [frameWindow,rightFrame,window,ite_self,hH,
    List.replicate_succ,List.replicate_zero,List.nil_append,hhi,hlo,digits,hnc,
    List.cons_append,List.zipWith_cons_cons,hd,hs]

private theorem peel_neutral_head (f : CapFrame) (c : Nat) (Q Z : List Nat)
    (hc : c≤1) (hH : f.highLeft0.length=1) (hm : f.targetLeft.length=0)
    (hopp : c+exitCarry Q.reverse f.highIn=1)
    (ha : Accept (rightFrame f c (9*c) 9) (9::Q) (9::Z)) :
    Accept (rightFrame f c (9*c) 9) Q Z := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a ham
    exact ha.1 a (List.mem_cons_of_mem 9 ham)
  · simp only [rightFrame,ite_self]
  · have hw := ha.2.2.1
    rw [neutral_prefix_window f c Q hc hH hopp] at hw
    simp only [rightFrame,hm,List.replicate_zero,List.nil_append,List.cons_append] at hw ⊢
    exact (List.cons.inj hw).2
  · simpa only [rightFrame,exitCarry,nine_carry c hc] using ha.2.2.2

/-- At a nonmoving shifted edge, the successor's ACTUAL high exit is the
source neutral low inlet, for every binary successor inlet. The sole
exceptional source class is the wholly9 cap; original border exclusions
can discharge that class separately. -/
theorem accepted_nonnine_carry_flip (f : CapFrame) (c nextIn : Nat)
    (R Z : List Nat) (hc : c≤1) (hh : f.highIn≤1) (hn : nextIn≤1)
    (hH : f.highLeft0.length=1) (hm : f.targetLeft.length=0)
    (hwidth : R.length=Z.length) (hZ : bounded Z)
    (hnonnine : R≠List.replicate R.length 9)
    (ha : Accept (rightFrame f c (9*c) 9) ([9,9]++R) ([9,9]++Z)) :
    exitCarry Z.reverse nextIn=c := by
  induction R generalizing Z with
  | nil => simp at hnonnine
  | cons x T ih =>
    cases Z with
    | nil => simp at hwidth
    | cons y U =>
      have he := accepted_head_equations f true false c x y T U hc hh hH hm ha
      have hx : x≤18 := ha.1 x (by simp)
      have hT : bounded T.reverse := by
        intro a ham
        exact ha.1 a (by simp [List.mem_reverse.mp ham])
      have hU : bounded U := by
        intro a ham
        exact hZ a (List.mem_cons_of_mem y ham)
      have hUr : bounded U.reverse := by
        intro a ham
        exact hU a (List.mem_reverse.mp ham)
      have hb := exit_bound T.reverse f.highIn hh hT
      have hk := exit_bound U.reverse nextIn hn hUr
      by_cases hxn : x=9
      · subst x
        have hy : y=9 := by
          have hv := he.2
          have hcv : c=0 ∨ c=1 := by omega
          rcases hcv with rfl|rfl <;> simpa using hv
        subst y
        have hnt : T≠List.replicate T.length 9 := by
          intro ht
          apply hnonnine
          simpa only [List.length_cons,List.replicate_succ] using congrArg (List.cons 9) ht
        have hop : c+exitCarry (9::9::T).reverse f.highIn=1 := by
          have hv := he.1
          simp only [nine_carry _ hb] at hv
          simpa only [List.reverse_cons,exit_append,exitCarry,nine_carry _ hb] using hv
        have hp := peel_neutral_head f c (9::9::T) (9::9::U) hc hH hm hop ha
        have hwt : T.length=U.length := by simpa using hwidth
        have hrec := ih U hwt hU hnt hp
        simp only [List.reverse_cons,exit_append,exitCarry,hrec,nine_carry c hc]
      · have hy : y=(x+c)%10+9*c := he.2
        have hf := nonnine_head_flip x c _ _ hx hc hb hk he.1 hxn
        simpa only [List.reverse_cons,exit_append,exitCarry,hy] using hf

#print axioms accepted_nonnine_carry_flip
end NeutralNineCap

/- Component: PureNine -/

/-! The actual right exterior excludes a completely neutral source cap at
every original nonmoving even phase. This supplies the nonempty-defect
premise for the independently proved first-defect carry flip. -/
namespace NeutralNineCap

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.RepairedUniform
open N76UniformCapGluing N76LiteralBridge

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private theorem zip_replicate_terminal (n a b d : Nat) :
    List.zipWith (·+·) (List.replicate n a ++ [d]) (List.replicate (n+1) b) =
      List.replicate n (a+b) ++ [d+b] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [List.replicate_succ, List.cons_append, List.zipWith_cons_cons] using
      congrArg (List.cons (a+b)) ih

private theorem zip_shifted_terminal (n a b p d : Nat) :
    List.zipWith (·+·) (List.replicate (n+2) a ++ [d])
      ([p] ++ List.replicate (n+2) b) =
      (a+p) :: (List.replicate (n+1) (a+b) ++ [d+b]) := by
  change (a+p) :: List.zipWith (·+·)
      (List.replicate (n+1) a ++ [d]) (List.replicate (n+2) b) = _
  rw [zip_replicate_terminal (n+1) a b d]

/-- Both directional normalizations are actual. A neutral source forces
opposite carry ports; the final raw output is the genuine low exterior
digit plus the high neutral digit. -/
theorem pure_nine_terminal (f : CapFrame) (c n : Nat) (Z : List Nat)
    (ell0 ell1 v : Nat) (hc : c≤1) (hh : f.highIn≤1)
    (hH : f.highLeft0.length=1)
    (hR0 : f.highRight0=[]) (hR1 : f.highRight1=[])
    (hL0 : f.lowHead0=[ell0]) (hL1 : f.lowHead1=[ell1])
    (hm : f.targetLeft=[]) (hv : f.targetRight=[v])
    (ha : Accept (rightFrame f c (9*c) 9)
      (List.replicate (n+2) 9) (9::9::Z)) :
    c+f.highIn=1 ∧ (if c=0 then ell0 else ell1)+9*c=v := by
  let d := if c=0 then ell0 else ell1
  have hw : frameWindow (rightFrame f c (9*c) 9) (List.replicate (n+2) 9) =
      ((9+c)%10+9*c) ::
        (List.replicate (n+1) ((9+c)%10+(9+f.highIn)%10) ++
          [d+(9+f.highIn)%10]) := by
    simp only [frameWindow, rightFrame, window, List.reverse_replicate,
      digits_rep 9 c (n+2) (nine_carry c hc),
      digits_rep 9 f.highIn (n+2) (nine_carry f.highIn hh),
      exit_rep 9 c (n+2) (nine_carry c hc),
      exit_rep 9 f.highIn (n+2) (nine_carry f.highIn hh),
      hH, hR0, hR1, hL0, hL1, ite_self, List.append_nil]
    by_cases hc0 : c=0
    · simp only [hc0, if_pos rfl, d]
      exact zip_shifted_terminal n _ _ _ _
    · simp only [hc0, if_false, d]
      exact zip_shifted_terminal n _ _ _ _
  have he := ha.2.2.1
  rw [hw] at he
  simp only [rightFrame, hm, List.length_nil, List.replicate_zero, List.nil_append, hv] at he
  have hpair := congrArg (fun A : List Nat => A.getD 1 0) he
  simp only [List.getD_cons_succ, List.replicate_succ, List.cons_append,
    List.getD_cons_zero] at hpair
  have hlast := congrArg List.getLast? he
  have ht : d+(9+f.highIn)%10=v := by simpa [List.getLast?_cons] using hlast
  have hopp : c+f.highIn=1 := by
    have hc' : c=0 ∨ c=1 := by omega
    have hh' : f.highIn=0 ∨ f.highIn=1 := by omega
    rcases hc' with h0|h1 <;> rcases hh' with g0|g1 <;> omega
  have hd : (9+f.highIn)%10=9*c := by
    have hc' : c=0 ∨ c=1 := by omega
    rcases hc' with h0|h1 <;> omega
  exact ⟨hopp, by simpa only [hd, d] using ht⟩

/-- These are the three actual right-border patterns, checked directly in
the original 76-frame table. No external parsed phase list is assumed. -/
private theorem even_nonmoving_table : ∀ t : Fin 76,
    t.val%2=0 → (tableFrame t.val).targetLeft=[] →
    (tableFrame t.val).highLeft0.length=1 ∧
    (tableFrame t.val).highRight0=[] ∧
    (tableFrame t.val).highRight1=[] ∧
    (((tableFrame t.val).highIn=1 ∧
       (tableFrame t.val).lowHead0=[0] ∧
       (tableFrame t.val).lowHead1=[1] ∧
       ((tableFrame t.val).targetRight=[2] ∨ (tableFrame t.val).targetRight=[5])) ∨
      ((tableFrame t.val).highIn=0 ∧
       (tableFrame t.val).lowHead0=[4] ∧
       (tableFrame t.val).lowHead1=[5] ∧
       (tableFrame t.val).targetRight=[5])) := by
  decide +kernel

/-- Every accepted neutral right collar at a nonmoving even phase contains
a non-nine source coefficient, regardless of cap width or target cap. -/
theorem no_pure_nine_right (t c n : Nat) (Z : List Nat) (ht : t<76)
    (heven : t%2=0) (hmove : (tableFrame t).targetLeft=[]) (hc : c≤1) :
    ¬ Accept (rightFrame (tableFrame t) c (9*c) 9)
      (List.replicate (n+2) 9) (9::9::Z) := by
  intro ha
  obtain ⟨hH,hR0,hR1,hpatterns⟩ := even_nonmoving_table ⟨t,ht⟩ heven hmove
  rcases hpatterns with ⟨hh,hL0,hL1,hv|hv⟩ | ⟨hh,hL0,hL1,hv⟩
  · change (tableFrame t).highIn=1 at hh
    have h := pure_nine_terminal (tableFrame t) c n Z 0 1 2 hc (by rw [hh]; decide)
      hH hR0 hR1 hL0 hL1 hmove hv ha
    have hop := h.1
    rw [hh] at hop
    have hz : c=0 := by omega
    simpa [hz] using h.2
  · change (tableFrame t).highIn=1 at hh
    have h := pure_nine_terminal (tableFrame t) c n Z 0 1 5 hc (by rw [hh]; decide)
      hH hR0 hR1 hL0 hL1 hmove hv ha
    have hop := h.1
    rw [hh] at hop
    have hz : c=0 := by omega
    simpa [hz] using h.2
  · change (tableFrame t).highIn=0 at hh
    have h := pure_nine_terminal (tableFrame t) c n Z 4 5 5 hc (by rw [hh]; decide)
      hH hR0 hR1 hL0 hL1 hmove hv ha
    have hop := h.1
    rw [hh] at hop
    have hz : c=1 := by omega
    simpa [hz] using h.2

/-- Manifest-facing name for the original nonmoving-even all-width result. -/
theorem original_nonmoving_even_not_pure_nine (t c n : Nat) (Z : List Nat)
    (ht : t<76) (heven : t%2=0) (hmove : (tableFrame t).targetLeft=[]) (hc : c≤1) :
    ¬ Accept (rightFrame (tableFrame t) c (9*c) 9)
      (List.replicate (n+2) 9) (9::9::Z) :=
  no_pure_nine_right t c n Z ht heven hmove hc

end NeutralNineCap

#print axioms NeutralNineCap.pure_nine_terminal
#print axioms NeutralNineCap.no_pure_nine_right
#print axioms NeutralNineCap.original_nonmoving_even_not_pure_nine

/- Component: PhaseFacts -/

/-! Exact phase-set binding for the neutral-nine head restrictions.
All membership characterizations inspect the original tableFrame data in
Lean; parsed external tables are not premises. -/
namespace NeutralNineCap

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def shiftedMovingPhases : List Nat := [22,30,60,68]
def unshiftedMovingPhases : List Nat := [7,15,37,45,53,75]
def nonmovingEvenPhases : List Nat :=
  [0,2,4,6,8,10,12,14,16,18,20,24,26,28,32,34,36,38,40,42,44,46,
   48,50,52,54,56,58,62,64,66,70,72,74]

private theorem phase_table : ∀ t : Fin 76,
    (tableFrame t.val).highLeft0.length=1-t.val%2 ∧
    ((t.val∈shiftedMovingPhases) ↔
      (tableFrame t.val).highLeft0.length=1 ∧ (tableFrame t.val).targetLeft.length=1) ∧
    ((t.val∈unshiftedMovingPhases) ↔
      (tableFrame t.val).highLeft0.length=0 ∧ (tableFrame t.val).targetLeft.length=1) ∧
    ((t.val∈nonmovingEvenPhases) ↔
      t.val%2=0 ∧ (tableFrame t.val).targetLeft.length=0) := by
  decide +kernel

theorem original_high_in_le (t : Nat) (ht : t<76) : (tableFrame t).highIn≤1 := by
  unfold tableFrame
  rw [← N76Construction.WidthFour.frames_checked ⟨t,ht⟩]
  exact N76CycleLift.highInlet_le t 0 (by decide)

theorem original_high_left_length (t : Nat) (ht : t<76) :
    (tableFrame t).highLeft0.length=1-t%2 :=
  (phase_table ⟨t,ht⟩).1

theorem shifted_moving_phase_iff (t : Nat) (ht : t<76) :
    t∈shiftedMovingPhases ↔
      (tableFrame t).highLeft0.length=1 ∧ (tableFrame t).targetLeft.length=1 :=
  (phase_table ⟨t,ht⟩).2.1

theorem unshifted_moving_phase_iff (t : Nat) (ht : t<76) :
    t∈unshiftedMovingPhases ↔
      (tableFrame t).highLeft0.length=0 ∧ (tableFrame t).targetLeft.length=1 :=
  (phase_table ⟨t,ht⟩).2.2.1

theorem nonmoving_even_phase_iff (t : Nat) (ht : t<76) :
    t∈nonmovingEvenPhases ↔ t%2=0 ∧ (tableFrame t).targetLeft=[] := by
  simpa only [List.length_eq_zero_iff] using (phase_table ⟨t,ht⟩).2.2.2

theorem phase_counts : shiftedMovingPhases.length=4 ∧
    unshiftedMovingPhases.length=6 ∧ nonmovingEvenPhases.length=34 := by decide

theorem phase_sets_nodup : shiftedMovingPhases.Nodup ∧
    unshiftedMovingPhases.Nodup ∧ nonmovingEvenPhases.Nodup := by decide

theorem original_nonmoving_even_lengths (t : Nat) (ht : t<76)
    (hp : t∈nonmovingEvenPhases) :
    (tableFrame t).highLeft0.length=1 ∧ (tableFrame t).targetLeft.length=0 := by
  have he := (phase_table ⟨t,ht⟩).2.2.2.mp hp
  refine ⟨?_,he.2⟩
  rw [original_high_left_length t ht, he.1]

/-- The four shifted moving phases force the first physical cap cell to9. -/
theorem original_shifted_moving_head_is_nine (t c x y : Nat) (T Z : List Nat)
    (ht : t<76) (hp : t∈shiftedMovingPhases) (hc : c≤1)
    (ha : Accept (rightFrame (tableFrame t) c (9*c) 9)
      (9::9::x::T) (9::9::y::Z)) : x=9 := by
  obtain ⟨hH,hm⟩ := (shifted_moving_phase_iff t ht).mp hp
  exact moving_shifted_head_is_nine (tableFrame t) c x y T Z hc
    (original_high_in_le t ht) hH hm ha

/-- The six unshifted moving phases retain precisely the two exceptional
first-cell options, with the actual tail carry attached to each option. -/
theorem original_unshifted_moving_head_options (t c x y : Nat) (T Z : List Nat)
    (ht : t<76) (hp : t∈unshiftedMovingPhases) (hc : c≤1)
    (ha : Accept (rightFrame (tableFrame t) c (9*c) 9)
      (9::9::x::T) (9::9::y::Z)) :
    x=9 ∨ (x=4 ∧ exitCarry T.reverse (tableFrame t).highIn=0) ∨
      (x=14 ∧ exitCarry T.reverse (tableFrame t).highIn=1) := by
  obtain ⟨hH,hm⟩ := (unshifted_moving_phase_iff t ht).mp hp
  exact moving_unshifted_head_options (tableFrame t) c x y T Z hc
    (original_high_in_le t ht) hH hm ha

end NeutralNineCap

#print axioms NeutralNineCap.shifted_moving_phase_iff
#print axioms NeutralNineCap.original_high_in_le
#print axioms NeutralNineCap.unshifted_moving_phase_iff
#print axioms NeutralNineCap.nonmoving_even_phase_iff
#print axioms NeutralNineCap.phase_counts
#print axioms NeutralNineCap.phase_sets_nodup
#print axioms NeutralNineCap.original_nonmoving_even_lengths
#print axioms NeutralNineCap.original_shifted_moving_head_is_nine
#print axioms NeutralNineCap.original_unshifted_moving_head_options

/- Component: OriginalRules -/

/-! Original-frame carry rules for the neutral-nine candidate constructor.
The nonneutral-defect premise is discharged using the actual physical
right exterior, and the final equation includes both neutral collar cells. -/
namespace NeutralNineCap

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- At every original nonmoving even phase, complete right-cap acceptance
forces the successor's actual high exit to equal the source low inlet.
The result permits either binary successor inlet. -/
theorem original_nonmoving_even_carry_flip (t c nextIn : Nat) (R Z : List Nat)
    (ht : t<76) (hp : t∈nonmovingEvenPhases) (hc : c≤1) (hn : nextIn≤1)
    (hwidth : R.length=Z.length) (hZ : bounded Z)
    (ha : Accept (rightFrame (tableFrame t) c (9*c) 9)
      ([9,9]++R) ([9,9]++Z)) :
    exitCarry Z.reverse nextIn=c := by
  obtain ⟨heven,hmove⟩ := (nonmoving_even_phase_iff t ht).mp hp
  obtain ⟨hH,hm⟩ := original_nonmoving_even_lengths t ht hp
  have hnon : R≠List.replicate R.length 9 := by
    intro hr
    have hsource : [9,9]++R=List.replicate (R.length+2) 9 := by
      calc
        [9,9]++R=[9,9]++List.replicate R.length 9 :=
          congrArg (fun S : List Nat => [9,9]++S) hr
        _=List.replicate (R.length+2) 9 := rfl
    have hbad := ha
    rw [hsource] at hbad
    exact original_nonmoving_even_not_pure_nine t c R.length Z ht heven hmove hc hbad
  exact accepted_nonnine_carry_flip (tableFrame t) c nextIn R Z hc
    (original_high_in_le t ht) hn hH hm hwidth hZ hnon ha

/-- The next neutral low inlet is the complement of the actual high exit
through the complete successor collar. Thus the 34 nonmoving even phases
per76-step lap impose genuine carry flips on the candidate model. -/
theorem actual_neutral_inlet_flip (t c nextIn : Nat) (R Z : List Nat)
    (ht : t<76) (hp : t∈nonmovingEvenPhases) (hc : c≤1) (hn : nextIn≤1)
    (hwidth : R.length=Z.length) (hZ : bounded Z)
    (ha : Accept (rightFrame (tableFrame t) c (9*c) 9)
      ([9,9]++R) ([9,9]++Z)) :
    1-exitCarry ([9,9]++Z).reverse nextIn=1-c := by
  have hh := original_nonmoving_even_carry_flip t c nextIn R Z ht hp hc hn hwidth hZ ha
  rw [List.reverse_append, exit_append, hh]
  change 1-exitCarry [9,9] c=1-c
  simp only [exitCarry,nine_carry c hc]

/-- The actual228-phase schedule contains exactly102 instances of the
proved original nonmoving-even rule. -/
theorem original_carry_flip_phase_count :
    ((List.range 228).filter (fun t => decide (t%76∈nonmovingEvenPhases))).length=102 := by
  decide +kernel

end NeutralNineCap

#print axioms NeutralNineCap.original_nonmoving_even_carry_flip
#print axioms NeutralNineCap.actual_neutral_inlet_flip
#print axioms NeutralNineCap.original_carry_flip_phase_count
