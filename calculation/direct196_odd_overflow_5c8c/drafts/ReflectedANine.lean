import P196.Direct196Overflow.ReflectedRun
import P196.Direct196Overflow.ZeroGapANine
import P196.Direct196Overflow.RegularFullOddOverflow

/-!
Exact target-half language for the complete A nine-run predecessor.
Two fixed sevens are followed by a nonempty half of the existing symmetric
state00 return. The ordinary first-hit binding reuses the accepted full
word theorem, including its original clock, width, and absence hypothesis.
-/
namespace Direct196Overflow.ReflectedANine
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open RegularInverse ReflectedRun
open ZeroGapBFull (Edge)
open P196.Agent9.InverseFibers (mirror)
abbrev BaseState := ZeroGapBSecond.State

inductive TargetState
  | start
  | second
  | empty
  | middle (s : BaseState × BaseState)
  deriving DecidableEq

def TargetEdge : TargetState → Nat → TargetState → Prop
  | .start, a, .second => a = 7
  | .second, a, .empty => a = 7
  | .empty, a, .middle s =>
      HalfEdge Edge (ZeroGapBSecond.State.s00,ZeroGapBSecond.State.s00) a s
  | .middle s, a, .middle t => HalfEdge Edge s a t
  | _, _, _ => False

def TargetFinal : TargetState → Prop
  | .middle s => HalfFinal s
  | _ => False

private theorem accepts_cons_iff {Q : Type}
    (E : Q → Nat → Q → Prop) (F : Q → Prop)
    (s : Q) (a : Nat) (xs : List Nat) :
    Accepts E F s (a :: xs) ↔ ∃ t, E s a t ∧ Accepts E F t xs := by
  constructor
  · rintro ⟨z, ⟨t,he,hr⟩, hf⟩
    exact ⟨t,he,z,hr,hf⟩
  · rintro ⟨t,he,z,hr,hf⟩
    exact ⟨z,⟨t,he,hr⟩,hf⟩

private theorem run_middle_iff (xs : List Nat)
    (s : BaseState × BaseState) (z : TargetState) :
    Run TargetEdge (.middle s) xs z ↔
      ∃ t, z = .middle t ∧ Run (HalfEdge Edge) s xs t := by
  induction xs generalizing s z with
  | nil =>
      constructor
      · intro h
        change TargetState.middle s = z at h
        exact ⟨s,h.symm,rfl⟩
      · rintro ⟨t,rfl,h⟩
        change s = t at h
        subst t
        rfl
  | cons a xs ih =>
      constructor
      · rintro ⟨y,he,hr⟩
        cases y with
        | start => exact False.elim he
        | second => exact False.elim he
        | empty => exact False.elim he
        | middle p =>
            obtain ⟨t,hz,ht⟩ := (ih p z).mp hr
            exact ⟨t,hz,⟨p,he,ht⟩⟩
      · rintro ⟨t,rfl,⟨p,he,hr⟩⟩
        exact ⟨.middle p,he,(ih p (.middle t)).mpr ⟨t,rfl,hr⟩⟩

private theorem middle_accepts_iff (xs : List Nat)
    (s : BaseState × BaseState) :
    Accepts TargetEdge TargetFinal (.middle s) xs ↔
      Accepts (HalfEdge Edge) HalfFinal s xs := by
  constructor
  · rintro ⟨z,hr,hf⟩
    obtain ⟨t,hz,ht⟩ := (run_middle_iff xs s z).mp hr
    subst z
    exact ⟨t,ht,hf⟩
  · rintro ⟨t,ht,hf⟩
    exact ⟨.middle t,(run_middle_iff xs s (.middle t)).mpr
      ⟨t,rfl,ht⟩,hf⟩

private theorem empty_accepts_iff (xs : List Nat) :
    Accepts TargetEdge TargetFinal .empty xs ↔
      1 ≤ xs.length ∧
        Accepts (HalfEdge Edge) HalfFinal (ZeroGapBSecond.State.s00,ZeroGapBSecond.State.s00) xs := by
  cases xs with
  | nil =>
      simp [Accepts, Run, TargetFinal]
  | cons a xs =>
      constructor
      · rintro ⟨z,⟨y,he,hr⟩,hf⟩
        cases y with
        | start => exact False.elim he
        | second => exact False.elim he
        | empty => exact False.elim he
        | middle s =>
            obtain ⟨t,ht,hfinal⟩ :=
              (middle_accepts_iff xs s).mp ⟨z,hr,hf⟩
            exact ⟨by simp, t, ⟨s,he,ht⟩, hfinal⟩
      · rintro ⟨_,t,⟨s,he,hr⟩,hf⟩
        exact ⟨.middle t,⟨.middle s,he,
          (run_middle_iff xs s (.middle t)).mpr ⟨t,rfl,hr⟩⟩,hf⟩

private theorem start_cons_iff (a : Nat) (xs : List Nat) :
    Accepts TargetEdge TargetFinal .start (a :: xs) ↔
      a = 7 ∧ Accepts TargetEdge TargetFinal .second xs := by
  rw [accepts_cons_iff]
  constructor
  · rintro ⟨s,he,hr⟩
    cases s with
    | start => exact False.elim he
    | second => exact ⟨he,hr⟩
    | empty => exact False.elim he
    | middle p => exact False.elim he
  · rintro ⟨he,hr⟩
    exact ⟨.second,he,hr⟩

private theorem second_cons_iff (a : Nat) (xs : List Nat) :
    Accepts TargetEdge TargetFinal .second (a :: xs) ↔
      a = 7 ∧ Accepts TargetEdge TargetFinal .empty xs := by
  rw [accepts_cons_iff]
  constructor
  · rintro ⟨s,he,hr⟩
    cases s with
    | start => exact False.elim he
    | second => exact False.elim he
    | empty => exact ⟨he,hr⟩
    | middle p => exact False.elim he
  · rintro ⟨he,hr⟩
    exact ⟨.empty,he,hr⟩

/-- Exactly two sevens and a nonempty reflected state00 return are read.
The nonempty guard retains m≥1 in the full A family. -/
theorem target_accepts_iff (ys : List Nat) :
    Accepts TargetEdge TargetFinal .start ys ↔
      ∃ u : List Nat, ys = 7 :: 7 :: u ∧ 1 ≤ u.length ∧
        Run Edge ZeroGapBSecond.State.s00 (u ++ u.reverse) ZeroGapBSecond.State.s00 := by
  cases ys with
  | nil => simp [Accepts, Run, TargetFinal]
  | cons a ys =>
      cases ys with
      | nil =>
          rw [start_cons_iff]
          simp [Accepts, Run, TargetFinal]
      | cons b u =>
          rw [start_cons_iff, second_cons_iff, empty_accepts_iff]
          constructor
          · rintro ⟨rfl,rfl,hu,hr⟩
            exact ⟨u,rfl,hu,
              (half_accepts_iff Edge u ZeroGapBSecond.State.s00 ZeroGapBSecond.State.s00).mp hr⟩
          · rintro ⟨v,hword,hv,hr⟩
            simp only [List.cons.injEq] at hword
            rcases hword with ⟨ha,hb,hu⟩
            refine ⟨ha,hb,?_,?_⟩
            · simpa only [hu] using hv
            · rw [hu]
              exact (half_accepts_iff Edge v ZeroGapBSecond.State.s00 ZeroGapBSecond.State.s00).mpr hr

/-- Reconstruct the complete target, not only its low prefix. -/
theorem mirror_target (u : List Nat) :
    mirror (7 :: 7 :: u) = 7 :: 7 :: (mirror u ++ [7,7]) := by
  simp [mirror, List.append_assoc]

private theorem reverse_eq_of_getD (v : List Nat)
    (hs : ∀ i, i < v.length →
      v.getD i 0 = v.getD (v.length - 1 - i) 0) :
    v.reverse = v := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have h := hs i hj
    simp only [List.getD_eq_getElem?_getD] at h
    have he : (v.reverse[i]?).getD 0 = (v[i]?).getD 0 := by
      rw [List.getElem?_reverse hj]
      exact h.symm
    simpa only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
      Option.getD_some] using he

/-- The accepted complete-A first-hit contract supplies this exact target
recognizer on the same canonical time-(t-3) word. No entry is assumed. -/
theorem first_hit_full_A_target_half (t m : Nat) (d : Nat → Nat)
    (ht : 102 ≤ t) (hm : 1 ≤ m)
    (hcan : Canonical (orbit 196 t) d (m + 6))
    (hp : wordPrefix (columnSum d (m + 6)) (m + 5) = ZeroGapA.target m 0)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) :
    m % 2 = 1 ∧ ∃ e : Nat → Nat, ∃ u : List Nat,
      Canonical (orbit 196 (t - 3)) e (m + 5) ∧
      DecimalDigits.carry (columnSum e (m + 5)) (m + 5) = 0 ∧
      2 * u.length = m + 1 ∧ 1 ≤ u.length ∧
      Accepts TargetEdge TargetFinal .start (7 :: 7 :: u) ∧
      wordPrefix (columnSum e (m + 5)) (m + 5) = mirror (7 :: 7 :: u) := by
  obtain ⟨hodd,e,v,he,hcarry,hlen,hrun,hword,hsym⟩ :=
    ZeroGapANine.first_hit_full_A_nine_predecessor t m d ht hm hcan hp hfirst
  have hvlen : v.length = 2 * ((m + 1) / 2) := by omega
  have hvrev : v.reverse = v := reverse_eq_of_getD v (by
    intro i hi
    simpa only [hlen] using hsym i (by omega))
  let u := v.take ((m + 1) / 2)
  have hu : 2 * u.length = m + 1 := by
    simp only [u, List.length_take, hlen]
    omega
  have hup : 1 ≤ u.length := by omega
  have hmirror : mirror u = v :=
    P196.Agent9.NoOverflowHorizon.mirror_of_symmetric_even
      v ((m + 1) / 2) hvlen hvrev
  have hloop : Run Edge ZeroGapBSecond.State.s00 (u ++ u.reverse) ZeroGapBSecond.State.s00 := by
    rw [← hmirror] at hrun
    exact hrun
  refine ⟨hodd,e,u,he,hcarry,hu,hup,
    (target_accepts_iff (7 :: 7 :: u)).mpr ⟨u,rfl,hup,hloop⟩,?_⟩
  rw [mirror_target, hmirror]
  exact hword

/-- Exact physical odd-source overflow into this complete target family.
The actual source width and canonical centre remain in the reused product. -/
theorem product_accepts_iff (w : List Nat) (k : Nat)
    (hlen : w.length = 2*k+1)
    (hw : P196.Agent2.OverflowFibers.Canonical w) :
    RegularFullOddOverflow.productAccept TargetEdge TargetFinal .start k
      (fun i => (w[i]?).getD 0) ↔
      ∃ u : List Nat, 1 ≤ u.length ∧
        Run Edge ZeroGapBSecond.State.s00 (u ++ u.reverse) ZeroGapBSecond.State.s00 ∧
        P196.Agent2.OverflowFibers.ActualOverflowFiber w.length
          (7 :: 7 :: (mirror u ++ [7,7])) w := by
  rw [RegularFullOddOverflow.productAccept_iff_actual
    TargetEdge TargetFinal .start w k hlen hw]
  constructor
  · rintro ⟨ys,hy,ha⟩
    obtain ⟨u,rfl,hu,hr⟩ := (target_accepts_iff ys).mp hy
    exact ⟨u,hu,hr,by simpa only [mirror_target] using ha⟩
  · rintro ⟨u,hu,hr,ha⟩
    exact ⟨7 :: 7 :: u,
      (target_accepts_iff _).mpr ⟨u,rfl,hu,hr⟩,
      by simpa only [mirror_target] using ha⟩

#print axioms target_accepts_iff
#print axioms mirror_target
#print axioms first_hit_full_A_target_half
#print axioms product_accepts_iff
end Direct196Overflow.ReflectedANine
