import P196.Direct196Overflow.BTwoOverflowObstruction
import P196.Direct196Overflow.ZeroGapBFull
import P196.Direct196Overflow.ReflectedRun
import P196.Agent107FoldedTransducer.Agent107TransducerOutput
import P196.Drafts.Agent9NooverflowHorizon.Agent9HorizonCounts

/-!
The actual forward path of two overflows followed by a nongrowth step
cannot end in the complete symmetric B state11 word. The three rows and
both centre emissions are coupled by their actual next-column equalities.
This module uses only necessity of accepted physical paths; it does not
construct an even-source inverse converse.
-/
namespace Direct196Overflow.BTwoOverflowActual

open DecimalDigits FoldedDecimal SevenColumnProjection
open Agent107.FoldedTransducer
open RegularInverse ReflectedRun
open ZeroGapBFull (Edge)
open P196.Agent9.InverseFibers (mirror)

set_option autoImplicit false
set_option Elab.async false

private def physical (k : Nat) (q0 q1 q2 : Nat → Nat)
    (i : Nat) (l r : ZeroGapBSecond.State) :
    BTwoOverflowObstruction.State where
  first := actualState (2 * k) q0 i
  second := actualState (2 * k + 1) q1 i
  third := actualState (2 * k + 2) q2 i
  left := l
  right := r

private theorem middle_half (v : List Nat) (k : Nat)
    (hlen : v.length = 2 * k - 2)
    (hrun : Run Edge ZeroGapBSecond.State.s11 v ZeroGapBSecond.State.s11)
    (hsym : ∀ i, i < v.length →
      v.getD i 0 = v.getD (v.length - 1 - i) 0) :
    ∃ u : List Nat, ∃ l r : ZeroGapBSecond.State,
      u.length = k - 1 ∧ v = u ++ u.reverse ∧
      Run (HalfEdge Edge) (ZeroGapBSecond.State.s11,ZeroGapBSecond.State.s11)
        u (l,r) ∧ l = r := by
  have hvrev : v.reverse = v := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have h := hsym i hj
      simp only [List.getD_eq_getElem?_getD] at h
      have he : (v.reverse[i]?).getD 0 = (v[i]?).getD 0 := by
        rw [List.getElem?_reverse hj]
        exact h.symm
      simpa only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
        Option.getD_some] using he
  let u := v.take (k - 1)
  have hu : u.length = k - 1 := by
    simp only [u, List.length_take, hlen]
    omega
  have hmirror : mirror u = v :=
    P196.Agent9.NoOverflowHorizon.mirror_of_symmetric_even v (k - 1)
      (by omega) hvrev
  have hloop : Run Edge ZeroGapBSecond.State.s11 (u ++ u.reverse)
      ZeroGapBSecond.State.s11 := by
    rw [← hmirror] at hrun
    exact hrun
  obtain ⟨⟨l,r⟩,hhalf,hmeet⟩ :=
    (half_accepts_iff Edge u ZeroGapBSecond.State.s11
      ZeroGapBSecond.State.s11).mpr hloop
  exact ⟨u,l,r,hu,hmirror.symm,hhalf,hmeet⟩

private theorem middle_coefficient (q : Nat → Nat) (k : Nat)
    (u v : List Nat) (hu : u.length = k - 1)
    (hv : v = u ++ u.reverse)
    (hp : wordPrefix q (2 * k + 2) = 2 :: 17 :: (v ++ [17,2]))
    (i : Nat) (hi : i < u.length) :
    u.getD i 0 = q (i + 2) := by
  have h := ZeroGapBWhole.prefix_value q (2 * k + 2)
    (2 :: 17 :: (v ++ [17,2])) hp (i + 2) (by omega)
  change q (i + 2) = (v ++ [17,2]).getD i 0 at h
  have hiv : i < v.length := by
    rw [hv, List.length_append, List.length_reverse]
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hiv,
    hv, List.getElem?_append_left hi] at h
  simpa only [List.getD_eq_getElem?_getD] using h.symm

private theorem raw_actual_step (k : Nat) (q0 q1 q2 q3 : Nat → Nat)
    (ha0 : Admissible (2 * k) q0)
    (ha1 : Admissible (2 * k + 1) q1)
    (ha2 : Admissible (2 * k + 2) q2)
    (hg0 : DecimalDigits.carry q0 (2 * k) = 1)
    (hg1 : DecimalDigits.carry q1 (2 * k + 1) = 1)
    (hg2 : DecimalDigits.carry q2 (2 * k + 2) = 0)
    (h01 : ∀ i, i < 2 * k + 1 → nextColumns q0 (2 * k) i = q1 i)
    (h12 : ∀ i, i < 2 * k + 2 → nextColumns q1 (2 * k + 1) i = q2 i)
    (h23 : ∀ i, i < 2 * k + 2 → nextColumns q2 (2 * k + 2) i = q3 i)
    (i : Nat) (hi : i < k) :
    BTwoOverflowObstruction.RawStep (q0 i) (q3 i)
      (actualState (2 * k) q0 i) (actualState (2 * k + 1) q1 i)
      (actualState (2 * k + 2) q2 i)
      (actualState (2 * k) q0 (i + 1)) (actualState (2 * k + 1) q1 (i + 1))
      (actualState (2 * k + 2) q2 (i + 1)) := by
  have ht0 := actual_transition (2 * k) q0 ha0 i (by omega)
  have ht1 := actual_transition (2 * k + 1) q1 ha1 i (by omega)
  have ht2 := actual_transition (2 * k + 2) q2 ha2 i (by omega)
  have he0 : emit (actualState (2 * k) q0 i) (q0 i)
      (actualState (2 * k) q0 (i + 1)).high = q1 i :=
    (actual_emit_overflow (2 * k) q0 i (by omega) hg0).trans (h01 i (by omega))
  have he1 : emit (actualState (2 * k + 1) q1 i) (q1 i)
      (actualState (2 * k + 1) q1 (i + 1)).high = q2 i :=
    (actual_emit_overflow (2 * k + 1) q1 i (by omega) hg1).trans (h12 i (by omega))
  have he2 : emit (actualState (2 * k + 2) q2 i) (q2 i)
      (actualState (2 * k + 2) q2 (i + 1)).high = q3 i :=
    (actual_emit_no_overflow (2 * k + 2) q2 i (by omega)
      ha2.2.2.2.1 hg2).trans (h23 i (by omega))
  unfold BTwoOverflowObstruction.RawStep
  rw [he0, he1, he2]
  exact ⟨ht0,ht1,ht2,rfl⟩

/-- Propagate the finite invariant along the same actual output letters.
Exactly one final grammar letter remains for the physical centre closure. -/
private theorem good_to_last (k : Nat) (q0 q1 q2 q3 : Nat → Nat)
    (hraw : ∀ i, i < k →
      BTwoOverflowObstruction.RawStep (q0 i) (q3 i)
        (actualState (2 * k) q0 i) (actualState (2 * k + 1) q1 i)
        (actualState (2 * k + 2) q2 i)
        (actualState (2 * k) q0 (i + 1))
        (actualState (2 * k + 1) q1 (i + 1))
        (actualState (2 * k + 2) q2 (i + 1)))
    (n i : Nat) (hi : i + n = k) (xs : List Nat)
    (hlen : xs.length = n + 1)
    (hletters : ∀ j, j < xs.length → xs.getD j 0 = q3 (i + j))
    (l r lfin rfin : ZeroGapBSecond.State)
    (hgood : BTwoOverflowObstruction.Good (physical k q0 q1 q2 i l r))
    (hrun : Run (HalfEdge Edge) (l,r) xs (lfin,rfin)) :
    ∃ a b : ZeroGapBSecond.State,
      BTwoOverflowObstruction.Good (physical k q0 q1 q2 k a b) ∧
      Edge a (q3 k) lfin ∧ Edge rfin (q3 k) b := by
  induction n generalizing i xs l r with
  | zero =>
      have hik : i = k := by omega
      subst i
      cases xs with
      | nil => simp at hlen
      | cons x tail =>
          cases tail with
          | nil =>
              obtain ⟨z,he,hend⟩ := hrun
              change z = (lfin,rfin) at hend
              subst z
              have hx := hletters 0 (by simp)
              change x = q3 (k + 0) at hx
              simp only [Nat.add_zero] at hx
              exact ⟨l,r,hgood,by simpa only [hx] using he.1,
                by simpa only [hx] using he.2⟩
          | cons y ys =>
              simp only [List.length_cons, List.length_nil] at hlen
              omega
  | succ n ih =>
      cases xs with
      | nil => simp at hlen
      | cons x tail =>
          obtain ⟨⟨l',r'⟩,he,htail⟩ := hrun
          have hx := hletters 0 (by simp)
          change x = q3 (i + 0) at hx
          simp only [Nat.add_zero] at hx
          have hstep : BTwoOverflowObstruction.Step
              (physical k q0 q1 q2 i l r) (q0 i)
              (physical k q0 q1 q2 (i + 1) l' r') := by
            refine ⟨q3 i,hraw i (by omega),?_,?_⟩
            · simpa only [hx] using he.1
            · simpa only [hx] using he.2
          have hgood' := BTwoOverflowObstruction.good_step
            (physical k q0 q1 q2 i l r)
            (physical k q0 q1 q2 (i + 1) l' r') (q0 i) hgood hstep
          have hlen' : tail.length = n + 1 := by
            simp only [List.length_cons] at hlen
            omega
          have hletters' : ∀ j, j < tail.length →
              tail.getD j 0 = q3 ((i + 1) + j) := by
            intro j hj
            have h := hletters (j + 1) (by simp only [List.length_cons]; omega)
            change tail.getD j 0 = q3 (i + (j + 1)) at h
            simpa only [show i + (j + 1) = (i + 1) + j by omega] using h
          exact ih (i := i + 1) (hi := by omega) (xs := tail)
            (hlen := hlen') (hletters := hletters') (l := l') (r := r')
            (hgood := hgood') (hrun := htail)

/-- A necessary complete physical chain is incompatible with the finite
B invariant. The original three carry paths and the two centre emissions
all belong to the supplied rows; no carry-port choices are added. -/
theorem actual_three_step_impossible (k : Nat) (q0 q1 q2 q3 : Nat → Nat)
    (hk : 3 ≤ k)
    (ha0 : Admissible (2 * k) q0)
    (ha1 : Admissible (2 * k + 1) q1)
    (ha2 : Admissible (2 * k + 2) q2)
    (hg0 : DecimalDigits.carry q0 (2 * k) = 1)
    (hg1 : DecimalDigits.carry q1 (2 * k + 1) = 1)
    (hg2 : DecimalDigits.carry q2 (2 * k + 2) = 0)
    (h01 : ∀ i, i < 2 * k + 1 → nextColumns q0 (2 * k) i = q1 i)
    (h12 : ∀ i, i < 2 * k + 2 → nextColumns q1 (2 * k + 1) i = q2 i)
    (h23 : ∀ i, i < 2 * k + 2 → nextColumns q2 (2 * k + 2) i = q3 i)
    (v : List Nat) (hlen : v.length = 2 * k - 2)
    (hrun : Run Edge ZeroGapBSecond.State.s11 v ZeroGapBSecond.State.s11)
    (hword : wordPrefix q3 (2 * k + 2) = 2 :: 17 :: (v ++ [17,2]))
    (hsym : ∀ i, i < v.length →
      v.getD i 0 = v.getD (v.length - 1 - i) 0) : False := by
  have hraw := raw_actual_step k q0 q1 q2 q3 ha0 ha1 ha2
    hg0 hg1 hg2 h01 h12 h23
  have hinit0 : actualState (2 * k) q0 0 = initial 1 := by
    rw [actual_initial (2 * k) q0 ha0, hg0]
  have hinit1 : actualState (2 * k + 1) q1 0 = initial 1 := by
    rw [actual_initial (2 * k + 1) q1 ha1, hg1]
  have hinit2 : actualState (2 * k + 2) q2 0 = initial 0 := by
    rw [actual_initial (2 * k + 2) q2 ha2, hg2]
  have hv0 : q3 0 = 2 := by
    simpa using ZeroGapBWhole.prefix_value q3 (2 * k + 2)
      (2 :: 17 :: (v ++ [17,2])) hword 0 (by omega)
  have hv1 : q3 1 = 17 := by
    simpa using ZeroGapBWhole.prefix_value q3 (2 * k + 2)
      (2 :: 17 :: (v ++ [17,2])) hword 1 (by omega)
  have hraw0 := hraw 0 (by omega)
  rw [hinit0,hinit1,hinit2,hv0] at hraw0
  have hraw1 := hraw 1 (by omega)
  rw [hv1] at hraw1
  have hprefix : BTwoOverflowObstruction.PrefixTwo
      (physical k q0 q1 q2 2 ZeroGapBSecond.State.s11 ZeroGapBSecond.State.s11) := by
    exact ⟨rfl,rfl,q0 0,q0 1,actualState (2 * k) q0 1,
      actualState (2 * k + 1) q1 1,actualState (2 * k + 2) q2 1,
      hraw0,hraw1⟩
  have hgood2 := BTwoOverflowObstruction.prefix_two_good
    (physical k q0 q1 q2 2 ZeroGapBSecond.State.s11 ZeroGapBSecond.State.s11)
    hprefix
  obtain ⟨u,lfin,rfin,hu,hv,hhalf,hmeet⟩ :=
    middle_half v k hlen hrun hsym
  have hletters : ∀ j, j < u.length → u.getD j 0 = q3 (2 + j) := by
    intro j hj
    simpa only [show j + 2 = 2 + j by omega] using
      middle_coefficient q3 k u v hu hv hword j hj
  obtain ⟨l,r,hgood,hedgeL,hedgeR⟩ :=
    good_to_last k q0 q1 q2 q3 hraw (k - 2) 2 (by omega) u
      (by omega) hletters ZeroGapBSecond.State.s11 ZeroGapBSecond.State.s11
      lfin rfin hgood2 hhalf
  subst rfin
  have ht0 : Agent107.FoldedTransducer.Terminal
      (actualState (2 * k) q0 k) none := by
    simpa only [inputCenter, show (2 * k) / 2 = k by omega,
      show (2 * k) % 2 = 0 by omega, if_true] using
      actual_terminal (2 * k) q0 ha0
  have hcentre : q1 k = 2 * (actualState (2 * k) q0 k).delay.toNat := by
    rw [← h01 k (by omega)]
    simpa only [actualState, hg0, Nat.one_ne_zero, if_false, Int.toNat,
      show 2 * k - k = k by omega] using even_center_overflow q0 k hg0
  have ht1 : Agent107.FoldedTransducer.Terminal
      (actualState (2 * k + 1) q1 k)
      (some (2 * (actualState (2 * k) q0 k).delay.toNat)) := by
    have h := actual_terminal (2 * k + 1) q1 ha1
    simpa only [inputCenter, show (2 * k + 1) / 2 = k by omega,
      show (2 * k + 1) % 2 = 1 by omega, Nat.one_ne_zero, if_false,
      hcentre] using h
  have hlast : q2 k = BTwoOverflowObstruction.lastInput
      (actualState (2 * k) q0 k) (actualState (2 * k + 1) q1 k) := by
    have h := odd_center_overflow q1 k hg1
    rw [h12 k (by omega),hcentre] at h
    simpa only [BTwoOverflowObstruction.lastInput, actualState,
      hg0,hg1,Nat.one_ne_zero,if_false,Int.toNat,
      show 2 * k - k = k by omega,
      show 2 * k + 1 - k = k + 1 by omega] using h
  have hlaststep := actual_transition (2 * k + 2) q2 ha2 k (by omega)
  rw [hlast] at hlaststep
  have ht2 : Agent107.FoldedTransducer.Terminal
      (actualState (2 * k + 2) q2 (k + 1)) none := by
    simpa only [inputCenter, show (2 * k + 2) / 2 = k + 1 by omega,
      show (2 * k + 2) % 2 = 0 by omega, if_true] using
      actual_terminal (2 * k + 2) q2 ha2
  have hlastemit : emit (actualState (2 * k + 2) q2 k)
      (BTwoOverflowObstruction.lastInput
        (actualState (2 * k) q0 k) (actualState (2 * k + 1) q1 k))
      (actualState (2 * k + 2) q2 (k + 1)).high = q3 k := by
    rw [← hlast]
    exact (actual_emit_no_overflow (2 * k + 2) q2 k (by omega)
      ha2.2.2.2.1 hg2).trans (h23 k (by omega))
  have hterminal : BTwoOverflowObstruction.Terminal
      (physical k q0 q1 q2 k l r) := by
    refine ⟨ht0,ht1,actualState (2 * k + 2) q2 (k + 1),lfin,
      hlaststep,ht2,?_,?_⟩
    · simpa only [physical,hlastemit] using hedgeL
    · simpa only [physical,hlastemit] using hedgeR
  exact BTwoOverflowObstruction.good_no_terminal
    (physical k q0 q1 q2 k l r) hgood hterminal

#print axioms actual_three_step_impossible

end Direct196Overflow.BTwoOverflowActual
