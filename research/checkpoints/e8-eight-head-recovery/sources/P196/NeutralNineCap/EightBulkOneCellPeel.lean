import P196.NeutralNineCap.EightBulkWidth
import P196.PeriodicCapGluing.Rotation
import Lean.PrivateName

/-! Conditional removal of one reference cell from every actual cap row.
The cut advances by one cell; the full physical exterior is retained.
No premise that arbitrary caps have the reference head is proved here.
The complete return keeps every independent row and its true closing edge.
-/
namespace NeutralNineCap.EightBulkOneCellPeel

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkWidth

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/- Reuse the checked ports and rotation composition, without a new table. -/
macro "existingOneCellPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))

macro "existingOneCellRotations" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkCuts
    `NeutralNineCap.EightBulkCuts.rotations_compose))

private theorem word_cons (r t : Nat) :
    wordAt r t=(wordAt r t).headD 0::(wordAt r t).tail := by
  simpa only [wordAt_time] using
    (existingOneCellPorts (t+cutShift r)).2.2.2.2.2.2.2

private theorem word_rotate_one (r t : Nat) :
    wordAt (r+1) t=(wordAt r t).tail++[(wordAt r t).headD 0] := by
  let p : Fin 2 := ⟨phase t%2,Nat.mod_lt _ (by decide)⟩
  let a : Fin 8 := ⟨(shift t+r)%8,Nat.mod_lt _ (by decide)⟩
  have hm : ((shift t+r)%8+1)%8=(shift t+(r+1))%8 := by omega
  have hc := existingOneCellRotations p a (⟨1, by decide⟩ : Fin 8)
  have hr : (wordAt r t).rotateLeft 1=wordAt (r+1) t := by
    simpa only [wordAt,p,a,hm] using hc
  have hl := wordAt_length r t
  have hsmall : ¬ (8 : Nat)≤1 := by decide
  rw [← hr]
  simp only [List.rotateLeft,hl,hsmall,ite_false]
  change (wordAt r t).drop 1++(wordAt r t).take 1=
    (wordAt r t).tail++[(wordAt r t).headD 0]
  cases hw : wordAt r t with
  | nil =>
      simp only [hw,List.length_nil] at hl
      omega
  | cons x xs => rfl

private theorem word_snoc (r t : Nat) :
    wordAt r t++[(wordAt r t).headD 0]=
      (wordAt r t).headD 0::wordAt (r+1) t := by
  calc
    wordAt r t++[(wordAt r t).headD 0] =
        ((wordAt r t).headD 0::(wordAt r t).tail)++
          [(wordAt r t).headD 0] :=
      congrArg (fun W => W++[(wordAt r t).headD 0]) (word_cons r t)
    _ = (wordAt r t).headD 0::
        ((wordAt r t).tail++[(wordAt r t).headD 0]) := rfl
    _ = (wordAt r t).headD 0::wordAt (r+1) t := by
      rw [word_rotate_one]

private theorem word_head_rearrange (r t : Nat) (R : List Nat) :
    wordAt r t++((wordAt r t).headD 0::R)=
      (wordAt r t).headD 0::(wordAt (r+1) t++R) := by
  calc
    wordAt r t++((wordAt r t).headD 0::R) =
        (wordAt r t++[(wordAt r t).headD 0])++R := by
      simp only [List.append_assoc,List.singleton_append]
    _ = ((wordAt r t).headD 0::wordAt (r+1) t)++R := by
      rw [word_snoc]
    _ = (wordAt r t).headD 0::(wordAt (r+1) t++R) := rfl

private theorem low_reset (r t c : Nat) (hc : c≤1) :
    exitCarry (wordAt r t) c=lowInAt r t := by
  rw [wordAt_time,lowInAt_time]
  exact ((existingOneCellPorts (t+cutShift r)).2.2.2.2.1
    ⟨c,by omega⟩).1

private theorem head_bound (r t : Nat) : (wordAt r t).headD 0≤18 := by
  have hb : bounded (wordAt r t) := by
    rw [wordAt_time]
    exact (existingOneCellPorts (t+cutShift r)).2.2.2.1
  have hc : bounded ((wordAt r t).headD 0::(wordAt r t).tail) := by
    rw [← word_cons r t]
    exact hb
  exact hc _ List.mem_cons_self

private theorem low_step (r t : Nat) :
    ((wordAt r t).headD 0+lowInAt r t)/10=lowInAt (r+1) t := by
  have ha := head_bound r t
  have hl := lowInAt_le r t
  let q := ((wordAt r t).headD 0+lowInAt r t)/10
  have hq : q≤1 := by dsimp only [q]; omega
  have he := congrArg (fun W => exitCarry W (lowInAt r t)) (word_snoc r t)
  dsimp only at he
  rw [exit_append,low_reset r t (lowInAt r t) hl] at he
  change q=exitCarry (wordAt (r+1) t) q at he
  exact he.trans (low_reset (r+1) t q hq)

private theorem high_last (r t : Nat) :
    highAAt (r+1) t=((wordAt r t).headD 0+highInAt (r+1) t)%10 := by
  simp only [highAAt,word_rotate_one,List.reverse_append,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.singleton_append,digits,
    List.getLast?_concat,Option.getD]

private theorem next_last (r t : Nat) :
    vPrevAt (r+1) t=(wordAt r (t+1)).headD 0 := by
  simp only [vPrevAt,word_rotate_one,List.getLast?_concat,Option.getD]

/-- Remove one extra reference head from the source and target of a
complete actual edge. The new cut is r+1, and the exterior guard uses the
normalization exit of the same physical source. -/
theorem accept_peel_one (r t : Nat) (R Z : List Nat)
    (h : Accept (rightFrameAtCut r t)
      (wordAt r t++((wordAt r t).headD 0::R))
      (wordAt r (t+1)++((wordAt r (t+1)).headD 0::Z))) :
    Accept (rightFrameAtCut (r+1) t)
      (wordAt (r+1) t++R) (wordAt (r+1) (t+1)++Z) := by
  let f := tableFrame (t%76)
  let a := (wordAt r t).headD 0
  let a' := (wordAt r (t+1)).headD 0
  let B := wordAt (r+1) t++R
  let ZB := wordAt (r+1) (t+1)++Z
  have hf := table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hR : bounded R := by
    intro x hx
    exact h.1 x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have ha : Accept
      (PeriodicCapGluing.rightFrame f (lowInAt r t) (highAAt r t) (vPrevAt r t))
      (a::B) (a'::ZB) := by
    rw [word_head_rearrange r t R,word_head_rearrange r (t+1) Z] at h
    exact h
  have hL : (a+lowInAt r t)/10=lowInAt (r+1) t := low_step r t
  have hB : exitCarry B.reverse f.highIn=highInAt (r+1) t :=
    right_high_exit (r+1) t R f.highIn hR hf.highIn
  have hA : (a+highInAt (r+1) t)%10=highAAt (r+1) t :=
    (high_last r t).symm
  have hw := PeriodicCapGluing.right_window_extend f B a
    (lowInAt (r+1) t) (lowInAt r t) (highInAt (r+1) t)
    ((a+lowInAt r t)%10) (highAAt (r+1) t) (highAAt r t)
    (vPrevAt (r+1) t) (vPrevAt r t) hf.highSum hL rfl hB hA
  have ht := congrArg List.tail (hw.symm.trans ha.2.2.1)
  have hv : vPrevAt (r+1) t=a' := next_last r t
  have hcases : f.targetLeft.length=0 ∨ f.targetLeft.length=1 := by
    have hsum := hf.targetSum
    change f.targetLeft.length+f.targetRight.length=1 at hsum
    omega
  change Accept
    (PeriodicCapGluing.rightFrame f (lowInAt (r+1) t)
      (highAAt (r+1) t) (vPrevAt (r+1) t)) B ZB
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    exact ha.1 x (List.mem_cons_of_mem _ hx)
  · simp only [PeriodicCapGluing.rightFrame,ite_self]
  · rcases hcases with hzero | hone
    · simpa only [PeriodicCapGluing.rightFrame,hzero,List.replicate_zero,
        List.nil_append,List.cons_append,List.tail_cons] using ht
    · simpa only [PeriodicCapGluing.rightFrame,hone,List.replicate_succ,
        List.replicate_zero,List.nil_append,List.cons_append,List.tail_cons,hv] using ht
  · have he := (PeriodicCapGluing.normalize_cons B a (lowInAt r t) f.highIn
      (lowInAt (r+1) t) (highInAt (r+1) t) ((a+lowInAt r t)%10)
      (highAAt (r+1) t) hL rfl hB hA).2.2
    simpa only [PeriodicCapGluing.rightFrame,he] using ha.2.2.2

private theorem word_congr (r u v : Nat) (h : u%304=v%304) :
    wordAt r u=wordAt r v := by
  have hm : (u+cutShift r)%304=(v+cutShift r)%304 := by
    rw [Nat.add_mod u (cutShift r) 304,Nat.add_mod v (cutShift r) 304,h]
  exact (wordAt_time r u).trans
    ((existingEightCutWordCongr (u+cutShift r) (v+cutShift r) hm).trans
      (wordAt_time r v).symm)

/-- The same one-cell removal applies simultaneously to all actual rows.
The all-row reference-head premise is explicit, and the true full-period
closing edge is retained even when k contains many304-step laps. -/
theorem returning_right_caps_peel_one (k r : Nat) (R Q : Nat → List Nat)
    (h : ReturningRightCapsAt (304*k) r R)
    (hprefix : ∀ t, t<304*k → R t=(wordAt r t).headD 0::Q t) :
    ReturningRightCapsAt (304*k) (r+1) Q := by
  intro t ht
  have hp : 0<304*k := by omega
  let j := (t+1)%(304*k)
  have hj : j<304*k := Nat.mod_lt _ hp
  have hm : j%304=(t+1)%304 :=
    Nat.mod_mod_of_dvd (t+1) (show 304∣304*k from ⟨k,rfl⟩)
  have hw := word_congr r j (t+1) hm
  have ha := h t ht
  change Accept (rightFrameAtCut r t) (wordAt r t++R t)
    (wordAt r (t+1)++R j) at ha
  rw [hprefix t ht,hprefix j hj,hw] at ha
  exact accept_peel_one r t (Q t) (Q j) ha

/-- The checked inverse time transport restores cut zero after the
conditional peel. Its root width is smaller by exactly one, with the
same positive304*k period and no row-periodicity hypothesis. -/
theorem returning_to_zero_peel_one_with_width (k r : Nat)
    (R Q : Nat → List Nat) (hk : 0<k)
    (h : ReturningRightCapsAt (304*k) r R)
    (hprefix : ∀ t, t<304*k → R t=(wordAt r t).headD 0::Q t) :
    EightBulkMass.ReturningRightCaps (304*k) (backShiftCaps (304*k) (r+1) Q) ∧
      (R 0).length=1+(backShiftCaps (304*k) (r+1) Q 0).length := by
  have hQ := returning_right_caps_peel_one k r R Q h hprefix
  obtain ⟨hreturn,hwidth⟩ := returning_to_zero_with_root_width k (r+1) Q hk hQ
  refine ⟨hreturn,?_⟩
  rw [hwidth,hprefix 0 (by omega),List.length_cons]
  omega

#print axioms accept_peel_one
#print axioms returning_right_caps_peel_one
#print axioms returning_to_zero_peel_one_with_width

end NeutralNineCap.EightBulkOneCellPeel
