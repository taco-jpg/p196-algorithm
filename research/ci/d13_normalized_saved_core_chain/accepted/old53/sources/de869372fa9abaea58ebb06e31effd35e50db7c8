import P196.UniformSixRelaxationProbe.StationaryTripleTailBridge
import P196.UniformSixRelaxationProbe.StationaryTripleProjection
import P196.PaperCarryCentralizer.Words

/-!
Exact coefficient/inlet complement for the original three-column relation.
All source ports stay paired. Both original orientation/crop flags remain
unchanged. Odd six-clock rotations use the complement and a three-phase
shift; even rotations retain the original row. Target validity stays explicit.
Source only until actual strict compilation, same-object replay and full audit.
-/
namespace UniformSixRelaxationProbe.StationaryClockComplement

open N76UniformCapGluing
open N76UniformLeftTailTemporal (TwoTailStep)
open UniformCapLeftTailTriples (ThreeTailStep)
open StationaryTripleCycle StationaryTripleProjection StationaryTripleTailBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem carry_complement (q i : Nat) (hq : q ≤ 18) (hi : i ≤ 1) :
    ((18-q)+(1-i))/10 = 1-(q+i)/10 := by
  simpa using congrArg Prod.snd
    (P196.PaperCarryCentralizer.complement_column (b := 10) (p := q) (c := i)
      (by decide) hq hi)

private theorem digit_complement (q i : Nat) (hq : q ≤ 18) (hi : i ≤ 1) :
    ((18-q)+(1-i))%10 = 9-(q+i)%10 := by
  simpa using congrArg Prod.fst
    (P196.PaperCarryCentralizer.complement_column (b := 10) (p := q) (c := i)
      (by decide) hq hi)

/-- Bounds are proved before any nested tail relation enters the context. -/
private theorem carry_bound (q i : Nat) (hq : q ≤ 18) (hi : i ≤ 1) :
    (q+i)/10 ≤ 1 := by
  omega

private theorem top_quotient_complement (u : Nat) (hu : u ≤ 18) (hu9 : u ≠ 9) :
    (18-u)/10 = 1-u/10 := by
  omega

/-- Complement a sum of decimal digits in an isolated two-variable context. -/
private theorem complement_mod_sum (p q : Nat) :
    18-(p%10+q%10) = (9-p%10)+(9-q%10) := by
  have hp := Nat.mod_lt p (by decide : 0 < 10)
  have hq := Nat.mod_lt q (by decide : 0 < 10)
  omega

private theorem two_tail_complement
    (H m : Bool) (u z x w k z' x' : Nat) (hu9 : u ≠ 9)
    (h : TwoTailStep H m u z x w k z' x') :
    TwoTailStep H m (18-u) (18-z) (18-x) (18-w) (1-k)
      (18-z') (18-x') := by
  rcases h with ⟨hu,hz,hx,hw,hk,hz',hx',hb,hxu,hzu⟩
  have hc : u/10 ≤ 1 := by
    simpa only [Nat.add_zero] using carry_bound u 0 hu (by decide)
  have ha : (w+k)/10 ≤ 1 := carry_bound w k hw hk
  have hlowx : (z+(w+k)/10)/10 ≤ 1 := carry_bound z ((w+k)/10) hz ha
  have he : (x+(z+(w+k)/10)/10)/10 ≤ 1 :=
    carry_bound x ((z+(w+k)/10)/10) hx hlowx
  have hhighx : (x+u/10)/10 ≤ 1 := carry_bound x (u/10) hx hc
  have hhighz : (z+(x+u/10)/10)/10 ≤ 1 :=
    carry_bound z ((x+u/10)/10) hz hhighx
  have huC := top_quotient_complement u hu hu9
  have haC := carry_complement w k hw hk
  have hbC := carry_complement z ((w+k)/10) hz ha
  have heC := carry_complement x ((z+(w+k)/10)/10) hx hlowx
  have hhxC := carry_complement x (u/10) hx hc
  have hhzC := carry_complement z ((x+u/10)/10) hz hhighx
  unfold TwoTailStep
  dsimp only
  simp only [huC,haC,hbC,heC,hhxC,hhzC,
    digit_complement u (u/10) hu hc,
    digit_complement u ((x+(z+(w+k)/10)/10)/10) hu he,
    digit_complement x (u/10) hx hc,
    digit_complement x ((z+(w+k)/10)/10) hx hlowx,
    digit_complement z ((x+u/10)/10) hz hhighx,
    digit_complement z ((w+k)/10) hz ha,
    digit_complement w ((z+(x+u/10)/10)/10) hw hhighz]
  refine ⟨Nat.sub_le 18 u,Nat.sub_le 18 z,Nat.sub_le 18 x,
    Nat.sub_le 18 w,Nat.sub_le 1 k,Nat.sub_le 18 z',Nat.sub_le 18 x',?_,?_,?_⟩
  · cases H <;> cases m <;>
      simp only [Bool.false_eq_true,if_false,if_true] at hb ⊢
    all_goals
      simpa only [complement_mod_sum] using congrArg (fun n : Nat => 18-n) hb
  · intro hm
    subst m
    have hnext := hxu rfl
    cases H <;>
      simp only [Bool.false_eq_true,if_false,if_true] at hnext ⊢
    all_goals
      simpa only [complement_mod_sum] using congrArg (fun n : Nat => 18-n) hnext
  · cases H <;> cases m <;>
      simp only [Bool.false_eq_true,if_false,if_true] at hzu ⊢
    all_goals
      simpa only [complement_mod_sum] using congrArg (fun n : Nat => 18-n) hzu

/-- Exact complement for both original flags. Nine is excluded only from
the uniform value; other bounded coefficients may equal nine. -/
theorem three_tail_complement
    (H m : Bool) (u v w z x inlet w' z' x' : Nat)
    (hu9 : u ≠ 9)
    (h : ThreeTailStep H m u v w z x inlet w' z' x') :
    ThreeTailStep H m (18-u) (18-v) (18-w) (18-z) (18-x)
      (1-inlet) (18-w') (18-z') (18-x') := by
  rcases h with ⟨hv,hi,hw',htwo,hwu⟩
  have htwoC := two_tail_complement H m u z x w ((v+inlet)/10) z' x' hu9 htwo
  rcases htwo with ⟨hu,hz,hx,hw,hk,_hz',_hx',_hb,_hxu,_hzu⟩
  have hc : u/10 ≤ 1 := by
    simpa only [Nat.add_zero] using carry_bound u 0 hu (by decide)
  have ha : (w+(v+inlet)/10)/10 ≤ 1 :=
    carry_bound w ((v+inlet)/10) hw hk
  have hhighx : (x+u/10)/10 ≤ 1 := carry_bound x (u/10) hx hc
  have hhighz : (z+(x+u/10)/10)/10 ≤ 1 :=
    carry_bound z ((x+u/10)/10) hz hhighx
  have hhighw : (w+(z+(x+u/10)/10)/10)/10 ≤ 1 :=
    carry_bound w ((z+(x+u/10)/10)/10) hw hhighz
  have huC := top_quotient_complement u hu hu9
  have hkC := carry_complement v inlet hv hi
  have haC := carry_complement w ((v+inlet)/10) hw hk
  have hhxC := carry_complement x (u/10) hx hc
  have hhzC := carry_complement z ((x+u/10)/10) hz hhighx
  have hhwC := carry_complement w ((z+(x+u/10)/10)/10) hw hhighz
  unfold ThreeTailStep
  dsimp only
  refine ⟨Nat.sub_le 18 v,Nat.sub_le 1 inlet,Nat.sub_le 18 w',?_,?_⟩
  · simpa only [hkC] using htwoC
  · simp only [huC,hkC,haC,hhxC,hhzC,hhwC,
      digit_complement z ((w+(v+inlet)/10)/10) hz ha,
      digit_complement w ((z+(x+u/10)/10)/10) hw hhighz,
      digit_complement z ((x+u/10)/10) hz hhighx,
      digit_complement w ((v+inlet)/10) hw hk,
      digit_complement v ((w+(z+(x+u/10)/10)/10)/10) hv hhighw]
    cases H <;> cases m <;>
      simp only [Bool.false_eq_true,if_false,if_true] at hwu ⊢
    all_goals
      simpa only [complement_mod_sum] using congrArg (fun n : Nat => 18-n) hwu

def complementRow (s : Row) : Row :=
  ⟨18-s.w,18-s.z,18-s.x,18-s.v,1-s.inlet⟩

def complementVertex (s : Vertex) : Vertex :=
  ⟨18-s.w,18-s.z,18-s.x,1-s.b⟩

def normalizeRow (rotation : Nat) (s : Row) : Row :=
  if rotation%2=0 then s else complementRow s

def normalizeVertex (rotation : Nat) (s : Vertex) : Vertex :=
  if rotation%2=0 then s else complementVertex s

def clockOffset (rotation : Nat) : Nat :=
  rotation + if rotation%2=0 then 0 else 3

def normalizedPhase (rotation t : Nat) : Phase :=
  phase (t+clockOffset rotation)

/-- Clock arithmetic is isolated from the supplied row relation. -/
private theorem even_clock_offset (rotation : Nat) : clockOffset rotation%2=0 := by
  by_cases he : rotation%2=0
  · simpa only [clockOffset,if_pos he,Nat.add_zero] using he
  · simp only [clockOffset,if_neg he]
    omega

private theorem parity_after_offset (rotation t : Nat) :
    (t+clockOffset rotation)%2=t%2 := by
  rw [Nat.add_mod,even_clock_offset rotation,Nat.add_zero,Nat.mod_mod]

private theorem sixValue_eq_uniform (rotation t : Nat) :
    sixValue rotation t = uniform (t+rotation) := rfl

private theorem uniform_ne_nine (t : Nat) : uniform t ≠ 9 := by
  have hc : ∀ p : Phase, uniform p.val ≠ 9 := by decide +kernel
  simpa only [uniform,Nat.mod_mod] using hc ⟨t%6,Nat.mod_lt _ (by decide)⟩

private theorem uniform_complement (t : Nat) :
    uniform (t+3) = 18-uniform t := by
  have hc : ∀ p : Phase, uniform (p.val+3) = 18-uniform p.val := by
    decide +kernel
  simpa only [uniform,Nat.add_mod,Nat.mod_mod] using
    hc ⟨t%6,Nat.mod_lt _ (by decide)⟩

/-- Normalize an arbitrary six-clock rotation while preserving absolute
update parity and the same jointly transformed source port. -/
theorem normalized_three_tail (rotation t : Nat) (s r : Row)
    (h : ThreeTailStep (decide (t%2=0)) false (sixValue rotation t)
      s.v s.w s.z s.x s.inlet r.w r.z r.x) :
    ThreeTailStep (decide ((t+clockOffset rotation)%2=0)) false
      (uniform (t+clockOffset rotation))
      (normalizeRow rotation s).v (normalizeRow rotation s).w
      (normalizeRow rotation s).z (normalizeRow rotation s).x
      (normalizeRow rotation s).inlet
      (normalizeRow rotation r).w (normalizeRow rotation r).z
      (normalizeRow rotation r).x := by
  by_cases he : rotation%2=0
  · have hp := parity_after_offset rotation t
    have hu : uniform (t+clockOffset rotation)=sixValue rotation t := by
      simp only [clockOffset,if_pos he,Nat.add_zero]
      rfl
    simpa only [normalizeRow,if_pos he,hp,hu] using h
  · have hp := parity_after_offset rotation t
    have hu : uniform (t+clockOffset rotation)=18-sixValue rotation t := by
      simpa only [clockOffset,if_neg he,Nat.add_assoc,sixValue_eq_uniform] using
        uniform_complement (t+rotation)
    have hn : sixValue rotation t ≠ 9 := by
      rw [sixValue_eq_uniform]
      exact uniform_ne_nine _
    have hh := three_tail_complement (decide (t%2=0)) false
      (sixValue rotation t) s.v s.w s.z s.x s.inlet r.w r.z r.x hn h
    simpa only [normalizeRow,if_neg he,complementRow,hp,hu] using hh

/-- Original Step for the same normalized rows. Target validity is
supplied explicitly; the three update equations alone do not provide it. -/
theorem normalized_step (rotation t : Nat) (s r : Row)
    (h : ThreeTailStep (decide (t%2=0)) false (sixValue rotation t)
      s.v s.w s.z s.x s.inlet r.w r.z r.x)
    (htarget : Valid (normalizedPhase rotation (t+1)) (normalizeRow rotation r)) :
    Step (normalizedPhase rotation t) (normalizeRow rotation s) (normalizeRow rotation r) := by
  apply reference_step_of_three_tail_step (t+clockOffset rotation)
    (normalizeRow rotation s) (normalizeRow rotation r)
    (normalized_three_tail rotation t s r h)
  simpa only [normalizedPhase,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using htarget

/-- The visible quotient of the same complemented source pair is 1-b. -/
theorem normalized_project (rotation : Nat) (s : Row)
    (hv : s.v ≤ 18) (hi : s.inlet ≤ 1) :
    project (normalizeRow rotation s) = normalizeVertex rotation (project s) := by
  by_cases he : rotation%2=0
  · simp only [normalizeRow,normalizeVertex,if_pos he]
  · simp only [normalizeRow,normalizeVertex,if_neg he,complementRow,
      complementVertex,project,carry_complement s.v s.inlet hv hi]

#print axioms three_tail_complement
#print axioms normalized_three_tail
#print axioms normalized_step
#print axioms normalized_project

end UniformSixRelaxationProbe.StationaryClockComplement
