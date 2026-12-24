import P196.Boundaries.UniformCaps.NeutralNineCap.EightBulkMass
import P196.Boundaries.UniformCaps.UniformCapGluing.Right114

/-! All spatial cuts of the already catalogued eight-cell A/B band.

The original right-frame period38 is imported. The band advances by five
spatial cells in those38 steps, so every cut is a cyclic time translate of
cut zero. This file keeps all actual physical pads and guards and reindexes
the complete304/912 returns. It adds no new normalization table and makes
no claim about2736-step or arbitrary-period returns.
-/
namespace NeutralNineCap.EightBulkCuts

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge
open NeutralNineCap.FrontierZeroCycle NeutralNineCap.EightBulkRotation

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- The cut displacement is reduced modulo the eight-cell spatial period. -/
def wordAt (r t : Nat) : List Nat :=
  (if EightBulkRotation.phase t%2=0 then eightEven else eightOdd).rotateLeft
    ((shift t+r)%8)

def lowInAt (r t : Nat) : Nat :=
  (if EightBulkRotation.phase t%2=0 then [1,0,1,0,0,0,1,1]
   else [0,1,0,1,1,1,0,0]).getD ((shift t+r)%8) 0

def highInAt (r t : Nat) : Nat :=
  (if EightBulkRotation.phase t%2=0 then [0,1,0,0,0,1,1,0]
   else [1,0,1,1,1,0,0,0]).getD ((shift t+r)%8) 0

def highAAt (r t : Nat) : Nat :=
  ((digits (wordAt r t).reverse (highInAt r t)).reverse).getLast?.getD 0

def vPrevAt (r t : Nat) : Nat :=
  (wordAt r (t+1)).getLast?.getD 0

/-- Every retained physical field comes from the original frame at time t. -/
def rightFrameAtCut (r t : Nat) :=
  PeriodicCapGluing.rightFrame (tableFrame (t%76))
    (lowInAt r t) (highAAt r t) (vPrevAt r t)

/-- Since five is its own inverse modulo eight, this is the time translate
corresponding to spatial cut r:38*(5*r mod8). -/
def cutShift (r : Nat) : Nat := (190*r)%304

theorem cutShift_formula (r : Nat) :
    cutShift r=38*((5*r)%8) := by
  unfold cutShift
  omega

private theorem clock38 (t : Nat) :
    EightBulkRotation.phase (t+38)%2=EightBulkRotation.phase t%2 ∧
    shift (t+38)=(shift t+5)%8 := by
  constructor
  · simp only [EightBulkRotation.phase]
    omega
  · by_cases h : t%304<266
    · have hp : (t+38)%304=t%304+38 := by omega
      have hd : 10*(t%304+38)/76=10*(t%304)/76+5 := by omega
      simp only [shift,EightBulkRotation.phase]
      rw [hp,hd]
      omega
    · have hp : (t+38)%304+266=t%304 := by omega
      have hd : 10*(t%304)/76=10*((t+38)%304)/76+35 := by omega
      simp only [shift,EightBulkRotation.phase]
      rw [hd]
      omega

private theorem shift_many38 (n t : Nat) :
    shift (t+38*n)=(shift t+5*n)%8 := by
  induction n with
  | zero => simp only [Nat.mul_zero,Nat.add_zero,shift,Nat.mod_mod]
  | succ n ih =>
      have ht : t+38*(n+1)=(t+38*n)+38 := by omega
      rw [ht,(clock38 (t+38*n)).2,ih]
      omega

private theorem clock_cut (r t : Nat) :
    EightBulkRotation.phase (t+cutShift r)%2=EightBulkRotation.phase t%2 ∧
    shift (t+cutShift r)=(shift t+r)%8 := by
  constructor
  · simp only [cutShift,EightBulkRotation.phase]
    omega
  · rw [cutShift_formula,shift_many38]
    omega

/- This is only128 equalities of rotations of the two existing literal
words. It binds the spatial-cut notation to List.rotateLeft; it evaluates
no normalizers, physical frames or cap rows. -/
private theorem rotations_compose : ∀ p : Fin 2, ∀ a b : Fin 8,
    ((if p.val=0 then eightEven else eightOdd).rotateLeft a.val).rotateLeft b.val =
      (if p.val=0 then eightEven else eightOdd).rotateLeft ((a.val+b.val)%8) := by
  decide +kernel

/-- A cut really is a spatial rotation of the same current bulk word. -/
theorem wordAt_eq_rotate (r : Fin 8) (t : Nat) :
    wordAt r.val t=(word t).rotateLeft r.val := by
  let p : Fin 2 := ⟨EightBulkRotation.phase t%2,Nat.mod_lt _ (by decide)⟩
  let a : Fin 8 := ⟨shift t,Nat.mod_lt _ (by decide)⟩
  simpa only [wordAt,word,p,a] using (rotations_compose p a r).symm

theorem wordAt_mod8 (r t : Nat) : wordAt (r%8) t=wordAt r t := by
  have hm : (shift t+r%8)%8=(shift t+r)%8 := by omega
  simp only [wordAt,hm]

/-- Symbolic scheduling identity; no304-row normalizer census is repeated. -/
theorem word_time38 (r t : Nat) :
    wordAt r (t+38)=wordAt (r+5) t := by
  have h := clock38 t
  have hm : ((shift t+5)%8+r)%8=(shift t+(r+5))%8 := by omega
  simp only [wordAt,h.1,h.2,hm]

private theorem low_time38 (r t : Nat) :
    lowInAt r (t+38)=lowInAt (r+5) t := by
  have h := clock38 t
  have hm : ((shift t+5)%8+r)%8=(shift t+(r+5))%8 := by omega
  simp only [lowInAt,h.1,h.2,hm]

private theorem high_time38 (r t : Nat) :
    highInAt r (t+38)=highInAt (r+5) t := by
  have h := clock38 t
  have hm : ((shift t+5)%8+r)%8=(shift t+(r+5))%8 := by omega
  simp only [highInAt,h.1,h.2,hm]

private theorem highA_time38 (r t : Nat) :
    highAAt r (t+38)=highAAt (r+5) t := by
  simp only [highAAt,word_time38,high_time38]

private theorem vPrev_time38 (r t : Nat) :
    vPrevAt r (t+38)=vPrevAt (r+5) t := by
  have ht : t+38+1=(t+1)+38 := by omega
  simp only [vPrevAt,ht,word_time38]

theorem ports_time38 (r t : Nat) :
    lowInAt r (t+38)=lowInAt (r+5) t ∧
    highInAt r (t+38)=highInAt (r+5) t ∧
    highAAt r (t+38)=highAAt (r+5) t ∧
    vPrevAt r (t+38)=vPrevAt (r+5) t :=
  ⟨low_time38 r t,high_time38 r t,highA_time38 r t,vPrev_time38 r t⟩

/-- The imported arbitrary-collar period38 preserves all original physical
fields, including both actual exit-selected branches and suffix guards. -/
theorem right_frame_time38 (r t : Nat) :
    rightFrameAtCut r (t+38)=rightFrameAtCut (r+5) t := by
  simp only [rightFrameAtCut,low_time38,highA_time38,vPrev_time38]
  change N76UniformCapGluing.rightFrame (tableFrame ((t+38)%76))
      (lowInAt (r+5) t) (highAAt (r+5) t) (vPrevAt (r+5) t) =
    N76UniformCapGluing.rightFrame (tableFrame (t%76))
      (lowInAt (r+5) t) (highAAt (r+5) t) (vPrevAt (r+5) t)
  exact N76UniformCapGluing.rightFrame_period38 t _ _ _

theorem wordAt_time (r t : Nat) :
    wordAt r t=word (t+cutShift r) := by
  have h := clock_cut r t
  simp only [wordAt,word,h.1,h.2]

theorem lowInAt_time (r t : Nat) :
    lowInAt r t=lowIn (t+cutShift r) := by
  have h := clock_cut r t
  simp only [lowInAt,lowIn,h.1,h.2]

theorem highInAt_time (r t : Nat) :
    highInAt r t=highIn (t+cutShift r) := by
  have h := clock_cut r t
  simp only [highInAt,highIn,h.1,h.2]

private theorem base_word_mod304 (t : Nat) : word (t%304)=word t := by
  simp only [word,shift,EightBulkRotation.phase,Nat.mod_mod]

private theorem base_word_next (t : Nat) : word (EightBulkRotation.next t)=word (t+1) := by
  simpa only [EightBulkRotation.next] using base_word_mod304 (t+1)

theorem highAAt_time (r t : Nat) :
    highAAt r t=highA (t+cutShift r) := by
  simp only [highAAt,highA,highWord,wordAt_time,highInAt_time]

theorem vPrevAt_time (r t : Nat) :
    vPrevAt r t=vPrev (t+cutShift r) := by
  have ht : t+1+cutShift r=t+cutShift r+1 := by omega
  simp only [vPrevAt,vPrev,wordAt_time,base_word_next,ht]

private theorem physical_right_cut (r t c d v : Nat) :
    PeriodicCapGluing.rightFrame (tableFrame ((t+cutShift r)%76)) c d v =
      PeriodicCapGluing.rightFrame (tableFrame (t%76)) c d v := by
  change N76UniformCapGluing.rightFrame (tableFrame ((t+cutShift r)%76)) c d v =
    N76UniformCapGluing.rightFrame (tableFrame (t%76)) c d v
  rw [N76UniformCapGluing.rightFrame_reduce38,
    N76UniformCapGluing.rightFrame_reduce38]
  have hm : (t+cutShift r)%38=t%38 := by
    unfold cutShift
    omega
  rw [hm]

theorem right_frame_time (r t : Nat) :
    rightFrameAtCut r t=EightBulkRotation.rightFrameAt (t+cutShift r) := by
  simp only [rightFrameAtCut,EightBulkRotation.rightFrameAt,
    lowInAt_time,highAAt_time,vPrevAt_time]
  exact (physical_right_cut r t _ _ _).symm

/-- The spatially shifted inlet is the already checked actual bulk inlet. -/
theorem lowInAt_le (r t : Nat) : lowInAt r t≤1 := by
  rw [lowInAt_time]
  exact low_in_le _

/-- An arbitrary bounded physical suffix still resets the full high scan
to the spatial cut's actual port. This reuses the checked cut-zero fact. -/
theorem right_high_exit (r t : Nat) (R : List Nat) (b : Nat)
    (hR : bounded R) (hb : b≤1) :
    exitCarry (wordAt r t++R).reverse b=highInAt r t := by
  rw [wordAt_time,highInAt_time]
  exact right_collar_high_exit _ R b hR hb

private theorem base_frame_mod304 (t : Nat) :
    EightBulkRotation.rightFrameAt (t%304)=EightBulkRotation.rightFrameAt t := by
  have h76 : (t%304)%76=t%76 := by omega
  have hn : EightBulkRotation.next (t%304)=EightBulkRotation.next t := by unfold EightBulkRotation.next; omega
  have hlo : lowIn (t%304)=lowIn t := by
    simp only [lowIn,shift,EightBulkRotation.phase,Nat.mod_mod]
  have hhi : highIn (t%304)=highIn t := by
    simp only [highIn,shift,EightBulkRotation.phase,Nat.mod_mod]
  have hA : highA (t%304)=highA t := by
    simp only [highA,highWord,base_word_mod304,hhi]
  have hv : vPrev (t%304)=vPrev t := by
    simp only [vPrev,hn]
  simp only [EightBulkRotation.rightFrameAt,h76,hlo,hA,hv]

private theorem base_word_congr (u v : Nat) (h : u%304=v%304) :
    word u=word v :=
  (base_word_mod304 u).symm.trans ((congrArg word h).trans (base_word_mod304 v))

private theorem base_frame_congr (u v : Nat) (h : u%304=v%304) :
    EightBulkRotation.rightFrameAt u=EightBulkRotation.rightFrameAt v :=
  (base_frame_mod304 u).symm.trans
    ((congrArg EightBulkRotation.rightFrameAt h).trans (base_frame_mod304 v))

/-- Complete original physical right-cap acceptance at one spatial cut.
Every row is independent; the actual final edge returns to row zero. -/
def ReturningRightCapsAt (period r : Nat) (R : Nat → List Nat) : Prop :=
  ∀ t, t<period → Accept (rightFrameAtCut r t)
    (wordAt r t++R t) (wordAt r (t+1)++R ((t+1)%period))

def backShiftCaps (period r : Nat) (R : Nat → List Nat) (t : Nat) : List Nat :=
  R ((t+period-cutShift r)%period)

private theorem return_indices (period r t : Nat)
    (hp : period=304 ∨ period=912) (ht : t<period) :
    let u := (t+period-cutShift r)%period
    u<period ∧
    (u+cutShift r)%304=t%304 ∧
    (u+1+cutShift r)%304=(t+1)%304 ∧
    (u+1)%period=(((t+1)%period+period-cutShift r)%period) := by
  have hd : cutShift r<304 := Nat.mod_lt _ (by decide)
  rcases hp with rfl | rfl <;> dsimp only <;> omega

/-- Rotate all cap rows by the inverse time displacement. Every source,
successor, physical frame and closing edge maps to the checked cut-zero
return. No shorter cap period or equality of independent rows is assumed. -/
theorem returning_right_caps_to_zero (period r : Nat) (R : Nat → List Nat)
    (hp : period=304 ∨ period=912) (h : ReturningRightCapsAt period r R) :
    EightBulkMass.ReturningRightCaps period (backShiftCaps period r R) := by
  intro t ht
  let u := (t+period-cutShift r)%period
  have hi := return_indices period r t hp ht
  have hh := h u hi.1
  have hf : rightFrameAtCut r u=EightBulkRotation.rightFrameAt t :=
    (right_frame_time r u).trans
      (base_frame_congr (u+cutShift r) t hi.2.1)
  have hw : wordAt r u=word t :=
    (wordAt_time r u).trans (base_word_congr (u+cutShift r) t hi.2.1)
  have hz : wordAt r (u+1)=word (EightBulkRotation.next t) :=
    ((wordAt_time r (u+1)).trans
      (base_word_congr (u+1+cutShift r) (t+1) hi.2.2.1)).trans
        (base_word_next t).symm
  change Accept (EightBulkRotation.rightFrameAt t)
    (word t++R u)
    (word (EightBulkRotation.next t)++R (((t+1)%period+period-cutShift r)%period))
  have hn : (u+1)%period=(((t+1)%period+period-cutShift r)%period) := hi.2.2.2
  rw [hf,hw,hz,hn] at hh
  exact hh

/-- All eight spatial cuts inherit the cut-zero304-step obstruction.
The quantified cap rows may have arbitrary widths, including empty tails. -/
theorem no_returning_right_caps304_all_cuts (r : Nat) (R : Nat → List Nat) :
    ¬ ReturningRightCapsAt 304 r R := by
  intro h
  exact EightBulkMass.no_returning_right_caps304 (backShiftCaps 304 r R)
    (returning_right_caps_to_zero 304 r R (Or.inl rfl) h)

/-- The same complete transport covers all spatial cuts for912 steps.
No exclusion of2736-step or arbitrary-period returns is claimed. -/
theorem no_returning_right_caps912_all_cuts (r : Nat) (R : Nat → List Nat) :
    ¬ ReturningRightCapsAt 912 r R := by
  intro h
  exact EightBulkMass.no_returning_right_caps912 (backShiftCaps 912 r R)
    (returning_right_caps_to_zero 912 r R (Or.inr rfl) h)

#print axioms wordAt_eq_rotate
#print axioms cutShift_formula
#print axioms word_time38
#print axioms ports_time38
#print axioms right_frame_time38
#print axioms wordAt_time
#print axioms lowInAt_time
#print axioms highInAt_time
#print axioms highAAt_time
#print axioms vPrevAt_time
#print axioms right_frame_time
#print axioms right_high_exit
#print axioms returning_right_caps_to_zero
#print axioms no_returning_right_caps304_all_cuts
#print axioms no_returning_right_caps912_all_cuts

end NeutralNineCap.EightBulkCuts
