import P196.NeutralNineCap.EightBulkGapCollarCandidates
import P196.NeutralNineCap.EightBulkPrefixLift

/-! Exact finite observed data for one original physical step.
The same admissible full source row supplies both scans and the global
overflow. The target observations are of nextColumns of that same row.
Literal collar existence and actual temporal crop placement remain
explicit premises. This file does not yet infer the E8 frame ports. -/
namespace NeutralNineCap.EightBulkObservedPhysicalTransition

open DecimalDigits FoldedDecimal
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkGapCollarCandidates

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingPhysicalObservedGapCell" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkGapCollarCandidates
    `NeutralNineCap.EightBulkGapCollarCandidates.actual_gap_cell))
macro "existingPhysicalObservedSchedule" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.schedule_table))

def observedLow (x y : Nat) (gap : List Nat) (i : Nat) : Nat :=
  localScan (gapCell x y gap) (x/10) i

def observedHigh (x y : Nat) (gap : List Nat) (i : Nat) : Nat :=
  localScan (fun d=>gapCell x y gap (gap.length+8-d))
    (y/10) (gap.length+9-i)

/-- The actual flat/growth interior formula. At relative position0,
the preceding cell is also the known constant left label. -/
def observedOutput (x y : Nat) (gap : List Nat) (g i : Nat) : Nat :=
  (gapCell x y gap i+observedLow x y gap i)%10 +
    (if g=0 then
      (gapCell x y gap i+observedHigh x y gap (i+1))%10
    else
      (gapCell x y gap (i-1)+observedHigh x y gap i)%10)

/-- Read a target window from the source cut. A zero/one target crop
uses at most the single actual coefficient before its target collar. -/
def croppedGapCell (x y : Nat) (gap : List Nat) (c crop i : Nat) : Nat :=
  if i<crop then gapCell x y gap (c-1)
  else gapCell x y gap (c+(i-crop))

/-- A finite, decidable physical edge on exact gap data. This is a
physical-output equality, not a postulated E8 Step. -/
def CandidatePhysicalEdge (t : Fin 304)
    (x y : Nat) (gap : List Nat) (c : Fin (gap.length+1))
    (x' y' : Nat) (gap' : List Nat) (c' : Fin (gap'.length+1))
    (g : Nat) : Prop :=
  ∀ i : Fin 15,
    observedOutput x y gap g (c.val+i.val) =
      croppedGapCell x' y' gap' c'.val
        (rightFrameAt t.val).targetLeft.length i.val

private theorem actual_next_interior
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (i : Nat) (hpos : 0<i) (hi : i<L) :
    nextColumns q L i =
      (q i+carry q i)%10 +
        (if carry q L=0 then
          (q i+carry q (L-(i+1)))%10
        else
          (q (i-1)+carry q (L-i))%10) := by
  have hs0 := hAd.2.2.2.1 i hi
  have hm0 : L-1-i=L-(i+1) := by omega
  have hs1 := hAd.2.2.2.1 (i-1) (by omega)
  have hm1 : L-1-(i-1)=L-i := by omega
  rw [hm1] at hs1
  by_cases hg : carry q L=0
  · simp only [nextColumns,if_pos hg,columnSum,reflected,output]
    rw [←hs0,hm0]
  · have hidx : L+1-1-i=L-i := by omega
    have hrev : L-i<L := by omega
    simp only [nextColumns,if_neg hg,columnSum,reflected,hidx,
      extended,if_pos hi,if_pos hrev,output]
    rw [←hs1]

private theorem actual_previous_gap_cell
    (q : Nat→Nat) (a m n x y : Nat) (gap : List Nat)
    (hm : 2≤m) (hn : 8≤n) (hfit : m≤a)
    (hleft : ∀ i,a-m≤i→i<a→q i=x)
    (hgap : ∀ i,i<gap.length→q (a+i)=gap.getD i 0)
    (hright : ∀ i,a+gap.length≤i→i<a+gap.length+n→q i=y)
    (i : Nat) (hi : i<gap.length+9) :
    q (a-1+i-1)=gapCell x y gap (i-1) := by
  by_cases hz : i=0
  · subst i
    have he : a-1+0-1=a-2 := by omega
    change q (a-1+0-1)=x
    rw [he]
    exact hleft _ (by omega) (by omega)
  · have he : a-1+i-1=a-1+(i-1) := by omega
    rw [he]
    exact existingPhysicalObservedGapCell q a m n x y gap
      (by omega) hn hfit hleft hgap hright (i-1) (by omega)

/-- Every emitted coefficient in the entire observed buffer is a
function of the gap, its stable labels and the actual global overflow.
Both directional carries are the forced scans of the SAME full row.
The ninth right cell supplies the flat branch's final reverse inlet. -/
theorem actual_observed_buffer_output
    (L : Nat) (q : Nat→Nat) (a m n x y : Nat) (gap : List Nat)
    (hAd : Admissible L q)
    (hm : 8≤m) (hn : 9≤n) (hfit : m≤a)
    (hend : a+gap.length+n≤L)
    (hx : x=6 ∨ x=12) (hy : y=6 ∨ y=12)
    (hleft : ∀ i,a-m≤i→i<a→q i=x)
    (hgap : ∀ i,i<gap.length→q (a+i)=gap.getD i 0)
    (hright : ∀ i,a+gap.length≤i→i<a+gap.length+n→q i=y) :
    ∀ i,i≤gap.length+8 →
      nextColumns q L (a-1+i)=observedOutput x y gap (carry q L) i := by
  have hc := actual_observed_buffer_carries L q a m n x y gap
    hAd hm hn hfit hend hx hy hleft hgap hright
  intro i hi
  have hcell := existingPhysicalObservedGapCell q a m n x y gap
    (by omega) (by omega) hfit hleft hgap hright i (by omega)
  have hprev := actual_previous_gap_cell q a m n x y gap
    (by omega) (by omega) hfit hleft hgap hright i (by omega)
  have hl := hc i (by omega)
  have hh := hc (i+1) (by omega)
  have he := actual_next_interior L q hAd (a-1+i) (by omega) (by omega)
  have hidx : L-(a-1+i+1)=L-(a-1+(i+1)) := by omega
  rw [hidx,hcell,hprev,hl.1,hl.2,hh.2] at he
  simpa only [observedOutput,observedLow,observedHigh] using he

private theorem crop_bound (t : Fin 304) :
    (rightFrameAt t.val).targetLeft.length≤1 := by
  have h : (rightFrameAt t.val).targetLeft.length<2 := by
    simpa only [rightFrameAt,PeriodicCapGluing.rightFrame,List.length_replicate]
      using (existingPhysicalObservedSchedule t).2.2.2
  omega

/-- An actual physical step with two explicitly present E8 candidates
and the original temporal crop induces the finite observed edge.
The target margins/gap belong to nextColumns q L itself, not an
independently selected next row. No E8 port compatibility is inferred. -/
theorem actual_candidate_physical_edge
    (L : Nat) (q : Nat→Nat)
    (a m n x y : Nat) (gap : List Nat)
    (a' m' n' x' y' : Nat) (gap' : List Nat)
    (t : Fin 304)
    (c : Fin (gap.length+1)) (c' : Fin (gap'.length+1))
    (hAd : Admissible L q)
    (hm : 8≤m) (hn : 9≤n) (hfit : m≤a)
    (hend : a+gap.length+n≤L)
    (hx : x=6 ∨ x=12) (hy : y=6 ∨ y=12)
    (hleft : ∀ i,a-m≤i→i<a→q i=x)
    (hgap : ∀ i,i<gap.length→q (a+i)=gap.getD i 0)
    (hright : ∀ i,a+gap.length≤i→i<a+gap.length+n→q i=y)
    (hm' : 8≤m') (hn' : 8≤n') (hfit' : m'≤a')
    (hend' : a'+gap'.length+n'≤nextWidth q L)
    (hleft' : ∀ i,a'-m'≤i→i<a'→nextColumns q L i=x')
    (hgap' : ∀ i,i<gap'.length→
      nextColumns q L (a'+i)=gap'.getD i 0)
    (hright' : ∀ i,a'+gap'.length≤i→i<a'+gap'.length+n'→
      nextColumns q L i=y')
    (hsource : IsCandidate x y gap t.val c)
    (htarget : IsCandidate x' y' gap' (t.val+1) c')
    (hposition : a'-1+c'.val=
      a-1+c.val+(rightFrameAt t.val).targetLeft.length) :
    CandidatePhysicalEdge t x y gap c x' y' gap' c' (carry q L) ∧
    (∀ i : Fin 7,gapCell x y gap (c.val+8+i.val)≤18) ∧
    (∀ i : Fin 7,gapCell x' y' gap' (c'.val+8+i.val)≤18) ∧
    observedHigh x y gap (c.val+15)≤1 := by
  have hcrop := crop_bound t
  have hs := hsource.1
  have ht := htarget.1
  have hout := actual_observed_buffer_output L q a m n x y gap hAd
    hm hn hfit hend hx hy hleft hgap hright
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have hi := i.isLt
    calc
      observedOutput x y gap (carry q L) (c.val+i.val) =
          nextColumns q L (a-1+(c.val+i.val)) :=
        (hout (c.val+i.val) (by omega)).symm
      _ = croppedGapCell x' y' gap' c'.val
          (rightFrameAt t.val).targetLeft.length i.val := by
        unfold croppedGapCell
        split
        next hbefore =>
          have he : a-1+(c.val+i.val)=a'-1+c'.val-1 := by omega
          rw [he]
          exact actual_previous_gap_cell (nextColumns q L)
            a' m' n' x' y' gap' (by omega) hn' hfit'
            hleft' hgap' hright' c'.val (by omega)
        next hafter =>
          have he : a-1+(c.val+i.val)=
              a'-1+(c'.val+(i.val-(rightFrameAt t.val).targetLeft.length)) := by
            omega
          rw [he]
          exact existingPhysicalObservedGapCell (nextColumns q L)
            a' m' n' x' y' gap' (by omega) hn' hfit'
            hleft' hgap' hright'
            (c'.val+(i.val-(rightFrameAt t.val).targetLeft.length)) (by omega)
  · intro i
    have hi := i.isLt
    have he := existingPhysicalObservedGapCell q a m n x y gap
      (by omega) (by omega) hfit hleft hgap hright
      (c.val+8+i.val) (by omega)
    rw [←he]
    exact hAd.2.2.1 _ (by omega)
  · intro i
    have hi := i.isLt
    have he := existingPhysicalObservedGapCell (nextColumns q L)
      a' m' n' x' y' gap' (by omega) hn' hfit'
      hleft' hgap' hright' (c'.val+8+i.val) (by omega)
    rw [←he]
    exact (NormalizationBridge.admissible_next q L hAd).2.2.1 _ (by omega)
  · have hh := (actual_observed_buffer_carries L q a m n x y gap
      hAd hm hn hfit hend hx hy hleft hgap hright)
      (c.val+15) (by omega)
    unfold observedHigh
    rw [←hh.2]
    exact carry_bounded q L hAd.2.2.1 _ (by omega)

#print axioms actual_observed_buffer_output
#print axioms actual_candidate_physical_edge

end NeutralNineCap.EightBulkObservedPhysicalTransition
