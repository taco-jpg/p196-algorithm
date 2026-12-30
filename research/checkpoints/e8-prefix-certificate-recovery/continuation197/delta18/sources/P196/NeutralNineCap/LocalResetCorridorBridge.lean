import P196.NeutralNineCap.UnboundedTrimActualRows
import P196.CarrySkewness.CorridorBoundaryCost
import Lean.PrivateName

/-!
A cap-local sufficient condition for the original successor metric, together
with an exact temporal obstruction to preserving that condition. The concrete
family loses every mixed neutral corridor after one legitimate flat step,
while its central stock remains three. No zero successor cost, all-time
survival, palindrome, or entry from 196 is inferred for that next row.
-/
namespace NeutralNineCap.LocalResetCorridorBridge
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.CarrySkewness
open NeutralNineCap.ActualLocalResetCap
open NeutralNineCap.LocalResetAbsorptionFamily
open NeutralNineCap.UnboundedTrimActualRows
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

macro "localCorridorMirrorLeft" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.UnboundedTrimActualRows
    `NeutralNineCap.UnboundedTrimActualRows.mirror_left))
macro "localCorridorMirrorMiddle" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.UnboundedTrimActualRows
    `NeutralNineCap.UnboundedTrimActualRows.mirror_middle))
macro "localCorridorMirrorSymmetric" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.UnboundedTrimActualRows
    `NeutralNineCap.UnboundedTrimActualRows.mirror_symmetric))
macro "localCorridorAppendRight" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.UnboundedTrimActualRows
    `NeutralNineCap.UnboundedTrimActualRows.getD_append_right))
macro "localCorridorReplicate" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.UnboundedTrimActualRows
    `NeutralNineCap.UnboundedTrimActualRows.getD_replicate))

/-- A nonempty run of neutral coefficients bracketed by opposite reset types. -/
def MixedNeutralCorridor (L : Nat) (q : Nat→Nat) : Prop :=
  ∃ a b,a+1<b ∧ b<L ∧ q a≠9 ∧ q b≠9 ∧
    (∀ i,a<i→i<b→q i=9) ∧ ¬ ((q a<9) ↔ (q b<9))

/-- A corridor wholly inside the actual source cap contributes the original
boundary-corrected metric lower bound. Only in-width coefficient equality is
used; the input numeral need not have a single-stock representation outside
that width. -/
theorem one_stock_cap_corridor_lower
    (B : List Nat) (c m : Nat) (d : Nat→Nat)
    (hd : ∀ i,i<2*B.length+m→d i≤9)
    (hrow : ∀ i,i<2*B.length+m→
      columnSum d (2*B.length+m) i=mirrorRow B c m i)
    (a b : Nat) (hab : a+1<b) (hb : b<B.length)
    (ha : B.getD a 0≠9) (hstrict : B.getD b 0≠9)
    (hneutral : ∀ i,a<i→i<b→B.getD i 0=9)
    (htypes : ¬ ((B.getD a 0<9) ↔ (B.getD b 0<9))) :
    18*(b-(a+2))+min 18 (edgeCost (B.getD a 0)+edgeCost (B.getD b 0))
      ≤successorCost d (2*B.length+m) := by
  have hcol (i : Nat) (hi : i<B.length) :
      columnSum d (2*B.length+m) i=B.getD i 0 :=
    (hrow i (by omega)).trans (localCorridorMirrorLeft B c m i hi)
  have hA:=hcol a (by omega)
  have hB:=hcol b hb
  have hcost:=actual_mixed_corridor_boundary_lower d (2*B.length+m) a b
    hd hab (by omega)
    (by simpa only [hA] using ha)
    (by simpa only [hB] using hstrict)
    (fun i hai hib=>by
      rw [hcol i (by omega)]
      exact hneutral i hai hib)
    (by simpa only [hA,hB] using htypes)
  simpa only [hA,hB] using hcost

private theorem source_prefix (r : Nat) :
    sourceRow r 1=12 ∧ sourceRow r 2=9 ∧ sourceRow r 3=0 := by
  have hlen : (sourceCap r).length=4*r+7 :=
    (arbitrary_growing_absorption r).2.2.2.2.2.1
  refine ⟨?_,?_,?_⟩
  · change mirrorRow (sourceCap r) 6 3 1=12
    rw [localCorridorMirrorLeft (sourceCap r) 6 3 1 (by omega)]
    rfl
  · change mirrorRow (sourceCap r) 6 3 2=9
    rw [localCorridorMirrorLeft (sourceCap r) 6 3 2 (by omega)]
    rfl
  · change mirrorRow (sourceCap r) 6 3 3=0
    rw [localCorridorMirrorLeft (sourceCap r) 6 3 3 (by omega)]
    rfl

/-- Every canonical realization of the actual source family has positive
successor cost, witnessed by its literal 12,9,0 corridor. -/
theorem actual_source_cost_lower
    (n r : Nat) (d : Nat→Nat) (hc : Canonical n d (sourceWidth r))
    (hrow : ∀ i,i<sourceWidth r→
      columnSum d (sourceWidth r) i=sourceRow r i) :
    18≤successorCost d (sourceWidth r) ∧
      ¬ Lychrel196.Palindrome (Lychrel196.step n) := by
  have hW : 17≤sourceWidth r := by dsimp [sourceWidth]; omega
  obtain ⟨hq1,hq2,hq3⟩:=source_prefix r
  have h1 : columnSum d (sourceWidth r) 1=12 :=
    (hrow 1 (by omega)).trans hq1
  have h2 : columnSum d (sourceWidth r) 2=9 :=
    (hrow 2 (by omega)).trans hq2
  have h3 : columnSum d (sourceWidth r) 3=0 :=
    (hrow 3 (by omega)).trans hq3
  have hcost:=actual_mixed_corridor_boundary_lower d (sourceWidth r) 1 3
    hc.2.1 (by omega) (by omega)
    (by rw [h1]; omega) (by rw [h3]; omega)
    (fun i hi hj=>by
      have he : i=2 := by omega
      subst i
      exact h2)
    (by rw [h1,h3]; simp)
  rw [h1,h3] at hcost
  change 18≤successorCost d (sourceWidth r) at hcost
  exact ⟨hcost,(actual_step_nonpalindrome_iff_successorCost_pos
    n d (sourceWidth r) hc).mpr (by omega)⟩

private theorem middle_width (r : Nat) :
    2*(middleCap r).length+3=sourceWidth r := by
  have hlen : (middleCap r).length=4*r+7 :=
    (arbitrary_growing_absorption r).2.2.2.2.2.2.1
  dsimp [sourceWidth]
  omega

private theorem middle_prefix (r : Nat) :
    middleRow r 1=4 ∧ middleRow r 3=2 := by
  have hlen : (middleCap r).length=4*r+7 :=
    (arbitrary_growing_absorption r).2.2.2.2.2.2.1
  constructor
  · change mirrorRow (middleCap r) 12 3 1=4
    rw [localCorridorMirrorLeft (middleCap r) 12 3 1 (by omega)]
    rfl
  · change mirrorRow (middleCap r) 12 3 3=2
    rw [localCorridorMirrorLeft (middleCap r) 12 3 3 (by omega)]
    rfl

private theorem middle_cap_nine (r i : Nat)
    (hi : i<(middleCap r).length) (h9 : (middleCap r).getD i 0=9) :
    i=2 := by
  have hlen : (middleCap r).length=4*r+7 :=
    (arbitrary_growing_absorption r).2.2.2.2.2.2.1
  by_cases hs : i<4
  · have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases hc with rfl | rfl | rfl | rfl
    · change 17=9 at h9
      omega
    · change 4=9 at h9
      omega
    · rfl
    · change 2=9 at h9
      omega
  · have ht : i-4<4*r+3 := by omega
    change ([17,4,9,2]++List.replicate (4*r+3) 3).getD i 0=9 at h9
    rw [localCorridorAppendRight [17,4,9,2] _ i (by change 4≤i; omega),
      localCorridorReplicate (4*r+3) 3 (i-4) ht] at h9
    omega

private theorem middle_symmetry (r i : Nat) (hi : i<sourceWidth r) :
    middleRow r i=middleRow r (sourceWidth r-1-i) := by
  have hw:=middle_width r
  simpa only [middleRow,hw] using
    localCorridorMirrorSymmetric (middleCap r) 12 3 i (by omega)

private theorem middle_row_nine (r i : Nat)
    (hi : i<sourceWidth r) (h9 : middleRow r i=9) :
    i=2 ∨ i=sourceWidth r-3 := by
  let k:=(middleCap r).length
  have hw : 2*k+3=sourceWidth r := middle_width r
  by_cases hl : i<k
  · have hleft : middleRow r i=(middleCap r).getD i 0 :=
      localCorridorMirrorLeft (middleCap r) 12 3 i hl
    exact Or.inl (middle_cap_nine r i hl (hleft.symm.trans h9))
  · by_cases hm : i<k+3
    · have hmid : middleRow r i=12 :=
        localCorridorMirrorMiddle (middleCap r) 12 3 i (by change k≤i; omega) hm
      rw [hmid] at h9
      omega
    · let j:=sourceWidth r-1-i
      have hj : j<k := by dsimp [j]; omega
      have hs : middleRow r i=middleRow r j := middle_symmetry r i hi
      have hj9 : middleRow r j=9 := hs.symm.trans h9
      have hjleft : middleRow r j=(middleCap r).getD j 0 :=
        localCorridorMirrorLeft (middleCap r) 12 3 j hj
      have he : j=2 := middle_cap_nine r j hj (hjleft.symm.trans hj9)
      right
      dsimp [j] at he
      omega

private theorem middle_nine_neighbors (r i : Nat)
    (hi : i<sourceWidth r) (h9 : middleRow r i=9) :
    0<i ∧ i+1<sourceWidth r ∧
      middleRow r (i-1)<9 ∧ middleRow r (i+1)<9 := by
  have hW : 17≤sourceWidth r := by dsimp [sourceWidth]; omega
  obtain ⟨h1,h3⟩:=middle_prefix r
  rcases middle_row_nine r i hi h9 with he | he
  · subst i
    refine ⟨by omega,by omega,?_,?_⟩
    · change middleRow r 1<9
      rw [h1]
      omega
    · change middleRow r 3<9
      rw [h3]
      omega
  · have hminus : sourceWidth r-1-(i-1)=3 := by omega
    have hplus : sourceWidth r-1-(i+1)=1 := by omega
    have hlo:=middle_symmetry r (i-1) (by omega)
    have hhi:=middle_symmetry r (i+1) (by omega)
    rw [hminus,h3] at hlo
    rw [hplus,h1] at hhi
    exact ⟨by omega,by omega,by rw [hlo]; omega,by rw [hhi]; omega⟩

private theorem middle_no_mixed (r : Nat) :
    ¬ MixedNeutralCorridor (sourceWidth r) (middleRow r) := by
  intro ⟨a,b,hab,hb,_,_,hn,htypes⟩
  have h9:=hn (a+1) (by omega) hab
  obtain ⟨_,_,hleft,hright⟩:=middle_nine_neighbors r (a+1) (by omega) h9
  have hA : middleRow r a<9 := by
    simpa only [Nat.add_sub_cancel] using hleft
  have hBindex : b=a+2 := by
    by_cases hgap : a+2<b
    · have hnext:=hn (a+2) (by omega) hgap
      have hsmall : middleRow r (a+2)<9 := by
        simpa only [Nat.add_assoc] using hright
      omega
    · omega
  have hB : middleRow r b<9 := by
    rw [hBindex]
    simpa only [Nat.add_assoc] using hright
  exact htypes ⟨fun _=>hB,fun _=>hA⟩

/-- The mixed-corridor certificate is not an invariant of the actual
single-stock transfer. The successor still has its complete central stock
of three, but it has no such corridor anywhere within its physical width.
The conclusion is about this witness, not about zero metric cost. -/
theorem mixed_corridor_not_preserved (r : Nat) :
    let W:=sourceWidth r
    let q:=sourceRow r
    let Q:=nextColumns q W
    Admissible W q ∧ carry q W=0 ∧ nextWidth q W=W ∧
    MixedNeutralCorridor W q ∧
    (∀ i,i<W→Q i=middleRow r i) ∧
    Admissible W Q ∧ carry Q W=1 ∧ ¬ MixedNeutralCorridor W Q := by
  change Admissible (sourceWidth r) (sourceRow r) ∧
    carry (sourceRow r) (sourceWidth r)=0 ∧
    nextWidth (sourceRow r) (sourceWidth r)=sourceWidth r ∧
    MixedNeutralCorridor (sourceWidth r) (sourceRow r) ∧
    (∀ i,i<sourceWidth r→nextColumns (sourceRow r) (sourceWidth r) i=middleRow r i) ∧
    Admissible (sourceWidth r) (nextColumns (sourceRow r) (sourceWidth r)) ∧
    carry (nextColumns (sourceRow r) (sourceWidth r)) (sourceWidth r)=1 ∧
    ¬ MixedNeutralCorridor (sourceWidth r) (nextColumns (sourceRow r) (sourceWidth r))
  obtain ⟨hAd,hg,hwidth,_,heq,hAQ,hQg,_,_,_,_,_⟩:=actual_two_rows r
  have hW : 17≤sourceWidth r := by dsimp [sourceWidth]; omega
  obtain ⟨h1,h2,h3⟩:=source_prefix r
  have hsource : MixedNeutralCorridor (sourceWidth r) (sourceRow r) := by
    refine ⟨1,3,by omega,by omega,by rw [h1]; omega,
      by rw [h3]; omega,?_,?_⟩
    · intro i hi hj
      have he : i=2 := by omega
      subst i
      exact h2
    · rw [h1,h3]
      simp
  refine ⟨hAd,hg,hwidth,hsource,heq,hAQ,hQg,?_⟩
  intro ⟨a,b,hab,hb,ha,hstrict,hn,htypes⟩
  apply middle_no_mixed r
  refine ⟨a,b,hab,hb,?_,?_,?_,?_⟩
  · simpa only [heq a (by omega)] using ha
  · simpa only [heq b hb] using hstrict
  · intro i hai hib
    simpa only [heq i (by omega)] using hn i hai hib
  · simpa only [heq a (by omega),heq b hb] using htypes

#print axioms one_stock_cap_corridor_lower
#print axioms actual_source_cost_lower
#print axioms mixed_corridor_not_preserved
end NeutralNineCap.LocalResetCorridorBridge
