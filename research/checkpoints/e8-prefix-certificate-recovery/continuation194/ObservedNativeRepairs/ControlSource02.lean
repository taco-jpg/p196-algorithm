import Lean.PrivateName
import P196.NeutralNineCap.EightBulkPhysicalPrefixEdge

/-! A single concrete full physical interface can continue once and then
lose its next growth boundary. The original row, clock, collar ports,
four exterior ports and prescribed crops are retained. This is a
counterexample to automatic persistence of those finite hypotheses,
not an assertion about the orbit of196 or alternative collar positions. -/
namespace NeutralNineCap.EightBulkFullInterfacePersistenceControl

open DecimalDigits FoldedDecimal
open N76UniformCapGluing N76LiteralBridge
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixLift
open NeutralNineCap.EightBulkGapCollarCandidates
open NeutralNineCap.EightBulkPhysicalPrefixEdge

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

macro "existingFullControlSchedule" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.schedule_table))

def controlGap : List Nat := [6,10,7,12,13,11,5,7,4,12]
def controlHalf : List Nat :=
  [7] ++ List.replicate 8 6 ++ controlGap ++ List.replicate 9 12
def controlRow (i : Nat) : Nat :=
  (controlHalf ++ controlHalf.reverse).getD i 0
def controlNext : Nat→Nat := nextColumns controlRow 56
def controlCandidate : Fin (controlGap.length+1) := ⟨2,by decide⟩

private theorem small_shift_frame
    (t : Fin 304) (h0 : shift t.val=0) (h1 : shift (next t.val)=0) :
    (rightFrameAt t.val).highLeft0.length=1-phase t.val%2 ∧
    (rightFrameAt t.val).targetLeft.length=0 := by
  have hs := existingFullControlSchedule t
  have hstep := hs.2.1
  have hbound := hs.2.2.2
  simp only [h0,h1,Nat.zero_add] at hstep
  have hc : (tableFrame (t.val%76)).targetLeft.length=0 := by omega
  constructor
  · simpa only [rightFrameAt,PeriodicCapGluing.rightFrame,
      List.length_replicate] using hs.2.2.1
  · simpa only [rightFrameAt,PeriodicCapGluing.rightFrame,
      List.length_replicate] using hc

private theorem fixed_frames :
    (rightFrameAt 1).highLeft0.length=0 ∧
    (rightFrameAt 1).targetLeft.length=0 ∧
    (rightFrameAt 2).highLeft0.length=1 ∧
    (rightFrameAt 2).targetLeft.length=0 := by
  have h1 := small_shift_frame (⟨1,by decide⟩ : Fin 304)
    (by decide +kernel) (by decide +kernel)
  have h2 := small_shift_frame (⟨2,by decide⟩ : Fin 304)
    (by decide +kernel) (by decide +kernel)
  simpa only [phase,Nat.reduceMod,Nat.reduceSub] using
    And.intro h1.1 (And.intro h1.2 h2)

private theorem source_facts :
    0<controlRow 0 ∧
    (∀ i : Fin 56,controlRow i.val≤18 ∧
      controlRow i.val=controlRow (55-i.val)) ∧
    (∀ i : Fin 8,controlRow (1+i.val)=6) ∧
    (∀ i : Fin 10,controlRow (9+i.val)=controlGap.getD i.val 0) ∧
    (∀ i : Fin 9,controlRow (19+i.val)=12) ∧
    (∀ i : Fin 8,controlRow (10+i.val)=(word 1).getD i.val 0) ∧
    IsCandidate 6 12 controlGap 1 controlCandidate ∧
    carry controlRow 10=lowIn 1 ∧
    carry controlRow 38=highIn 1 ∧ carry controlRow 56=0 ∧
    carry controlRow 1=0 ∧ carry controlRow 47=0 ∧
    carry controlRow 19=1 ∧ carry controlRow 28=1 := by
  unfold IsCandidate
  decide +kernel

private theorem row_admissible : Admissible 56 controlRow := by
  refine ⟨by decide,source_facts.1,?_,?_,?_⟩
  · intro i hi
    exact (source_facts.2.1 ⟨i,hi⟩).1
  · intro i hi
    simpa only [Nat.reduceSub] using (source_facts.2.1 ⟨i,hi⟩).2
  · intro i hi he
    omega

private theorem next_facts :
    nextWidth controlRow 56=56 ∧
    (∀ i : Fin 8,controlNext (1+i.val)=12) ∧
    (∀ i : Fin 9,controlNext (19+i.val)=6) ∧
    (∀ i : Fin 8,controlNext (10+i.val)=(word 2).getD i.val 0) ∧
    carry controlNext 10=lowIn 2 ∧
    carry controlNext 38=highIn 2 ∧ carry controlNext 56=1 ∧
    controlNext 9=13 ∧ controlNext 18=5 ∧ controlNext 0=14 ∧
    nextColumns controlNext 56 10=4 ∧ (word 3).getD 0 0=10 := by
  decide +kernel

/-- The complete original first interface is present at phase1,
width56 and cut10, with an observed gap at9 and margins8/9.
Both wrap/delay hypotheses are satisfied in the no-growth zero-crop
branch; all four exterior ports have their prescribed stable values. -/
theorem control_current_interface :
    Admissible 56 controlRow ∧
    (∀ i,1≤i→i<9→controlRow i=6) ∧
    (∀ i,i<10→controlRow (9+i)=controlGap.getD i 0) ∧
    (∀ i,19≤i→i<28→controlRow i=12) ∧
    IsCandidate 6 12 controlGap 1 controlCandidate ∧
    (∀ i,i<8→controlRow (10+i)=(word 1).getD i 0) ∧
    carry controlRow 10=lowIn 1 ∧
    carry controlRow (56-(10+8))=highIn 1 ∧
    carry controlRow 56=(rightFrameAt 1).highLeft0.length ∧
    (rightFrameAt 1).targetLeft.length=0 ∧
    ((rightFrameAt 1).targetLeft.length=1 →
      nextColumns controlRow 56 18=vPrev 1) ∧
    ((rightFrameAt 1).targetLeft.length=0 → carry controlRow 56=1 →
      extended controlRow 56 46=highA 1) ∧
    (carry controlRow 56=0 →
      carry controlRow 1=6/10 ∧ carry controlRow 47=6/10 ∧
      carry controlRow 19=12/10 ∧ carry controlRow 28=12/10) ∧
    (carry controlRow 56=1 →
      0<1 ∧ 28<56 ∧
      (controlRow 0=6 ∨ controlRow 0=27-2*6) ∧
      (controlRow 28=12 ∨ controlRow 28=27-2*12)) := by
  obtain ⟨_,_,hl,hgap,hr,hcollar,hcand,hlo,hhi,hg,he0,he1,he2,he3⟩ :=
    source_facts
  obtain ⟨hg1,hc1,_,_⟩ := fixed_frames
  refine ⟨row_admissible,?_,?_,?_,hcand,?_,hlo,hhi,hg.trans hg1.symm,
    hc1,?_,?_,?_,?_⟩
  · intro i h0 h1
    have h := hl ⟨i-1,by omega⟩
    have hi : 1+(i-1)=i := by omega
    simpa only [hi] using h
  · intro i hi
    exact hgap ⟨i,hi⟩
  · intro i h0 h1
    have h := hr ⟨i-19,by omega⟩
    have hi : 19+(i-19)=i := by omega
    simpa only [hi] using h
  · intro i hi
    exact hcollar ⟨i,hi⟩
  · intro hc
    omega
  · intro _ hbad
    omega
  · intro _
    exact ⟨he0,he1,he2,he3⟩
  · intro hbad
    omega

/-- The first physical transition really succeeds, including the
original prefix Step and the next collar ports and global clock.
The three displayed next coefficients are precisely the one-cell
source emissions used by the local and global reset criteria. -/
theorem control_first_transition_and_next_ports :
    nextWidth controlRow 56=56 ∧
    Admissible 56 controlNext ∧
    (∀ i,1≤i→i<9→controlNext i=12) ∧
    (∀ i,19≤i→i<28→controlNext i=6) ∧
    (∀ i,i<8→controlNext (10+i)=(word (next 1)).getD i 0) ∧
    Step (⟨1,by decide⟩ : Fin 304)
      (cells controlRow 18 7) (cells controlNext 18 7)
      (carry controlRow 31) ∧
    carry controlNext 10=lowIn (next 1) ∧
    carry controlNext (56-(10+8))=highIn (next 1) ∧
    carry controlNext 56=(rightFrameAt (next 1)).highLeft0.length ∧
    controlNext 9=13 ∧ controlNext 18=5 ∧ controlNext 0=14 := by
  obtain ⟨hw,hl,hr,hcollar,hlo,hhi,hg,h9,h18,h0,_,_⟩ := next_facts
  have hsource : ∀ i,i<8→controlRow (10+i)=(word 1).getD i 0 :=
    control_current_interface.2.2.2.2.2.1
  have htarget : ∀ i,i<8→controlNext (10+i)=(word (next 1)).getD i 0 := by
    intro i hi
    simpa only [next,Nat.reduceAdd,Nat.reduceMod] using hcollar ⟨i,hi⟩
  have hstep := actual_collar_prefix_step 56 controlRow 10
    (⟨1,by decide⟩ : Fin 304) row_admissible (by decide) (by decide)
    hsource (by
      intro i hi
      simpa only [fixed_frames.2.1,Nat.add_zero] using htarget i hi)
  have hAd : Admissible 56 controlNext := by
    have h := NormalizationBridge.admissible_next controlRow 56 row_admissible
    simpa only [hw,controlNext] using h
  refine ⟨hw,hAd,?_,?_,htarget,?_,?_,?_,?_,h9,h18,h0⟩
  · intro i h0 h1
    have h := hl ⟨i-1,by omega⟩
    have hi : 1+(i-1)=i := by omega
    simpa only [hi] using h
  · intro i h0 h1
    have h := hr ⟨i-19,by omega⟩
    have hi : 19+(i-19)=i := by omega
    simpa only [hi] using h
  · simpa only [fixed_frames.2.1,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceSub,controlNext] using hstep
  · simpa only [next,Nat.reduceAdd,Nat.reduceMod] using hlo
  · simpa only [next,Nat.reduceAdd,Nat.reduceMod,Nat.reduceSub] using hhi
  · simpa only [next,Nat.reduceAdd,Nat.reduceMod,fixed_frames.2.2.1] using hg

/-- The successful first interface is not a persistence theorem.
At the following growth edge the left exterior coefficient14 is
neither12 nor3, and the prescribed phase3 collar fails at its head.
No claim is made about any other position or about actual196. -/
theorem control_next_growth_boundary_and_prescribed_collar_fail :
    carry controlNext 56=1 ∧
    (rightFrameAt 2).targetLeft.length=0 ∧
    controlNext 0=14 ∧
    ¬(controlNext 0=12 ∨ controlNext 0=27-2*12) ∧
    nextColumns controlNext 56 10=4 ∧ (word (next 2)).getD 0 0=10 ∧
    ¬(∀ i,i<8 →
      nextColumns controlNext 56 (10+(rightFrameAt 2).targetLeft.length+i)=
        (word (next 2)).getD i 0) := by
  obtain ⟨_,_,_,_,_,_,hg,_,_,h0,hbad,hhead⟩ := next_facts
  have hc := fixed_frames.2.2.2
  have hh : (word (next 2)).getD 0 0=10 := by
    simpa only [next,Nat.reduceAdd,Nat.reduceMod] using hhead
  refine ⟨hg,hc,h0,?_,hbad,hh,?_⟩
  · rw [h0]
    decide
  · intro h
    have hfirst := h 0 (by decide)
    simp only [hc,Nat.add_zero] at hfirst
    have he : (4 : Nat)=10 := hbad.symm.trans (hfirst.trans hh)
    omega

#print axioms control_current_interface
#print axioms control_first_transition_and_next_ports
#print axioms control_next_growth_boundary_and_prescribed_collar_fail

end NeutralNineCap.EightBulkFullInterfacePersistenceControl
