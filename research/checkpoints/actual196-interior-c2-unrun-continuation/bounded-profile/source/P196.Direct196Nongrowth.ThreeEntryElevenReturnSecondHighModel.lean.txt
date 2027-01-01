import P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior

/-!
SOURCE_ONLY_UNCOMPILED.
The original k3 profile already supplies a non-low second row C.
A complete fixed physical window satisfies that strengthened relation.
This is not a seed196 occurrence, an earlier-image exclusion, or a
counterexample to the original actual first-hit statement.
-/
namespace Direct196Nongrowth.ThreeEntryElevenReturnSecondHighModel

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
open Direct196Nongrowth.ThreeEntryElevenReturnInterior

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

/-- The SAME complete relation, including genuine C width, center,
nongrowth and the second non-low witness supplied by the old profile. -/
def ReturnRowsWithSecondHigh (K W L : Nat) (S P R Q B : Nat → Nat) : Prop :=
  ReturnRows K W L S P R Q B ∧
  Admissible L (nextColumns B L) ∧
  carry (nextColumns B L) L=0 ∧
  ∃ j,j<L ∧ 10≤nextColumns B L j

/-- This uses earlier_high1, actual1 and zero1 of the supplied record.
It does not add a second non-low hypothesis. -/
theorem same_selected_second_high
    (t L W : Nat) (d e g : Nat → Nat)
    (old : IncomingEntryProfiledRun t L 3 W d e g) :
    Admissible L (nextColumns (columnSum e L) L) ∧
    carry (nextColumns (columnSum e L) L) L=0 ∧
    ∃ j,j<L ∧ 10≤nextColumns (columnSum e L) L j := by
  obtain ⟨f,canonical,mapped⟩ :=
    old.strong.entry.full.profiled.run.actual 1 (by decide)
  have sameColumns : ∀ j,j<L →
      columnSum f L j=nextColumns (columnSum e L) L j := by
    simpa only [iterPairs] using mapped
  have admissible := NormalizationBridge.admissible_congr L
    (columnSum f L) (nextColumns (columnSum e L) L)
    (NormalizationBridge.canonical_admissible _ f L canonical) sameColumns
  have flat : carry (nextColumns (columnSum e L) L) L=0 := by
    simpa only [iterPairs] using
      old.strong.entry.full.profiled.run.zero 1 (by decide)
  have high : ∃ j,j<L ∧ 10≤nextColumns (columnSum e L) L j := by
    simpa only [iterPairs] using
      old.strong.entry.full.profiled.earlier_high 1 (by decide)
  exact ⟨admissible,flat,high⟩

/-- Whole c404 selected conclusion first; every supplied ReturnRows
record is strengthened at the same Q and B without changing r or count. -/
theorem same_selected_eleven_second_high
    (t L W : Nat) (d e g : Nat → Nat)
    (old : IncomingEntryProfiledRun t L 3 W d e g)
    (canonical : Canonical (orbit 196 (t-3)) g W)
    (growing : carry (columnSum g W) W=1) :
    SelectedInteriorData t L W d e g ∧
    (∀ (K : Nat) (S P R : Nat → Nat),
      ReturnRows K W L S P R (columnSum g W) (columnSum e L) →
      ReturnRowsWithSecondHigh K W L S P R
        (columnSum g W) (columnSum e L)) := by
  have retained := same_selected_eleven_return_interior
    t L W d e g old canonical growing
  have second := same_selected_second_high t L W d e g old
  refine ⟨retained,?_⟩
  intro K S P R rows
  exact ⟨rows,second⟩

private theorem bounded_from_fin {L : Nat} {p : Nat → Prop}
    (h : ∀ i : Fin L,p i.val) :
    ∀ i,i<L → p i := by
  intro i room
  exact h ⟨i,room⟩

private theorem positive_from_fin {L : Nat} {p : Nat → Prop}
    (h : ∀ i : Fin L,0<i.val → p i.val) :
    ∀ i,0<i → i<L → p i := by
  intro i positive room
  exact h ⟨i,room⟩ positive

private theorem admissible_from_fin (L : Nat) (q : Nat → Nat)
    (h : 0<L ∧ 0<q 0 ∧
      ∀ i : Fin L,q i.val≤18 ∧ q i.val=q (L-1-i.val) ∧
        (i.val=L-1-i.val → q i.val%2=0)) :
    Admissible L q := by
  refine ⟨h.1,h.2.1,?_,?_,?_⟩
  · intro i room
    exact (h.2.2 ⟨i,room⟩).1
  · intro i room
    exact (h.2.2 ⟨i,room⟩).2.1
  · intro i room center
    exact (h.2.2 ⟨i,room⟩).2.2 center

def modelS (i : Nat) : Nat :=
  ([11,7,8,0,18,18,0,8,7,11] : List Nat).getD i 0

def modelP (i : Nat) : Nat :=
  ([2,9,15,8,9,18,9,8,15,9,2] : List Nat).getD i 0

def modelR (i : Nat) : Nat :=
  ([5,9,10,18,9,16,9,18,10,9,5] : List Nat).getD i 0

def modelQ (i : Nat) : Nat :=
  ([11,9,1,18,0,14,0,18,1,9,11] : List Nat).getD i 0

def modelB (i : Nat) : Nat :=
  ([2,1,11,10,9,5,5,9,10,11,1,2] : List Nat).getD i 0

def modelC (i : Nat) : Nat :=
  ([4,3,3,1,9,11,11,9,1,3,3,4] : List Nat).getD i 0

def modelD (i : Nat) : Nat :=
  ([8,6,6,3,9,3,3,9,3,6,6,8] : List Nat).getD i 0

/-- Finite universal proofs check EVERY position of the fixed full words,
including all centers and both endpoints. No candidate search is performed. -/
theorem model_return_rows :
    ReturnRows 10 11 12 modelS modelP modelR modelQ modelB := by
  refine ⟨admissible_from_fin _ _ (by decide),
    admissible_from_fin _ _ (by decide),
    admissible_from_fin _ _ (by decide),
    admissible_from_fin _ _ (by decide),
    admissible_from_fin _ _ (by decide),
    by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    bounded_from_fin (by decide),bounded_from_fin (by decide),
    bounded_from_fin (by decide),bounded_from_fin (by decide),
    by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide,
    bounded_from_fin (by decide),⟨2,by decide,by decide⟩,
    positive_from_fin (by decide)⟩

theorem model_second_high :
    ReturnRowsWithSecondHigh 10 11 12 modelS modelP modelR modelQ modelB := by
  exact ⟨model_return_rows,admissible_from_fin _ _ (by decide),
    by decide,⟨5,by decide,by decide⟩⟩

theorem model_following_rows :
    (∀ i,i<12 → nextColumns modelB 12 i=modelC i) ∧
    (∀ i,i<12 → nextColumns modelC 12 i=modelD i) ∧
    Admissible 12 modelC ∧ Admissible 12 modelD ∧
    carry modelC 12=0 ∧ carry modelD 12=0 ∧
    modelB 2=11 ∧ modelC 5=11 ∧ (∀ i,i<12 → modelD i≤9) := by
  exact ⟨bounded_from_fin (by decide),bounded_from_fin (by decide),
    admissible_from_fin _ _ (by decide),admissible_from_fin _ _ (by decide),
    by decide,by decide,by decide,by decide,bounded_from_fin (by decide)⟩

def modelValue (j : Nat) : Nat :=
  ([2000990879,11781980881,30590899592,60190709095,
    119281418201,222095601112,433202191334,866393393668] : List Nat).getD j 0

def modelWidth (j : Nat) : Nat :=
  if j=0 then 10 else if j≤3 then 11 else 12

def modelDigits (j i : Nat) : Nat :=
  (modelValue j / 10^i)%10

def modelColumn (j i : Nat) : Nat :=
  match j with
  | 0 => modelS i
  | 1 => modelP i
  | 2 => modelR i
  | 3 => modelQ i
  | 4 => modelB i
  | 5 => modelC i
  | 6 => modelD i
  | _ => 0

theorem model_canonical (j : Nat) (room : j<8) :
    Canonical (modelValue j) (modelDigits j) (modelWidth j) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact (by decide : ∀ k : Fin 8,0<modelWidth k.val) ⟨j,room⟩
  · intro i _
    have bound := Nat.mod_lt (modelValue j/10^i) (by decide : 0<10)
    change (modelValue j/10^i)%10≤9
    omega
  · exact (by decide : ∀ k : Fin 8,
      0<modelDigits k.val (modelWidth k.val-1)) ⟨j,room⟩
  · exact (by decide : ∀ k : Fin 8,
      value (modelDigits k.val) (modelWidth k.val)=modelValue k.val) ⟨j,room⟩

/-- The SAME eight canonical integers give all seven numeric transitions,
all seven complete folded words, and their first palindrome at the last row.
No time label is assigned to this independent local window. -/
theorem model_physical_window :
    (∀ j,j<8 → Canonical (modelValue j) (modelDigits j) (modelWidth j)) ∧
    (∀ j,j<7 → step (modelValue j)=modelValue (j+1)) ∧
    (∀ j,j<7 → ∀ i,i<modelWidth j →
      columnSum (modelDigits j) (modelWidth j) i=modelColumn j i) ∧
    (∀ j,j<7 → ¬Palindrome (modelValue j)) ∧
    Palindrome (modelValue 7) := by
  refine ⟨model_canonical,bounded_from_fin (by decide),?_,
    bounded_from_fin (by decide),by decide⟩
  intro j room
  exact bounded_from_fin
    ((by decide : ∀ k : Fin 7,∀ i : Fin (modelWidth k.val),
      columnSum (modelDigits k.val) (modelWidth k.val) i.val=
        modelColumn k.val i.val) ⟨j,room⟩)

/-- This refutes only the generic physical exclusion. It does not negate
the original seed196 first-hit hypothesis or assert its occurrence. -/
theorem not_uniform_second_high_exclusion :
    ¬ (∀ (K W L : Nat) (S P R Q B : Nat → Nat),
      ReturnRowsWithSecondHigh K W L S P R Q B → False) := by
  intro excluded
  exact excluded 10 11 12 modelS modelP modelR modelQ modelB model_second_high

/-- Missing actual-history link, allowing EVERY canonical numeric
realization of the folded S word, not only the chosen modelValue0.
No inhabitant or universal negation of this proposition is supplied. -/
def Original196FoldedCompletion (r : Nat) : Prop :=
  104≤r ∧
  (∃ f,Canonical (orbit 196 r) f 10 ∧
    ∀ i,i<10 → columnSum f 10 i=modelS i) ∧
  (∀ u,u<r → ¬Palindrome (orbit 196 u))

#print axioms same_selected_second_high
#print axioms same_selected_eleven_second_high
#print axioms model_second_high
#print axioms model_physical_window
#print axioms not_uniform_second_high_exclusion

end Direct196Nongrowth.ThreeEntryElevenReturnSecondHighModel
