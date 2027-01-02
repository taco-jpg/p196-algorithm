import P196.Actual196NongrowthAdjacency.SourceNineEighteenReturn
import P196.Actual196NongrowthAdjacency.SourceNineFourthGap
import P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior
import Lean.PrivateName

set_option autoImplicit false
set_option Elab.async false

/- Imported-object audit. The historical FULL artifact is retained separately.
The twelve alias proofs only apply the exact imported private declarations;
no original candidate proof body is copied or re-elaborated here. -/

macro "c404_imported_private_1" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior `Direct196Nongrowth.ThreeEntryElevenReturnInterior.least_failure))

macro "c404_imported_private_2" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior `Direct196Nongrowth.ThreeEntryElevenReturnInterior.first_nine_exit))

macro "c404_imported_private_3" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior `Direct196Nongrowth.ThreeEntryElevenReturnInterior.nine_prefix_ports))

macro "c404_imported_private_4" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior `Direct196Nongrowth.ThreeEntryElevenReturnInterior.low_prefix_carry))

macro "c404_imported_private_5" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior `Direct196Nongrowth.ThreeEntryElevenReturnInterior.growing_row))

macro "c404_imported_private_6" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior `Direct196Nongrowth.ThreeEntryElevenReturnInterior.source_toggle))

macro "c404_imported_private_7" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior `Direct196Nongrowth.ThreeEntryElevenReturnInterior.source_nine_prefix))

macro "c404_imported_private_8" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior `Direct196Nongrowth.ThreeEntryElevenReturnInterior.growth_small_prefix))

macro "c404_imported_private_9" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior `Direct196Nongrowth.ThreeEntryElevenReturnInterior.guarded_small_prefix))

macro "c404_imported_private_10" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior `Direct196Nongrowth.ThreeEntryElevenReturnInterior.nine_eleven_low_next))

macro "c404_imported_private_11" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior `Direct196Nongrowth.ThreeEntryElevenReturnInterior.temporal_admissible))

macro "c404_imported_private_12" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior `Direct196Nongrowth.ThreeEntryElevenReturnInterior.same_selected_count_one_interior))

namespace Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FirstHitIncomingHeadDispatch
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.FirstHitElevenReturnSourceSeven
open Direct196Nongrowth.ThreeEntryIncomingAdjacent

theorem literal_private_least_failure (f : Nat → Nat) (n : Nat) (bad : f n≠9) :
    ∃ i,i≤n ∧ f i≠9 ∧ ∀ j,j<i → f j=9 := by
  exact c404_imported_private_1 f n bad

theorem literal_private_first_nine_exit (W : Nat) (P : Nat → Nat)
    (admissible : Admissible W P) (head : P 0=2) (second : P 1=9)
    (room : 1<W) :
    ∃ i,2≤i ∧ i<W ∧ P i≠9 ∧ ∀ j,0<j → j<i → P j=9 := by
  exact c404_imported_private_2 W P admissible head second room

theorem literal_private_nine_prefix_ports (W i : Nat) (q : Nat → Nat)
    (admissible : Admissible W q) (room : i<W)
    (sourcePrefix : ∀ j,0<j → j<i → q j=9) :
    ∀ j,0<j → j≤i →
      carry q j=carry q 1 ∧ carry q (W-j)=carry q (W-1) := by
  exact c404_imported_private_3 W i q admissible room sourcePrefix

theorem literal_private_low_prefix_carry (q : Nat → Nat) (i : Nat)
    (low : ∀ j,j<i → q j≤9) : carry q i=0 := by
  exact c404_imported_private_4 q i low

theorem literal_private_growing_row (K W : Nat) (S P : Nat → Nat)
    (admissible : Admissible K S) (width : K+1=W)
    (growing : carry S K=1)
    (mapped : ∀ j,j<W → nextColumns S K j=P j)
    (i : Nat) (positive : 0<i) (room : i<K) :
    P i=(S i+carry S i)%10+(S (i-1)+carry S (K-i))%10 := by
  exact c404_imported_private_5 K W S P admissible width growing mapped i positive room

theorem literal_private_source_toggle (x y a b u v : Nat)
    (xb : x≤18) (yb : y≤18) (ub : u≤1) (vb : v≤1)
    (ordinary : a=(x+u)/10) (reflected : b=(y+v)/10)
    (row : 9=(y+a)%10+(x+b)%10) :
    ((x=7 ∨ x=16) → y=2 ∨ y=11) ∧
    ((x=2 ∨ x=11) → y=7 ∨ y=16) := by
  exact c404_imported_private_6 x y a b u v xb yb ub vb ordinary reflected row

theorem literal_private_source_nine_prefix (K W i : Nat) (S P : Nat → Nat)
    (admissible : Admissible K S) (width : K+1=W)
    (growing : carry S K=1)
    (mapped : ∀ j,j<W → nextColumns S K j=P j)
    (second : S 1=7) (room : i<K)
    (sourcePrefix : ∀ j,0<j → j<i → P j=9) :
    ∀ j,0<j → j<i →
      (j%2=1 → S j=7 ∨ S j=16) ∧
      (j%2=0 → S j=2 ∨ S j=11) := by
  exact c404_imported_private_7 K W i S P admissible width growing mapped second room sourcePrefix

theorem literal_private_growth_small_prefix (W L i : Nat) (Q B : Nat → Nat)
    (admissible : Admissible W Q) (width : W+1=L)
    (growing : carry Q W=1)
    (mapped : ∀ j,j<L → nextColumns Q W j=B j)
    (head : Q 0=11) (room : i<W) (_two : 2≤i)
    (sourcePrefix : ∀ j,0<j → j<i → Q j=9) :
    ∀ j,j<i → B j≤2 ∨ B j=9 := by
  exact c404_imported_private_8 W L i Q B admissible width growing mapped head room _two sourcePrefix

theorem literal_private_guarded_small_prefix (L i : Nat) (B : Nat → Nat)
    (admissible : Admissible L B) (flat : carry B L=0)
    (room : i<L)
    (guard : ∀ j,j<L → DoubleLowGuard (B j)
      (carry B j+carry B (L-1-j))
      (carry (nextColumns B L) j+carry (nextColumns B L) (L-1-j)))
    (small : ∀ j,j<i → B j≤2 ∨ B j=9) :
    carry B i=0 ∧ carry (nextColumns B L) i=0 := by
  exact c404_imported_private_9 L i B admissible flat room guard small

theorem literal_private_nine_eleven_low_next (W L : Nat) (Q B : Nat → Nat)
    (admissible : Admissible W Q) (width : W+1=L)
    (growing : carry Q W=1)
    (mapped : ∀ j,j<L → nextColumns Q W j=B j)
    (head : Q 0=11)
    (alphabet : ∀ j,j<W → Q j=9 ∨ Q j=11) :
    ∀ j,j<L → B j≤4 := by
  exact c404_imported_private_10 W L Q B admissible width growing mapped head alphabet

theorem literal_private_temporal_admissible (t W : Nat) (g : Nat → Nat)
    (temporal : ElevenTemporalData t W g) (u : Nat) (before : u≤t) :
    Admissible (ActualWidth u) (ActualColumns u) := by
  exact c404_imported_private_11 t W g temporal u before

theorem literal_private_same_selected_count_one_interior
    (t L W : Nat) (d e g : Nat → Nat)
    (old : IncomingEntryProfiledRun t L 3 W d e g)
    (canonical : Canonical (orbit 196 (t-3)) g W)
    (growing : carry (columnSum g W) W=1)
    (selected : IncomingAdjacentData W L g e)
    (outer : columnSum g W 0=11)
    (r : Nat) (time : t-3=r+3) (edge : ThreeStepElevenReturn r) :
    ReturnRows (ActualWidth r) W L
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
      (columnSum g W) (columnSum e L) ∧
    ∃ i,ReturnInteriorAt (ActualWidth r) W
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
      (columnSum g W) i := by
  exact c404_imported_private_12 t L W d e g old canonical growing selected outer r time edge

/- Literal source-header applications for all three public theorems. -/
example (K W L : Nat) (S P R Q B : Nat → Nat)
    (rows : ReturnRows K W L S P R Q B) :
    ∃ i,ReturnInteriorAt K W S P R Q i := by
  exact Direct196Nongrowth.ThreeEntryElevenReturnInterior.return_rows_interior K W L S P R Q B rows

example
    (t L W : Nat) (d e g : Nat → Nat)
    (old : IncomingEntryProfiledRun t L 3 W d e g)
    (canonical : Canonical (orbit 196 (t-3)) g W)
    (growing : carry (columnSum g W) W=1) :
    SelectedInteriorData t L W d e g := by
  exact Direct196Nongrowth.ThreeEntryElevenReturnInterior.same_selected_eleven_return_interior t L W d e g old canonical growing

example
    (t L : Nat) (d : Nat → Nat)
    (time : 110≤t) (canonical : Canonical (orbit 196 t) d L)
    (minimal : ∀ u,u≤t → ¬Palindrome (orbit 196 u))
    (palindrome : Palindrome (orbit 196 (t+1))) :
    (IncomingEntryCases t L d ∧ IncomingAdjacentCases t L d) ∧
    (∀ (W : Nat) (e g : Nat → Nat),
      IncomingEntryProfiledRun t L 3 W d e g →
      Canonical (orbit 196 (t-3)) g W →
      carry (columnSum g W) W=1 → SelectedInteriorData t L W d e g) := by
  exact Direct196Nongrowth.ThreeEntryElevenReturnInterior.first_hit_eleven_return_interior t L d time canonical minimal palindrome

end Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit

/- Imported literal audit: the exact historical source is retained separately. Imported recursive clauses remain complete in CONTRACTS; their audit entries below assert signatures only. -/

namespace Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FirstHitIncomingHeadDispatch
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.FirstHitElevenReturnSourceSeven
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
set_option autoImplicit false
set_option Elab.async false

example (K W L : Nat) (S P R Q B : Nat → Nat) : (Direct196Nongrowth.ThreeEntryElevenReturnInterior.ReturnRows K W L S P R Q B) ↔ (
  Admissible K S ∧ Admissible W P ∧ Admissible W R ∧
  Admissible W Q ∧ Admissible L B ∧ K+1=W ∧ W+1=L ∧
  carry S K=1 ∧ carry P W=0 ∧ carry R W=0 ∧ carry Q W=1 ∧
  carry B L=0 ∧
  (∀ j,j<W → nextColumns S K j=P j) ∧
  (∀ j,j<W → nextColumns P W j=R j) ∧
  (∀ j,j<W → nextColumns R W j=Q j) ∧
  (∀ j,j<L → nextColumns Q W j=B j) ∧
  S 0=11 ∧ S 1=7 ∧ P 0=2 ∧ P 1=9 ∧ R 0=5 ∧ R 1=9 ∧
  Q 0=11 ∧ Q 1=9 ∧ carry P (W-1)=1 ∧ carry R (W-1)=1 ∧
  (∀ j,j<L → DoubleLowGuard (B j)
    (carry B j+carry B (L-1-j))
    (carry (nextColumns B L) j+carry (nextColumns B L) (L-1-j))) ∧
  (∃ j,j<L ∧ 10≤B j) ∧
  (∀ j,0<j → j<W → IncomingPhysicalCell W L Q B j ∧
    IncomingPairRestrictions W Q j)
) := Iff.rfl

#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ReturnRows
#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ReturnRows

end Direct196Nongrowth.ThreeEntryElevenReturnInterior

namespace Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FirstHitIncomingHeadDispatch
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.FirstHitElevenReturnSourceSeven
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
set_option autoImplicit false
set_option Elab.async false

example (K W : Nat) (S P R Q : Nat → Nat) (i : Nat) : (Direct196Nongrowth.ThreeEntryElevenReturnInterior.ReturnInteriorAt K W S P R Q i) ↔ (
  2≤i ∧ i<K ∧ 2*i+2<W ∧ i%2=0 ∧
  (∀ j,0<j → j<i → P j=9 ∧ R j=9 ∧ Q j=9) ∧
  (∀ j,0<j → j<i →
    (j%2=1 → S j=7 ∨ S j=16) ∧
    (j%2=0 → S j=2 ∨ S j=11)) ∧
  carry P i=0 ∧ carry P (W-i)=1 ∧
  carry R i=0 ∧ carry R (W-i)=1 ∧ carry Q i=1 ∧
  14≤P i ∧ P i≤17 ∧ 9≤R i ∧ Q i≤11 ∧
  carry P (W-1-i)≤1 ∧ carry R (W-1-i)≤1 ∧
  R i+20=2*P i+carry P (W-1-i) ∧
  Q i+10*(R i/10+1)=2*R i+carry R (W-1-i) ∧
  Q i≠3 ∧ Q i≠8 ∧
  (P i=15 → carry P (W-1-i)+carry R (W-1-i)≤1) ∧
  (P i=17 → 1≤carry P (W-1-i)+carry R (W-1-i) ∧
    S (i-1)=7 ∧ S i=9 ∧ carry S i=0 ∧
    carry S (i+1)=0 ∧ carry S (K-i)=1 ∧ carry S (K-1-i)=1)
) := Iff.rfl

#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ReturnInteriorAt
#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ReturnInteriorAt

end Direct196Nongrowth.ThreeEntryElevenReturnInterior

namespace Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FirstHitIncomingHeadDispatch
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.FirstHitElevenReturnSourceSeven
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
set_option autoImplicit false
set_option Elab.async false

example (f : Nat → Nat) (n : Nat) (bad : f n≠9) : ∃ i,i≤n ∧ f i≠9 ∧ ∀ j,j<i → f j=9 := by
  exact Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_least_failure f n bad

#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_least_failure
#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_least_failure

end Direct196Nongrowth.ThreeEntryElevenReturnInterior

namespace Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FirstHitIncomingHeadDispatch
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.FirstHitElevenReturnSourceSeven
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
set_option autoImplicit false
set_option Elab.async false

example (W : Nat) (P : Nat → Nat)
    (admissible : Admissible W P) (head : P 0=2) (second : P 1=9)
    (room : 1<W) : ∃ i,2≤i ∧ i<W ∧ P i≠9 ∧ ∀ j,0<j → j<i → P j=9 := by
  exact Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_first_nine_exit W P admissible head second room

#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_first_nine_exit
#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_first_nine_exit

end Direct196Nongrowth.ThreeEntryElevenReturnInterior

namespace Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FirstHitIncomingHeadDispatch
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.FirstHitElevenReturnSourceSeven
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
set_option autoImplicit false
set_option Elab.async false

example (W i : Nat) (q : Nat → Nat)
    (admissible : Admissible W q) (room : i<W)
    (sourcePrefix : ∀ j,0<j → j<i → q j=9) : ∀ j,0<j → j≤i →
      carry q j=carry q 1 ∧ carry q (W-j)=carry q (W-1) := by
  exact Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_nine_prefix_ports W i q admissible room sourcePrefix

#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_nine_prefix_ports
#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_nine_prefix_ports

end Direct196Nongrowth.ThreeEntryElevenReturnInterior

namespace Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FirstHitIncomingHeadDispatch
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.FirstHitElevenReturnSourceSeven
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (i : Nat)
    (low : ∀ j,j<i → q j≤9) : carry q i=0 := by
  exact Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_low_prefix_carry q i low

#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_low_prefix_carry
#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_low_prefix_carry

end Direct196Nongrowth.ThreeEntryElevenReturnInterior

namespace Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FirstHitIncomingHeadDispatch
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.FirstHitElevenReturnSourceSeven
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
set_option autoImplicit false
set_option Elab.async false

example (K W : Nat) (S P : Nat → Nat)
    (admissible : Admissible K S) (width : K+1=W)
    (growing : carry S K=1)
    (mapped : ∀ j,j<W → nextColumns S K j=P j)
    (i : Nat) (positive : 0<i) (room : i<K) : P i=(S i+carry S i)%10+(S (i-1)+carry S (K-i))%10 := by
  exact Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_growing_row K W S P admissible width growing mapped i positive room

#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_growing_row
#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_growing_row

end Direct196Nongrowth.ThreeEntryElevenReturnInterior

namespace Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FirstHitIncomingHeadDispatch
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.FirstHitElevenReturnSourceSeven
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
set_option autoImplicit false
set_option Elab.async false

example (x y a b u v : Nat)
    (xb : x≤18) (yb : y≤18) (ub : u≤1) (vb : v≤1)
    (ordinary : a=(x+u)/10) (reflected : b=(y+v)/10)
    (row : 9=(y+a)%10+(x+b)%10) : ((x=7 ∨ x=16) → y=2 ∨ y=11) ∧
    ((x=2 ∨ x=11) → y=7 ∨ y=16) := by
  exact Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_source_toggle x y a b u v xb yb ub vb ordinary reflected row

#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_source_toggle
#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_source_toggle

end Direct196Nongrowth.ThreeEntryElevenReturnInterior

namespace Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FirstHitIncomingHeadDispatch
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.FirstHitElevenReturnSourceSeven
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
set_option autoImplicit false
set_option Elab.async false

example (K W i : Nat) (S P : Nat → Nat)
    (admissible : Admissible K S) (width : K+1=W)
    (growing : carry S K=1)
    (mapped : ∀ j,j<W → nextColumns S K j=P j)
    (second : S 1=7) (room : i<K)
    (sourcePrefix : ∀ j,0<j → j<i → P j=9) : ∀ j,0<j → j<i →
      (j%2=1 → S j=7 ∨ S j=16) ∧
      (j%2=0 → S j=2 ∨ S j=11) := by
  exact Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_source_nine_prefix K W i S P admissible width growing mapped second room sourcePrefix

#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_source_nine_prefix
#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_source_nine_prefix

end Direct196Nongrowth.ThreeEntryElevenReturnInterior

namespace Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FirstHitIncomingHeadDispatch
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.FirstHitElevenReturnSourceSeven
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
set_option autoImplicit false
set_option Elab.async false

example (W L i : Nat) (Q B : Nat → Nat)
    (admissible : Admissible W Q) (width : W+1=L)
    (growing : carry Q W=1)
    (mapped : ∀ j,j<L → nextColumns Q W j=B j)
    (head : Q 0=11) (room : i<W) (_two : 2≤i)
    (sourcePrefix : ∀ j,0<j → j<i → Q j=9) : ∀ j,j<i → B j≤2 ∨ B j=9 := by
  exact Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_growth_small_prefix W L i Q B admissible width growing mapped head room _two sourcePrefix

#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_growth_small_prefix
#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_growth_small_prefix

end Direct196Nongrowth.ThreeEntryElevenReturnInterior

namespace Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FirstHitIncomingHeadDispatch
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.FirstHitElevenReturnSourceSeven
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
set_option autoImplicit false
set_option Elab.async false

example (L i : Nat) (B : Nat → Nat)
    (admissible : Admissible L B) (flat : carry B L=0)
    (room : i<L)
    (guard : ∀ j,j<L → DoubleLowGuard (B j)
      (carry B j+carry B (L-1-j))
      (carry (nextColumns B L) j+carry (nextColumns B L) (L-1-j)))
    (small : ∀ j,j<i → B j≤2 ∨ B j=9) : carry B i=0 ∧ carry (nextColumns B L) i=0 := by
  exact Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_guarded_small_prefix L i B admissible flat room guard small

#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_guarded_small_prefix
#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_guarded_small_prefix

end Direct196Nongrowth.ThreeEntryElevenReturnInterior

namespace Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FirstHitIncomingHeadDispatch
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.FirstHitElevenReturnSourceSeven
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
set_option autoImplicit false
set_option Elab.async false

example (W L : Nat) (Q B : Nat → Nat)
    (admissible : Admissible W Q) (width : W+1=L)
    (growing : carry Q W=1)
    (mapped : ∀ j,j<L → nextColumns Q W j=B j)
    (head : Q 0=11)
    (alphabet : ∀ j,j<W → Q j=9 ∨ Q j=11) : ∀ j,j<L → B j≤4 := by
  exact Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_nine_eleven_low_next W L Q B admissible width growing mapped head alphabet

#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_nine_eleven_low_next
#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_nine_eleven_low_next

end Direct196Nongrowth.ThreeEntryElevenReturnInterior

namespace Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FirstHitIncomingHeadDispatch
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.FirstHitElevenReturnSourceSeven
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
set_option autoImplicit false
set_option Elab.async false

example (K W L : Nat) (S P R Q B : Nat → Nat)
    (rows : ReturnRows K W L S P R Q B) : ∃ i,ReturnInteriorAt K W S P R Q i := by
  exact Direct196Nongrowth.ThreeEntryElevenReturnInterior.return_rows_interior K W L S P R Q B rows

#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.return_rows_interior
#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.return_rows_interior

end Direct196Nongrowth.ThreeEntryElevenReturnInterior

namespace Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FirstHitIncomingHeadDispatch
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.FirstHitElevenReturnSourceSeven
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
set_option autoImplicit false
set_option Elab.async false

example (t W : Nat) (g : Nat → Nat)
    (temporal : ElevenTemporalData t W g) (u : Nat) (before : u≤t) : Admissible (ActualWidth u) (ActualColumns u) := by
  exact Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_temporal_admissible t W g temporal u before

#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_temporal_admissible
#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_temporal_admissible

end Direct196Nongrowth.ThreeEntryElevenReturnInterior

namespace Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FirstHitIncomingHeadDispatch
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.FirstHitElevenReturnSourceSeven
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
set_option autoImplicit false
set_option Elab.async false

example (t L W : Nat) (d e g : Nat → Nat)
    (old : IncomingEntryProfiledRun t L 3 W d e g)
    (canonical : Canonical (orbit 196 (t-3)) g W)
    (growing : carry (columnSum g W) W=1)
    (selected : IncomingAdjacentData W L g e)
    (outer : columnSum g W 0=11)
    (r : Nat) (time : t-3=r+3) (edge : ThreeStepElevenReturn r) : ReturnRows (ActualWidth r) W L
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
      (columnSum g W) (columnSum e L) ∧
    ∃ i,ReturnInteriorAt (ActualWidth r) W
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
      (columnSum g W) i := by
  exact Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_same_selected_count_one_interior t L W d e g old canonical growing selected outer r time edge

#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_same_selected_count_one_interior
#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_same_selected_count_one_interior

end Direct196Nongrowth.ThreeEntryElevenReturnInterior

namespace Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FirstHitIncomingHeadDispatch
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.FirstHitElevenReturnSourceSeven
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
set_option autoImplicit false
set_option Elab.async false

example (t L W : Nat) (d e g : Nat → Nat) : (Direct196Nongrowth.ThreeEntryElevenReturnInterior.CountOneTerminalData t L W d e g) ↔ (
  ∃ r count : Nat,
    (t-3=r+3*count ∧ OuterElevenEntry r ∧
      (∀ j,j≤count → ActualHead (r+3*j)=11) ∧
      (∀ j,j<count → ThreeStepElevenReturn (r+3*j)) ∧
      W=ActualWidth r+count ∧ count≤1 ∧
      ((∀ u,u<t-3 → ActualHead u≠11) → r=t-3 ∧ count=0) ∧
      (count=1 → ActualColumns r 1=7 ∧ columnSum g W 1=9 ∧ columnSum d L 0=8) ∧
      (columnSum d L 0=9 → count=0)) ∧
    (count=1 →
      ReturnRows (ActualWidth r) W L
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) (columnSum e L) ∧
      ∃ i,ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) i)
) := Iff.rfl

#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.CountOneTerminalData
#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.CountOneTerminalData

end Direct196Nongrowth.ThreeEntryElevenReturnInterior

namespace Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FirstHitIncomingHeadDispatch
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.FirstHitElevenReturnSourceSeven
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
set_option autoImplicit false
set_option Elab.async false

example (t L W : Nat) (d e g : Nat → Nat) : (Direct196Nongrowth.ThreeEntryElevenReturnInterior.SelectedInteriorData t L W d e g) ↔ (
  (IncomingEntryProfiledRun t L 3 W d e g ∧ IncomingAdjacentData W L g e) ∧
  ((IncomingHeadData 3 L W e g ∧
      (3=3 → columnSum g W 0=11 → ElevenTemporalData (t-3) W g)) ∧
    (3=3 → columnSum g W 0=11 → SevenReturnTerminalData t L 3 W d g)) ∧
  (columnSum g W 0=11 → CountOneTerminalData t L W d e g)
) := Iff.rfl

#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.SelectedInteriorData
#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.SelectedInteriorData

end Direct196Nongrowth.ThreeEntryElevenReturnInterior

namespace Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FirstHitIncomingHeadDispatch
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.FirstHitElevenReturnSourceSeven
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
set_option autoImplicit false
set_option Elab.async false

example (t L W : Nat) (d e g : Nat → Nat)
    (old : IncomingEntryProfiledRun t L 3 W d e g)
    (canonical : Canonical (orbit 196 (t-3)) g W)
    (growing : carry (columnSum g W) W=1) : SelectedInteriorData t L W d e g := by
  exact Direct196Nongrowth.ThreeEntryElevenReturnInterior.same_selected_eleven_return_interior t L W d e g old canonical growing

#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.same_selected_eleven_return_interior
#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.same_selected_eleven_return_interior

end Direct196Nongrowth.ThreeEntryElevenReturnInterior

namespace Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FirstHitIncomingHeadDispatch
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.FirstHitElevenReturnSourceSeven
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
set_option autoImplicit false
set_option Elab.async false

example (t L : Nat) (d : Nat → Nat)
    (time : 110≤t) (canonical : Canonical (orbit 196 t) d L)
    (minimal : ∀ u,u≤t → ¬Palindrome (orbit 196 u))
    (palindrome : Palindrome (orbit 196 (t+1))) : (IncomingEntryCases t L d ∧ IncomingAdjacentCases t L d) ∧
    (∀ (W : Nat) (e g : Nat → Nat),
      IncomingEntryProfiledRun t L 3 W d e g →
      Canonical (orbit 196 (t-3)) g W →
      carry (columnSum g W) W=1 → SelectedInteriorData t L W d e g) := by
  exact Direct196Nongrowth.ThreeEntryElevenReturnInterior.first_hit_eleven_return_interior t L d time canonical minimal palindrome

#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.first_hit_eleven_return_interior
#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.first_hit_eleven_return_interior

end Direct196Nongrowth.ThreeEntryElevenReturnInterior

namespace Lychrel196

set_option autoImplicit false
set_option Elab.async false

example (n : Nat) : Nat → Nat := by
  exact Lychrel196.orbit n

#check Lychrel196.orbit
#print axioms Lychrel196.orbit

end Lychrel196

namespace Lychrel196

set_option autoImplicit false
set_option Elab.async false

example (n : Nat) : (Lychrel196.Palindrome n) ↔ (
  reverse10 n = n
) := Iff.rfl

#check Lychrel196.Palindrome
#print axioms Lychrel196.Palindrome

end Lychrel196

namespace DecimalDigits

set_option autoImplicit false
set_option Elab.async false

example (n : Nat) (d : Nat → Nat) (L : Nat) : (DecimalDigits.Canonical n d L) ↔ (
  0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n
) := Iff.rfl

#check DecimalDigits.Canonical
#print axioms DecimalDigits.Canonical

end DecimalDigits

namespace DecimalDigits

set_option autoImplicit false
set_option Elab.async false

example (d : Nat → Nat) : Nat → Nat := by
  exact DecimalDigits.value d

#check DecimalDigits.value
#print axioms DecimalDigits.value

end DecimalDigits

namespace DecimalDigits

set_option autoImplicit false
set_option Elab.async false

example (d : Nat → Nat) (L : Nat) (i : Nat) : (DecimalDigits.reflected d L i) = (
  d (L - 1 - i)
) := rfl

#check DecimalDigits.reflected
#print axioms DecimalDigits.reflected

end DecimalDigits

namespace DecimalDigits

set_option autoImplicit false
set_option Elab.async false

example (d : Nat → Nat) (L : Nat) (i : Nat) : (DecimalDigits.columnSum d L i) = (
  d i + reflected d L i
) := rfl

#check DecimalDigits.columnSum
#print axioms DecimalDigits.columnSum

end DecimalDigits

namespace DecimalDigits

set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) : Nat → Nat := by
  exact DecimalDigits.carry q

#check DecimalDigits.carry
#print axioms DecimalDigits.carry

end DecimalDigits

namespace DecimalDigits

set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (i : Nat) : (DecimalDigits.output q i) = (
  (q i + carry q i) % 10
) := rfl

#check DecimalDigits.output
#print axioms DecimalDigits.output

end DecimalDigits

namespace DecimalDigits

set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L i : Nat) : (DecimalDigits.extended q L i) = (
  if i < L then output q i else carry q L
) := rfl

#check DecimalDigits.extended
#print axioms DecimalDigits.extended

end DecimalDigits

namespace FoldedDecimal
open DecimalDigits
set_option autoImplicit false
set_option Elab.async false

example (L : Nat) (q : Nat → Nat) : (FoldedDecimal.Admissible L q) ↔ (
  0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧
  (∀ i, i < L → q i = q (L - 1 - i)) ∧
  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)
) := Iff.rfl

#check FoldedDecimal.Admissible
#print axioms FoldedDecimal.Admissible

end FoldedDecimal

namespace FoldedDecimal
open DecimalDigits
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L : Nat) (i : Nat) : (FoldedDecimal.nextColumns q L i) = (
  if carry q L = 0 then columnSum (output q) L i
  else columnSum (extended q L) (L + 1) i
) := rfl

#check FoldedDecimal.nextColumns
#print axioms FoldedDecimal.nextColumns

end FoldedDecimal

namespace FoldedDecimal
open DecimalDigits
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L : Nat) : (FoldedDecimal.nextWidth q L) = (
  if carry q L = 0 then L else L + 1
) := rfl

#check FoldedDecimal.nextWidth
#print axioms FoldedDecimal.nextWidth

end FoldedDecimal

namespace OverflowCarryNormalization
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L : Nat) : Nat → Nat × (Nat → Nat) := by
  exact OverflowCarryNormalization.iterPairs q L

#check OverflowCarryNormalization.iterPairs
#print axioms OverflowCarryNormalization.iterPairs

end OverflowCarryNormalization

namespace DecimalDigits

set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (i : Nat) : output q i + 10 * carry q (i + 1) = q i + carry q i := by
  exact DecimalDigits.column_equation q i

#check DecimalDigits.column_equation
#print axioms DecimalDigits.column_equation

end DecimalDigits

namespace DecimalDigits

set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L : Nat)
    (hq : ∀ i, i < L → q i ≤ 18) : ∀ i, i ≤ L → carry q i ≤ 1 := by
  exact DecimalDigits.carry_bounded q L hq

#check DecimalDigits.carry_bounded
#print axioms DecimalDigits.carry_bounded

end DecimalDigits

namespace FoldedDecimal
open DecimalDigits
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) : carry q (i + 1) = (q i + carry q i) / 10 ∧
    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10 := by
  exact FoldedDecimal.folded_carry_transition q L i hi hs

#check FoldedDecimal.folded_carry_transition
#print axioms FoldedDecimal.folded_carry_transition

end FoldedDecimal

namespace FoldedDecimal
open DecimalDigits
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L : Nat)
    (hL : 0 < L) (hc : carry q L = 1) : nextColumns q L 0 + 10 * carry q 1 = q 0 + 1 := by
  exact FoldedDecimal.next_column_overflow_outer q L hL hc

#check FoldedDecimal.next_column_overflow_outer
#print axioms FoldedDecimal.next_column_overflow_outer

end FoldedDecimal

namespace FoldedDecimal
open DecimalDigits
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L i : Nat)
    (hi0 : 0 < i) (hi : i < L)
    (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 1) : nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i + 1)) =
      q i + q (i - 1) + carry q i + carry q (L - i) := by
  exact FoldedDecimal.next_column_overflow_interior q L i hi0 hi hs hc

#check FoldedDecimal.next_column_overflow_interior
#print axioms FoldedDecimal.next_column_overflow_interior

end FoldedDecimal

namespace NormalizationBridge
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate
set_option autoImplicit false
set_option Elab.async false

example (n : Nat) (d : Nat → Nat) (L : Nat)
    (hc : Canonical n d L) : Admissible L (columnSum d L) := by
  exact NormalizationBridge.canonical_admissible n d L hc

#check NormalizationBridge.canonical_admissible
#print axioms NormalizationBridge.canonical_admissible

end NormalizationBridge

namespace Direct196Nongrowth.GlobalFrontier
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization CarryHistory
open Direct196Nongrowth.FirstHitReduction Direct196Nongrowth.LastGrowthWindow
set_option autoImplicit false
set_option Elab.async false

example (t L k : Nat) (d e : Nat → Nat) : Prop := by
  exact Direct196Nongrowth.GlobalFrontier.NongrowthRun t L k d e

example (t L k : Nat) (d e : Nat → Nat) (held : Direct196Nongrowth.GlobalFrontier.NongrowthRun t L k d e) : 1 ≤ k :=
  held.positive

example (t L k : Nat) (d e : Nat → Nat) (held : Direct196Nongrowth.GlobalFrontier.NongrowthRun t L k d e) : Canonical (orbit 196 (t - k + 1)) e L :=
  held.start

example (t L k : Nat) (d e : Nat → Nat) (held : Direct196Nongrowth.GlobalFrontier.NongrowthRun t L k d e) : ∀ j, j ≤ k → (iterPairs (columnSum e L) L j).1 = L :=
  held.width

example (t L k : Nat) (d e : Nat → Nat) (held : Direct196Nongrowth.GlobalFrontier.NongrowthRun t L k d e) : ∀ j, j ≤ k → ∃ f,
    Canonical (orbit 196 (t - k + 1 + j)) f L ∧
    ∀ i, i < L → columnSum f L i = (iterPairs (columnSum e L) L j).2 i :=
  held.actual

example (t L k : Nat) (d e : Nat → Nat) (held : Direct196Nongrowth.GlobalFrontier.NongrowthRun t L k d e) : ∀ j, j < k → carry (iterPairs (columnSum e L) L j).2 L = 0 :=
  held.zero

example (t L k : Nat) (d e : Nat → Nat) (held : Direct196Nongrowth.GlobalFrontier.NongrowthRun t L k d e) : ∀ i, i < L →
    (iterPairs (columnSum e L) L (k - 1)).2 i = columnSum d L i :=
  held.final_columns

#check Direct196Nongrowth.GlobalFrontier.NongrowthRun
#print axioms Direct196Nongrowth.GlobalFrontier.NongrowthRun

end Direct196Nongrowth.GlobalFrontier

namespace Direct196Nongrowth.ProfiledFrontier
open Lychrel196 DecimalDigits FoldedDecimal
open OverflowCarryNormalization
open Direct196Nongrowth.FirstHitReduction Direct196Nongrowth.GlobalFrontier
set_option autoImplicit false
set_option Elab.async false

example (L : Nat) (e : Nat → Nat) : (Direct196Nongrowth.ProfiledFrontier.ThreeProfile L e) ↔ (
  ∀ i, i < L →
    DoubleLowGuard (columnSum e L i)
      (carry (columnSum e L) i + carry (columnSum e L) (L - 1 - i))
      (carry (nextColumns (columnSum e L) L) i +
        carry (nextColumns (columnSum e L) L) (L - 1 - i)) ∧
    TwoSourceGuard (columnSum e L i)
      (carry (columnSum e L) i) (carry (columnSum e L) (L - 1 - i)) ∧
    columnSum e L i ≠ 3 ∧ columnSum e L i ≠ 8 ∧
    columnSum e L i ≠ 13 ∧ columnSum e L i ≠ 18
) := Iff.rfl

#check Direct196Nongrowth.ProfiledFrontier.ThreeProfile
#print axioms Direct196Nongrowth.ProfiledFrontier.ThreeProfile

end Direct196Nongrowth.ProfiledFrontier

namespace Direct196Nongrowth.ProfiledFrontier
open Lychrel196 DecimalDigits FoldedDecimal
open OverflowCarryNormalization
open Direct196Nongrowth.FirstHitReduction Direct196Nongrowth.GlobalFrontier
set_option autoImplicit false
set_option Elab.async false

example (t L k : Nat) (d e : Nat → Nat) : Prop := by
  exact Direct196Nongrowth.ProfiledFrontier.ProfiledRun t L k d e

example (t L k : Nat) (d e : Nat → Nat) (held : Direct196Nongrowth.ProfiledFrontier.ProfiledRun t L k d e) : NongrowthRun t L k d e :=
  held.run

example (t L k : Nat) (d e : Nat → Nat) (held : Direct196Nongrowth.ProfiledFrontier.ProfiledRun t L k d e) : ∀ j, j < k - 1 →
    ∃ i, i < L ∧ 10 ≤ (iterPairs (columnSum e L) L j).2 i :=
  held.earlier_high

example (t L k : Nat) (d e : Nat → Nat) (held : Direct196Nongrowth.ProfiledFrontier.ProfiledRun t L k d e) : ∀ i, i < L →
    (iterPairs (columnSum e L) L (k - 1)).2 i ≤ 9 :=
  held.final_low

example (t L k : Nat) (d e : Nat → Nat) (held : Direct196Nongrowth.ProfiledFrontier.ProfiledRun t L k d e) : k = 2 → TwoProfile L e :=
  held.two

example (t L k : Nat) (d e : Nat → Nat) (held : Direct196Nongrowth.ProfiledFrontier.ProfiledRun t L k d e) : k = 3 → ThreeProfile L e :=
  held.three

#check Direct196Nongrowth.ProfiledFrontier.ProfiledRun
#print axioms Direct196Nongrowth.ProfiledFrontier.ProfiledRun

end Direct196Nongrowth.ProfiledFrontier

namespace Direct196Nongrowth.FullProfiledFrontier
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.FirstHitReduction Direct196Nongrowth.GlobalFrontier
open Direct196Nongrowth.ProfiledFrontier
set_option autoImplicit false
set_option Elab.async false

example (k L : Nat) (e : Nat → Nat) : (Direct196Nongrowth.FullProfiledFrontier.TerminalGuard k L e) ↔ (
  match k with
  | 1 => ∀ i, i < L → columnSum e L i ≤ 9
  | 2 => ∀ i, i < L → LowGuard (columnSum e L i)
      (carry (columnSum e L) i) (carry (columnSum e L) (L - 1 - i))
  | 3 => ∀ i, i < L → DoubleLowGuard (columnSum e L i)
      (carry (columnSum e L) i + carry (columnSum e L) (L - 1 - i))
      (carry (nextColumns (columnSum e L) L) i +
        carry (nextColumns (columnSum e L) L) (L - 1 - i))
  | 4 => ∀ i, i < L → TripleLowGuard (columnSum e L i)
      (carry (columnSum e L) i + carry (columnSum e L) (L - 1 - i))
      (carry (nextColumns (columnSum e L) L) i +
        carry (nextColumns (columnSum e L) L) (L - 1 - i))
      (carry (nextColumns (nextColumns (columnSum e L) L) L) i +
        carry (nextColumns (nextColumns (columnSum e L) L) L) (L - 1 - i))
  | _ => False
) := Iff.rfl

#check Direct196Nongrowth.FullProfiledFrontier.TerminalGuard
#print axioms Direct196Nongrowth.FullProfiledFrontier.TerminalGuard

end Direct196Nongrowth.FullProfiledFrontier

namespace Direct196Nongrowth.FullProfiledFrontier
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.FirstHitReduction Direct196Nongrowth.GlobalFrontier
open Direct196Nongrowth.ProfiledFrontier
set_option autoImplicit false
set_option Elab.async false

example (t L k : Nat) (d e : Nat → Nat) : Prop := by
  exact Direct196Nongrowth.FullProfiledFrontier.FullProfiledRun t L k d e

example (t L k : Nat) (d e : Nat → Nat) (held : Direct196Nongrowth.FullProfiledFrontier.FullProfiledRun t L k d e) : ProfiledRun t L k d e :=
  held.profiled

example (t L k : Nat) (d e : Nat → Nat) (held : Direct196Nongrowth.FullProfiledFrontier.FullProfiledRun t L k d e) : TerminalGuard k L e :=
  held.terminal_guard

#check Direct196Nongrowth.FullProfiledFrontier.FullProfiledRun
#print axioms Direct196Nongrowth.FullProfiledFrontier.FullProfiledRun

end Direct196Nongrowth.FullProfiledFrontier

namespace Direct196Nongrowth.EntryFrontier
open Lychrel196 DecimalDigits FoldedDecimal
open SevenColumnProjection Direct196Overflow
open Direct196Nongrowth.FirstHitReduction Direct196Nongrowth.GlobalFrontier
open Direct196Nongrowth.FullProfiledFrontier
set_option autoImplicit false
set_option Elab.async false

example (t L k W : Nat) (d e g : Nat → Nat) : Prop := by
  exact Direct196Nongrowth.EntryFrontier.EntryProfiledRun t L k W d e g

example (t L k W : Nat) (d e g : Nat → Nat) (held : Direct196Nongrowth.EntryFrontier.EntryProfiledRun t L k W d e g) : FullProfiledRun t L k d e :=
  held.full

example (t L k W : Nat) (d e g : Nat → Nat) (held : Direct196Nongrowth.EntryFrontier.EntryProfiledRun t L k W d e g) : W + 1 = L :=
  held.incoming_width

example (t L k W : Nat) (d e g : Nat → Nat) (held : Direct196Nongrowth.EntryFrontier.EntryProfiledRun t L k W d e g) : ∀ i, i < L →
    nextColumns (columnSum g W) W i = columnSum e L i :=
  held.incoming_columns

example (t L k W : Nat) (d e g : Nat → Nat) (held : Direct196Nongrowth.EntryFrontier.EntryProfiledRun t L k W d e g) : k = 2 →
    Direct196History100.SourceGuard (columnSum g W) W ∧
    (10 ≤ columnSum g W 0 ∧ columnSum g W 0 ≤ 13) ∧
    ∀ i, 0 < i → i < W → Direct196History100.AllowedPair
      (columnSum g W (i - 1)) (columnSum g W i) :=
  held.two_source

example (t L k W : Nat) (d e g : Nat → Nat) (held : Direct196Nongrowth.EntryFrontier.EntryProfiledRun t L k W d e g) : k = 4 → columnSum e L 0 = 1 ∧ columnSum g W 0 = 10 :=
  held.four_outer

example (t L k W : Nat) (d e g : Nat → Nat) (held : Direct196Nongrowth.EntryFrontier.EntryProfiledRun t L k W d e g) : k = 4 → columnSum e L 1 = 0 → columnSum e L 3 = 0 →
    columnSum g W 0 = 10 ∧ columnSum g W 1 = 9 ∧
    columnSum g W 2 = 0 ∧ columnSum g W 3 = 0 ∧ columnSum e L 2 = 10 :=
  held.four_gap

#check Direct196Nongrowth.EntryFrontier.EntryProfiledRun
#print axioms Direct196Nongrowth.EntryFrontier.EntryProfiledRun

end Direct196Nongrowth.EntryFrontier

namespace Direct196Nongrowth.StrongEntryFrontier
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.FirstHitReduction
set_option autoImplicit false
set_option Elab.async false

example (t L k W : Nat) (d e g : Nat → Nat) : Prop := by
  exact Direct196Nongrowth.StrongEntryFrontier.StrongEntryProfiledRun t L k W d e g

example (t L k W : Nat) (d e g : Nat → Nat) (held : Direct196Nongrowth.StrongEntryFrontier.StrongEntryProfiledRun t L k W d e g) : EntryFrontier.EntryProfiledRun t L k W d e g :=
  held.entry

example (t L k W : Nat) (d e g : Nat → Nat) (held : Direct196Nongrowth.StrongEntryFrontier.StrongEntryProfiledRun t L k W d e g) : k = 4 → FourEntryStrong.StrongFourFirstHit t L W d e g :=
  held.four

#check Direct196Nongrowth.StrongEntryFrontier.StrongEntryProfiledRun
#print axioms Direct196Nongrowth.StrongEntryFrontier.StrongEntryProfiledRun

end Direct196Nongrowth.StrongEntryFrontier

namespace Direct196Nongrowth.IncomingEntryFrontier
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.FirstHitReduction
set_option autoImplicit false
set_option Elab.async false

example (t L k W : Nat) (d e g : Nat → Nat) : Prop := by
  exact Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryProfiledRun t L k W d e g

example (t L k W : Nat) (d e g : Nat → Nat) (held : Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryProfiledRun t L k W d e g) : StrongEntryFrontier.StrongEntryProfiledRun t L k W d e g :=
  held.strong

example (t L k W : Nat) (d e g : Nat → Nat) (held : Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryProfiledRun t L k W d e g) : k = 1 →
    ∃ (p : Nat → Nat) (K : Nat),
      Actual196OneGrowthFirstHitNineZeroExclusion.IncomingWithoutEighteenZeroZero
        t W L K g d p :=
  held.one

#check Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryProfiledRun
#print axioms Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryProfiledRun

end Direct196Nongrowth.IncomingEntryFrontier

namespace Direct196Nongrowth.IncomingEntryFrontier
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.FirstHitReduction
set_option autoImplicit false
set_option Elab.async false

example (t L : Nat) (d : Nat → Nat) : (Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryNongrowthBranch t L d) ↔ (
  carry (columnSum d L) L = 0 ∧
  (∀ i, i < L → columnSum d L i ≤ 9) ∧
  ∃ (k : Nat) (g : Nat → Nat) (W : Nat) (e : Nat → Nat),
    1 ≤ k ∧ k ≤ 4 ∧ Canonical (orbit 196 (t - k)) g W ∧
    carry (columnSum g W) W = 1 ∧
    (∀ s, t - k < s → s ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0) ∧
    IncomingEntryProfiledRun t L k W d e g
) := Iff.rfl

#check Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryNongrowthBranch
#print axioms Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryNongrowthBranch

end Direct196Nongrowth.IncomingEntryFrontier

namespace Direct196Nongrowth.IncomingEntryFrontier
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.FirstHitReduction
set_option autoImplicit false
set_option Elab.async false

example (t L : Nat) (d : Nat → Nat) : (Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryCases t L d) ↔ (
  (carry (columnSum d L) L = 1 ∧
    (NonfullA t L d ∨ EntryFrontier.NonfullB t L d)) ∨
  IncomingEntryNongrowthBranch t L d
) := Iff.rfl

#check Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryCases
#print axioms Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryCases

end Direct196Nongrowth.IncomingEntryFrontier

namespace Direct196Nongrowth.IncomingEntryFrontier
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.FirstHitReduction
set_option autoImplicit false
set_option Elab.async false

example (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) : IncomingEntryCases t L d := by
  exact Direct196Nongrowth.IncomingEntryFrontier.first_hit_incoming_entry_cases t L d ht hcan hfirst hpal

#check Direct196Nongrowth.IncomingEntryFrontier.first_hit_incoming_entry_cases
#print axioms Direct196Nongrowth.IncomingEntryFrontier.first_hit_incoming_entry_cases

end Direct196Nongrowth.IncomingEntryFrontier

namespace Direct196Nongrowth

set_option autoImplicit false
set_option Elab.async false

example (a s t : Nat) : (Direct196Nongrowth.DoubleLowGuard a s t) ↔ (
  a % 5 = 0 ∨
  (a % 5 = 1 ∧ 2 * s + t ≤ 5) ∨
  (a % 5 = 2 ∧ s = 0 ∧ t ≤ 1) ∨
  (a % 5 = 4 ∧ (s = 2 ∨ (s = 1 ∧ 1 ≤ t)))
) := Iff.rfl

#check Direct196Nongrowth.DoubleLowGuard
#print axioms Direct196Nongrowth.DoubleLowGuard

end Direct196Nongrowth

namespace Direct196Nongrowth

set_option autoImplicit false
set_option Elab.async false

example (a s t : Nat)
    (hg : DoubleLowGuard a s t) : a % 5 ≠ 3 := by
  exact Direct196Nongrowth.double_guard_excludes_three a s t hg

#check Direct196Nongrowth.double_guard_excludes_three
#print axioms Direct196Nongrowth.double_guard_excludes_three

end Direct196Nongrowth

namespace FoldedDecimal
open DecimalDigits
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 0) : nextColumns q L i =
      (q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10 := by
  exact FoldedDecimal.folded_emission_no_overflow q L i hi hs hc

#check FoldedDecimal.folded_emission_no_overflow
#print axioms FoldedDecimal.folded_emission_no_overflow

end FoldedDecimal

namespace FoldedDecimal
open DecimalDigits
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hc : carry q L = 1) : nextColumns q L i =
      (q i + carry q i) % 10 + extended q L (L - i) := by
  exact FoldedDecimal.folded_emission_overflow q L i hi hc

#check FoldedDecimal.folded_emission_overflow
#print axioms FoldedDecimal.folded_emission_overflow

end FoldedDecimal

namespace FoldedDecimal
open DecimalDigits
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) : extended q L (L - (i + 1)) =
      (q i + carry q (L - 1 - i)) % 10 := by
  exact FoldedDecimal.folded_delay_update q L i hi hs

#check FoldedDecimal.folded_delay_update
#print axioms FoldedDecimal.folded_delay_update

end FoldedDecimal

namespace FoldedDecimal
open DecimalDigits
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 0) : nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) =
      2 * q i + carry q i + carry q (L - 1 - i) := by
  exact FoldedDecimal.next_column_no_overflow q L i hi hs hc

#check FoldedDecimal.next_column_no_overflow
#print axioms FoldedDecimal.next_column_no_overflow

end FoldedDecimal

namespace NormalizationBridge
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate
set_option autoImplicit false
set_option Elab.async false

example (L : Nat) (q r : Nat → Nat) (ha : Admissible L q)
    (he : ∀ i, i<L → q i=r i) : Admissible L r := by
  exact NormalizationBridge.admissible_congr L q r ha he

#check NormalizationBridge.admissible_congr
#print axioms NormalizationBridge.admissible_congr

end NormalizationBridge

namespace P196.Research.Actual196OuterTenTemporalEntry
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

example : (P196.Research.Actual196OuterTenTemporalEntry.SeedDigits) = (
  fun i => ([6,9,1] : List Nat).getD i 0
) := rfl

#check P196.Research.Actual196OuterTenTemporalEntry.SeedDigits
#print axioms P196.Research.Actual196OuterTenTemporalEntry.SeedDigits

end P196.Research.Actual196OuterTenTemporalEntry

namespace P196.Research.Actual196OuterTenTemporalEntry
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

example (t : Nat) : (P196.Research.Actual196OuterTenTemporalEntry.ActualWidth t) = (
  (iterPairs (columnSum SeedDigits 3) 3 t).1
) := rfl

#check P196.Research.Actual196OuterTenTemporalEntry.ActualWidth
#print axioms P196.Research.Actual196OuterTenTemporalEntry.ActualWidth

end P196.Research.Actual196OuterTenTemporalEntry

namespace P196.Research.Actual196OuterTenTemporalEntry
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

example (t i : Nat) : (P196.Research.Actual196OuterTenTemporalEntry.ActualColumns t i) = (
  (iterPairs (columnSum SeedDigits 3) 3 t).2 i
) := rfl

#check P196.Research.Actual196OuterTenTemporalEntry.ActualColumns
#print axioms P196.Research.Actual196OuterTenTemporalEntry.ActualColumns

end P196.Research.Actual196OuterTenTemporalEntry

namespace P196.Research.Actual196OuterTenTemporalEntry
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

example (t : Nat) : (P196.Research.Actual196OuterTenTemporalEntry.ActualHead t) = (
  ActualColumns t 0
) := rfl

#check P196.Research.Actual196OuterTenTemporalEntry.ActualHead
#print axioms P196.Research.Actual196OuterTenTemporalEntry.ActualHead

end P196.Research.Actual196OuterTenTemporalEntry

namespace P196.Research.Actual196OuterTenTemporalEntry
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

example (t : Nat) : (P196.Research.Actual196OuterTenTemporalEntry.ActualGrowth t) = (
  carry (ActualColumns t) (ActualWidth t)
) := rfl

#check P196.Research.Actual196OuterTenTemporalEntry.ActualGrowth
#print axioms P196.Research.Actual196OuterTenTemporalEntry.ActualGrowth

end P196.Research.Actual196OuterTenTemporalEntry

namespace Direct196Nongrowth.FirstHitIncomingElevenTemporal
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.FirstHitReduction
open Direct196Nongrowth.GlobalFrontier
open Direct196Nongrowth.ProfiledFrontier
open Direct196Nongrowth.FullProfiledFrontier
open Direct196Nongrowth.FirstHitIncomingHeadDispatch
set_option autoImplicit false
set_option Elab.async false

example (t : Nat) : (Direct196Nongrowth.FirstHitIncomingElevenTemporal.ActualHigh t) = (
  carry (ActualColumns t) (ActualWidth t-1)
) := rfl

#check Direct196Nongrowth.FirstHitIncomingElevenTemporal.ActualHigh
#print axioms Direct196Nongrowth.FirstHitIncomingElevenTemporal.ActualHigh

end Direct196Nongrowth.FirstHitIncomingElevenTemporal

namespace Direct196Nongrowth.FirstHitIncomingElevenTemporal
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.FirstHitReduction
open Direct196Nongrowth.GlobalFrontier
open Direct196Nongrowth.ProfiledFrontier
open Direct196Nongrowth.FullProfiledFrontier
open Direct196Nongrowth.FirstHitIncomingHeadDispatch
set_option autoImplicit false
set_option Elab.async false

example (r : Nat) : (Direct196Nongrowth.FirstHitIncomingElevenTemporal.OuterElevenEntry r) ↔ (
  (∃ s : Nat,
    r=s+2 ∧ ActualHead s=14 ∧ ActualHead (s+1)=5 ∧ ActualHead r=11 ∧
    ActualGrowth s=1 ∧ ActualGrowth (s+1)=0 ∧ ActualHigh (s+1)=1 ∧
    ActualWidth r=ActualWidth s+1) ∨
  (∃ s : Nat,
    r=s+4 ∧ ActualHead s=10 ∧ ActualHead (s+1)=1 ∧
    ActualHead (s+2)=2 ∧ ActualHead (s+3)=5 ∧ ActualHead r=11 ∧
    ActualGrowth s=1 ∧ ActualGrowth (s+1)=0 ∧
    ActualGrowth (s+2)=0 ∧ ActualGrowth (s+3)=0 ∧
    ActualHigh (s+1)=0 ∧ ActualHigh (s+2)=1 ∧ ActualHigh (s+3)=1 ∧
    ActualWidth r=ActualWidth s+1)
) := Iff.rfl

#check Direct196Nongrowth.FirstHitIncomingElevenTemporal.OuterElevenEntry
#print axioms Direct196Nongrowth.FirstHitIncomingElevenTemporal.OuterElevenEntry

end Direct196Nongrowth.FirstHitIncomingElevenTemporal

namespace Direct196Nongrowth.FirstHitIncomingElevenTemporal
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.FirstHitReduction
open Direct196Nongrowth.GlobalFrontier
open Direct196Nongrowth.ProfiledFrontier
open Direct196Nongrowth.FullProfiledFrontier
open Direct196Nongrowth.FirstHitIncomingHeadDispatch
set_option autoImplicit false
set_option Elab.async false

example (s : Nat) : (Direct196Nongrowth.FirstHitIncomingElevenTemporal.ThreeStepElevenReturn s) ↔ (
  ActualHead s=11 ∧ ActualHead (s+1)=2 ∧
  ActualHead (s+2)=5 ∧ ActualHead (s+3)=11 ∧
  ActualGrowth s=1 ∧ ActualGrowth (s+1)=0 ∧ ActualGrowth (s+2)=0 ∧
  ActualHigh (s+1)=1 ∧ ActualHigh (s+2)=1 ∧
  ActualWidth (s+3)=ActualWidth s+1
) := Iff.rfl

#check Direct196Nongrowth.FirstHitIncomingElevenTemporal.ThreeStepElevenReturn
#print axioms Direct196Nongrowth.FirstHitIncomingElevenTemporal.ThreeStepElevenReturn

end Direct196Nongrowth.FirstHitIncomingElevenTemporal

namespace Direct196Nongrowth.FirstHitIncomingElevenTemporal
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.FirstHitReduction
open Direct196Nongrowth.GlobalFrontier
open Direct196Nongrowth.ProfiledFrontier
open Direct196Nongrowth.FullProfiledFrontier
open Direct196Nongrowth.FirstHitIncomingHeadDispatch
set_option autoImplicit false
set_option Elab.async false

example (t W : Nat) (d : Nat → Nat) : (Direct196Nongrowth.FirstHitIncomingElevenTemporal.ElevenTemporalData t W d) ↔ (
  ActualWidth t=W ∧
    (∀ i, i<W → ActualColumns t i=columnSum d W i) ∧
    (∀ u, u≤t → ∃ e : Nat → Nat,
      Canonical (orbit 196 u) e (ActualWidth u) ∧
      (∀ i, i<ActualWidth u →
        columnSum e (ActualWidth u) i=ActualColumns u i)) ∧
    (∀ u, u<t →
      ActualWidth (u+1)=nextWidth (ActualColumns u) (ActualWidth u) ∧
      (∀ i, i<ActualWidth (u+1) →
        ActualColumns (u+1) i=nextColumns (ActualColumns u) (ActualWidth u) i)) ∧
    (∃ r count : Nat,
      t=r+3*count ∧ OuterElevenEntry r ∧
      (∀ j, j≤count → ActualHead (r+3*j)=11) ∧
      (∀ j, j<count → ThreeStepElevenReturn (r+3*j)) ∧
      W=ActualWidth r+count ∧ count≤1 ∧
      ((∀ u, u<t → ActualHead u≠11) → r=t ∧ count=0))
) := Iff.rfl

#check Direct196Nongrowth.FirstHitIncomingElevenTemporal.ElevenTemporalData
#print axioms Direct196Nongrowth.FirstHitIncomingElevenTemporal.ElevenTemporalData

end Direct196Nongrowth.FirstHitIncomingElevenTemporal

namespace Direct196Nongrowth.FirstHitIncomingElevenTemporal
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.FirstHitReduction
open Direct196Nongrowth.GlobalFrontier
open Direct196Nongrowth.ProfiledFrontier
open Direct196Nongrowth.FullProfiledFrontier
open Direct196Nongrowth.FirstHitIncomingHeadDispatch
set_option autoImplicit false
set_option Elab.async false

example (t : Nat) (d : Nat → Nat) (W : Nat)
    (hc : Canonical (orbit 196 t) d W)
    (houter : columnSum d W 0=11) : ElevenTemporalData t W d := by
  exact Direct196Nongrowth.FirstHitIncomingElevenTemporal.same_actual196_outer_eleven_temporal_descent t d W hc houter

#check Direct196Nongrowth.FirstHitIncomingElevenTemporal.same_actual196_outer_eleven_temporal_descent
#print axioms Direct196Nongrowth.FirstHitIncomingElevenTemporal.same_actual196_outer_eleven_temporal_descent

end Direct196Nongrowth.FirstHitIncomingElevenTemporal

namespace Direct196Nongrowth.FirstHitElevenReturnSourceSeven
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.GlobalFrontier
open Direct196Nongrowth.FirstHitIncomingHeadDispatch
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
set_option autoImplicit false
set_option Elab.async false

example (t L k W : Nat) (d g : Nat → Nat) : (Direct196Nongrowth.FirstHitElevenReturnSourceSeven.SevenReturnTerminalData t L k W d g) ↔ (
  ∃ r count : Nat,
    t-k=r+3*count ∧ OuterElevenEntry r ∧
    (∀ j,j≤count → ActualHead (r+3*j)=11) ∧
    (∀ j,j<count → ThreeStepElevenReturn (r+3*j)) ∧
    W=ActualWidth r+count ∧ count≤1 ∧
    ((∀ u,u<t-k → ActualHead u≠11) → r=t-k ∧ count=0) ∧
    (count=1 →
      ActualColumns r 1=7 ∧ columnSum g W 1=9 ∧ columnSum d L 0=8) ∧
    (columnSum d L 0=9 → count=0)
) := Iff.rfl

#check Direct196Nongrowth.FirstHitElevenReturnSourceSeven.SevenReturnTerminalData
#print axioms Direct196Nongrowth.FirstHitElevenReturnSourceSeven.SevenReturnTerminalData

end Direct196Nongrowth.FirstHitElevenReturnSourceSeven

namespace Direct196Nongrowth.FirstHitElevenReturnSourceSeven
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.GlobalFrontier
open Direct196Nongrowth.FirstHitIncomingHeadDispatch
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
set_option autoImplicit false
set_option Elab.async false

example (s : Nat) (edge : ThreeStepElevenReturn s) : ((ActualColumns s 1=7 ∨ ActualColumns s 1=16) ∧
      ActualColumns (s+1) 1=9 ∧ ActualColumns (s+2) 1=9 ∧
      ActualColumns (s+3) 1=9) ∧ ActualColumns s 1=7 := by
  exact Direct196Nongrowth.FirstHitElevenReturnSourceSeven.same_actual_eleven_return_source_seven s edge

#check Direct196Nongrowth.FirstHitElevenReturnSourceSeven.same_actual_eleven_return_source_seven
#print axioms Direct196Nongrowth.FirstHitElevenReturnSourceSeven.same_actual_eleven_return_source_seven

end Direct196Nongrowth.FirstHitElevenReturnSourceSeven

namespace Direct196Nongrowth.FirstHitElevenReturnSourceSeven
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.GlobalFrontier
open Direct196Nongrowth.FirstHitIncomingHeadDispatch
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
set_option autoImplicit false
set_option Elab.async false

example (t L k W : Nat) (d e g : Nat → Nat)
    (run : NongrowthRun t L k d e)
    (canonical : Canonical (orbit 196 (t-k)) g W)
    (growing : carry (columnSum g W) W=1) : (IncomingHeadData k L W e g ∧
      (k=3 → columnSum g W 0=11 → ElevenTemporalData (t-k) W g)) ∧
    (k=3 → columnSum g W 0=11 → SevenReturnTerminalData t L k W d g) := by
  exact Direct196Nongrowth.FirstHitElevenReturnSourceSeven.same_selected_eleven_return_terminal_eight t L k W d e g run canonical growing

#check Direct196Nongrowth.FirstHitElevenReturnSourceSeven.same_selected_eleven_return_terminal_eight
#print axioms Direct196Nongrowth.FirstHitElevenReturnSourceSeven.same_selected_eleven_return_terminal_eight

end Direct196Nongrowth.FirstHitElevenReturnSourceSeven

namespace Direct196Nongrowth.FirstHitIncomingHeadDispatch
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open Direct196Nongrowth.FirstHitReduction
open Direct196Nongrowth.GlobalFrontier
open Direct196Nongrowth.ProfiledFrontier
open Direct196Nongrowth.FullProfiledFrontier
set_option autoImplicit false
set_option Elab.async false

example (k L W : Nat) (e g : Nat → Nat) : (Direct196Nongrowth.FirstHitIncomingHeadDispatch.IncomingHeadData k L W e g) ↔ (
  let q := columnSum e L
  let r := columnSum g W
  let q1 := nextColumns q L
  let q2 := nextColumns q1 L
  let u := carry q (L-1)
  let v := carry q1 (L-1)
  W+1=L ∧
  (∀ i, i<L → nextColumns r W i=q i) ∧
  carry r 1=1 ∧ r 0=q 0+9 ∧
  (k=1 → 10≤r 0 ∧ r 0≤18) ∧
  (k=2 → 10≤r 0 ∧ r 0≤13) ∧
  (k=3 →
    u≤1 ∧ v≤1 ∧
    ((r 0=10 ∧ q 0=1 ∧ q1 0=2+u ∧ q2 0=4+2*u+v) ∨
     (r 0=11 ∧ q 0=2 ∧ u=0 ∧ q1 0=4 ∧ q2 0=8+v))) ∧
  (k=4 → r 0=10 ∧ q 0=1)
) := Iff.rfl

#check Direct196Nongrowth.FirstHitIncomingHeadDispatch.IncomingHeadData
#print axioms Direct196Nongrowth.FirstHitIncomingHeadDispatch.IncomingHeadData

end Direct196Nongrowth.FirstHitIncomingHeadDispatch

namespace Direct196Nongrowth.ThreeEntryIncomingAdjacent
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.FirstHitReduction
open Direct196Nongrowth.IncomingEntryFrontier
set_option autoImplicit false
set_option Elab.async false

example (W L : Nat) (q r : Nat → Nat) (i : Nat) : (Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingPhysicalCell W L q r i) ↔ (
  r i + 10 * (carry q (i + 1) + carry q (W - i + 1)) =
    q i + q (i - 1) + carry q i + carry q (W - i) ∧
  carry q i = (q (i - 1) + carry q (i - 1)) / 10 ∧
  carry q (W - i) = (q i + carry q (W - 1 - i)) / 10 ∧
  carry q (i + 1) = (q i + carry q i) / 10 ∧
  carry q (W - i + 1) = (q (i - 1) + carry q (W - i)) / 10 ∧
  carry q i ≤ 1 ∧ carry q (W - i) ≤ 1 ∧
  carry q (i + 1) ≤ 1 ∧ carry q (W - i + 1) ≤ 1 ∧ i < L
) := Iff.rfl

#check Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingPhysicalCell
#print axioms Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingPhysicalCell

end Direct196Nongrowth.ThreeEntryIncomingAdjacent

namespace Direct196Nongrowth.ThreeEntryIncomingAdjacent
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.FirstHitReduction
open Direct196Nongrowth.IncomingEntryFrontier
set_option autoImplicit false
set_option Elab.async false

example (W : Nat) (q : Nat → Nat) (i : Nat) : (Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingPairRestrictions W q i) ↔ (
  (q (i - 1) + q i + carry q i + carry q (W - i)) % 5 ≠ 3 ∧
  (q (i - 1) ≤ 8 → q i ≤ 8 →
    (q (i - 1) + q i) % 5 ≠ 3) ∧
  (q (i - 1) ≤ 8 → 10 ≤ q i →
    (q (i - 1) + q i) % 5 ≠ 2) ∧
  (10 ≤ q (i - 1) → q i ≤ 8 →
    (q (i - 1) + q i) % 5 ≠ 2) ∧
  (10 ≤ q (i - 1) → 10 ≤ q i →
    (q (i - 1) + q i) % 5 ≠ 1) ∧
  (q (i - 1) = 9 → q i = 9 →
    1 ≤ carry q i + carry q (W - i))
) := Iff.rfl

#check Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingPairRestrictions
#print axioms Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingPairRestrictions

end Direct196Nongrowth.ThreeEntryIncomingAdjacent

namespace Direct196Nongrowth.ThreeEntryIncomingAdjacent
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.FirstHitReduction
open Direct196Nongrowth.IncomingEntryFrontier
set_option autoImplicit false
set_option Elab.async false

example (W L : Nat) (g e : Nat → Nat) : (Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentData W L g e) ↔ (
  let q := columnSum g W
  let r := columnSum e L
  Admissible W q ∧ Admissible L r ∧ W + 1 = L ∧
  (∀ i, i < L → nextColumns q W i = r i) ∧
  (r 0 + 10 * carry q 1 = q 0 + 1) ∧
  r W = r 0 ∧
  (∀ i, i < L →
    DoubleLowGuard (r i)
      (carry r i + carry r (L - 1 - i))
      (carry (nextColumns r L) i +
        carry (nextColumns r L) (L - 1 - i))) ∧
  (∀ i, 0 < i → i < W →
    IncomingPhysicalCell W L q r i ∧ IncomingPairRestrictions W q i)
) := Iff.rfl

#check Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentData
#print axioms Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentData

end Direct196Nongrowth.ThreeEntryIncomingAdjacent

namespace Direct196Nongrowth.ThreeEntryIncomingAdjacent
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.FirstHitReduction
open Direct196Nongrowth.IncomingEntryFrontier
set_option autoImplicit false
set_option Elab.async false

example (t L k W : Nat) (d e g : Nat → Nat) : (Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentProfiledRun t L k W d e g) ↔ (
  IncomingEntryProfiledRun t L k W d e g ∧
    (k = 3 → IncomingAdjacentData W L g e)
) := Iff.rfl

#check Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentProfiledRun
#print axioms Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentProfiledRun

end Direct196Nongrowth.ThreeEntryIncomingAdjacent

namespace Direct196Nongrowth.ThreeEntryIncomingAdjacent
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.FirstHitReduction
open Direct196Nongrowth.IncomingEntryFrontier
set_option autoImplicit false
set_option Elab.async false

example (t L : Nat) (d : Nat → Nat) : (Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentCases t L d) ↔ (
  (carry (columnSum d L) L = 1 ∧
    (NonfullA t L d ∨ EntryFrontier.NonfullB t L d)) ∨
  (carry (columnSum d L) L = 0 ∧
    (∀ i, i < L → columnSum d L i ≤ 9) ∧
    ∃ (k : Nat) (g : Nat → Nat) (W : Nat) (e : Nat → Nat),
      1 ≤ k ∧ k ≤ 4 ∧ Canonical (orbit 196 (t - k)) g W ∧
      carry (columnSum g W) W = 1 ∧
      (∀ s, t - k < s → s ≤ t → ∀ (f : Nat → Nat) (K : Nat),
        Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0) ∧
      IncomingAdjacentProfiledRun t L k W d e g)
) := Iff.rfl

#check Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentCases
#print axioms Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentCases

end Direct196Nongrowth.ThreeEntryIncomingAdjacent

namespace Direct196Nongrowth.ThreeEntryIncomingAdjacent
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.FirstHitReduction
open Direct196Nongrowth.IncomingEntryFrontier
set_option autoImplicit false
set_option Elab.async false

example (t L W : Nat) (d e g : Nat → Nat)
    (old : IncomingEntryProfiledRun t L 3 W d e g)
    (canonical : Canonical (orbit 196 (t - 3)) g W)
    (growing : carry (columnSum g W) W = 1) : IncomingEntryProfiledRun t L 3 W d e g ∧
      IncomingAdjacentData W L g e := by
  exact Direct196Nongrowth.ThreeEntryIncomingAdjacent.same_selected_three_incoming_adjacent t L W d e g old canonical growing

#check Direct196Nongrowth.ThreeEntryIncomingAdjacent.same_selected_three_incoming_adjacent
#print axioms Direct196Nongrowth.ThreeEntryIncomingAdjacent.same_selected_three_incoming_adjacent

end Direct196Nongrowth.ThreeEntryIncomingAdjacent

namespace Direct196Nongrowth.ThreeEntryIncomingAdjacent
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.FirstHitReduction
open Direct196Nongrowth.IncomingEntryFrontier
set_option autoImplicit false
set_option Elab.async false

example (t L : Nat) (d : Nat → Nat)
    (time : 110 ≤ t) (canonical : Canonical (orbit 196 t) d L)
    (minimal : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (palindrome : Palindrome (orbit 196 (t + 1))) : IncomingEntryCases t L d ∧ IncomingAdjacentCases t L d := by
  exact Direct196Nongrowth.ThreeEntryIncomingAdjacent.first_hit_incoming_adjacent_cases t L d time canonical minimal palindrome

#check Direct196Nongrowth.ThreeEntryIncomingAdjacent.first_hit_incoming_adjacent_cases
#print axioms Direct196Nongrowth.ThreeEntryIncomingAdjacent.first_hit_incoming_adjacent_cases

end Direct196Nongrowth.ThreeEntryIncomingAdjacent

namespace P196.Actual196NongrowthAdjacency.SourceNineFourthGap.ImportedAudit

open Direct196Nongrowth.ThreeEntryElevenReturnInterior

set_option autoImplicit false
set_option Elab.async false

example (K W L : Nat) (S P R Q B : Nat → Nat)
    (rows : ReturnRows K W L S P R Q B)
    (event : ReturnInteriorAt K W S P R Q 2)
    (nine : S 2=9) :
    S 3≤9 ∨ 14≤S 3 :=
  supplied_return_source_nine_fourth_gap K W L S P R Q B rows event nine

#check supplied_return_source_nine_fourth_gap
#print axioms supplied_return_source_nine_fourth_gap

end P196.Actual196NongrowthAdjacency.SourceNineFourthGap.ImportedAudit


namespace P196.Actual196NongrowthAdjacency.SourceNineEighteenReturn.ImportedAudit
open DecimalDigits FoldedDecimal
open Direct196Nongrowth
open Direct196Nongrowth.ThreeEntryElevenReturnInterior

set_option autoImplicit false
set_option Elab.async false

example
    (K W L : Nat) (S P R Q B : Nat → Nat)
    (rows : ReturnRows K W L S P R Q B)
    (event : ReturnInteriorAt K W S P R Q 2)
    (nine : S 2=9) (eighteen : S 3=18) :
    EighteenReturnTrace L P R Q B
  := supplied_source_nine_eighteen_trace K W L S P R Q B rows event nine eighteen

example (L : Nat) (P R Q B : Nat → Nat) :
    EighteenReturnTrace L P R Q B = (P 2=17 ∧ P 3=8 ∧ R 2=14 ∧ (R 3=17 ∨ R 3=18) ∧
  Q 2=9 ∧ (Q 3=15 ∨ Q 3=16 ∨ Q 3=18) ∧
  B 2=0 ∧ (B 3=6 ∨ B 3=7 ∨ B 3=9) ∧ carry B 3=0 ∧
  (Q 3=16 → carry B (L-4)=0 ∧
    carry (nextColumns B L) 3+carry (nextColumns B L) (L-4)≤1) ∧
  (Q 3=18 → carry B (L-4)=1 ∧
    1≤carry (nextColumns B L) 3+carry (nextColumns B L) (L-4))) := rfl

#check supplied_source_nine_eighteen_trace
#print axioms supplied_source_nine_eighteen_trace
#check EighteenReturnTrace
#print axioms EighteenReturnTrace

end P196.Actual196NongrowthAdjacency.SourceNineEighteenReturn.ImportedAudit
