import P196.Direct196Overflow.COneAOneFiveParentActual
import P196.Direct196Overflow.COneOnePairedNine
import P196.Direct196Overflow.COneAOneG46EighthBound
import P196.Direct196Overflow.COneAOneG42G47EighthLower

/-!
SOURCE_ONLY_UNCOMPILED.
Five actual predecessor alternatives and the paired-nine transition are
combined on the SAME canonical predecessor. The complete five-row
history stays as the first conjunct of the SAME witnesses.
G46 is excluded by its eighth upper bound; G42/G47 retain eighth16.
No new inverse, table, width or clock premise is introduced.
-/
namespace Direct196Overflow.COneAOnePairedParentSelection
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.COneAOneFiveParentFinite
open Direct196Overflow.COneOnePairedNine
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def FourPairedParentHeads : List (List Nat) :=
  [[10,6,10,7,7,7,11],
   [10,15,1,16,7,16,2],
   [10,15,1,16,16,7,11],
   [10,15,1,16,16,16,11]]

/-- The SAME five-ancestor history survives paired selection.
G42/G47 have eighth16; G17/G45 retain the paired alternative7/16. -/
theorem actual_c1a1_paired_parent_selection
    (t n : Nat) (d p current : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[1,7,7,8,14,14,9])
    (adP : Admissible n p)
    (zeroR : carry (columnSum d n) n=0)
    (zeroP : carry p n=0)
    (mapR : ∀ j,j<n → nextColumns (columnSum d n) n j=p j)
    (mapP : ∀ j,j<n → nextColumns p n j=current j)
    (cut : OneZeroCut n 7 (columnSum d n) p)
    (nine : columnSum d n 7=9) :
    14≤n ∧ 21≤t ∧
    ∃ a A b B c C e E f F,
      (Canonical (orbit 196 (t-1)) a A ∧
      Canonical (orbit 196 (t-2)) b B ∧
      Canonical (orbit 196 (t-3)) c C ∧
      Canonical (orbit 196 (t-4)) e E ∧
      Canonical (orbit 196 (t-5)) f F ∧
      nextWidth (columnSum a A) A=n ∧
      nextWidth (columnSum b B) B=A ∧
      nextWidth (columnSum c C) C=B ∧
      nextWidth (columnSum e E) E=C ∧
      nextWidth (columnSum f F) F=E ∧
      (∀ i,i<n → nextColumns (columnSum a A) A i=columnSum d n i) ∧
      (∀ i,i<A → nextColumns (columnSum b B) B i=columnSum a A i) ∧
      (∀ i,i<B → nextColumns (columnSum c C) C i=columnSum b B i) ∧
      (∀ i,i<C → nextColumns (columnSum e E) E i=columnSum c C i) ∧
      (∀ i,i<E → nextColumns (columnSum f F) F i=columnSum e E i) ∧
      wordPrefix (columnSum a A) 7 ∈ FiveParentHeads ∧
      carry (columnSum a A) A=1 ∧ A+1=n) ∧
      wordPrefix (columnSum a A) 7 ∈ FourPairedParentHeads ∧
      columnSum d n 8=9 ∧ p 7=9 ∧ p 8=9 ∧
      OneZeroCut n 9 (columnSum d n) p ∧
      (columnSum a A 7=7 ∨ columnSum a A 7=16) ∧
      (columnSum a A 8=2 ∨ columnSum a A 8=11) ∧
      ((wordPrefix (columnSum a A) 7=[10,15,1,16,7,16,2] ∨
        wordPrefix (columnSum a A) 7=[10,15,1,16,16,16,11]) →
        columnSum a A 7=16) := by
  obtain ⟨room,clock,a,A,b,B,c,C,e,E,f,F,
      canA,canB,canC,canE,canF,nextA,nextB,nextC,nextE,nextF,
      mapA,mapB,mapC,mapE,mapF,live,oneA,widthA⟩ :=
    Direct196Overflow.COneAOneFiveParentActual.actual_c1a1_five_parents
      t n d can head
  have previous : columnSum a A 6=2 ∨ columnSum a A 6=11 := by
    have alternatives := live
    simp only [FiveParentHeads,List.mem_cons,List.mem_singleton] at alternatives
    rcases alternatives with h17 | h42 | h45 | h46 | h47
    · right
      exact congrArg (fun w : List Nat => w.getD 6 0) h17
    · left
      exact congrArg (fun w : List Nat => w.getD 6 0) h42
    · right
      exact congrArg (fun w : List Nat => w.getD 6 0) h45
    · left
      exact congrArg (fun w : List Nat => w.getD 6 0) h46
    · right
      exact congrArg (fun w : List Nat => w.getD 6 0) h47
  have adR := canonical_admissible _ _ _ can
  have paired := growing_paired_nine_advance A 7
    (columnSum a A) (columnSum d n) p current
    (by decide) (by omega) (canonical_admissible _ _ _ canA)
    (by simpa only [widthA] using adR)
    (by simpa only [widthA] using adP)
    oneA (by simpa only [widthA] using zeroR)
    (by simpa only [widthA] using zeroP)
    (by simpa only [widthA] using mapA)
    (by simpa only [widthA] using mapR)
    (by simpa only [widthA] using mapP)
    (by simpa only [widthA] using cut)
    previous nine
  rcases paired with ⟨rNext,pHere,pNext,cutNext,hereCases,nextCases⟩
  have cut9 : OneZeroCut n 9 (columnSum d n) p := by
    simpa only [widthA] using cutNext
  have four : wordPrefix (columnSum a A) 7 ∈ FourPairedParentHeads := by
    have alternatives := live
    simp only [FiveParentHeads,List.mem_cons,List.mem_singleton] at alternatives
    simp only [FourPairedParentHeads,List.mem_cons,List.mem_singleton]
    rcases alternatives with h17 | h42 | h45 | h46 | h47
    · exact Or.inl h17
    · exact Or.inr (Or.inl h42)
    · exact Or.inr (Or.inr (Or.inl h45))
    · have upper := Direct196Overflow.COneAOneG46EighthBound.actual_g46_eighth_bound
        (t-1) A a canA h46
      rcases hereCases with seven | sixteen <;> omega
    · exact Or.inr (Or.inr (Or.inr h47))
  have largeCases :
      (wordPrefix (columnSum a A) 7=[10,15,1,16,7,16,2] ∨
       wordPrefix (columnSum a A) 7=[10,15,1,16,16,16,11]) →
      columnSum a A 7=16 := by
    intro alternative
    have lower : 9≤columnSum a A 7 := by
      rcases alternative with h42 | h47
      · exact Direct196Overflow.COneAOneG42G47EighthLower.actual_g42_eighth_lower
          (t-1) A a canA h42
      · exact Direct196Overflow.COneAOneG42G47EighthLower.actual_g47_eighth_lower
          (t-1) A a canA h47
    rcases hereCases with seven | sixteen
    · omega
    · exact sixteen
  exact ⟨room,clock,a,A,b,B,c,C,e,E,f,F,
    ⟨canA,canB,canC,canE,canF,nextA,nextB,nextC,nextE,nextF,
      mapA,mapB,mapC,mapE,mapF,live,oneA,widthA⟩,
    four,rNext,pHere,pNext,cut9,hereCases,nextCases,largeCases⟩

#print axioms FourPairedParentHeads
#print axioms actual_c1a1_paired_parent_selection
end Direct196Overflow.COneAOnePairedParentSelection
