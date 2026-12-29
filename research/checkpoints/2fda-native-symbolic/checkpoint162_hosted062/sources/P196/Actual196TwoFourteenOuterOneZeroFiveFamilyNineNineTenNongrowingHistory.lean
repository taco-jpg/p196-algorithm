import P196.Actual196TwoFourteenOuterOneZeroFiveFamilyNineNineTenGrowingObstruction
import P196.Actual196TwoFourteenOuterOneZeroFiveFamilyFixedSAncestry

/-! Preserve the complete supplied six-predecessor history and classify its
SAME final Q predecessor. Both source-nine alternatives and both original
Q bits remain. Two private structural list helpers are exact attributed
copies; no new original age or width premise is introduced. -/
namespace Actual196TwoFourteenOuterOneZero

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem prefix_five (q : Nat → Nat) :
    wordPrefix q 5 = [q 0,q 1,q 2,q 3,q 4] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem image_five
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 5 = wordPrefix (columnSum d L) 5 := by
  rw [prefix_five,prefix_five,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega),hcols 3 (by omega),hcols 4 (by omega)]

theorem actual_five_family_nine_nine_ten_five_nongrowing_sources
    (t L a b : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (ha : a < 2) (hb : b < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [9,9,10,2+9*a,4+9*b]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      NoOverflow [9,9,10,2+9*a,4+9*b] (wordPrefix (columnSum e K) 5) 0 0 ∧
      (wordPrefix (columnSum e K) 5 = [4,9,15,5*a,12+4*b-10*a] ∨
        wordPrefix (columnSum e K) 5 = [4,14,14,10+5*a,11+5*b-10*a]) := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change columnSum d L 0 = 9 at h0
  change columnSum d L 1 = 9 at h1
  change columnSum d L 2 = 10 at h2
  change columnSum d L 3 = 2+9*a at h3
  have hp4 : wordPrefix (columnSum d L) 4 = [9,9,10,2+9*a] := by
    rw [prefix_four,h0,h1,h2,h3]
  obtain ⟨e,K,he,hKL,hw,hmap,ho,_hno4⟩ :=
    actual_five_family_nine_nine_ten_two_plus_nongrowing_predecessor
      t L a d hL ha hd hp4
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  have hip := (image_five q K L d (by omega) hmap).trans hp
  have hno := nongrowing_prefix q K 5 [9,9,10,2+9*a,4+9*b]
    hadm (by omega) ho hip
  have hs := five_family_nine_nine_ten_two_plus_nongrowing_sources a b ha hb _ hno
  exact ⟨e,K,he,hKL,hw,hmap,ho,hno,hs⟩

theorem five_family_fixed_s_q_nongrowing_history
    (t L : Nat) (d R T U V W Q : Nat → Nat) (K H a b z : Nat)
    (h : FiveFamilyFixedSSixPredecessors t L d R T U V W Q K H a b z) :
    FiveFamilyFixedSSixPredecessors t L d R T U V W Q K H a b z ∧
    ∃ e I, Canonical (orbit 196 (t-7)) e I ∧ I = H ∧
      nextWidth (columnSum e I) I = H ∧
      (∀ i, i < H → nextColumns (columnSum e I) I i = columnSum Q H i) ∧
      DecimalDigits.carry (columnSum e I) I = 0 ∧
      NoOverflow [9,9,10,2+9*a,4+9*b] (wordPrefix (columnSum e I) 5) 0 0 ∧
      (wordPrefix (columnSum e I) 5 = [4,9,15,5*a,12+4*b-10*a] ∨
        wordPrefix (columnSum e I) 5 = [4,14,14,10+5*a,11+5*b-10*a]) := by
  obtain ⟨e,I,he,hIH,hw,hmap,ho,hno,hs⟩ :=
    actual_five_family_nine_nine_ten_five_nongrowing_sources
      (t-6) H a b Q (by have hh := h.qWidthLower; omega) h.qA h.qB
      h.qCanonical h.qPrefix
  have he7 : Canonical (orbit 196 (t-7)) e I := by
    have htime : t-6-1 = t-7 := by omega
    simpa only [htime] using he
  exact ⟨h,e,I,he7,hIH,hw,hmap,ho,hno,hs⟩

#print axioms actual_five_family_nine_nine_ten_five_nongrowing_sources
#print axioms five_family_fixed_s_q_nongrowing_history

end Actual196TwoFourteenOuterOneZero
