import P196.Dynamics.RepunitQuotients.PalindromicSources.Source

/-! Literal signed differences and the paper's least-residue adjustment. -/

namespace PaperX07PalindromicSources

open Agent120.Neutral LatticeBand PaperX07Renewal

def repeatSigned (w : List Int) : Nat → List Int
  | 0 => []
  | n + 1 => w ++ repeatSigned w n

def signedBlock (a : Nat) : List Int :=
  [7] ++ repeatSigned [0, -6, -9, 9, 6, 0] (a + 1) ++ [-7]

def signedWord (counts : List Nat) : List Int :=
  [7, -5, -2] ++ counts.flatMap signedBlock ++ [2, 5, -7]

def signedDifferences (A : List Nat) : List Int :=
  List.zipWith (fun (a b : Nat) => (a : Int) - b) A A.reverse

theorem repeat_signed_map (f : Int → Nat) (w : List Int) (n : Nat) :
    (repeatSigned w n).map f = rp (w.map f) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repeatSigned, rp, ih]

theorem map_rp_signed (f : Nat → Int) (w : List Nat) (n : Nat) :
    (rp w n).map f = repeatSigned (w.map f) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repeatSigned, rp, ih]

theorem positive_signed_block (a : Nat) :
    (signedBlock a).map Int.toNat = digitBlock a := by
  simp only [signedBlock, List.map_append, repeat_signed_map]
  rfl

/-- Before the two mirrored adjustments, every digit is the positive part
of its prescribed signed difference. -/
theorem positive_signed_word (counts : List Nat) :
    (signedWord counts).map Int.toNat = rawA counts 0 0 := by
  have hm : (counts.flatMap signedBlock).map Int.toNat = counts.flatMap digitBlock := by
    induction counts with
    | nil => rfl
    | cons a cs ih => simp only [List.flatMap_cons, List.map_append, positive_signed_block, ih]
  simp only [signedWord, List.map_append, hm]
  rfl

theorem coefficient_signed_block (a : Nat) :
    (coeffBlock a).map (fun n : Nat => (n : Int) - 9) = signedBlock a := by
  simp only [coeffBlock, List.map_append, map_rp_signed]
  rfl

theorem coefficient_signed_word (counts : List Nat) :
    (naturalHalf counts).map (fun n : Nat => (n : Int) - 9) = signedWord counts := by
  have hm : (counts.flatMap coeffBlock).map (fun n : Nat => (n : Int) - 9) =
      counts.flatMap signedBlock := by
    induction counts with
    | nil => rfl
    | cons a cs ih => simp only [List.flatMap_cons, List.map_append, coefficient_signed_block, ih]
  simp only [naturalHalf, List.map_append, hm]
  rfl

theorem subtract_nine_pairs (A B : List Nat) (hb : ∀ b ∈ B, b < 10) :
    (List.zipWith (· + ·) A (comp B)).map (fun n : Nat => (n : Int) - 9) =
      List.zipWith (fun (a b : Nat) => (a : Int) - b) A B := by
  induction A generalizing B with
  | nil => rfl
  | cons a as ih =>
    cases B with
    | nil => rfl
    | cons b bs =>
      have hb0 := hb b (by simp)
      have hbt : ∀ x ∈ bs, x < 10 := fun x hx => hb x (by simp [hx])
      simp only [comp, List.map_cons, List.zipWith_cons_cons, List.map_cons]
      congr 1
      · omega
      · exact ih bs hbt

theorem half_signed_differences (A : List Nat) (ha : ∀ a ∈ A, a < 10) :
    (List.zipWith (· + ·) A (compRev A)).map (fun n : Nat => (n : Int) - 9) =
      signedDifferences A := by
  have hr : ∀ a ∈ A.reverse, a < 10 := fun a h => ha a (List.mem_reverse.mp h)
  have he : compRev A = comp A.reverse := by simp [compRev, comp, List.map_reverse]
  rw [he]
  exact subtract_nine_pairs A A.reverse hr

theorem source_signed_differences (counts : List Nat) (hpal : counts.reverse = counts) :
    signedDifferences (sourceA counts) = signedWord counts := by
  rw [← half_signed_differences _ (sourceA_bounded counts)]
  have h := rawA_pair_half counts (adjustA counts) (adjustB counts) hpal
    (adjustment_bounds counts).1 (by have := (adjustment_bounds counts).2.1; omega)
  change List.zipWith (· + ·) (sourceA counts) (compRev (sourceA counts)) = naturalHalf counts at h
  rw [h, coefficient_signed_word]

theorem adjustment_least_residue (counts : List Nat) :
    (adjustment counts : Int) = (5 * (8 - ((rawA counts 0 0).sum : Int))) % 9 := by
  rw [rawA_sum]
  unfold adjustment
  omega

theorem signed_differences_length (A : List Nat) :
    (signedDifferences A).length = A.length := by
  simp [signedDifferences]

theorem signed_differences_antisymmetric (A : List Nat) :
    (signedDifferences A).reverse = (signedDifferences A).map (fun r => -r) := by
  unfold signedDifferences
  rw [List.reverse_zipWith (by simp), List.reverse_reverse, List.map_zipWith,
    List.zipWith_comm]
  congr 1
  funext a b
  omega

theorem signed_word_antisymmetric (counts : List Nat) (hpal : counts.reverse = counts) :
    (signedWord counts).reverse = (signedWord counts).map (fun r => -r) := by
  rw [← source_signed_differences counts hpal]
  exact signed_differences_antisymmetric _

/-- Equal literal signed differences force equal coefficient halves. -/
theorem same_differences_half (A B : List Nat)
    (ha : ∀ a ∈ A, a < 10) (hb : ∀ b ∈ B, b < 10)
    (he : signedDifferences A = signedDifferences B) :
    List.zipWith (· + ·) A (compRev A) = List.zipWith (· + ·) B (compRev B) := by
  apply (List.map_inj_right (f := fun n : Nat => (n : Int) - 9) (by
    intro x y h
    change (x : Int) - 9 = (y : Int) - 9 at h
    omega)).mp
  rw [half_signed_differences A ha, half_signed_differences B hb, he]

theorem paired_complement_word (A : List Nat) :
    pairs (A ++ comp A) =
      List.zipWith (· + ·) A (compRev A) ++ (List.zipWith (· + ·) A (compRev A)).reverse := by
  have hs := zipWith_add_reverse_swap A (compRev A) (by rw [compRev_length])
  have hr : List.zipWith (· + ·) (comp A) A.reverse =
      (List.zipWith (· + ·) A (compRev A)).reverse := by
    simpa only [compRev, List.reverse_reverse] using hs
  unfold pairs
  rw [List.reverse_append, List.zipWith_append (by simp [comp_length])]
  change List.zipWith (· + ·) A (compRev A) ++ List.zipWith (· + ·) (comp A) A.reverse = _
  rw [hr]

theorem same_differences_pairword (A B : List Nat)
    (ha : ∀ a ∈ A, a < 10) (hb : ∀ b ∈ B, b < 10)
    (he : signedDifferences A = signedDifferences B) :
    pairs (A ++ comp A) = pairs (B ++ comp B) := by
  rw [paired_complement_word, paired_complement_word, same_differences_half A B ha hb he]

#print axioms positive_signed_word
#print axioms source_signed_differences
#print axioms signed_word_antisymmetric
#print axioms adjustment_least_residue
#print axioms same_differences_pairword

end PaperX07PalindromicSources
