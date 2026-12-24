import P196.Dynamics.RepunitQuotients.Renewal.Grammar

/-! Exact X/Y grammar for an arbitrary nonempty count list. Palindromicity
is not needed for the grammar; it enters only in the ordinary digit source. -/

namespace PaperX07PalindromicSources

open Agent120.Neutral MultiCounterJunction LatticeBand PaperX07Renewal

def countBlocks : List Nat → List Bool
  | [] => []
  | [a] => List.replicate a false
  | a::b::cs => List.replicate a false ++ true::countBlocks (b::cs)

def naturalHalf (counts : List Nat) : List Nat :=
  [16,4,7] ++ counts.flatMap coeffBlock ++ [11,14,2]

theorem countBlocks_cons (a : Nat) (cs : List Nat) (hcs : cs≠[]) :
    countBlocks (a::cs)=List.replicate a false ++ true::countBlocks cs := by
  cases cs with
  | nil => contradiction
  | cons b cs => rfl

theorem blockWidth_append (a b : List Bool) :
    blockWidth (a++b)=blockWidth a+blockWidth b := by
  induction a with
  | nil => simp [blockWidth]
  | cons x xs ih => simp [blockWidth,ih,Nat.add_assoc]

theorem blockWidth_replicate (b : Bool) (a : Nat) :
    blockWidth (List.replicate a b)=(if b then 8 else 6)*a := by
  induction a with
  | zero => simp [blockWidth]
  | succ a ih => simp [List.replicate_succ,blockWidth,ih,Nat.mul_succ,Nat.add_comm]

theorem countBlocks_width (counts : List Nat) :
    blockWidth (countBlocks counts)=6*counts.sum+8*(counts.length-1) := by
  induction counts with
  | nil => simp [countBlocks,blockWidth]
  | cons a cs ih =>
    cases cs with
    | nil => simp [countBlocks,blockWidth_replicate]
    | cons b cs =>
      rw [countBlocks_cons a (b::cs) (by simp),blockWidth_append]
      simp only [blockWidth_replicate,Bool.false_eq_true,if_false,blockWidth,
        if_true,List.sum_cons,List.length_cons] at ih ⊢
      omega

theorem coeffBlock_factorization (v : Nat) :
    coeffBlock v=[16,9,3,0,18] ++ (rp (row 0).X v ++ [15,9,2]) := by
  let U : List Nat := [9,3,0,18]
  let V : List Nat := [15,9]
  change [16] ++ (rp (U++V) (v+1) ++ [2])=
    ([16]++U) ++ (rp (V++U) v ++ (V++[2]))
  rw [rp_succ']
  have hh := rp_rotate U V v
  simp only [List.append_assoc] at hh ⊢
  rw [← List.append_assoc (rp (U++V) v) U,← hh]
  simp only [List.append_assoc]

theorem countBlocks_factorization (counts : List Nat) (hne : counts≠[]) :
    counts.flatMap coeffBlock=
      [16,9,3,0,18] ++ (blocks (row 0) (countBlocks counts) ++ [15,9,2]) := by
  induction counts with
  | nil => contradiction
  | cons a cs ih =>
    cases cs with
    | nil =>
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,countBlocks,
        blocks_replicate,Bool.false_eq_true,if_false]
      exact coeffBlock_factorization a
    | cons b cs =>
      have ht := ih (by simp)
      rw [List.flatMap_cons,coeffBlock_factorization,ht,
        countBlocks_cons a (b::cs) (by simp),blocks_append,blocks_replicate]
      simp only [Bool.false_eq_true,if_false,blocks,if_true,List.append_assoc]
      rfl

theorem naturalHalf_eq_row (counts : List Nat) (hne : counts≠[]) :
    naturalHalf counts=half (row 0) (countBlocks counts) := by
  rw [naturalHalf,countBlocks_factorization counts hne]
  unfold half
  simp only [List.append_assoc]
  rfl

end PaperX07PalindromicSources

#print axioms PaperX07PalindromicSources.countBlocks_width
#print axioms PaperX07PalindromicSources.coeffBlock_factorization
#print axioms PaperX07PalindromicSources.countBlocks_factorization
#print axioms PaperX07PalindromicSources.naturalHalf_eq_row
