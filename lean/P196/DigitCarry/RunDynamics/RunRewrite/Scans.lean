import P196.DigitCarry.RunDynamics.RunRewrite.Lists

/-! The left and right states below are computed by the existing decimal
normalizer; none is an assumed carry itinerary. -/

namespace PaperRunRewrite

open Agent109

def leftDigits (rs : List Run) (a : Nat) : Word := (norm (word rs) a).1
def rightDigits (rs : List Run) (b : Nat) : Word := (norm (word rs).reverse b).1.reverse
def rightCarry (rs : List Run) (b : Nat) : Nat := (norm (word rs).reverse b).2

theorem rightCarry_bit (rs : List Run) (b : Nat) (h : Good rs) (hb : b≤1) :
    rightCarry rs b≤1 :=
  norm_carry_le _ _ (bounded_reverse _ (word_bounded rs h)) hb

theorem left_split (r : Run) (rs : List Run) (a : Nat)
    (hr : r.symbol≤18) (ha : a≤1) :
    leftDigits (r::rs) a=runDigits r a++leftDigits rs (f r.symbol a) := by
  simp only [leftDigits,word,norm_append,norm_run r a hr ha]

theorem right_split (r : Run) (rs : List Run) (b : Nat)
    (hr : r.symbol≤18) (hs : Good rs) (hb : b≤1) :
    rightDigits (r::rs) b=(runDigits r (rightCarry rs b)).reverse++rightDigits rs b := by
  have hc:=rightCarry_bit rs b hs hb
  simp only [rightDigits,word,List.reverse_append,norm_append,
    Run.word,List.reverse_replicate]
  change (norm r.word (rightCarry rs b)).1.reverse ++
    (norm (word rs).reverse b).1.reverse=_
  rw [norm_run r _ hr hc]

theorem rightCarry_cons (r : Run) (rs : List Run) (b : Nat)
    (hr : r.symbol≤18) (hs : Good rs) (hb : b≤1) :
    rightCarry (r::rs) b=f r.symbol (rightCarry rs b) := by
  have hc:=rightCarry_bit rs b hs hb
  simp only [rightCarry,word,List.reverse_append,norm_append,
    Run.word,List.reverse_replicate]
  change (norm r.word (rightCarry rs b)).2=_
  rw [norm_run r _ hr hc]
  rfl

theorem leftDigits_length (rs : List Run) (a : Nat) :
    (leftDigits rs a).length=(word rs).length := norm_length _ _

theorem rightDigits_length (rs : List Run) (b : Nat) :
    (rightDigits rs b).length=(word rs).length := by
  simp only [rightDigits,List.length_reverse,norm_length]

theorem leftDigits_head (r : Run) (rs : List Run) (a : Nat) :
    (leftDigits (r::rs) a).headD 0=g r.symbol a := by
  simp only [leftDigits,word,Run.word,List.replicate_succ,List.cons_append,norm,
    List.headD_cons,g]

theorem leftDigits_ne_nil (r : Run) (rs : List Run) (a : Nat) :
    leftDigits (r::rs) a≠[] := by
  intro h
  have hl:=leftDigits_length (r::rs) a
  rw [h,List.length_nil] at hl
  have hn:=word_ne_nil r rs
  have he : word (r::rs)=[]:=List.length_eq_zero_iff.mp hl.symm
  exact hn he

theorem rightDigits_ne_nil (r : Run) (rs : List Run) (b : Nat) :
    rightDigits (r::rs) b≠[] := by
  intro h
  have hl:=rightDigits_length (r::rs) b
  rw [h,List.length_nil] at hl
  exact word_ne_nil r rs (List.length_eq_zero_iff.mp hl.symm)

def rewriteZero : List Run → Nat → Nat → Word
  | [], _, _ => []
  | r::rs, a, b =>
      runFold r a (rightCarry rs b) ++ rewriteZero rs (f r.symbol a) b

/-- Every run contributes its exact no-overflow rule, in order. -/
theorem two_sided_fold (rs : List Run) (a b : Nat) (h : Good rs)
    (ha : a≤1) (hb : b≤1) :
    zipAdd (leftDigits rs a) (rightDigits rs b)=rewriteZero rs a b := by
  induction rs generalizing a with
  | nil => rfl
  | cons r rs ih =>
      have hr : r.symbol≤18:=h r (by simp)
      have hs : Good rs:=fun s hs=>h s (by simp [hs])
      rw [left_split r rs a hr ha,right_split r rs b hr hs hb,
        zipAdd_append _ _ _ _ (by simp [runDigits_length]),
        run_fold r a _ ha (rightCarry_bit rs b hs hb),
        ih (f r.symbol a) hs (f_bit r.symbol a hr ha)]
      rfl

end PaperRunRewrite

#print axioms PaperRunRewrite.right_split
#print axioms PaperRunRewrite.rightCarry_cons
#print axioms PaperRunRewrite.two_sided_fold
