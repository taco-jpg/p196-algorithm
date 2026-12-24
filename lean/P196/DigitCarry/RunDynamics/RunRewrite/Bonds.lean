import P196.DigitCarry.RunDynamics.RunRewrite.Scans

/-! The overflow case contains one symbol for every bond, plus the two
actual endpoints. Positive run lengths include all singleton boundaries. -/

namespace PaperRunRewrite

open Agent109

def interface (t s a b : Nat) : Nat := g s (f t a)+g t (f s b)

def rewriteBonds : List Run → Nat → Nat → Word
  | [], _, _ => []
  | r::rs, a, b =>
      List.replicate r.extra (runBulk r a (rightCarry rs b)) ++
      match rs with
      | [] => []
      | s::ss => [interface r.symbol s.symbol a (rightCarry ss b)] ++
          rewriteBonds (s::ss) (f r.symbol a) b

/-- All internal and between-run bonds, with right carries computed by
the entire suffix and left carries computed by the entire prefix. -/
theorem two_sided_bonds (rs : List Run) (a b : Nat) (h : Good rs)
    (ha : a≤1) (hb : b≤1) :
    overlap (leftDigits rs a) (rightDigits rs b)=rewriteBonds rs a b := by
  induction rs generalizing a with
  | nil => rfl
  | cons r rs ih =>
      have hr : r.symbol≤18:=h r (by simp)
      have hs : Good rs:=fun s hs=>h s (by simp [hs])
      rw [left_split r rs a hr ha,right_split r rs b hr hs hb]
      cases rs with
      | nil =>
          simpa only [leftDigits,rightDigits,rightCarry,word,norm,List.reverse_nil,
            List.append_nil,rewriteBonds] using run_bonds r a b ha hb
      | cons s ss =>
          have hss : Good ss:=fun t ht=>hs t (by simp [ht])
          have hs18 : s.symbol≤18:=hs s (by simp)
          rw [overlap_append _ _ _ _ (by simp [runDigits_length])
            (runDigits_ne_nil r a) (leftDigits_ne_nil s ss (f r.symbol a))
            (by simpa using runDigits_ne_nil r (rightCarry (s::ss) b))
            (rightDigits_ne_nil s ss b),
            run_bonds r a _ ha (rightCarry_bit (s::ss) b hs hb),
            leftDigits_head,last_reverse,runDigits_head,
            ih (f r.symbol a) hs (f_bit r.symbol a hr ha)]
          have hi : g s.symbol (f r.symbol a)+g r.symbol (rightCarry (s::ss) b)=
              interface r.symbol s.symbol a (rightCarry ss b) := by
            unfold interface
            rw [rightCarry_cons s ss b hs18 hss hb]
          rw [hi]
          simp only [rewriteBonds,List.append_assoc]

theorem symmetric_digits (rs : List Run) (h : (word rs).reverse=word rs) :
    rightDigits rs 0=(leftDigits rs 0).reverse := by
  simp only [rightDigits,leftDigits,h]

theorem zero_overflow_rewrite (rs : List Run) (h : Good rs)
    (hs : (word rs).reverse=word rs) (hδ : (norm (word rs) 0).2=0) :
    stepWord (word rs)=rewriteZero rs 0 0 := by
  have hf:=two_sided_fold rs 0 0 h (by omega) (by omega)
  rw [symmetric_digits rs hs] at hf
  rw [stepWord,normalize_eq_norm,hδ]
  simpa only [carryWord,ite_true,List.append_nil,pair,leftDigits] using hf

theorem one_overflow_rewrite (r : Run) (rs : List Run) (h : Good (r::rs))
    (hs : (word (r::rs)).reverse=word (r::rs))
    (hδ : (norm (word (r::rs)) 0).2=1) :
    stepWord (word (r::rs))=
      [g r.symbol 0+1] ++ rewriteBonds (r::rs) 0 0 ++ [g r.symbol 0+1] := by
  have hf:=two_sided_bonds (r::rs) 0 0 h (by omega) (by omega)
  rw [symmetric_digits (r::rs) hs] at hf
  rw [stepWord,normalize_eq_norm,hδ]
  simp only [carryWord,Nat.one_ne_zero,if_false]
  change pair (leftDigits (r::rs) 0++[1])=_
  rw [pair_append_one _ (leftDigits_ne_nil r rs 0),hf,leftDigits_head]

def rewrite (rs : List Run) : Word :=
  match rs with
  | [] => []
  | r::_ =>
      if (norm (word rs) 0).2=0 then rewriteZero rs 0 0
      else [g r.symbol 0+1] ++ rewriteBonds rs 0 0 ++ [g r.symbol 0+1]

/-- REPORT_205 D1, with the actual overflow deciding the complete rewrite.
Maximality is unnecessary: every positive run decomposition is supported. -/
theorem exact_run_rewrite (rs : List Run) (h : Good rs)
    (hs : (word rs).reverse=word rs) : stepWord (word rs)=rewrite rs := by
  cases rs with
  | nil => rfl
  | cons r rs =>
      have hc:=norm_carry_le (word (r::rs)) 0 (word_bounded _ h) (by omega)
      change stepWord (word (r::rs))=
        if (norm (word (r::rs)) 0).2=0 then rewriteZero (r::rs) 0 0
        else [g r.symbol 0+1] ++ rewriteBonds (r::rs) 0 0 ++ [g r.symbol 0+1]
      split
      · rename_i hz
        exact zero_overflow_rewrite (r::rs) h hs hz
      · rename_i hn
        exact one_overflow_rewrite r rs h hs (by omega)

theorem rewrite_length (rs : List Run) (h : Good rs)
    (hs : (word rs).reverse=word rs) :
    (rewrite rs).length=(word rs).length+(norm (word rs) 0).2 := by
  rw [← exact_run_rewrite rs h hs,stepWord,pair,zipAdd_length _ _ (by simp),
    normalize_eq_norm,List.length_append,norm_length]
  have hc:=norm_carry_le (word rs) 0 (word_bounded rs h) (by omega)
  unfold carryWord
  split <;> simp_all <;> omega

end PaperRunRewrite

#print axioms PaperRunRewrite.two_sided_bonds
#print axioms PaperRunRewrite.zero_overflow_rewrite
#print axioms PaperRunRewrite.one_overflow_rewrite
#print axioms PaperRunRewrite.exact_run_rewrite
#print axioms PaperRunRewrite.rewrite_length
