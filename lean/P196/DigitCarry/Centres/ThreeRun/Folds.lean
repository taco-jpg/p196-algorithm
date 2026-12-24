import P196.DigitCarry.Centres.ThreeRun.Normalize

/-! Exact full successor words in the seven three-run carry regimes. -/

namespace PaperThreeRun

open Agent109

theorem pair_seven_blocks (w₁ w₂ w₃ w₄ w₅ w₆ w₇ : List Nat)
    (h17 : w₁.length = w₇.length) (h26 : w₂.length = w₆.length)
    (h35 : w₃.length = w₅.length) :
    pair (w₁++w₂++w₃++w₄++w₅++w₆++w₇) =
      zipAdd w₁ w₇.reverse ++ zipAdd w₂ w₆.reverse ++ zipAdd w₃ w₅.reverse ++
        pair w₄ ++ zipAdd w₅ w₃.reverse ++ zipAdd w₆ w₂.reverse ++ zipAdd w₇ w₁.reverse := by
  unfold pair
  simp only [List.reverse_append,List.append_assoc]
  rw [zipAdd_append _ _ _ _ (by simp [h17]),
    zipAdd_append _ _ _ _ (by simp [h26]),
    zipAdd_append _ _ _ _ (by simp [h35]),
    zipAdd_append _ _ _ _ (by simp),
    zipAdd_append _ _ _ _ (by simp [h35]),
    zipAdd_append _ _ _ _ (by simp [h26])]

theorem pair_replicate (a L : Nat) :
    pair (List.replicate L a) = List.replicate L (2*a) := by
  simp only [pair,List.reverse_replicate,zipAdd_replicate]
  congr 1
  omega

theorem fold_three_low (a b u v : Nat) (ha : a≤9) (hb : b≤9) :
    stepWord (three a b u v)=three (2*a) (2*b) u v := by
  rw [stepWord,normalize_three_low a b u v ha hb,pair,three_reverse]
  simp only [three,List.append_assoc]
  rw [zipAdd_append _ _ _ _ (by simp),zipAdd_append _ _ _ _ (by simp)]
  simp only [zipAdd_replicate]
  have ha : a+a=2*a := by omega
  have hb : b+b=2*b := by omega
  rw [ha,hb]

def highFold (A B U V : Nat) : List Nat :=
  [A] ++ List.replicate U (2*A) ++ [A+B] ++ List.replicate V (2*B) ++
    [A+B] ++ List.replicate U (2*A) ++ [A]

def neutralHighFold (B U V : Nat) : List Nat :=
  [10] ++ List.replicate U 9 ++ [B-1] ++ List.replicate V (2*B) ++
    [B-1] ++ List.replicate U 9 ++ [10]

def lowHighFoldOne (a B U : Nat) : List Nat :=
  List.replicate U (2*a) ++ [2*a+1] ++ [2*B] ++ [2*a+1] ++ List.replicate U (2*a)

def lowHighFold (a B U V : Nat) : List Nat :=
  List.replicate U (2*a) ++ [2*a+1] ++ [2*B+1] ++ List.replicate V (2*B+2) ++
    [2*B+1] ++ [2*a+1] ++ List.replicate U (2*a)

/-- Case II with central width one. -/
theorem fold_case_II_one (a B U : Nat) (ha : a ≤ 8) (hB : B ≤ 8) :
    stepWord (three a (B+10) (U+1) 1) = lowHighFoldOne a B U := by
  have hn := normalize_case_II a B U 0 ha hB
  change normalize (three a (B+10) (U+1) 1) 0 = _ at hn
  rw [stepWord,hn,List.replicate_succ']
  have hf := pair_seven_blocks (List.replicate U a) [a] [] [B] [] [a+1]
    (List.replicate U a) (by simp) (by simp) (by simp)
  simp only [List.append_nil,List.nil_append] at hf
  simp only [List.replicate_zero,List.append_nil]
  rw [hf]
  simp only [List.reverse_replicate,List.reverse_cons,List.reverse_nil,List.nil_append,
    zipAdd_replicate,zipAdd,pair,List.append_nil,List.nil_append]
  have h1 : a+a=2*a := by omega
  have h2 : a+(a+1)=2*a+1 := by omega
  have h3 : a+1+a=2*a+1 := by omega
  simp only [h1,h2,h3]
  simp [lowHighFoldOne]
  omega

/-- Case II with central width at least two; V=0 is retained. -/
theorem fold_case_II (a B U V : Nat) (ha : a ≤ 8) (hB : B ≤ 8) :
    stepWord (three a (B+10) (U+1) (V+2)) = lowHighFold a B U V := by
  have hn := normalize_case_II a B U (V+1) ha hB
  rw [stepWord,hn,List.replicate_succ' (n := U),List.replicate_succ' (n := V)]
  simp only [← List.append_assoc]
  rw [pair_seven_blocks _ _ _ _ _ _ _ (by simp) (by simp) (by simp)]
  simp only [List.reverse_replicate,List.reverse_cons,List.reverse_nil,List.nil_append,
    zipAdd_replicate,zipAdd,pair]
  have h1 : a+a=2*a := by omega
  have h2 : a+(a+1)=2*a+1 := by omega
  have h3 : a+1+a=2*a+1 := by omega
  have h4 : B+(B+1)=2*B+1 := by omega
  have h5 : B+1+B=2*B+1 := by omega
  have h6 : B+1+(B+1)=2*B+2 := by omega
  simp [h1,h2,h3,h4,h5,h6,lowHighFold,List.append_assoc]

theorem fold_case_IV (B U V : Nat) (hB : 1 ≤ B) (hB9 : B ≤ 9) :
    stepWord (three 9 (B+9) (U+1) (V+1)) = neutralHighFold B U V := by
  rw [stepWord,normalize_case_IV B U V hB hB9]
  rw [List.replicate_succ (n := U) (a := 9),List.replicate_succ (n := U) (a := 0)]
  have hf := pair_seven_blocks [9] (List.replicate U 9) [B-1] (List.replicate V B)
    [0] (List.replicate U 0) [1] (by simp) (by simp) (by simp)
  simp only [List.append_assoc,List.singleton_append] at hf ⊢
  rw [hf]
  simp only [List.reverse_replicate,List.reverse_cons,List.reverse_nil,List.nil_append,
    zipAdd_replicate,zipAdd,pair]
  have hb : B+B=2*B := by omega
  simp [neutralHighFold,hb,List.append_assoc]

theorem fold_case_V (A B U V : Nat) (hA : 1 ≤ A) (hA9 : A ≤ 9) (hB : B ≤ 8) :
    stepWord (three (A+9) B (U+1) (V+1)) = highFold A B U V := by
  rw [stepWord,normalize_case_V A B U V hA hA9 hB,
    pair_seven_blocks _ _ _ _ _ _ _ (by simp) (by simp) (by simp)]
  simp only [List.reverse_replicate,List.reverse_cons,List.reverse_nil,List.nil_append,
    zipAdd_replicate,zipAdd,pair]
  have h1 : A-1+1=A := by omega
  have h2 : 1+(A-1)=A := by omega
  have h3 : A+A=2*A := by omega
  have h4 : B+1+(A-1)=A+B := by omega
  have h5 : A-1+(B+1)=A+B := by omega
  have h6 : B+B=2*B := by omega
  simp [highFold,h1,h2,h3,h4,h5,h6,List.append_assoc]

theorem fold_case_VI (A U V : Nat) (hA : 1 ≤ A) (hA9 : A ≤ 9) :
    stepWord (three (A+9) 9 (U+1) (V+1)) = highFold A 0 U V := by
  rw [stepWord,normalize_case_VI A U V hA hA9,
    List.replicate_succ (n := V) (a := 0),List.replicate_succ (n := U) (a := A)]
  have hf := pair_seven_blocks [A-1] (List.replicate U A) [0] (List.replicate V 0)
    [A] (List.replicate U A) [1] (by simp) (by simp) (by simp)
  simp only [List.append_assoc,List.singleton_append] at hf ⊢
  rw [hf]
  simp only [List.reverse_replicate,List.reverse_cons,List.reverse_nil,List.nil_append,
    zipAdd_replicate,zipAdd,pair]
  have h1 : A-1+1=A := by omega
  have h2 : 1+(A-1)=A := by omega
  have h3 : A+A=2*A := by omega
  simp [highFold,h1,h2,h3,List.append_assoc]

theorem fold_case_VII (A B U V : Nat) (hA : 1 ≤ A) (hA9 : A ≤ 9)
    (hB : 1 ≤ B) (hB9 : B ≤ 9) :
    stepWord (three (A+9) (B+9) (U+1) (V+1)) = highFold A B U V := by
  rw [stepWord,normalize_case_VII A B U V hA hA9 hB hB9,
    List.replicate_succ (n := V) (a := B),List.replicate_succ (n := U) (a := A)]
  have hf := pair_seven_blocks [A-1] (List.replicate U A) [B] (List.replicate V B)
    [A] (List.replicate U A) [1] (by simp) (by simp) (by simp)
  simp only [List.append_assoc,List.singleton_append] at hf ⊢
  rw [hf]
  simp only [List.reverse_replicate,List.reverse_cons,List.reverse_nil,List.nil_append,
    zipAdd_replicate,zipAdd,pair]
  have h1 : A-1+1=A := by omega
  have h2 : 1+(A-1)=A := by omega
  have h3 : A+A=2*A := by omega
  have h4 : B+B=2*B := by omega
  simp [highFold,h1,h2,h3,h4,Nat.add_comm,List.append_assoc]

theorem fold_one_high (A L : Nat) (hA : 1 ≤ A) (hA9 : A ≤ 9) :
    stepWord (List.replicate (L+1) (A+9)) = three A (2*A) 1 L := by
  rw [stepWord,normalize_one_high A L hA hA9]
  have hf := pair_seven_blocks [A-1] [] [] (List.replicate L A) [] [] [1]
    (by simp) (by simp) (by simp)
  simp only [List.append_nil,List.nil_append] at hf
  rw [hf]
  simp only [List.reverse_replicate,List.reverse_cons,List.reverse_nil,List.nil_append,
    zipAdd_replicate,zipAdd,pair]
  have h1 : A-1+1=A := by omega
  have h2 : 1+(A-1)=A := by omega
  have h3 : A+A=2*A := by omega
  simp [three,h1,h2,h3,List.append_assoc]

end PaperThreeRun
