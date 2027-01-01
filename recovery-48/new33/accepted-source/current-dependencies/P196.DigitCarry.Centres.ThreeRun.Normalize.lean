import P196.Bands.SaturatedEightCycle.TemplateStep

/-! REPORT_207: the seven carry cases, using the existing exact full-word
decimal normalization, with zero-length displayed tails retained. -/

namespace PaperThreeRun

open Agent109

def three (a b u v : Nat) : List Nat :=
  List.replicate u a ++ List.replicate v b ++ List.replicate u a

theorem three_length (a b u v : Nat) : (three a b u v).length = 2*u+v := by
  simp [three]
  omega

theorem three_reverse (a b u v : Nat) : (three a b u v).reverse = three a b u v := by
  simp [three,List.reverse_append,List.append_assoc]

theorem norm_low (a m : Nat) (ha : a ≤ 9) :
    norm (List.replicate m a) 0 = (List.replicate m a,0) := by
  have ht := norm_band_tail a m (by omega)
  have hk : kOf a = 0 := by simp [kOf]; omega
  simpa only [hk,tOf,Nat.mul_zero,Nat.sub_zero] using ht

theorem norm_low_reset (a m : Nat) (ha : a ≤ 8) :
    norm (List.replicate (m+1) a) 1 = ((a+1)::List.replicate m a,0) := by
  have ht := norm_band a m 1 (by omega) (by omega) (by omega)
  have hk : kOf a = 0 := by simp [kOf]; omega
  simpa only [hk,tOf,Nat.mul_zero,Nat.sub_zero] using ht

theorem norm_high (A m e : Nat) (hA : 1 ≤ A) (hA9 : A ≤ 9) (he : e ≤ 1) :
    norm (List.replicate (m+1) (A+9)) e =
      ((A+e-1)::List.replicate m A,1) := by
  have ht := norm_band (A+9) m e (by omega) (by omega) he
  have hk : kOf (A+9) = 1 := by simp [kOf]; omega
  have hv : tOf (A+9) = A := by simp [tOf,hk]
  have hd : A+9+e-10*1=A+e-1 := by omega
  simpa only [hk,hv,hd] using ht

theorem norm_nine (m e : Nat) (he : e ≤ 1) :
    norm (List.replicate m 9) e = (List.replicate m ((9+e)%10),e) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hc : (9+e)/10=e := by omega
    simp only [List.replicate_succ,norm,hc,ih]

/-- Cases I and III have no carry and preserve the symmetric digit word. -/
theorem norm_three_low (a b u v : Nat) (ha : a ≤ 9) (hb : b ≤ 9) :
    norm (three a b u v) 0 = (three a b u v,0) := by
  simp only [three,norm_append,norm_low a u ha,norm_low b v hb]

theorem normalize_three_low (a b u v : Nat) (ha : a ≤ 9) (hb : b ≤ 9) :
    normalize (three a b u v) 0 = three a b u v := by
  rw [normalize_eq_norm,norm_three_low a b u v ha hb]
  simp [carryWord]

/-- Case II. U and V are the actual outer and central lengths minus one. -/
theorem norm_case_II (a B U V : Nat) (ha : a ≤ 8) (hB : B ≤ 8) :
    norm (three a (B+10) (U+1) (V+1)) 0 =
      (List.replicate (U+1) a ++ [B] ++ List.replicate V (B+1) ++
        [a+1] ++ List.replicate U a,0) := by
  have hh := norm_high (B+1) V 0 (by omega) (by omega) (by omega)
  have hb : B+1+9=B+10 := by omega
  rw [hb] at hh
  simp only [Nat.add_zero,Nat.add_sub_cancel] at hh
  simp only [three,norm_append,norm_low a (U+1) (by omega),hh,norm_low_reset a U ha]
  simp [List.append_assoc]

theorem normalize_case_II (a B U V : Nat) (ha : a ≤ 8) (hB : B ≤ 8) :
    normalize (three a (B+10) (U+1) (V+1)) 0 =
      List.replicate (U+1) a ++ [B] ++ List.replicate V (B+1) ++
        [a+1] ++ List.replicate U a := by
  rw [normalize_eq_norm,norm_case_II a B U V ha hB]
  simp [carryWord]

/-- Case IV. The last neutral run retains the high central carry. -/
theorem norm_case_IV (B U V : Nat) (hB : 1 ≤ B) (hB9 : B ≤ 9) :
    norm (three 9 (B+9) (U+1) (V+1)) 0 =
      (List.replicate (U+1) 9 ++ [B-1] ++ List.replicate V B ++
        List.replicate (U+1) 0,1) := by
  simp only [three,norm_append,norm_low 9 (U+1) (by omega),
    norm_high B V 0 hB hB9 (by omega),norm_nine (U+1) 1 (by omega)]
  simp [List.append_assoc]

theorem normalize_case_IV (B U V : Nat) (hB : 1 ≤ B) (hB9 : B ≤ 9) :
    normalize (three 9 (B+9) (U+1) (V+1)) 0 =
      List.replicate (U+1) 9 ++ [B-1] ++ List.replicate V B ++
        List.replicate (U+1) 0 ++ [1] := by
  rw [normalize_eq_norm,norm_case_IV B U V hB hB9]
  simp [carryWord]

/-- Case V. The low center resets the first carry and the last outer
run restarts it; both interface digits are kept. -/
theorem norm_case_V (A B U V : Nat) (hA : 1 ≤ A) (hA9 : A ≤ 9) (hB : B ≤ 8) :
    norm (three (A+9) B (U+1) (V+1)) 0 =
      ([A-1] ++ List.replicate U A ++ [B+1] ++ List.replicate V B ++
        [A-1] ++ List.replicate U A,1) := by
  simp only [three,norm_append,norm_high A U 0 hA hA9 (by omega),
    norm_low_reset B V hB]
  simp [List.append_assoc]

theorem normalize_case_V (A B U V : Nat) (hA : 1 ≤ A) (hA9 : A ≤ 9) (hB : B ≤ 8) :
    normalize (three (A+9) B (U+1) (V+1)) 0 =
      [A-1] ++ List.replicate U A ++ [B+1] ++ List.replicate V B ++
        [A-1] ++ List.replicate U A ++ [1] := by
  rw [normalize_eq_norm,norm_case_V A B U V hA hA9 hB]
  simp [carryWord]

/-- Case VI. The neutral center propagates carry one. -/
theorem norm_case_VI (A U V : Nat) (hA : 1 ≤ A) (hA9 : A ≤ 9) :
    norm (three (A+9) 9 (U+1) (V+1)) 0 =
      ([A-1] ++ List.replicate U A ++ List.replicate (V+1) 0 ++
        List.replicate (U+1) A,1) := by
  simp only [three,norm_append,norm_high A U 0 hA hA9 (by omega),
    norm_nine (V+1) 1 (by omega),norm_high A U 1 hA hA9 (by omega)]
  simp [List.append_assoc,List.replicate_succ]

theorem normalize_case_VI (A U V : Nat) (hA : 1 ≤ A) (hA9 : A ≤ 9) :
    normalize (three (A+9) 9 (U+1) (V+1)) 0 =
      [A-1] ++ List.replicate U A ++ List.replicate (V+1) 0 ++
        List.replicate (U+1) A ++ [1] := by
  rw [normalize_eq_norm,norm_case_VI A U V hA hA9]
  simp [carryWord]

/-- Case VII. Every column after the first carries one. -/
theorem norm_case_VII (A B U V : Nat) (hA : 1 ≤ A) (hA9 : A ≤ 9)
    (hB : 1 ≤ B) (hB9 : B ≤ 9) :
    norm (three (A+9) (B+9) (U+1) (V+1)) 0 =
      ([A-1] ++ List.replicate U A ++ List.replicate (V+1) B ++
        List.replicate (U+1) A,1) := by
  simp only [three,norm_append,norm_high A U 0 hA hA9 (by omega),
    norm_high B V 1 hB hB9 (by omega),norm_high A U 1 hA hA9 (by omega)]
  simp [List.append_assoc,List.replicate_succ]

theorem normalize_case_VII (A B U V : Nat) (hA : 1 ≤ A) (hA9 : A ≤ 9)
    (hB : 1 ≤ B) (hB9 : B ≤ 9) :
    normalize (three (A+9) (B+9) (U+1) (V+1)) 0 =
      [A-1] ++ List.replicate U A ++ List.replicate (V+1) B ++
        List.replicate (U+1) A ++ [1] := by
  rw [normalize_eq_norm,norm_case_VII A B U V hA hA9 hB hB9]
  simp [carryWord]

theorem normalize_one_high (A L : Nat) (hA : 1 ≤ A) (hA9 : A ≤ 9) :
    normalize (List.replicate (L+1) (A+9)) 0 =
      [A-1] ++ List.replicate L A ++ [1] := by
  rw [normalize_eq_norm,norm_high A L 0 hA hA9 (by omega)]
  simp [carryWord]

end PaperThreeRun
