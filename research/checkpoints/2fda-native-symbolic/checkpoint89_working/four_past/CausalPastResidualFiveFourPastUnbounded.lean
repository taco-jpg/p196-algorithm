import P196.Agent101ProtectedFamily.Agent101NormalizationValue
import P196.Drafts.Agent103ResidualFiveFibers.ResidualFiveResidues
import P196.Agent105NumericDecoder.Agent105DecoderTarget9df76b

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-!
A symbolic four-past family at unbounded width with actual width clock0010
and the five196 residues modulo99. Depth stays four. No actual196 entry,
arbitrary-depth, or global exclusion claim. Source-only; no inverse query.
-/

namespace P196.CausalPastResidualFiveFourPastUnbounded
open Agent101 DecimalDigits Lychrel196 FoldedDecimal
open Agent103.ResidualFiveResidues

private def copies (B : List Nat) : Nat → List Nat
  | 0 => []
  | t + 1 => B ++ copies B t

private theorem copies_length (B : List Nat) (t : Nat) :
    (copies B t).length = B.length * t := by
  induction t with
  | zero => simp [copies]
  | succ t ih =>
      simp only [copies, List.length_append, ih, Nat.mul_succ]
      omega

private theorem copies_add (B : List Nat) (s t : Nat) :
    copies B (s + t) = copies B s ++ copies B t := by
  induction s with
  | zero => simp [copies]
  | succ s ih =>
      simp only [Nat.succ_add, copies, ih, List.append_assoc]

private theorem copies_right (B : List Nat) (t : Nat) :
    copies B (t + 1) = copies B t ++ B := by
  simpa only [copies, List.append_nil] using copies_add B t 1

private theorem copies_reverse (B : List Nat) (t : Nat) :
    (copies B t).reverse = copies B.reverse t := by
  induction t with
  | zero => simp [copies]
  | succ t ih =>
      rw [copies, List.reverse_append, ih, ← copies_right]

private theorem zip_comm (xs ys : List Nat) :
    List.zipWith Nat.add xs ys = List.zipWith Nat.add ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
      cases ys with
      | nil => rfl
      | cons y ys =>
          change (x + y) :: List.zipWith Nat.add xs ys =
            (y + x) :: List.zipWith Nat.add ys xs
          rw [ih ys]
          exact congrArg (fun n : Nat => n :: List.zipWith Nat.add ys xs)
            (Nat.add_comm x y)

private theorem zip_copies (A B : List Nat) (hlen : A.length = B.length)
    (t : Nat) :
    List.zipWith Nat.add (copies A t) (copies B t) =
      copies (List.zipWith Nat.add A B) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [copies]
      rw [List.zipWith_append hlen, ih]

private theorem pair_copies (B : List Nat) (t : Nat) :
    digitPairSums (copies B t) = copies (digitPairSums B) t := by
  unfold digitPairSums
  rw [copies_reverse, zip_copies B B.reverse (by simp)]

private theorem pair_middle (A B : List Nat) (c : Nat)
    (hlen : A.length = B.length) :
    digitPairSums (A ++ [c] ++ B.reverse) =
      List.zipWith Nat.add A B ++ [2*c] ++
        (List.zipWith Nat.add A B).reverse := by
  have hr : (A ++ [c] ++ B.reverse).reverse = B ++ [c] ++ A.reverse := by
    simp [List.reverse_append, List.append_assoc]
  unfold digitPairSums
  rw [hr]
  simp only [List.append_assoc]
  rw [List.zipWith_append hlen]
  simp only [List.cons_append, List.nil_append, List.zipWith_cons_cons]
  rw [zip_comm B.reverse A.reverse, ← List.reverse_zipWith hlen]
  simp only [Nat.two_mul] <;> rfl

private theorem copies_rotate (a : Nat) (T : List Nat) (t : Nat) :
    copies (a :: T) t ++ [a] = a :: copies (T ++ [a]) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [copies, List.append_assoc, List.cons_append, ih,
        List.nil_append]

private theorem copies_replicate (d n t : Nat) :
    copies (List.replicate n d) t = List.replicate (n*t) d := by
  induction t with
  | zero => simp [copies]
  | succ t ih =>
      rw [copies, ih, List.replicate_append_replicate]
      congr 1
      simp only [Nat.mul_succ]
      omega

private theorem bounded_append (A B : List Nat)
    (hA : digitsBounded A) (hB : digitsBounded B) :
    digitsBounded (A ++ B) := by
  intro d hd
  exact (List.mem_append.mp hd).elim (hA d) (hB d)

private theorem copies_bounded (B : List Nat) (hB : digitsBounded B)
    (t : Nat) : digitsBounded (copies B t) := by
  induction t with
  | zero =>
      intro d hd
      simp only [copies, List.not_mem_nil] at hd
  | succ t ih => exact bounded_append B (copies B t) hB ih

private theorem normalize_copies (Q D : List Nat) (e : Nat)
    (hblock : ∀ tail, Agent8.normalize (Q ++ tail) e =
      D ++ Agent8.normalize tail e)
    (t : Nat) (tail : List Nat) :
    Agent8.normalize (copies Q t ++ tail) e =
      copies D t ++ Agent8.normalize tail e := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [copies, List.append_assoc]
      rw [hblock, ih]

private theorem normalize_nines (n : Nat) (tail : List Nat) :
    Agent8.normalize (List.replicate n 9 ++ tail) 1 =
      List.replicate n 0 ++ Agent8.normalize tail 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simpa only [List.replicate_succ, List.cons_append,
        Agent8.normalize] using congrArg (List.cons 0) ih

private theorem double_wrap (a b c d : Nat) (xs : List Nat) :
    wrapDigits a d (wrapDigits b c xs) = [a,b] ++ xs ++ [c,d] := by
  simp only [wrapDigits, List.cons_append, List.nil_append, List.append_assoc]


private theorem copies_double (A : List Nat) (k : Nat) :
    copies (A ++ A) k = copies A (2*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [copies, ih, show 2*(k+1)=2+2*k by omega, copies_add] <;> rfl

private theorem copies_sandwich (A B : List Nat) (k : Nat) :
    copies (A ++ B) (k+1) = A ++ copies (B ++ A) k ++ B := by
  induction k with
  | zero => simp [copies]
  | succ k ih =>
      rw [copies, ih]
      simp only [copies, List.append_assoc]

private theorem bounded_reverse (A : List Nat) (h : digitsBounded A) :
    digitsBounded A.reverse := by
  intro d hd
  exact h d (List.mem_reverse.mp hd)

private theorem halves_canonical (A B : List Nat) (c : Nat)
    (hA : digitsBounded A) (hB : digitsBounded B) (hc : c ≤ 9)
    (hb : 0 < B.headD 0) :
    canonicalDigits (A ++ [c] ++ B.reverse) := by
  refine ⟨bounded_append _ _ (bounded_append A [c] hA (by
    intro d hd
    have he : d=c := List.mem_singleton.mp hd
    simpa only [he] using hc)) (bounded_reverse B hB), ?_⟩
  cases B with
  | nil => simp at hb
  | cons b bs =>
      have hpos : 0 < b := hb
      have he : A ++ [c] ++ (b :: bs).reverse =
          (A ++ [c] ++ bs.reverse) ++ [b] := by
        simp only [List.reverse_cons, List.append_assoc]
      rw [he, List.getLastD_concat]
      exact hpos

private theorem bounded_four (X Y Z W : List Nat) (k : Nat)
    (hX : digitsBounded X) (hY : digitsBounded Y)
    (hZ : digitsBounded Z) (hW : digitsBounded W) :
    digitsBounded (X ++ Y ++ copies Z k ++ W) :=
  bounded_append _ _ (bounded_append _ _
    (bounded_append X Y hX hY) (copies_bounded Z hZ k)) hW

private def P : List Nat := [2,13,11,14]
private def A : List Nat := [5,9,12,3,2,4]
private def B : List Nat := [16,4,2,3,12,4]
private def C : List Nat := [6,4,12,3,2,4]
private def K : List Nat := [12,9,4,7,4,9]
private def T : List Nat := [4,9,12,9,4,7]
private def E : List Nat := [4,9,2,0,5,7]
private def R : List Nat := [9,9,4,9,9,14]
private def F : List Nat := [4,9,14,14,9,4]
private def J : List Nat := [0,0,5,9,9,4]
private def D : List Nat := [4,9,4,5,0,5]
private def L0 : List Nat := [0,9,9,9]
private def R0 : List Nat := [2,4,2,5]
private def LA : List Nat := [5,9,9,3,2,4]
private def RA : List Nat := [0,0,3,0,0,0]
private def LB : List Nat := [9,4,2,3,9,4]
private def RB : List Nat := [7,0,0,0,3,0]
private def LC : List Nat := [6,4,9,3,2,4]
private def RC : List Nat := [0,0,3,0,0,0]
private def U0 : List Nat := [2,3,2,5]
private def V0 : List Nat := [3,4,2,4]
private def UA : List Nat := [6,9,2,4,2,4]
private def VA : List Nat := [6,0,2,3,2,5]
private def UB : List Nat := [6,5,2,3,2,5]
private def VB : List Nat := [6,4,2,4,2,4]
private def UC : List Nat := [6,4,2,4,2,4]
private def VC : List Nat := [6,5,2,3,2,5]

private def halfWord (k : Nat) : List Nat :=
  P ++ A ++ copies (B ++ C) k ++ B
private def leftDigits (k : Nat) : List Nat :=
  L0 ++ LA ++ copies (LB ++ LC) k ++ LB
private def rightDigits (k : Nat) : List Nat :=
  R0 ++ RA ++ copies (RB ++ RC) k ++ RB
private def firstLeft (k : Nat) : List Nat :=
  U0 ++ UA ++ copies (UB ++ UC) k ++ UB
private def firstRight (k : Nat) : List Nat :=
  V0 ++ VA ++ copies (VB ++ VC) k ++ VB
private def sourceDigits (k : Nat) : List Nat :=
  leftDigits k ++ [3] ++ (rightDigits k).reverse
private def firstDigits (k : Nat) : List Nat :=
  firstLeft k ++ [6] ++ (firstRight k).reverse
private def secondDigits (t : Nat) : List Nat :=
  wrapDigits 5 5 ([7] ++ copies E t)
private def thirdDigits (t : Nat) : List Nat :=
  wrapDigits 0 1 (wrapDigits 5 1 (copies J t))
private def fourthDigits (t : Nat) : List Nat :=
  wrapDigits 1 1 (wrapDigits 6 6 (copies D t))

private theorem source_canonical (k : Nat) : canonicalDigits (sourceDigits k) := by
  apply halves_canonical
  · exact bounded_four L0 LA (LB ++ LC) LB k
      (by simp [digitsBounded, L0]) (by simp [digitsBounded, LA])
      (by simp [digitsBounded, LB, LC]) (by simp [digitsBounded, LB])
  · exact bounded_four R0 RA (RB ++ RC) RB k
      (by simp [digitsBounded, R0]) (by simp [digitsBounded, RA])
      (by simp [digitsBounded, RB, RC]) (by simp [digitsBounded, RB])
  · decide
  · change 0 < 2
    decide

private theorem source_length (k : Nat) :
    (sourceDigits k).length = 24*k+33 := by
  simp only [sourceDigits, leftDigits, rightDigits, List.length_append,
    List.length_reverse, copies_length, L0, LA, LB, LC,
    R0, RA, RB, RC, List.length_cons, List.length_nil]
  omega

private theorem first_canonical (k : Nat) : canonicalDigits (firstDigits k) := by
  apply halves_canonical
  · exact bounded_four U0 UA (UB ++ UC) UB k
      (by simp [digitsBounded, U0]) (by simp [digitsBounded, UA])
      (by simp [digitsBounded, UB, UC]) (by simp [digitsBounded, UB])
  · exact bounded_four V0 VA (VB ++ VC) VB k
      (by simp [digitsBounded, V0]) (by simp [digitsBounded, VA])
      (by simp [digitsBounded, VB, VC]) (by simp [digitsBounded, VB])
  · decide
  · change 0 < 3
    decide

private theorem first_length (k : Nat) :
    (firstDigits k).length = 24*k+33 := by
  simp only [firstDigits, firstLeft, firstRight, List.length_append,
    List.length_reverse, copies_length, U0, UA, UB, UC,
    V0, VA, VB, VC, List.length_cons, List.length_nil]
  omega

private theorem second_canonical (t : Nat) : canonicalDigits (secondDigits t) := by
  apply (canonicalDigits_wrapDigits _ _ _).mpr
  refine ⟨by decide, ?_, by decide, by decide⟩
  exact bounded_append [7] _ (by simp [digitsBounded])
    (copies_bounded E (by simp [digitsBounded, E]) t)

private theorem second_length (t : Nat) :
    (secondDigits t).length = 6*t+3 := by
  simp only [secondDigits, length_wrapDigits, List.length_append,
    copies_length, E, List.length_cons, List.length_nil]
  omega

private theorem third_canonical (t : Nat) : canonicalDigits (thirdDigits t) := by
  apply (canonicalDigits_wrapDigits _ _ _).mpr
  refine ⟨by decide, ?_, by decide, by decide⟩
  exact (digitsBounded_wrapDigits _ _ _).mpr
    ⟨by decide, copies_bounded J (by simp [digitsBounded, J]) t, by decide⟩

private theorem third_length (t : Nat) :
    (thirdDigits t).length = 6*t+4 := by
  simp only [thirdDigits, length_wrapDigits, copies_length, J,
    List.length_cons, List.length_nil]
  omega

private theorem fourth_canonical (t : Nat) : canonicalDigits (fourthDigits t) := by
  apply (canonicalDigits_wrapDigits _ _ _).mpr
  refine ⟨by decide, ?_, by decide, by decide⟩
  exact (digitsBounded_wrapDigits _ _ _).mpr
    ⟨by decide, copies_bounded D (by simp [digitsBounded, D]) t, by decide⟩

private theorem fourth_length (t : Nat) :
    (fourthDigits t).length = 6*t+4 := by
  simp only [fourthDigits, length_wrapDigits, copies_length, D,
    List.length_cons, List.length_nil]
  omega

private theorem source_pair_word (k : Nat) :
    digitPairSums (sourceDigits k) =
      halfWord k ++ [6] ++ (halfWord k).reverse := by
  have hlen : (leftDigits k).length = (rightDigits k).length := by
    simp only [leftDigits, rightDigits, List.length_append, copies_length,
      L0, LA, LB, LC, R0, RA, RB, RC, List.length_cons, List.length_nil]
  have hz : List.zipWith Nat.add (leftDigits k) (rightDigits k) =
      halfWord k := by
    simp only [leftDigits, rightDigits, List.append_assoc]
    rw [List.zipWith_append (by decide : L0.length=R0.length),
      List.zipWith_append (by decide : LA.length=RA.length),
      List.zipWith_append (by
        simp only [copies_length, List.length_append, LB, LC, RB, RC,
          List.length_cons, List.length_nil]),
      zip_copies (LB ++ LC) (RB ++ RC) (by decide)]
    simp only [halfWord, List.append_assoc] <;> rfl
  rw [sourceDigits, pair_middle _ _ 3 hlen, hz] <;> rfl

private theorem normalize_source (k : Nat) :
    Agent8.normalize (digitPairSums (sourceDigits k)) 0 = firstDigits k := by
  rw [source_pair_word]
  simp only [halfWord, List.reverse_append, copies_reverse, List.append_assoc]
  change U0 ++ UA ++ Agent8.normalize
    (copies (B ++ C) k ++ B ++ [6] ++ B.reverse ++
      copies (C.reverse ++ B.reverse) k ++ A.reverse ++ P.reverse) 0 = _
  rw [normalize_copies (B ++ C) (UB ++ UC) 0 (by intro tail; rfl)]
  change U0 ++ UA ++ (copies (UB ++ UC) k ++
    (UB ++ [6] ++ VB.reverse ++
      Agent8.normalize (copies (C.reverse ++ B.reverse) k ++
        A.reverse ++ P.reverse) 1)) = _
  rw [normalize_copies (C.reverse ++ B.reverse) (VC.reverse ++ VB.reverse) 1
    (by intro tail; rfl)]
  simp only [firstDigits, firstLeft, firstRight, List.reverse_append,
    copies_reverse, List.append_assoc] <;> rfl

private theorem first_half_zip (k : Nat) :
    List.zipWith Nat.add (firstLeft k) (firstRight k) =
      [5,7,4,9] ++ copies K (2*k+2) := by
  simp only [firstLeft, firstRight, List.append_assoc]
  rw [List.zipWith_append (by decide : U0.length=V0.length),
    List.zipWith_append (by decide : UA.length=VA.length),
    List.zipWith_append (by
      simp only [copies_length, List.length_append, UB, UC, VB, VC,
        List.length_cons, List.length_nil]),
    zip_copies (UB ++ UC) (VB ++ VC) (by decide)]
  change [5,7,4,9] ++ K ++ copies (K ++ K) k ++ K =
    [5,7,4,9] ++ copies K (2*k+2)
  rw [copies_double]
  have he : K ++ copies K (2*k) ++ K = copies K (2*k+2) := by
    rw [List.append_assoc, ← copies_right] <;> rfl
  simpa only [List.append_assoc] using congrArg (List.append [5,7,4,9]) he

private theorem K_middle (n : Nat) :
    copies K n ++ [12] ++ (copies K n).reverse =
      [12] ++ copies K.reverse (2*n) := by
  rw [copies_reverse]
  change (copies (12 :: [9,4,7,4,9]) n ++ [12]) ++
    copies K.reverse n = _
  rw [copies_rotate]
  change [12] ++ (copies K.reverse n ++ copies K.reverse n) = _
  rw [← copies_add, show n+n=2*n by omega]

private theorem first_profile_form (n : Nat) :
    ([5,7,4,9] ++ copies K n) ++ [12] ++
      ([5,7,4,9] ++ copies K n).reverse =
      [5,7] ++ copies T (2*n+1) ++ [5] := by
  rw [List.reverse_append]
  have hm := congrArg
    (fun xs : List Nat => [5,7,4,9] ++ xs ++ [9,4,7,5]) (K_middle n)
  have ht : copies T (2*n+1) =
      [4,9,12] ++ copies K.reverse (2*n) ++ [9,4,7] :=
    copies_sandwich [4,9,12] [9,4,7] (2*n)
  rw [ht]
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using hm

private theorem first_pair_word (k : Nat) :
    digitPairSums (firstDigits k) =
      [5,7] ++ copies T (4*k+5) ++ [5] := by
  have hlen : (firstLeft k).length = (firstRight k).length := by
    simp only [firstLeft, firstRight, List.length_append, copies_length,
      U0, UA, UB, UC, V0, VA, VB, VC, List.length_cons, List.length_nil]
  rw [firstDigits, pair_middle _ _ 6 hlen, first_half_zip]
  change ([5,7,4,9] ++ copies K (2*k+2)) ++ [12] ++
    ([5,7,4,9] ++ copies K (2*k+2)).reverse = _
  rw [first_profile_form, show 2*(2*k+2)+1=4*k+5 by omega]

private theorem normalize_first (k : Nat) :
    Agent8.normalize (digitPairSums (firstDigits k)) 0 =
      secondDigits (4*k+5) := by
  rw [first_pair_word]
  change 5 :: 7 :: Agent8.normalize (copies T (4*k+5) ++ [5]) 0 = _
  rw [normalize_copies T E 0 (by intro tail; rfl)]
  simp only [secondDigits, wrapDigits, List.cons_append,
    List.nil_append, List.append_assoc, Agent8.normalize] <;> rfl

private theorem second_pair_word (t : Nat) :
    digitPairSums (secondDigits t) =
      [10,14] ++ copies R t ++ [10] := by
  have hrot : [7] ++ copies E t =
      copies [7,4,9,2,0,5] t ++ [7] := by
    simpa only [E, List.cons_append, List.nil_append] using
      (copies_rotate 7 [4,9,2,0,5] t).symm
  have hinner : digitPairSums ([7] ++ copies E t) =
      [14] ++ copies R t := by
    unfold digitPairSums
    rw [List.reverse_append, copies_reverse, hrot]
    change List.zipWith Nat.add
      (copies [7,4,9,2,0,5] t ++ [7])
      (copies [7,5,0,2,9,4] t ++ [7]) = _
    rw [List.zipWith_append (by simp only [copies_length,
      List.length_cons, List.length_nil]),
      zip_copies [7,4,9,2,0,5] [7,5,0,2,9,4] (by decide)]
    change copies (14 :: [9,9,4,9,9]) t ++ [14] = _
    simpa only [R, List.cons_append, List.nil_append] using
      copies_rotate 14 [9,9,4,9,9] t
  rw [secondDigits, digitPairSums_wrapDigits, hinner] <;> rfl

private theorem normalize_second (t : Nat) :
    Agent8.normalize (digitPairSums (secondDigits t)) 0 =
      thirdDigits t := by
  rw [second_pair_word]
  change 0 :: 5 :: Agent8.normalize (copies R t ++ [10]) 1 = _
  rw [normalize_copies R J 1 (by intro tail; rfl)]
  simp only [thirdDigits, double_wrap, Agent8.normalize,
    List.cons_append, List.nil_append, List.append_assoc] <;> rfl

private theorem third_pair_word (t : Nat) :
    digitPairSums (thirdDigits t) =
      [1,6] ++ copies F t ++ [6,1] := by
  rw [thirdDigits, digitPairSums_wrapDigits, digitPairSums_wrapDigits,
    pair_copies]
  change wrapDigits 1 1 (wrapDigits 6 6 (copies F t)) = _
  exact double_wrap _ _ _ _ _

private theorem normalize_third (t : Nat) :
    Agent8.normalize (digitPairSums (thirdDigits t)) 0 =
      fourthDigits t := by
  rw [third_pair_word]
  change 1 :: 6 :: Agent8.normalize (copies F t ++ [6,1]) 0 = _
  rw [normalize_copies F D 0 (by intro tail; rfl)]
  simp only [fourthDigits, double_wrap, Agent8.normalize,
    List.cons_append, List.nil_append, List.append_assoc] <;> rfl

private theorem fourth_pair_word (t : Nat) :
    digitPairSums (fourthDigits t) =
      [2,12] ++ List.replicate (6*t) 9 ++ [12,2] := by
  rw [fourthDigits, digitPairSums_wrapDigits, digitPairSums_wrapDigits,
    pair_copies]
  change wrapDigits 2 2
    (wrapDigits 12 12 (copies (List.replicate 6 9) t)) = _
  rw [copies_replicate]
  exact double_wrap _ _ _ _ _

private theorem source_step (k : Nat) :
    step (natValue (sourceDigits k)) = natValue (firstDigits k) := by
  rw [step_eq_normalized_pair_value _ (source_canonical k), normalize_source]

private theorem first_step (k : Nat) :
    step (natValue (firstDigits k)) =
      natValue (secondDigits (4*k+5)) := by
  rw [step_eq_normalized_pair_value _ (first_canonical k), normalize_first]

private theorem second_step (t : Nat) :
    step (natValue (secondDigits t)) = natValue (thirdDigits t) := by
  rw [step_eq_normalized_pair_value _ (second_canonical t), normalize_second]

private theorem third_step (t : Nat) :
    step (natValue (thirdDigits t)) = natValue (fourthDigits t) := by
  rw [step_eq_normalized_pair_value _ (third_canonical t), normalize_third]

private theorem fourth_residual (t : Nat) :
    natValue (fourthDigits t) ∈ Agent103.ResidualFiveFibers.fiber (3*t) := by
  change natValue (fourthDigits t) ∈
    numericFiber (Agent103.ResidualFiveFibers.half (3*t)) none
  apply (mem_numericFiber_digits _ _ _).mpr
  refine ⟨fourthDigits t, fourth_canonical t, ?_, rfl⟩
  rw [fourth_pair_word, Agent103.ResidualFiveFibers.profile_shape,
    show 2*(3*t)=6*t by omega] <;> rfl

private theorem pow_two_mod99 (k : Nat) : 10^(2*k) % 99 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [show 2*(k+1)=2*k+2 by omega, Nat.pow_add, Nat.mul_mod, ih] <;> rfl

private theorem append_value_mod99 (X Y : List Nat)
    (hp : 10^X.length % 99 = 1) :
    natValue (X ++ Y) % 99 = (natValue X + natValue Y) % 99 := by
  rw [natValue_append, Nat.add_mod, Nat.mul_mod, hp, Nat.one_mul,
    ← Nat.add_mod]

private theorem copies_tail_mod99 (B tail : List Nat) (c a k : Nat)
    (hp : 10^B.length % 99 = 1)
    (hc : natValue B % 99 = c) (ha : natValue tail % 99 = a) :
    natValue (copies B k ++ tail) % 99 = (c*k+a) % 99 := by
  induction k with
  | zero =>
      change natValue tail % 99 = a % 99
      rw [← ha, Nat.mod_mod]
  | succ k ih =>
      rw [copies, List.append_assoc, append_value_mod99 _ _ hp,
        Nat.add_mod, hc, ih, Nat.mul_succ]
      omega

private theorem left_mod99 (k : Nat) :
    natValue (leftDigits k) % 99 = (59*k) % 99 := by
  have hp : natValue (L0 ++ LA) % 99 = 68 := by decide
  have ht := copies_tail_mod99 (LB ++ LC) LB 59 31 k
    (by decide) (by decide) (by decide)
  rw [leftDigits, List.append_assoc, append_value_mod99 _ _ (by decide)]
  omega

private theorem reverse_right_mod99 (k : Nat) :
    natValue (rightDigits k).reverse % 99 = (80+31*k) % 99 := by
  have he : (rightDigits k).reverse =
      RB.reverse ++ (copies (RC.reverse ++ RB.reverse) k ++
        (RA.reverse ++ R0.reverse)) := by
    simp only [rightDigits, List.reverse_append, copies_reverse,
      List.append_assoc]
  have hp : natValue RB.reverse % 99 = 1 := by decide
  have ht := copies_tail_mod99 (RC.reverse ++ RB.reverse)
    (RA.reverse ++ R0.reverse) 31 79 k (by decide) (by decide) (by decide)
  rw [he, append_value_mod99 _ _ (by decide)]
  omega

private theorem first_left_mod99 (k : Nat) :
    natValue (firstLeft k) % 99 = (8+72*k) % 99 := by
  have hp : natValue (U0 ++ UA) % 99 = 66 := by decide
  have ht := copies_tail_mod99 (UB ++ UC) UB 72 41 k
    (by decide) (by decide) (by decide)
  rw [firstLeft, List.append_assoc, append_value_mod99 _ _ (by decide)]
  omega

private theorem reverse_first_right_mod99 (k : Nat) :
    natValue (firstRight k).reverse % 99 = (80+27*k) % 99 := by
  have he : (firstRight k).reverse =
      VB.reverse ++ (copies (VC.reverse ++ VB.reverse) k ++
        (VA.reverse ++ V0.reverse)) := by
    simp only [firstRight, List.reverse_append, copies_reverse,
      List.append_assoc]
  have hp : natValue VB.reverse % 99 = 13 := by decide
  have ht := copies_tail_mod99 (VC.reverse ++ VB.reverse)
    (VA.reverse ++ V0.reverse) 27 67 k (by decide) (by decide) (by decide)
  rw [he, append_value_mod99 _ _ (by decide)]
  omega

private theorem halves_value_mod99 (X Y : List Nat) (c : Nat)
    (hp : 10^X.length % 99 = 1) :
    natValue (X ++ [c] ++ Y) % 99 =
      (natValue X + c + 10*natValue Y) % 99 := by
  rw [List.append_assoc, natValue_append, List.cons_append,
    List.nil_append, natValue_cons, Nat.add_mod, Nat.mul_mod,
    hp, Nat.one_mul, ← Nat.add_mod]
  omega

private theorem source_mod99 (k : Nat) :
    natValue (sourceDigits k) % 99 = (11+72*k) % 99 := by
  have hl : (leftDigits k).length = 12*k+16 := by
    simp only [leftDigits, List.length_append, copies_length, L0, LA,
      LB, LC, List.length_cons, List.length_nil]
    omega
  have hpow : 10^(leftDigits k).length % 99 = 1 := by
    rw [hl, show 12*k+16=2*(6*k+8) by omega]
    exact pow_two_mod99 _
  rw [sourceDigits, halves_value_mod99 _ _ _ hpow]
  have hL := left_mod99 k
  have hR := reverse_right_mod99 k
  omega

private theorem first_mod99 (k : Nat) :
    natValue (firstDigits k) % 99 = (22+45*k) % 99 := by
  have hl : (firstLeft k).length = 12*k+16 := by
    simp only [firstLeft, List.length_append, copies_length, U0, UA,
      UB, UC, List.length_cons, List.length_nil]
    omega
  have hpow : 10^(firstLeft k).length % 99 = 1 := by
    rw [hl, show 12*k+16=2*(6*k+8) by omega]
    exact pow_two_mod99 _
  rw [firstDigits, halves_value_mod99 _ _ _ hpow]
  have hL := first_left_mod99 k
  have hR := reverse_first_right_mod99 k
  omega

private theorem second_mod99 (t : Nat) :
    natValue (secondDigits t) % 99 = (80+72*t) % 99 := by
  have he : secondDigits t = [5,7] ++ (copies E t ++ [5]) := rfl
  have hp : natValue [5,7] % 99 = 75 := by decide
  have ht := copies_tail_mod99 E [5] 72 5 t
    (by decide) (by decide) (by decide)
  rw [he, append_value_mod99 _ _ (by decide)]
  omega

private theorem third_mod99 (t : Nat) :
    natValue (thirdDigits t) % 99 = (61+45*t) % 99 := by
  have he : thirdDigits t = [0,5] ++ (copies J t ++ [1,1]) := by
    simp only [thirdDigits, double_wrap, List.append_assoc]
  have hp : natValue [0,5] % 99 = 50 := by decide
  have ht := copies_tail_mod99 J [1,1] 45 11 t
    (by decide) (by decide) (by decide)
  rw [he, append_value_mod99 _ _ (by decide)]
  omega

private theorem fourth_mod99 (t : Nat) :
    natValue (fourthDigits t) % 99 = 77 := by
  have he : fourthDigits t = [1,6] ++ (copies D t ++ [6,1]) := by
    simp only [fourthDigits, double_wrap, List.append_assoc]
  have hp : natValue [1,6] % 99 = 61 := by decide
  have ht := copies_tail_mod99 D [6,1] 0 16 t
    (by decide) (by decide) (by decide)
  rw [he, append_value_mod99 _ _ (by decide)]
  omega
private theorem reverse_wrap (a b : Nat) (xs : List Nat) :
    (wrapDigits a b xs).reverse = wrapDigits b a xs.reverse := by
  simp only [wrapDigits, List.reverse_cons, List.reverse_append,
    List.reverse_nil, List.nil_append, List.cons_append, List.append_assoc]

private theorem palindrome_reverse (ds : List Nat) (hd : canonicalDigits ds)
    (hp : Palindrome (natValue ds)) : ds.reverse = ds := by
  have hc := (canonicalDigits_iff ds).mp hd
  have hs := (palindrome_value_iff (digitFn ds) ds.length
    hc.2.1 (Or.inr hc.2.2.1)).mp hp
  apply List.ext_getElem (by simp)
  intro i hi hj
  have hr : digitFn ds.reverse i =
      digitFn ds (ds.length-1-i) := by
    unfold digitFn
    rw [List.getElem?_reverse hj]
  calc
    ds.reverse[i] = digitFn ds.reverse i := (digitFn_getElem _ _ hi).symm
    _ = digitFn ds (ds.length-1-i) := hr
    _ = digitFn ds i := (hs i hj).symm
    _ = ds[i] := digitFn_getElem _ _ hj

private theorem not_palindrome_wrap (a b : Nat) (xs : List Nat)
    (hc : canonicalDigits (wrapDigits a b xs)) (hne : a ≠ b) :
    ¬ Palindrome (natValue (wrapDigits a b xs)) := by
  intro hp
  have hr := palindrome_reverse _ hc hp
  rw [reverse_wrap] at hr
  exact hne (wrapDigits_injective _ _ _ _ _ _ hr).1.symm


private theorem source_not_palindrome (k : Nat) :
    ¬ Palindrome (natValue (sourceDigits k)) := by
  intro hp
  have hr := palindrome_reverse _ (source_canonical k) hp
  have he : (sourceDigits k).reverse =
      rightDigits k ++ [3] ++ (leftDigits k).reverse := by
    simp only [sourceDigits, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.reverse_reverse,
      List.append_assoc]
  rw [he] at hr
  have hh := congrArg (fun xs : List Nat => xs.headD 0) hr
  change 2 = 0 at hh
  omega

private theorem first_not_palindrome (k : Nat) :
    ¬ Palindrome (natValue (firstDigits k)) := by
  intro hp
  have hr := palindrome_reverse _ (first_canonical k) hp
  have he : (firstDigits k).reverse =
      firstRight k ++ [6] ++ (firstLeft k).reverse := by
    simp only [firstDigits, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.reverse_reverse,
      List.append_assoc]
  rw [he] at hr
  have hh := congrArg (fun xs : List Nat => xs.headD 0) hr
  change 3 = 2 at hh
  omega

private theorem second_not_palindrome (t : Nat) (ht : 0 < t) :
    ¬ Palindrome (natValue (secondDigits t)) := by
  intro hp
  have hr := palindrome_reverse _ (second_canonical t) hp
  simp only [secondDigits, reverse_wrap] at hr
  have hi := (wrapDigits_injective _ _ _ _ _ _ hr).2.2
  have hh := congrArg (fun xs : List Nat => (xs.drop 1).headD 0) hi
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  simp only [List.reverse_append, copies_reverse, hj] at hh
  simp [copies, E] at hh

private theorem third_not_palindrome (t : Nat) :
    ¬ Palindrome (natValue (thirdDigits t)) :=
  not_palindrome_wrap _ _ _ (third_canonical t) (by decide)

private theorem fourth_not_palindrome (t : Nat) (ht : 0 < t) :
    ¬ Palindrome (natValue (fourthDigits t)) := by
  intro hp
  have hr := palindrome_reverse _ (fourth_canonical t) hp
  simp only [fourthDigits, reverse_wrap] at hr
  have h1 := (wrapDigits_injective _ _ _ _ _ _ hr).2.2
  have h2 := (wrapDigits_injective _ _ _ _ _ _ h1).2.2
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  simp only [copies_reverse, hj] at h2
  have hh := congrArg (fun xs : List Nat => xs.headD 0) h2
  simp [copies, D] at hh

def witness (u : Nat) : Nat := natValue (sourceDigits (11*u))

/-- Four genuine incoming steps, unbounded width, and the five original
seed residues. This does not assert actual seed-orbit membership. -/
theorem family_profile (u : Nat) :
    0 < witness u ∧
      (∀ j : Fin 3, decimalWidth (orbit (witness u) j.val) (33+264*u)) ∧
      decimalWidth (orbit (witness u) 3) (34+264*u) ∧
      decimalWidth (orbit (witness u) 4) (34+264*u) ∧
      (∀ j : Fin 5, orbit (witness u) j.val % 99 =
        orbit 196 (j.val+3) % 99) ∧
      orbit (witness u) 4 ∈ Agent103.ResidualFiveFibers.fiber (15+132*u) ∧
      (∀ j : Nat, j < 5 → ¬ Palindrome (orbit (witness u) j)) := by
  let k := 11*u
  let t := 4*k+5
  have ht : 0 < t := by dsimp [t]; omega
  have hw : witness u = natValue (sourceDigits k) := rfl
  rw [hw]
  refine ⟨natValue_positive _ (source_canonical k), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have hj : j.val=0 ∨ j.val=1 ∨ j.val=2 := by
      have hlt := j.isLt
      omega
    rcases hj with h0 | h1 | h2
    · rw [h0]
      change decimalWidth (natValue (sourceDigits k)) (33+264*u)
      have hwidth := canonical_decimalWidth _ _ _
        ((canonicalDigits_iff _).mp (source_canonical k))
      have hl : (sourceDigits k).length = 33+264*u := by
        rw [source_length]
        dsimp [k]
        omega
      simpa only [hl] using hwidth
    · rw [h1]
      change decimalWidth (step (natValue (sourceDigits k))) (33+264*u)
      rw [source_step]
      have hwidth := canonical_decimalWidth _ _ _
        ((canonicalDigits_iff _).mp (first_canonical k))
      have hl : (firstDigits k).length = 33+264*u := by
        rw [first_length]
        dsimp [k]
        omega
      simpa only [hl] using hwidth
    · rw [h2]
      change decimalWidth (step (step (natValue (sourceDigits k)))) (33+264*u)
      rw [source_step, first_step]
      have hwidth := canonical_decimalWidth _ _ _
        ((canonicalDigits_iff _).mp (second_canonical t))
      have hl : (secondDigits t).length = 33+264*u := by
        rw [second_length]
        dsimp [t, k]
        omega
      simpa only [hl] using hwidth
  · change decimalWidth
      (step (step (step (natValue (sourceDigits k))))) (34+264*u)
    rw [source_step, first_step, second_step]
    have hwidth := canonical_decimalWidth _ _ _
      ((canonicalDigits_iff _).mp (third_canonical t))
    have hl : (thirdDigits t).length = 34+264*u := by
      rw [third_length]
      dsimp [t, k]
      omega
    simpa only [hl] using hwidth
  · change decimalWidth
      (step (step (step (step (natValue (sourceDigits k)))))) (34+264*u)
    rw [source_step, first_step, second_step, third_step]
    have hwidth := canonical_decimalWidth _ _ _
      ((canonicalDigits_iff _).mp (fourth_canonical t))
    have hl : (fourthDigits t).length = 34+264*u := by
      rw [fourth_length]
      dsimp [t, k]
      omega
    simpa only [hl] using hwidth

  · intro j
    have hj : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4 := by
      have hlt := j.isLt
      omega
    rcases hj with h0 | h1 | h2 | h3 | h4
    · rw [h0]
      change natValue (sourceDigits k) % 99 = orbit 196 3 % 99
      rw [source_mod99, show orbit 196 3 % 99 = 11 by decide]
      dsimp [k]
      omega
    · rw [h1]
      change step (natValue (sourceDigits k)) % 99 = orbit 196 4 % 99
      rw [source_step, first_mod99, show orbit 196 4 % 99 = 22 by decide]
      dsimp [k]
      omega
    · rw [h2]
      change step (step (natValue (sourceDigits k))) % 99 = orbit 196 5 % 99
      rw [source_step, first_step, second_mod99,
        show orbit 196 5 % 99 = 44 by decide]
      dsimp [k]
      omega
    · rw [h3]
      change step (step (step (natValue (sourceDigits k)))) % 99 =
        orbit 196 6 % 99
      rw [source_step, first_step, second_step, third_mod99,
        show orbit 196 6 % 99 = 88 by decide]
      dsimp [k]
      omega
    · rw [h4]
      change step (step (step (step (natValue (sourceDigits k))))) % 99 =
        orbit 196 7 % 99
      rw [source_step, first_step, second_step, third_step, fourth_mod99]
      decide
  · have hf := fourth_residual t
    have he : 3*t=15+132*u := by dsimp [t, k]; omega
    rw [he] at hf
    simpa only [orbit, source_step, first_step, second_step, third_step] using hf
  · intro j hj
    have hcases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact source_not_palindrome k
    · simpa only [orbit, source_step] using first_not_palindrome k
    · simpa only [orbit, source_step, first_step] using
        second_not_palindrome t ht
    · simpa only [orbit, source_step, first_step, second_step] using
        third_not_palindrome t
    · simpa only [orbit, source_step, first_step, second_step, third_step] using
        fourth_not_palindrome t ht

/-- No width cutoff makes the four-past/clock/modulo99 conditions exclude
the residual-five fibers. The depth is fixed at four, not arbitrary. -/
theorem unbounded_width_counterexamples (N : Nat) :
    ∃ p r L : Nat,
      N < L ∧ 0 < p ∧
      (∀ j : Fin 3, decimalWidth (orbit p j.val) L) ∧
      decimalWidth (orbit p 3) (L+1) ∧
      decimalWidth (orbit p 4) (L+1) ∧
      (∀ j : Fin 5, orbit p j.val % 99 = orbit 196 (j.val+3) % 99) ∧
      orbit p 4 ∈ Agent103.ResidualFiveFibers.fiber r ∧
      (∀ j : Nat, j < 5 → ¬ Palindrome (orbit p j)) := by
  obtain ⟨hp, hw, hw3, hw4, hr, hf, hs⟩ := family_profile N
  refine ⟨witness N, 15+132*N, 33+264*N, by omega,
    hp, hw, ?_, ?_, hr, hf, hs⟩
  · simpa only [show 33+264*N+1=34+264*N by omega] using hw3
  · simpa only [show 33+264*N+1=34+264*N by omega] using hw4


private theorem outer_zero_two_no_image (Y : Nat) (e : Nat → Nat) (W : Nat)
    (hY : Canonical Y e W) (h0 : e 0 = 0) (hLast : e (W-1) = 2) :
    ¬ ∃ n, 0 < n ∧ step n = Y := by
  rintro ⟨n, hn, heq⟩
  obtain ⟨d,L,hd⟩ := canonical_exists n hn
  obtain ⟨h,hw,hp⟩ := Agent105DecoderTarget9df76b.canonical_predecessor_payload
    Y n e d W L hY hd heq
  rcases hw with ⟨hW,_⟩ | ⟨hW,_,htop⟩
  · have hL : L=W := hW.symm
    subst L
    let q := columnSum d W
    have hi : 0 < W := hY.1
    have hj : W-1 < W := by omega
    have hs : q 0 = q (W-1) := by
      simpa only [Nat.sub_zero] using hp.1.2.2.2.1 0 hi
    have hlo : output q 0 = 0 := (hp.2.1 0 hi).trans h0
    have hhi : output q (W-1) = 2 := (hp.2.1 (W-1) hj).trans hLast
    have ca := DecimalDigits.carry_bounded q W hp.1.2.2.1 0 (by omega)
    have cb := DecimalDigits.carry_bounded q W hp.1.2.2.1 1 (by omega)
    have cc := DecimalDigits.carry_bounded q W hp.1.2.2.1 (W-1) (by omega)
    have cd := DecimalDigits.carry_bounded q W hp.1.2.2.1 ((W-1)+1) (by omega)
    have el := DecimalDigits.column_equation q 0
    have er := DecimalDigits.column_equation q (W-1)
    rw [hlo] at el
    rw [hhi, ← hs] at er
    omega
  · have hi : W-1=L := by omega
    rw [hi] at hLast
    omega

private theorem source_last_digit (k : Nat) :
    digitFn (sourceDigits k) ((sourceDigits k).length-1) = 2 := by
  rw [digitFn_last]
  let tail := [4,2,5] ++ RA ++ copies (RB ++ RC) k ++ RB
  have hr : rightDigits k = 2 :: tail := rfl
  have he : sourceDigits k = (leftDigits k ++ [3] ++ tail.reverse) ++ [2] := by
    simp only [sourceDigits, hr, List.reverse_cons, List.append_assoc]
  rw [he, List.getLastD_concat]

/-- The selected canonical realization starts the four-past chain but has
no earlier positive reverse-add predecessor. Other decompositions of the
same folded coefficient word are not covered by this obstruction. -/
theorem witness_has_no_positive_predecessor (u : Nat) :
    ¬ ∃ n, 0 < n ∧ step n = witness u := by
  apply outer_zero_two_no_image (witness u)
    (digitFn (sourceDigits (11*u))) (sourceDigits (11*u)).length
  · exact (canonicalDigits_iff _).mp (source_canonical (11*u))
  · rfl
  · exact source_last_digit (11*u)

/-- This particular infinite family is disjoint from the actual seed
orbit. The conclusion does not exclude other residual-five ancestors. -/
theorem actual196_ne_witness (u k : Nat) : orbit 196 k ≠ witness u := by
  cases k with
  | zero =>
      intro he
      have hz : witness u % 10 = 0 := by
        change natValue (0 :: _) % 10 = 0
        rw [natValue_cons, Nat.zero_add]
        omega
      have hm := congrArg (fun n : Nat => n % 10) he
      change 6 = witness u % 10 at hm
      rw [hz] at hm
      omega
  | succ k =>
      intro he
      exact witness_has_no_positive_predecessor u
        ⟨orbit 196 k, DecimalDigits.orbit_positive 196 (by decide) k, he⟩

#print axioms family_profile
#print axioms unbounded_width_counterexamples
#print axioms witness_has_no_positive_predecessor
#print axioms actual196_ne_witness

end P196.CausalPastResidualFiveFourPastUnbounded
