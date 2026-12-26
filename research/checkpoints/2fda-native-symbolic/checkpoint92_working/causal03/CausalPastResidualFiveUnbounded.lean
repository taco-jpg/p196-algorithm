import P196.Agent101ProtectedFamily.Agent101NormalizationValue
import P196.Drafts.Agent103ResidualFiveFibers.ResidualFiveResidues

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-!
A symbolic extension of the reviewed residual-five causal-past witness.
All words use least-significant-first decimal digits. Six-column blocks
are repeated symbolically, without evaluating an inverse search.

This construction tests the weakened conjunction of two positive actual
predecessors, no previous palindrome, residual-five membership and the
three seed residues modulo99. It does not identify an iterate of196 and
does not assert equality of complete past carry words.
-/

namespace P196.CausalPastResidualFiveUnbounded

open Agent101 DecimalDigits Lychrel196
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

private def A : List Nat := [9,9,9,4,9,9]
private def B : List Nat := [5,0,0,0,0,0]
private def C : List Nat := [0,0,0,0,0,5]
private def Q : List Nat := [14,9,9,4,9,9]
private def Qr : List Nat := [9,9,4,9,9,14]
private def E : List Nat := [0,0,5,9,9,4]
private def F : List Nat := [4,9,14,14,9,4]
private def D : List Nat := [4,9,4,5,0,5]

private def sourceDigits (t : Nat) : List Nat :=
  wrapDigits 9 1 (copies A t ++ [7] ++ copies C t)

private def firstDigits (t : Nat) : List Nat :=
  wrapDigits 0 1 (wrapDigits 5 1 (copies E (2*t)))

private def secondDigits (t : Nat) : List Nat :=
  wrapDigits 1 1 (wrapDigits 6 6 (copies D (2*t)))

private def thirdDigits (t : Nat) : List Nat :=
  wrapDigits 2 3 (wrapDigits 2 3 (List.replicate (12*t) 0))

private def fourthDigits (t : Nat) : List Nat :=
  wrapDigits 5 5 (wrapDigits 5 5 (List.replicate (12*t) 0))

private theorem source_canonical (t : Nat) : canonicalDigits (sourceDigits t) := by
  apply (canonicalDigits_wrapDigits _ _ _).mpr
  refine ⟨by decide, ?_, by decide, by decide⟩
  simp only [List.append_assoc]
  exact bounded_append _ _ (copies_bounded A (by simp [digitsBounded, A]) t)
    (bounded_append [7] _ (by simp [digitsBounded])
      (copies_bounded C (by simp [digitsBounded, C]) t))

private theorem first_canonical (t : Nat) : canonicalDigits (firstDigits t) := by
  apply (canonicalDigits_wrapDigits _ _ _).mpr
  refine ⟨by decide, ?_, by decide, by decide⟩
  exact (digitsBounded_wrapDigits _ _ _).mpr
    ⟨by decide, copies_bounded E (by simp [digitsBounded, E]) (2*t), by decide⟩

private theorem second_canonical (t : Nat) : canonicalDigits (secondDigits t) := by
  apply (canonicalDigits_wrapDigits _ _ _).mpr
  refine ⟨by decide, ?_, by decide, by decide⟩
  exact (digitsBounded_wrapDigits _ _ _).mpr
    ⟨by decide, copies_bounded D (by simp [digitsBounded, D]) (2*t), by decide⟩

private theorem zero_bounded (n : Nat) : digitsBounded (List.replicate n 0) := by
  intro d hd
  have h : d = 0 := (List.mem_replicate.mp hd).2
  simpa only [h] using (show 0 ≤ 9 by decide)

private theorem third_canonical (t : Nat) : canonicalDigits (thirdDigits t) := by
  apply (canonicalDigits_wrapDigits _ _ _).mpr
  refine ⟨by decide, ?_, by decide, by decide⟩
  exact (digitsBounded_wrapDigits _ _ _).mpr
    ⟨by decide, zero_bounded (12*t), by decide⟩

private theorem fourth_canonical (t : Nat) : canonicalDigits (fourthDigits t) := by
  apply (canonicalDigits_wrapDigits _ _ _).mpr
  refine ⟨by decide, ?_, by decide, by decide⟩
  exact (digitsBounded_wrapDigits _ _ _).mpr
    ⟨by decide, zero_bounded (12*t), by decide⟩

private theorem source_length (t : Nat) :
    (sourceDigits t).length = 12*t+3 := by
  simp only [sourceDigits, length_wrapDigits, List.length_append,
    copies_length, A, C, List.length_cons, List.length_nil]
  omega

private theorem source_pair_word (t : Nat) :
    digitPairSums (sourceDigits t) =
      [10,14] ++ copies Qr (2*t) ++ [10] := by
  have hc : copies C t = (copies B t).reverse := by
    rw [copies_reverse]
    rfl
  have hz : List.zipWith Nat.add (copies A t) (copies B t) = copies Q t := by
    rw [zip_copies A B (by decide)]
    rfl
  have hrot : copies Q t ++ [14] = [14] ++ copies Qr t := by
    simpa only [Q, Qr, List.cons_append, List.nil_append] using
      copies_rotate 14 [9,9,4,9,9] t
  have hjoin : copies Qr t ++ copies Qr t = copies Qr (2*t) := by
    rw [← copies_add]
    congr 1
    omega
  have hmid : copies Q t ++ [14] ++ copies Qr t =
      [14] ++ copies Qr (2*t) := by
    rw [hrot, List.append_assoc, hjoin]
  rw [sourceDigits, digitPairSums_wrapDigits, hc,
    pair_middle (copies A t) (copies B t) 7 (by
      simp only [copies_length, A, B, List.length_cons, List.length_nil])]
  simp only [hz, copies_reverse]
  change wrapDigits 10 10 (copies Q t ++ [14] ++ copies Qr t) = _
  rw [hmid]
  rfl

private theorem normalize_source (t : Nat) :
    Agent8.normalize (digitPairSums (sourceDigits t)) 0 = firstDigits t := by
  rw [source_pair_word]
  change 0 :: 5 :: Agent8.normalize (copies Qr (2*t) ++ [10]) 1 =
    firstDigits t
  rw [normalize_copies Qr E 1 (by intro tail; rfl)]
  simp only [firstDigits, double_wrap, Agent8.normalize,
    List.cons_append, List.nil_append, List.append_assoc] <;> rfl

private theorem first_pair_word (t : Nat) :
    digitPairSums (firstDigits t) =
      [1,6] ++ copies F (2*t) ++ [6,1] := by
  rw [firstDigits, digitPairSums_wrapDigits, digitPairSums_wrapDigits,
    pair_copies]
  change wrapDigits 1 1 (wrapDigits 6 6 (copies F (2*t))) = _
  exact double_wrap _ _ _ _ _

private theorem normalize_first (t : Nat) :
    Agent8.normalize (digitPairSums (firstDigits t)) 0 = secondDigits t := by
  rw [first_pair_word]
  change 1 :: 6 :: Agent8.normalize (copies F (2*t) ++ [6,1]) 0 =
    secondDigits t
  rw [normalize_copies F D 0 (by intro tail; rfl)]
  simp only [secondDigits, double_wrap, Agent8.normalize,
    List.cons_append, List.nil_append, List.append_assoc] <;> rfl

private theorem second_pair_word (t : Nat) :
    digitPairSums (secondDigits t) =
      [2,12] ++ List.replicate (12*t) 9 ++ [12,2] := by
  rw [secondDigits, digitPairSums_wrapDigits, digitPairSums_wrapDigits,
    pair_copies]
  change wrapDigits 2 2
    (wrapDigits 12 12 (copies (List.replicate 6 9) (2*t))) = _
  rw [copies_replicate, show 6*(2*t)=12*t by omega]
  exact double_wrap _ _ _ _ _

private theorem normalize_second (t : Nat) :
    Agent8.normalize (digitPairSums (secondDigits t)) 0 = thirdDigits t := by
  rw [second_pair_word]
  change 2 :: 2 :: Agent8.normalize (List.replicate (12*t) 9 ++ [12,2]) 1 =
    thirdDigits t
  rw [normalize_nines]
  simp only [thirdDigits, double_wrap, Agent8.normalize,
    List.cons_append, List.nil_append, List.append_assoc] <;> rfl

private theorem third_pair_word (t : Nat) :
    digitPairSums (thirdDigits t) = fourthDigits t := by
  have hz (n : Nat) : digitPairSums (List.replicate n 0) =
      List.replicate n 0 := by
    unfold digitPairSums
    rw [List.reverse_replicate]
    induction n with
    | zero => rfl
    | succ n ih =>
        simpa only [List.replicate_succ, List.zipWith_cons_cons] using
          congrArg (List.cons 0) ih
  rw [thirdDigits, digitPairSums_wrapDigits, digitPairSums_wrapDigits, hz (12*t)]
  rfl

private theorem source_step (t : Nat) :
    step (natValue (sourceDigits t)) = natValue (firstDigits t) := by
  rw [step_eq_normalized_pair_value _ (source_canonical t), normalize_source]

private theorem first_step (t : Nat) :
    step (natValue (firstDigits t)) = natValue (secondDigits t) := by
  rw [step_eq_normalized_pair_value _ (first_canonical t), normalize_first]

private theorem second_step (t : Nat) :
    step (natValue (secondDigits t)) = natValue (thirdDigits t) := by
  rw [step_eq_normalized_pair_value _ (second_canonical t), normalize_second]

private theorem third_step (t : Nat) :
    step (natValue (thirdDigits t)) = natValue (fourthDigits t) := by
  rw [step_natValue _ (third_canonical t), third_pair_word]

private theorem second_residual (t : Nat) :
    natValue (secondDigits t) ∈ Agent103.ResidualFiveFibers.fiber (6*t) := by
  change natValue (secondDigits t) ∈
    numericFiber (Agent103.ResidualFiveFibers.half (6*t)) none
  apply (mem_numericFiber_digits _ _ _).mpr
  refine ⟨secondDigits t, second_canonical t, ?_, rfl⟩
  rw [second_pair_word, Agent103.ResidualFiveFibers.profile_shape]
  rw [show 2*(6*t)=12*t by omega]
  rfl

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

private theorem source_not_palindrome (t : Nat) :
    ¬ Palindrome (natValue (sourceDigits t)) :=
  not_palindrome_wrap _ _ _ (source_canonical t) (by decide)

private theorem first_not_palindrome (t : Nat) :
    ¬ Palindrome (natValue (firstDigits t)) :=
  not_palindrome_wrap _ _ _ (first_canonical t) (by decide)

private theorem second_not_palindrome (t : Nat) (ht : 0 < t) :
    ¬ Palindrome (natValue (secondDigits t)) := by
  intro hp
  have hr := palindrome_reverse _ (second_canonical t) hp
  simp only [secondDigits, reverse_wrap] at hr
  have h1 := (wrapDigits_injective _ _ _ _ _ _ hr).2.2
  have h2 := (wrapDigits_injective _ _ _ _ _ _ h1).2.2
  have hpos : 0 < 2*t := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  simp only [copies_reverse, hk] at h2
  have hh := congrArg (fun xs : List Nat => xs.headD 0) h2
  simp [copies, D] at hh

private theorem third_not_palindrome (t : Nat) :
    ¬ Palindrome (natValue (thirdDigits t)) :=
  not_palindrome_wrap _ _ _ (third_canonical t) (by decide)

private theorem fourth_palindrome (t : Nat) :
    Palindrome (natValue (fourthDigits t)) := by
  have hc := (canonicalDigits_iff _).mp (fourth_canonical t)
  apply (palindrome_value_iff (digitFn (fourthDigits t))
    (fourthDigits t).length hc.2.1 (Or.inr hc.2.2.1)).mpr
  have hr : (fourthDigits t).reverse = fourthDigits t := by
    simp only [fourthDigits, reverse_wrap, List.reverse_replicate]
  exact digitFn_symmetric_of_reverse _ hr

private theorem pow_six_mod99 (t : Nat) : 10^(6*t) % 99 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [show 6*(t+1)=6*t+6 by omega, Nat.pow_add, Nat.mul_mod, ih]

private theorem pow_six_plus_mod99 (t k : Nat) :
    10^(6*t+k) % 99 = 10^k % 99 := by
  rw [Nat.pow_add, Nat.mul_mod, pow_six_mod99]
  simp only [Nat.one_mul, Nat.mod_mod]

private theorem copies_value_mod99 (B : List Nat) (c t : Nat)
    (hlen : B.length = 6) (hc : natValue B % 99 = c) :
    natValue (copies B t) % 99 = (c*t) % 99 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [copies, natValue_append, hlen, Nat.add_mod, Nat.mul_mod, hc]
      have hp : 10^6 % 99 = 1 := by decide
      rw [hp, ih]
      simp only [Nat.one_mul, Nat.mod_mod, Nat.mul_succ]
      omega

private theorem source_mod99 (t : Nat) :
    natValue (sourceDigits t) % 99 = (80+45*t) % 99 := by
  have ha := copies_value_mod99 A 49 t (by decide) (by decide)
  have hc := copies_value_mod99 C 50 t (by decide) (by decide)
  have hpow : 10^(copies A t).length % 99 = 1 := by
    rw [copies_length, show A.length=6 by rfl, pow_six_mod99]
  have hlen : (copies A t ++ [7] ++ copies C t).length = 12*t+1 := by
    simp only [List.length_append, copies_length, A, C,
      List.length_cons, List.length_nil]
    omega
  have hend : 10^((copies A t ++ [7] ++ copies C t).length+1) % 99 = 1 := by
    rw [hlen, show 12*t+1+1=6*(2*t)+2 by omega, pow_six_plus_mod99]
  have hmid :
      natValue (copies A t ++ [7] ++ copies C t) % 99 =
        (natValue (copies A t) + (7 + 10 * natValue (copies C t))) % 99 := by
    rw [List.append_assoc, natValue_append, List.cons_append, List.nil_append,
      natValue_cons, Nat.add_mod, Nat.mul_mod, hpow, Nat.one_mul, Nat.mod_mod,
      ← Nat.add_mod]
  rw [sourceDigits, natValue_wrap]
  simp only [Nat.one_mul]
  omega

private theorem first_mod99 (t : Nat) :
    natValue (firstDigits t) % 99 = (61+90*t) % 99 := by
  have he := copies_value_mod99 E 45 (2*t) (by decide) (by decide)
  have hlen : (copies E (2*t)).length = 12*t := by
    rw [copies_length]
    change 6*(2*t)=12*t
    omega
  have h1 : 10^((copies E (2*t)).length+1) % 99 = 10 := by
    rw [hlen, show 12*t+1=6*(2*t)+1 by omega, pow_six_plus_mod99]
  have h3 : 10^((wrapDigits 5 1 (copies E (2*t))).length+1) % 99 = 10 := by
    rw [length_wrapDigits, hlen,
      show 12*t+2+1=6*(2*t)+3 by omega, pow_six_plus_mod99]
  rw [firstDigits, natValue_wrap, natValue_wrap]
  simp only [Nat.zero_add, Nat.one_mul]
  omega

private theorem second_mod99 (t : Nat) :
    natValue (secondDigits t) % 99 = 77 := by
  have hd := copies_value_mod99 D 0 (2*t) (by decide) (by decide)
  simp only [Nat.zero_mul, Nat.zero_mod] at hd
  have hlen : (copies D (2*t)).length = 12*t := by
    rw [copies_length]
    change 6*(2*t)=12*t
    omega
  have h1 : 10^((copies D (2*t)).length+1) % 99 = 10 := by
    rw [hlen, show 12*t+1=6*(2*t)+1 by omega, pow_six_plus_mod99]
  have h3 : 10^((wrapDigits 6 6 (copies D (2*t))).length+1) % 99 = 10 := by
    rw [length_wrapDigits, hlen,
      show 12*t+2+1=6*(2*t)+3 by omega, pow_six_plus_mod99]
  rw [secondDigits, natValue_wrap, natValue_wrap]
  simp only [Nat.one_mul]
  omega

/-- The least member is the previously reviewed ninety-nine-digit witness. -/
def witness (u : Nat) : Nat := natValue (sourceDigits (8+11*u))

/-- The width and residual-fiber parameter grow without changing the
three residue values at the two actual incoming steps. -/
theorem family_profile (u : Nat) :
    0 < witness u ∧ decimalWidth (witness u) (99+132*u) ∧
      (∀ j : Fin 3, orbit (witness u) j.val % 99 =
        orbit 196 (j.val+5) % 99) ∧
      step (step (witness u)) ∈
        Agent103.ResidualFiveFibers.fiber (48+66*u) ∧
      (∀ j : Nat, j < 4 → ¬ Palindrome (orbit (witness u) j)) ∧
      Palindrome (orbit (witness u) 4) := by
  let t := 8+11*u
  have ht : 0 < t := by dsimp [t]; omega
  have hw : witness u = natValue (sourceDigits t) := rfl
  rw [hw]
  refine ⟨natValue_positive _ (source_canonical t), ?_, ?_, ?_, ?_, ?_⟩
  · have hc := (canonicalDigits_iff _).mp (source_canonical t)
    have hwidth := canonical_decimalWidth _ _ _ hc
    have hlen : (sourceDigits t).length = 99+132*u := by
      rw [source_length]
      dsimp [t]
      omega
    simpa only [hlen] using hwidth
  · intro j
    have hj : j.val=0 ∨ j.val=1 ∨ j.val=2 := by
      have hjlt := j.isLt
      omega
    rcases hj with h0 | h1 | h2
    · rw [h0]
      change natValue (sourceDigits t) % 99 = orbit 196 5 % 99
      rw [source_mod99, show orbit 196 5 % 99 = 44 by decide]
      dsimp [t]
      omega
    · rw [h1]
      change step (natValue (sourceDigits t)) % 99 = orbit 196 6 % 99
      rw [source_step, first_mod99, show orbit 196 6 % 99 = 88 by decide]
      dsimp [t]
      omega
    · rw [h2]
      change step (step (natValue (sourceDigits t))) % 99 = orbit 196 7 % 99
      rw [source_step, first_step, second_mod99]
      decide
  · rw [source_step, first_step]
    have hf := second_residual t
    have he : 6*t=48+66*u := by dsimp [t]; omega
    simpa only [he] using hf
  · intro j hj
    have hcases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact source_not_palindrome t
    · simpa only [orbit, source_step] using first_not_palindrome t
    · simpa only [orbit, source_step, first_step] using second_not_palindrome t ht
    · simpa only [orbit, source_step, first_step, second_step] using
        third_not_palindrome t
  · simpa only [orbit, source_step, first_step, second_step, third_step]
      using fourth_palindrome t

/-- No width cutoff makes this weakened causal-history/residue filter
an infinite-avoidance certificate. This statement does not concern
complete past-carry agreement or membership in the actual orbit of196. -/
theorem unbounded_width_counterexamples (N : Nat) :
    ∃ p r L : Nat,
      N < L ∧ 0 < p ∧ decimalWidth p L ∧
      (∀ j : Fin 3, orbit p j.val % 99 =
        orbit 196 (j.val+5) % 99) ∧
      step (step p) ∈ Agent103.ResidualFiveFibers.fiber r ∧
      (∀ j : Nat, j < 4 → ¬ Palindrome (orbit p j)) ∧
      Palindrome (orbit p 4) := by
  obtain ⟨hp, hw, hr, hf, hs, he⟩ := family_profile N
  exact ⟨witness N, 48+66*N, 99+132*N, by omega, hp, hw, hr, hf, hs, he⟩

#print axioms family_profile
#print axioms unbounded_width_counterexamples

end P196.CausalPastResidualFiveUnbounded
