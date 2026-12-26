import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

/-!
The base-10 native successor_fold list algorithm and the accepted folded step.

NativeFold uses ordinary center digits, as the pinned Python implementation
does.  Its Word interpretation doubles that center exactly once.  validFold
models the checked natural-number portion of valid_fold: pair bounds, center
bounds, and the positive canonical leading condition.  Python's int/type
checks are represented by the Nat fields; this source does not verify a
Python interpreter or an uninspected saved execution.

scanColumns is the literal left-to-right divmod loop.  normalizedDigits adds
the carry only when nonzero, and foldDigits uses the resulting actual length.
The proof reuses the accepted carry/output/extended/nextWidth/nextColumns
definitions, rather than another reverse-add relation or a different DFA.
-/
namespace Agent104.DFASafety.NativeEncodingCompleteness.NativeSuccessorNormalization

open DecimalDigits FoldedDecimal Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

structure NativeFold where
  pairs : List Nat
  center : Option Nat
  deriving DecidableEq, Repr

def NativeFold.word (f : NativeFold) : Word :=
  ⟨f.pairs, f.center.map (fun c => 2 * c)⟩

/-- Exact base-10 value checks after values are represented as natural numbers. -/
def validFold (f : NativeFold) : Bool :=
  f.pairs.all (fun p => decide (p ≤ 18)) &&
  (match f.center with
    | none => true
    | some c => decide (c < 10)) &&
  (match f.pairs with
    | [] => match f.center with
      | none => false
      | some c => decide (0 < c)
    | p :: _ => decide (0 < p))

/-- The Python loop's prefix state: emitted low-to-high digits and carry. -/
def scanColumns (q : Nat → Nat) : Nat → List Nat × Nat
  | 0 => ([], 0)
  | i + 1 =>
      let previous := scanColumns q i
      (previous.1 ++ [(q i + previous.2) % 10], (q i + previous.2) / 10)

def normalizedDigits (q : Nat → Nat) (L : Nat) : List Nat :=
  let result := scanColumns q L
  if result.2 = 0 then result.1 else result.1 ++ [result.2]

/-- The original final refold, using the actual post-carry digit-list length. -/
def foldDigits (digits : List Nat) : NativeFold :=
  ⟨List.ofFn (fun i : Fin (digits.length / 2) =>
      digits.getD i.val 0 + digits.getD (digits.length - 1 - i.val) 0),
    if digits.length % 2 = 0 then none
    else some (digits.getD (digits.length / 2) 0)⟩

/-- Successful-call specification.  The caller must pass validFold before
identifying this total mathematical function with the partial Python API. -/
def successorFold (f : NativeFold) : NativeFold :=
  foldDigits (normalizedDigits (columns f.word) (width f.word))

private theorem getD_in_range (xs : List Nat) (i : Nat) (hi : i < xs.length) :
    xs.getD i 0 = xs[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] <;> rfl

private theorem getD_ofFn (d : Nat → Nat) (L i : Nat) (hi : i < L) :
    (List.ofFn (fun j : Fin L => d j.val)).getD i 0 = d i := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hi] <;> rfl

private theorem getD_left (xs ys : List Nat) (i : Nat) (hi : i < xs.length) :
    (xs ++ ys).getD i 0 = xs.getD i 0 := by
  have hfull : i < (xs ++ ys).length := by
    simp only [List.length_append]
    omega
  rw [getD_in_range (xs ++ ys) i hfull, List.getElem_append_left hi,
    getD_in_range xs i hi]

private theorem getD_middle (xs : List Nat) (c : Nat) :
    ((xs ++ [c]) ++ xs.reverse).getD xs.length 0 = c := by
  have hfull : xs.length < ((xs ++ [c]) ++ xs.reverse).length := by
    simp only [List.length_append, List.length_cons, List.length_nil,
      List.length_reverse]
    omega
  rw [getD_in_range _ _ hfull]
  rw [List.getElem_append_left (by simp)]
  rw [List.getElem_append_right (by omega)]
  simp only [Nat.sub_self, List.getElem_cons_zero]

/-- Full symmetric expansion folds back even before any validity assumption. -/
private theorem fold_full_word (w : Word) :
    foldPrefix (width w) (columns w) = w := by
  rcases w with ⟨ps, center⟩
  have hhalf : width (Word.mk ps center) / 2 = ps.length := by
    cases center <;> simp [width, fullCoefficients] <;> omega
  have hpairs :
      List.ofFn (fun i : Fin (width (Word.mk ps center) / 2) =>
        columns (Word.mk ps center) i.val) = ps := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using hhalf
    · intro i _hi hj
      rw [List.getElem_ofFn]
      change ((ps ++ center.toList) ++ ps.reverse).getD i 0 = ps[i]'hj
      rw [getD_left (ps ++ center.toList) ps.reverse i (by
        simp only [List.length_append]
        omega)]
      rw [getD_left ps center.toList i hj]
      exact getD_in_range ps i hj
  have hcenter : inputCenter (width (Word.mk ps center))
      (columns (Word.mk ps center)) = center := by
    cases center with
    | none =>
        have hm : width (Word.mk ps none) % 2 = 0 := by
          simp [width, fullCoefficients] <;> omega
        simp only [inputCenter, hm, ite_true]
    | some c =>
        have hm : width (Word.mk ps (some c)) % 2 ≠ 0 := by
          simp [width, fullCoefficients] <;> omega
        have hh : width (Word.mk ps (some c)) / 2 = ps.length := by
          simp [width, fullCoefficients] <;> omega
        simp only [inputCenter, hm, ite_false]
        apply congrArg some
        change ((ps ++ [c]) ++ ps.reverse).getD
          (width (Word.mk ps (some c)) / 2) 0 = c
        rw [hh]
        exact getD_middle ps c
  change (Word.mk
    (List.ofFn (fun i : Fin (width (Word.mk ps center) / 2) =>
      columns (Word.mk ps center) i.val))
    (inputCenter (width (Word.mk ps center))
      (columns (Word.mk ps center)))) = Word.mk ps center
  rw [hpairs, hcenter]

private theorem full_word_symmetric (w : Word) (i : Nat) (hi : i < width w) :
    columns w i = columns w (width w - 1 - i) := by
  have hr : (fullCoefficients w).reverse = fullCoefficients w := by
    rcases w with ⟨ps, center⟩
    cases center <;>
      simp [fullCoefficients, List.reverse_append, List.append_assoc]
  have hget := List.getElem?_reverse (l := fullCoefficients w) hi
  rw [hr] at hget
  change (fullCoefficients w).getD i 0 =
    (fullCoefficients w).getD ((fullCoefficients w).length - 1 - i) 0
  simpa only [List.getD_eq_getElem?_getD] using
    congrArg (fun z : Option Nat => z.getD 0) hget

private theorem native_middle_even (f : NativeFold) (i : Nat)
    (hi : i < width f.word) (hmid : i = width f.word - 1 - i) :
    columns f.word i % 2 = 0 := by
  rcases f with ⟨ps, center⟩
  cases center with
  | none =>
      have hw : width (NativeFold.mk ps none).word = 2 * ps.length := by
        simp [NativeFold.word, width, fullCoefficients] <;> omega
      rw [hw] at hi hmid
      omega
  | some c =>
      have hw : width (NativeFold.mk ps (some c)).word = 2 * ps.length + 1 := by
        simp [NativeFold.word, width, fullCoefficients] <;> omega
      have he : i = ps.length := by
        rw [hw] at hi hmid
        omega
      subst i
      change ((ps ++ [2 * c]) ++ ps.reverse).getD ps.length 0 % 2 = 0
      rw [getD_middle]
      omega

private theorem valid_fold_parts (f : NativeFold) (hvalid : validFold f = true) :
    (∀ p ∈ f.pairs, p ≤ 18) ∧
    (∀ c, f.center = some c → c < 10) ∧
    (match f.pairs with
      | [] => ∃ c, f.center = some c ∧ 0 < c
      | p :: _ => 0 < p) := by
  simp only [validFold, Bool.and_eq_true] at hvalid
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp hvalid.1.1 p hp)
  · intro c hc
    have h := hvalid.1.2
    simp only [hc] at h
    exact of_decide_eq_true h
  · have h := hvalid.2
    cases hp : f.pairs with
    | nil =>
        simp only [hp] at h
        cases hc : f.center with
        | none => simp [hc] at h
        | some c =>
            refine ⟨c, rfl, ?_⟩
            simp only [hc] at h
            exact of_decide_eq_true h
    | cons p ps =>
        simp only [hp] at h
        exact of_decide_eq_true h

/-- The actual native positive-fold grammar supplies every Ready conjunct,
including symmetric expansion, doubled-center parity, and exact fold-back. -/
theorem valid_fold_ready (f : NativeFold) (hvalid : validFold f = true) :
    Ready f.word := by
  have hparts := valid_fold_parts f hvalid
  have hbound : ∀ a ∈ fullCoefficients f.word, a ≤ 18 := by
    intro a ha
    change a ∈ (f.pairs ++ (f.center.map (fun c => 2 * c)).toList) ++
      f.pairs.reverse at ha
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with hp | hc
      · exact hparts.1 a hp
      · cases hcenter : f.center with
        | none => simp [hcenter] at hc
        | some c =>
            have he : a = 2 * c := by simpa [hcenter] using hc
            have hc' := hparts.2.1 c hcenter
            omega
    · exact hparts.1 a (List.mem_reverse.mp ha)
  have hpositive : 0 < width f.word ∧ 0 < columns f.word 0 := by
    cases hp : f.pairs with
    | nil =>
        have h := hparts.2.2
        simp only [hp] at h
        obtain ⟨c, hc, hpos⟩ := h
        have hw : width f.word = 1 := by
          simp [NativeFold.word, width, fullCoefficients, hp, hc]
        have hz : columns f.word 0 = 2 * c := by
          simp [NativeFold.word, columns, fullCoefficients, hp, hc]
        rw [hw, hz]
        omega
    | cons p ps =>
        have hpos : 0 < p := by simpa only [hp] using hparts.2.2
        have hw : 0 < width f.word := by
          simp only [NativeFold.word, width, fullCoefficients, hp,
            List.length_append, List.length_reverse, List.length_cons]
          omega
        have hz : columns f.word 0 = p := by
          simp [NativeFold.word, columns, fullCoefficients, hp]
        exact ⟨hw, by rw [hz]; exact hpos⟩
  refine ⟨hpositive.1, hpositive.2, ?_, ?_, ?_, fold_full_word f.word⟩
  · intro i
    change (fullCoefficients f.word).getD i.val 0 ≤ 18
    rw [getD_in_range _ _ i.isLt]
    exact hbound _ (List.mem_of_getElem rfl)
  · intro i
    exact full_word_symmetric f.word i.val i.isLt
  · intro i hm
    exact native_middle_even f i.val i.isLt hm

private theorem scan_columns_eq (q : Nat → Nat) (L : Nat) :
    scanColumns q L =
      (List.ofFn (fun i : Fin L => output q i.val), carry q L) := by
  induction L with
  | zero => simp [scanColumns, carry]
  | succ L ih =>
      simp only [scanColumns, ih]
      rw [ofFn_append_last] <;> rfl

private theorem normalized_digits_eq (q : Nat → Nat) (L : Nat) :
    normalizedDigits q L =
      if carry q L = 0 then List.ofFn (fun i : Fin L => output q i.val)
      else List.ofFn (fun i : Fin (L + 1) => extended q L i.val) := by
  unfold normalizedDigits
  rw [scan_columns_eq]
  by_cases hc : carry q L = 0
  · simp only [hc, ite_true]
  · simp only [hc, ite_false]
    rw [ofFn_append_last]
    have hp : List.ofFn (fun i : Fin L => extended q L i.val) =
        List.ofFn (fun i : Fin L => output q i.val) := by
      apply congrArg List.ofFn
      funext i
      simp only [extended, i.isLt, ite_true]
    rw [hp]
    simp only [extended, Nat.lt_irrefl, ite_false]

private theorem fold_digits_word (digits : List Nat) :
    (foldDigits digits).word =
      foldPrefix digits.length
        (columnSum (fun i => digits.getD i 0) digits.length) := by
  by_cases heven : digits.length % 2 = 0
  · simp only [foldDigits, NativeFold.word, foldPrefix, inputCenter,
      heven, ite_true, Option.map, columnSum, reflected]
  · have hm : digits.length - 1 - digits.length / 2 = digits.length / 2 := by
      omega
    have hdouble : 2 * digits.getD (digits.length / 2) 0 =
        digits.getD (digits.length / 2) 0 + digits.getD (digits.length / 2) 0 := by
      omega
    simp only [foldDigits, NativeFold.word, foldPrefix, inputCenter,
      heven, ite_false, Option.map, columnSum, reflected, hm, hdouble]

private theorem fold_digits_ofFn (d : Nat → Nat) (L : Nat) :
    (foldDigits (List.ofFn (fun i : Fin L => d i.val))).word =
      foldPrefix L (columnSum d L) := by
  rw [fold_digits_word]
  simp only [List.length_ofFn]
  apply foldPrefix_congr
  intro i hi
  simp only [columnSum, reflected]
  rw [getD_ofFn d L i hi, getD_ofFn d L (L - 1 - i) (by omega)]

/-- Literal schoolbook scan and post-carry refolding equal the already
accepted stepWord.  No transducer path, DFA, or alternative witness is chosen. -/
theorem successor_fold_eq_stepWord (f : NativeFold) :
    (successorFold f).word = stepWord f.word := by
  unfold successorFold
  rw [normalized_digits_eq]
  by_cases hc : carry (columns f.word) (width f.word) = 0
  · simp only [hc, ite_true]
    rw [fold_digits_ofFn]
    simp only [stepWord, nextWidth, hc, ite_true]
    apply foldPrefix_congr
    intro i _hi
    simp only [nextColumns, hc, ite_true]
  · simp only [hc, ite_false]
    rw [fold_digits_ofFn]
    simp only [stepWord, nextWidth, hc, ite_false]
    apply foldPrefix_congr
    intro i _hi
    simp only [nextColumns, hc, ite_false]

/-- A valid successful native edge supplies Edge's exact folded admission,
and preserves acceptance by the SAME supplied DFA under original Closed M.
All Rc, pool, label and numeric-assignment data remain untouched. -/
theorem native_edge_admitted {N : Nat} (M : DFA N) (hc : Closed M)
    (source target : NativeFold)
    (hvalid : validFold source = true) (hedge : successorFold source = target) :
    Ready source.word ∧ stepWord source.word = target.word ∧
      (M.accepts source.word → M.accepts target.word) := by
  have hr := valid_fold_ready source hvalid
  have he : stepWord source.word = target.word := by
    rw [← successor_fold_eq_stepWord source, hedge]
  refine ⟨hr, he, ?_⟩
  intro ha
  rw [← he]
  exact ready_step_accepted M hc hr ha

#print axioms valid_fold_ready
#print axioms successor_fold_eq_stepWord
#print axioms native_edge_admitted

end Agent104.DFASafety.NativeEncodingCompleteness.NativeSuccessorNormalization
