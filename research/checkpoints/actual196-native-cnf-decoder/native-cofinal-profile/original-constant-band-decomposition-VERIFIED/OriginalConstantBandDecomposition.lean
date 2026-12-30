import OriginalNineConstantSource
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000

/-- Literal constant band of a coefficient and its length. -/
abbrev OriginalConstantBand := Nat × Nat

def originalBandWord : List OriginalConstantBand → List Nat
  | [] => []
  | b::bs => List.replicate b.2 b.1++originalBandWord bs

def originalBandPrepend (q : Nat) : List OriginalConstantBand → List OriginalConstantBand
  | [] => [(q,1)]
  | b::bs => if q=b.1 then (q,b.2+1)::bs else (q,1)::b::bs

def originalBandDecompose : List Nat → List OriginalConstantBand
  | [] => []
  | q::qs => originalBandPrepend q (originalBandDecompose qs)

theorem originalBandWord_prepend (q : Nat) (bs : List OriginalConstantBand) :
    originalBandWord (originalBandPrepend q bs)=q::originalBandWord bs := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    by_cases h : q=b.1
    · simp [originalBandPrepend,h,originalBandWord,List.replicate_succ]
    · simp [originalBandPrepend,h,originalBandWord]

theorem originalBandWord_decompose (xs : List Nat) :
    originalBandWord (originalBandDecompose xs)=xs := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    rw [originalBandDecompose,originalBandWord_prepend,ih]

/-- Exact number of adjacent unequal literal coefficients. -/
def originalAdjacentChanges : List Nat → Nat
  | [] => 0
  | [_] => 0
  | a::b::xs => (if a=b then 0 else 1)+originalAdjacentChanges (b::xs)

theorem originalBandDecompose_head (a : Nat) (xs : List Nat) :
    ∃ n : Nat, ∃ bs : List OriginalConstantBand,
      originalBandDecompose (a::xs)=(a,n)::bs := by
  unfold originalBandDecompose
  cases h : originalBandDecompose xs with
  | nil => exact ⟨1,[],rfl⟩
  | cons b bs =>
    by_cases hq : a=b.1
    · exact ⟨b.2+1,bs,by simp [originalBandPrepend,hq]⟩
    · exact ⟨1,b::bs,by simp [originalBandPrepend,hq]⟩

/-- For a nonempty literal interval the exact constant-band count
    equals one plus its number of adjacent changes. -/
theorem originalBandDecompose_count_cons (a : Nat) (xs : List Nat) :
    (originalBandDecompose (a::xs)).length=originalAdjacentChanges (a::xs)+1 := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih =>
    obtain ⟨n,bs,he⟩ := originalBandDecompose_head b xs
    have hcount := ih b
    rw [he,List.length_cons] at hcount
    change (originalBandPrepend a (originalBandDecompose (b::xs))).length =
      (if a=b then 0 else 1)+originalAdjacentChanges (b::xs)+1
    rw [he]
    by_cases h : a=b
    · simp [originalBandPrepend,h]
      omega
    · simp [originalBandPrepend,h]
      omega

theorem originalBandDecompose_count_bound (xs : List Nat) :
    (originalBandDecompose xs).length≤originalAdjacentChanges xs+1 := by
  cases xs with
  | nil => decide
  | cons a xs => exact Nat.le_of_eq (originalBandDecompose_count_cons a xs)

/-- Every literal constant band of the decomposition occurs as a
    contiguous source subword, with an exact prefix and suffix. -/
theorem originalBand_occurs {b : OriginalConstantBand} {bs : List OriginalConstantBand}
    (h : b∈bs) : ∃ p r : List Nat,
      originalBandWord bs=p++List.replicate b.2 b.1++r := by
  induction bs with
  | nil => simp at h
  | cons a bs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨[],originalBandWord bs,rfl⟩
    · obtain ⟨p,r,he⟩ := ih h
      exact ⟨List.replicate a.2 a.1++p,r,by
        simp [originalBandWord,he,List.append_assoc]⟩

/-- If every materialized band has length <= m, then the entire
    literal word has length <= number-of-bands times m. -/
theorem originalBand_word_length_bound (bs : List OriginalConstantBand) (m : Nat)
    (h : ∀ b∈bs,b.2≤m) : (originalBandWord bs).length≤bs.length*m := by
  induction bs with
  | nil => simp [originalBandWord]
  | cons b bs ih =>
    have hb := h b (by simp)
    have hbs := ih (fun a ha => h a (by simp [ha]))
    simp [originalBandWord,Nat.succ_mul]
    omega

/-- The source constant-band membership condition and generic word
    length pigeonhole yield a band of any requested size, provided
    total length exceeds K*(L-1). -/
theorem originalBand_long_exists (xs : List Nat) (K L : Nat)
    (hK : (originalBandDecompose xs).length≤K) (hL : K*(L-1)<xs.length) :
    ∃ b∈originalBandDecompose xs, L≤b.2 := by
  classical
  apply Classical.byContradiction
  intro hn
  have h : ∀ b∈originalBandDecompose xs,b.2≤L-1 := by
    intro b hb
    by_cases hh : L≤b.2
    · exact False.elim (hn ⟨b,hb,hh⟩)
    · omega
  have hw := originalBand_word_length_bound (originalBandDecompose xs) (L-1) h
  rw [originalBandWord_decompose] at hw
  have hmul := Nat.mul_le_mul_right (L-1) hK
  omega

#print axioms OriginalConstantBand
#print axioms originalBandWord
#print axioms originalBandPrepend
#print axioms originalBandDecompose
#print axioms originalBandWord_prepend
#print axioms originalBandWord_decompose
#print axioms originalAdjacentChanges
#print axioms originalBandDecompose_head
#print axioms originalBandDecompose_count_cons
#print axioms originalBandDecompose_count_bound
#print axioms originalBand_occurs
#print axioms originalBand_word_length_bound
#print axioms originalBand_long_exists
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
