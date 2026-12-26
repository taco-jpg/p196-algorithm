import P196.Orbit196.NongrowthWindows.Adjacency.Profiles

/-!
Necessary source prefix of ONE complete1000 history. The predecessor,
reflected carry and two product edges are shared. No graph census is used.
-/
namespace P196.Actual196NongrowthAdjacency.Incoming1000Prefix
open DecimalDigits FoldedDecimal Lychrel196
open P196.Agent9.InverseFibers
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def PrefixAllowed (a x : Nat) : Prop :=
  (a = 10 ∧ x ≠ 2 ∧ x ≠ 7 ∧ x ≠ 11 ∧ x ≠ 16) ∨
  (a = 11 ∧ x ∈ [0,2,3,4,5,9,11,12,13,14])
instance (a x : Nat) : Decidable (PrefixAllowed a x) := by
  unfold PrefixAllowed
  infer_instance

def firstSymbol (a : Nat) : Symbol :=
  ⟨a % 10 + 1, by have := Nat.mod_lt a (by decide : 0 < 10); omega⟩
def secondValue (a x c : Nat) : Nat :=
  (x + 1) % 10 + (a + (x + c) / 10) % 10
def secondSymbol (a x c : Nat) : Symbol :=
  ⟨secondValue a x c, by
    have h1 := Nat.mod_lt (x + 1) (by decide : 0 < 10)
    have h2 := Nat.mod_lt (a + (x + c) / 10) (by decide : 0 < 10)
    unfold secondValue
    omega⟩

theorem zero_start_label : ∀ p : ProductState, ∀ x : Symbol,
    edgeB x 0 p = true → x.val ≤ 2 := by decide
private theorem finite_ten : ∀ p : ProductState, ∀ x : Symbol, ∀ c : Fin 2,
    edgeB 1 0 p = true → outgoingB (secondSymbol 10 x.val c.val) p = true →
    x.val ≠ 2 ∧ x.val ≠ 7 ∧ x.val ≠ 11 ∧ x.val ≠ 16 := by decide
private theorem finite_eleven : ∀ p : ProductState, ∀ x : Symbol, ∀ c : Fin 2,
    edgeB 2 0 p = true → outgoingB (secondSymbol 11 x.val c.val) p = true →
    x.val ∈ [0,2,3,4,5,9,11,12,13,14] := by decide

theorem prefix_of_shared_masks (a x c : Nat)
    (ha : a = 10 ∨ a = 11) (hx : x < 19) (hc : c < 2)
    (p : ProductState) (he : edgeB (firstSymbol a) 0 p = true)
    (hm : outgoingB (secondSymbol a x c) p = true) : PrefixAllowed a x := by
  rcases ha with rfl | rfl
  · exact Or.inl ⟨rfl, finite_ten p ⟨x,hx⟩ ⟨c,hc⟩ he hm⟩
  · exact Or.inr ⟨rfl, finite_eleven p ⟨x,hx⟩ ⟨c,hc⟩ he hm⟩

theorem profileState_zero (q : Nat → Nat) (L : Nat)
    (hq : ∀ j, j < L → q j ≤ 18)
    (hc0 : carry q L = 0) (hc1 : carry (nextColumns q L) L = 0) :
    profileState q L hq hc0 0 (Nat.zero_le _) = 0 := by
  apply Fin.ext
  simp [profileState, carryState, pack, mkState, hc0, hc1, carry]

/-- Complete incoming word and all suffix rows remain attached. -/
theorem whole_word_prefix (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL2 : 2 ≤ L) (hg : carry q L = 1)
    (h0 : carry (nextColumns q L) (L+1) = 0)
    (h1 : carry (nextColumns (nextColumns q L) (L+1)) (L+1) = 0)
    (hsmall : ∀ i, i < L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) i ≤ 9) :
    PrefixAllowed (q 0) (q 1) := by
  let post := nextColumns q L
  have hw : nextWidth q L = L+1 := by simp [nextWidth, hg]
  have hap : Admissible (L+1) post := by
    have h := NormalizationBridge.admissible_next q L ha
    rw [hw] at h
    exact h
  let s1 := profileState post (L+1) hap.2.2.1 h0 1 (by omega)
  have e0 := profile_edgeB post (L+1) hap.2.2.1 hap.2.2.2.1 h0 h1
    0 (by omega) (hsmall 0 (by omega))
  rw [profileState_zero post (L+1) hap.2.2.1 h0 h1] at e0
  have e1 := profile_edgeB post (L+1) hap.2.2.1 hap.2.2.2.1 h0 h1
    1 (by omega) (hsmall 1 (by omega))
  have hm := (edgeB_masks _ _ _ e1).2
  have houter : post 0 = q 0 % 10 + 1 := by
    simp [post, nextColumns, hg, columnSum, reflected, extended, ha.1,
      DecimalDigits.output, carry]
  have hpostsmall : post 0 ≤ 2 := zero_start_label _ _ e0
  have hq0 := ha.2.2.1 0 ha.1
  have hcprev := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have hs0 : q (L-1) = q 0 := by
    simpa only [Nat.sub_zero] using (ha.2.2.2.1 0 ha.1).symm
  have htop : (q 0 + carry q (L-1)) / 10 = 1 := by
    have hstep : carry q L = (q (L-1) + carry q (L-1)) / 10 := by
      calc
        carry q L = carry q ((L-1)+1) := congrArg (carry q) (by omega)
        _ = _ := rfl
    rw [hg, hs0] at hstep
    exact hstep.symm
  have hcases : q 0 = 10 ∨ q 0 = 11 := by omega
  have hlow : carry q 1 = 1 := by
    change (q 0 + 0) / 10 = 1
    omega
  have hs1 : q (L-2) = q 1 := by
    have h := (ha.2.2.2.1 1 (by omega)).symm
    have hh : L-1-1 = L-2 := by omega
    simpa only [hh] using h
  have hnear : carry q (L-1) = (q 1 + carry q (L-2)) / 10 := by
    calc
      carry q (L-1) = carry q ((L-2)+1) := congrArg (carry q) (by omega)
      _ = (q (L-2) + carry q (L-2)) / 10 := rfl
      _ = _ := by rw [hs1]
  have hsecond : post 1 = secondValue (q 0) (q 1) (carry q (L-2)) := by
    change nextColumns q L 1 = _
    simp only [nextColumns, hg, Nat.one_ne_zero, if_false, columnSum, reflected]
    have hh : L+1-1-1 = L-1 := by omega
    rw [hh]
    simp only [extended, show 1 < L by omega, show L-1 < L by omega,
      if_true, DecimalDigits.output]
    rw [hlow, hs0, hnear]
    rfl
  have e0' : edgeB (firstSymbol (q 0)) 0 s1 = true := by
    have heq : (⟨post 0, by have h := hap.2.2.1 0 (by omega); omega⟩ : Symbol) =
        firstSymbol (q 0) := by
      apply Fin.ext
      exact houter
    rw [heq] at e0
    exact e0
  have hm' : outgoingB (secondSymbol (q 0) (q 1) (carry q (L-2))) s1 = true := by
    have heq : (⟨post 1, by have h := hap.2.2.1 1 (by omega); omega⟩ : Symbol) =
        secondSymbol (q 0) (q 1) (carry q (L-2)) := by
      apply Fin.ext
      exact hsecond
    rw [heq] at hm
    exact hm
  exact prefix_of_shared_masks (q 0) (q 1) (carry q (L-2)) hcases
    (by have h := ha.2.2.1 1 (by omega); omega)
    (by have h := carry_bounded q L ha.2.2.1 (L-2) (by omega); omega)
    s1 e0' hm'


/-- The original canonical source passes through one overflow and three
nongrowth additions, ending in the supplied fourth-output palindrome. -/
theorem canonical_1000_prefix (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (hL2 : 2 ≤ L)
    (hg : carry (columnSum d L) L = 1)
    (h0 : carry (nextColumns (columnSum d L) L) (L+1) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d L) L) (L+1)) (L+1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L)
      (L+1)) (L+1)) (L+1) = 0)
    (hpal : Palindrome (step (step (step (step n))))) :
    PrefixAllowed (columnSum d L 0) (columnSum d L 1) := by
  have hc : Canonical (step n) (extended (columnSum d L) L) (L+1) :=
    canonical_next_overflow n d L hcan hg
  have hq1 : nextColumns (columnSum d L) L =
      columnSum (extended (columnSum d L) L) (L+1) := by
    funext i
    simp only [nextColumns, hg, Nat.one_ne_zero, if_false]
  have hsmall := canonical_three_nongrowth_small (step n)
    (extended (columnSum d L) L) (L+1) hc
    (by simpa only [hq1] using h0)
    (by simpa only [hq1] using h1)
    (by simpa only [hq1] using h2) hpal
  apply whole_word_prefix (columnSum d L) L
    (NormalizationBridge.canonical_admissible n d L hcan) hL2 hg h0 h1
  simpa only [hq1] using hsmall

/-- Necessary original prefix in the actual196 orbit, with all four
original carry decisions explicit and no first-hit minimality assumption. -/
theorem actual196_1000_prefix (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L) (hL2 : 2 ≤ L)
    (hg : carry (columnSum d L) L = 1)
    (h0 : carry (nextColumns (columnSum d L) L) (L+1) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d L) L) (L+1)) (L+1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L)
      (L+1)) (L+1)) (L+1) = 0)
    (hpal : Palindrome (orbit 196 (t+4))) :
    PrefixAllowed (columnSum d L 0) (columnSum d L 1) := by
  apply canonical_1000_prefix (orbit 196 t) d L hcan hL2 hg h0 h1 h2
  simpa only [show t+4 = (((t+1)+1)+1)+1 by omega, orbit] using hpal

/-- Any original prefix outside the two listed classes excludes the
fourth-output palindrome for the SAME actual1000 history. -/
theorem actual196_bad_1000_prefix_excludes_palindrome
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L) (hL2 : 2 ≤ L)
    (hg : carry (columnSum d L) L = 1)
    (h0 : carry (nextColumns (columnSum d L) L) (L+1) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d L) L) (L+1)) (L+1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L)
      (L+1)) (L+1)) (L+1) = 0)
    (hbad : ¬ PrefixAllowed (columnSum d L 0) (columnSum d L 1)) :
    ¬ Palindrome (orbit 196 (t+4)) := by
  intro hp
  exact hbad (actual196_1000_prefix t d L hcan hL2 hg h0 h1 h2 hp)

#print axioms zero_start_label
#print axioms prefix_of_shared_masks
#print axioms profileState_zero
#print axioms whole_word_prefix
#print axioms canonical_1000_prefix
#print axioms actual196_1000_prefix
#print axioms actual196_bad_1000_prefix_excludes_palindrome
end P196.Actual196NongrowthAdjacency.Incoming1000Prefix

