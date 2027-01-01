import P196.Automata.Actual196.FoldedDFA.FinitePrefixCertificate.Core

/-!
Arithmetic guard for the original all-width folded-word semantics.
The two literal exceptions are the seed and its first symbolic image.
All other words are selected by their literal symmetric value modulo33.
No fixed-width candidate, orbit-entry assumption, or automaton is introduced.
-/
namespace P196.OriginalArithmeticGuard

open DecimalDigits FoldedDecimal
open Agent104.DFASafety.FinitePrefixCertificate
open Agent107.FoldedTransducer

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

abbrev Word := Agent107.FoldedTransducer.Word

/-- Literal value of every coefficient, including the reflected half. -/
def V (w : Word) : Nat := value (columns w) (width w)

/-- The recognizer reads the stored pair list in its original list order. -/
def pairMod33 (xs : List Nat) : Nat :=
  xs.foldl (fun a q => (10 * a + q) % 33) 0

def foldedResidue33 (w : Word) : Nat :=
  match w.center with
  | none => (11 * pairMod33 w.pairs) % 33
  | some c =>
      if w.pairs.length % 2 = 0
      then (20 * pairMod33 w.pairs + c) % 33
      else (2 * pairMod33 w.pairs + 10 * c) % 33

def G (w : Word) : Prop :=
  w = (⟨[7], some 18⟩ : Word) ∨
  w = (⟨[15], some 16⟩ : Word) ∨
  V w % 33 = 11 ∨ V w % 33 = 22

private def pairValue : List Nat → Nat
  | [] => 0
  | q :: xs => q * 10 ^ xs.length + pairValue xs

private def listValue : List Nat → Nat
  | [] => 0
  | q :: xs => q + 10 * listValue xs

private theorem pairFold_lt (xs : List Nat) (a : Nat) (ha : a < 33) :
    xs.foldl (fun a q => (10 * a + q) % 33) a < 33 := by
  induction xs generalizing a with
  | nil => exact ha
  | cons q xs ih =>
    exact ih _ (Nat.mod_lt _ (by decide))

theorem pairMod33_lt (xs : List Nat) : pairMod33 xs < 33 :=
  pairFold_lt xs 0 (by decide)

theorem pairMod33_append (xs : List Nat) (q : Nat) :
    pairMod33 (xs ++ [q]) = (10 * pairMod33 xs + q) % 33 := by
  simp only [pairMod33, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem pairFold_mod (xs : List Nat) (a : Nat) :
    xs.foldl (fun a q => (10 * a + q) % 33) a % 33 =
      (a * 10 ^ xs.length + pairValue xs) % 33 := by
  induction xs generalizing a with
  | nil => simp [pairValue]
  | cons q xs ih =>
    rw [List.foldl_cons, ih]
    simp only [List.length_cons, pairValue, Nat.pow_succ]
    calc
      (((10 * a + q) % 33) * 10 ^ xs.length + pairValue xs) % 33 =
          ((10 * a + q) * 10 ^ xs.length + pairValue xs) % 33 := by
            simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
      _ = (a * (10 ^ xs.length * 10) +
          (q * 10 ^ xs.length + pairValue xs)) % 33 := by
            congr 1
            simp only [Nat.add_mul, Nat.add_assoc, Nat.mul_assoc]
            simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

private theorem pairMod33_eq_pairValue (xs : List Nat) :
    pairMod33 xs = pairValue xs % 33 := by
  calc
    pairMod33 xs = pairMod33 xs % 33 :=
      (Nat.mod_eq_of_lt (pairMod33_lt xs)).symm
    _ = (0 * 10 ^ xs.length + pairValue xs) % 33 :=
      pairFold_mod xs 0
    _ = pairValue xs % 33 := by simp

private theorem value_list (xs : List Nat) :
    value (fun i => xs.getD i 0) xs.length = listValue xs := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    rw [List.length_cons, value_shift]
    change q + 10 * value (fun i => xs.getD i 0) xs.length =
      q + 10 * listValue xs
    rw [ih]

private theorem V_eq_listValue (w : Word) :
    V w = listValue (fullCoefficients w) :=
  value_list (fullCoefficients w)

private theorem listValue_append (xs ys : List Nat) :
    listValue (xs ++ ys) =
      listValue xs + 10 ^ xs.length * listValue ys := by
  induction xs with
  | nil => simp [listValue]
  | cons q xs ih =>
    simp only [List.cons_append, listValue, List.length_cons, ih,
      Nat.pow_succ, Nat.mul_add]
    simp only [Nat.add_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

private theorem listValue_outer (q : Nat) (xs : List Nat) :
    listValue (q :: (xs ++ [q])) =
      q + 10 * listValue xs + q * 10 ^ (xs.length + 1) := by
  rw [listValue, listValue_append]
  simp only [listValue, Nat.mul_zero, Nat.add_zero, Nat.pow_succ, Nat.mul_add]
  simp only [Nat.add_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

private theorem V_outer_none (q : Nat) (xs : List Nat) :
    V (⟨q :: xs, none⟩ : Word) =
      q + 10 * V (⟨xs, none⟩ : Word) + q * 10 ^ (2 * xs.length + 1) := by
  have h := listValue_outer q (xs ++ xs.reverse)
  have hl : (xs ++ xs.reverse).length + 1 = 2 * xs.length + 1 := by
    simp only [List.length_append, List.length_reverse]
    omega
  rw [hl] at h
  simpa only [V_eq_listValue, fullCoefficients, Option.toList_none,
    List.append_nil, List.cons_append, List.reverse_cons, List.append_assoc] using h

private theorem V_outer_some (q : Nat) (xs : List Nat) (c : Nat) :
    V (⟨q :: xs, some c⟩ : Word) =
      q + 10 * V (⟨xs, some c⟩ : Word) + q * 10 ^ (2 * xs.length + 2) := by
  have h := listValue_outer q (xs ++ [c] ++ xs.reverse)
  have hl : (xs ++ [c] ++ xs.reverse).length + 1 = 2 * xs.length + 2 := by
    simp only [List.length_append, List.length_reverse, List.length_cons,
      List.length_nil]
    omega
  rw [hl] at h
  simpa only [V_eq_listValue, fullCoefficients, Option.toList_some,
    List.cons_append, List.reverse_cons, List.append_assoc] using h

/-- This is the mod33 projection of the existing mod99 power theorem. -/
private theorem ten_pow_mod33 (n : Nat) :
    10 ^ n % 33 = if n % 2 = 0 then 1 else 10 := by
  have h := congrArg (fun x : Nat => x % 33) (AstraModular.ten_pow_mod99 n)
  have hd : 33 ∣ 99 := by decide
  by_cases he : n % 2 = 0
  · simpa only [Nat.mod_mod_of_dvd _ hd, if_pos he, Nat.reduceMod] using h
  · simpa only [Nat.mod_mod_of_dvd _ hd, if_neg he, Nat.reduceMod] using h

private theorem value_none_mod33 (xs : List Nat) :
    V (⟨xs, none⟩ : Word) % 33 = (11 * pairValue xs) % 33 := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    rw [V_outer_none, pairValue]
    have hp := ten_pow_mod33 (2 * xs.length + 1)
    have hodd : (2 * xs.length + 1) % 2 ≠ 0 := by omega
    simp only [if_neg hodd] at hp
    have ht := ten_pow_mod33 xs.length
    by_cases he : xs.length % 2 = 0
    · simp only [if_pos he] at ht
      simp only [Nat.add_mod, Nat.mul_mod, hp, ht, ih, Nat.mod_mod,
        Nat.reduceMod, Nat.mul_one]
      omega
    · simp only [if_neg he] at ht
      simp only [Nat.add_mod, Nat.mul_mod, hp, ht, ih, Nat.mod_mod,
        Nat.reduceMod]
      omega

private theorem value_some_mod33 (xs : List Nat) (c : Nat) :
    V (⟨xs, some c⟩ : Word) % 33 =
      if xs.length % 2 = 0
      then (20 * pairValue xs + c) % 33
      else (2 * pairValue xs + 10 * c) % 33 := by
  induction xs with
  | nil =>
    simp [V, columns, width, fullCoefficients, value, pairValue]
  | cons q xs ih =>
    rw [V_outer_some, pairValue]
    have hp := ten_pow_mod33 (2 * xs.length + 2)
    have heven : (2 * xs.length + 2) % 2 = 0 := by omega
    simp only [if_pos heven] at hp
    have ht := ten_pow_mod33 xs.length
    by_cases he : xs.length % 2 = 0
    · have hs : (xs.length + 1) % 2 ≠ 0 := by omega
      simp only [if_pos he] at ht ih
      simp only [List.length_cons, if_neg hs]
      simp only [Nat.add_mod, Nat.mul_mod, hp, ht, ih, Nat.mod_mod,
        Nat.reduceMod, Nat.mul_one]
      omega
    · have hs : (xs.length + 1) % 2 = 0 := by omega
      simp only [if_neg he] at ht ih
      simp only [List.length_cons, if_pos hs]
      simp only [Nat.add_mod, Nat.mul_mod, hp, ht, ih, Nat.mod_mod,
        Nat.reduceMod, Nat.mul_one]
      omega

/-- Arbitrary natural pair and center coefficients are allowed here. -/
theorem value_mod33_equals_foldedResidue33 (w : Word) :
    V w % 33 = foldedResidue33 w := by
  rcases w with ⟨xs, center⟩
  cases center with
  | none =>
    simpa only [foldedResidue33, pairMod33_eq_pairValue, Nat.add_mod,
      Nat.mul_mod, Nat.mod_mod] using value_none_mod33 xs
  | some c =>
    simpa only [foldedResidue33, pairMod33_eq_pairValue, Nat.add_mod,
      Nat.mul_mod, Nat.mod_mod] using value_some_mod33 xs c

theorem residue33_iff_dvd11_not_mod3 (n : Nat) :
    (n % 33 = 11 ∨ n % 33 = 22) ↔ 11 ∣ n ∧ n % 3 ≠ 0 := by
  have h11 := Nat.mod_mod_of_dvd n (by decide : 11 ∣ 33)
  have h3 := Nat.mod_mod_of_dvd n (by decide : 3 ∣ 33)
  rw [Nat.dvd_iff_mod_eq_zero]
  omega

theorem G_iff_foldedResidue33 (w : Word) :
    G w ↔
      w = (⟨[7], some 18⟩ : Word) ∨
      w = (⟨[15], some 16⟩ : Word) ∨
      foldedResidue33 w = 11 ∨ foldedResidue33 w = 22 := by
  simp only [G, value_mod33_equals_foldedResidue33]

/-- Literal reconstruction of the original finite admissible coefficient word. -/
private theorem full_fold {L : Nat} {q : Nat → Nat} (ha : Admissible L q) :
    fullCoefficients (foldPrefix L q) = List.ofFn fun i : Fin L => q i.val := by
  let xs := List.ofFn fun i : Fin (L / 2) => q i.val
  let ys := (inputCenter L q).toList
  have hx : xs.length = L / 2 := List.length_ofFn
  have hy : ys.length = L % 2 := by
    unfold ys inputCenter
    split
    · simp <;> omega
    · simp <;> omega
  change xs ++ ys ++ xs.reverse = _
  apply List.ext_getElem
  · rw [List.length_append, List.length_append, List.length_reverse, hx, hy,
      List.length_ofFn]
    omega
  · intro i hi hj
    have hiL : i < L := by simpa using hj
    rw [List.getElem_ofFn]
    by_cases hl : i < (xs ++ ys).length
    · rw [List.getElem_append_left hl]
      by_cases h : i < xs.length
      · rw [List.getElem_append_left h]
        unfold xs
        rw [List.getElem_ofFn]
      · rw [List.getElem_append_right (Nat.le_of_not_gt h)]
        rw [List.length_append] at hl
        have hi' : i = L / 2 := by omega
        have hm : L % 2 ≠ 0 := by omega
        simp [ys, inputCenter, hm, hx, hi']
    · rw [List.getElem_append_right (Nat.le_of_not_gt hl), List.getElem_reverse]
      rw [List.length_append] at hl
      unfold xs
      rw [List.getElem_ofFn]
      simp only [List.length_append, List.length_ofFn, hy]
      rw [show L / 2 - 1 - (i - (L / 2 + L % 2)) = L - 1 - i by omega]
      exact (ha.2.2.2.1 i hiL).symm

private theorem width_foldPrefix {L : Nat} {q : Nat → Nat}
    (ha : Admissible L q) : width (foldPrefix L q) = L := by
  unfold width
  rw [full_fold ha, List.length_ofFn]

private theorem columns_foldPrefix {L : Nat} {q : Nat → Nat}
    (ha : Admissible L q) :
    ∀ i, i < L → columns (foldPrefix L q) i = q i := by
  intro i hi
  simp only [columns, full_fold ha, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, dif_pos hi, Option.getD_some]

theorem V_foldPrefix {L : Nat} {q : Nat → Nat} (ha : Admissible L q) :
    V (foldPrefix L q) = value q L := by
  unfold V
  rw [width_foldPrefix ha]
  exact value_congr _ _ L (columns_foldPrefix ha)

theorem ready_foldPrefix {L : Nat} {q : Nat → Nat} (ha : Admissible L q) :
    Ready (foldPrefix L q) := by
  simp only [Ready, width_foldPrefix ha]
  have hc := columns_foldPrefix ha
  refine ⟨ha.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc 0 ha.1]
    exact ha.2.1
  · intro i
    have hiL : i.val < L := by
      simpa only [width_foldPrefix ha] using i.isLt
    rw [hc i.val hiL]
    exact ha.2.2.1 i.val hiL
  · intro i
    have hiL : i.val < L := by
      simpa only [width_foldPrefix ha] using i.isLt
    rw [hc i.val hiL, hc (L - 1 - i.val) (by omega)]
    exact ha.2.2.2.1 i.val hiL
  · intro i hi
    have hiL : i.val < L := by
      simpa only [width_foldPrefix ha] using i.isLt
    rw [hc i.val hiL]
    exact ha.2.2.2.2 i.val hiL hi
  · exact foldPrefix_congr _ _ _ hc

private theorem nextWidth_congr (q r : Nat → Nat) (L : Nat)
    (he : ∀ i, i < L → q i = r i) :
    nextWidth q L = nextWidth r L := by
  unfold nextWidth
  rw [carry_congr_upto q r L he L (Nat.le_refl L)]

private theorem nextColumns_congr (q r : Nat → Nat) (L : Nat)
    (he : ∀ i, i < L → q i = r i) :
    ∀ i, i < nextWidth q L → nextColumns q L i = nextColumns r L i := by
  intro i hi
  have hc := carry_congr_upto q r L he L (Nat.le_refl L)
  by_cases hz : carry q L = 0
  · have hr : carry r L = 0 := hc.symm.trans hz
    have hiL : i < L := by simpa only [nextWidth, if_pos hz] using hi
    simp only [nextColumns, if_pos hz, if_pos hr, columnSum, reflected]
    rw [output_congr_upto q r L he i hiL,
      output_congr_upto q r L he (L - 1 - i) (by omega)]
  · have hr : carry r L ≠ 0 := by rw [← hc]; exact hz
    simp only [nextColumns, if_neg hz, if_neg hr, columnSum, reflected]
    rw [extended_congr_upto q r L he i,
      extended_congr_upto q r L he (L + 1 - 1 - i)]

theorem stepWord_foldPrefix {L : Nat} {q : Nat → Nat} (ha : Admissible L q) :
    stepWord (foldPrefix L q) =
      foldPrefix (nextWidth q L) (nextColumns q L) := by
  unfold stepWord
  rw [width_foldPrefix ha]
  have he := columns_foldPrefix ha
  have hw := nextWidth_congr (columns (foldPrefix L q)) q L he
  rw [hw]
  apply foldPrefix_congr
  intro i hi
  exact nextColumns_congr (columns (foldPrefix L q)) q L he i
    (by rw [hw]; exact hi)

/-- Composition of the existing finite realizability and numeric-step theorems. -/
private theorem value_nextColumns (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) :
    value (nextColumns q L) (nextWidth q L) = Lychrel196.step (value q L) := by
  obtain ⟨n, d, _, hcan, hrep⟩ := valid_word_realizable q L ha.1 ha.2.1
    ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2
  obtain ⟨e, hnext, hrepnext⟩ := representation_next n d q L hcan hrep
  have hfirst := step_eq_word_value n d q L hcan hrep
  have hsecond := step_eq_word_value (Lychrel196.step n) e
    (nextColumns q L) (nextWidth q L) hnext hrepnext
  rw [hfirst] at hsecond
  exact hsecond.symm

theorem value_stepWord (w : Word) (hr : Ready w) :
    V (stepWord w) = Lychrel196.step (V w) := by
  change V (foldPrefix (nextWidth (columns w) (width w))
    (nextColumns (columns w) (width w))) = Lychrel196.step (V w)
  rw [V_foldPrefix (NormalizationBridge.admissible_next _ _ (ready_admissible hr))]
  exact value_nextColumns _ _ (ready_admissible hr)

theorem G_seed : G (⟨[7], some 18⟩ : Word) := Or.inl rfl

theorem G_second : G (⟨[15], some 16⟩ : Word) := Or.inr (Or.inl rfl)

private theorem seed_stepWord :
    stepWord (⟨[7], some 18⟩ : Word) = (⟨[15], some 16⟩ : Word) := by
  decide

private theorem second_stepWord_residue :
    V (stepWord (⟨[15], some 16⟩ : Word)) % 33 = 11 := by
  decide

/-- Closure is for the original literal symbolic update on every Ready word. -/
theorem G_stepWord (w : Word) (hr : Ready w) (hg : G w) :
    G (stepWord w) := by
  rcases hg with hseed | hsecond | hres
  · rw [hseed, seed_stepWord]
    exact G_second
  · rw [hsecond]
    exact Or.inr (Or.inr (Or.inl second_stepWord_residue))
  · have hnum := (residue33_iff_dvd11_not_mod3 (V w)).mp hres
    apply Or.inr
    apply Or.inr
    apply (residue33_iff_dvd11_not_mod3 _).mpr
    rw [value_stepWord w hr]
    refine ⟨AstraModular.step_preserves_dvd11 _ hnum.1, ?_⟩
    have h3 := congrArg (fun n : Nat => n % 3) (Lychrel196.step_mod9 (V w))
    simp only [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] at h3
    have hn := hnum.2
    omega

/-- The full original Admissible closure, suitable for the original Closed predicate. -/
theorem G_original_closed (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (hg : G (foldPrefix L q)) :
    G (foldPrefix (nextWidth q L) (nextColumns q L)) := by
  have h := G_stepWord (foldPrefix L q) (ready_foldPrefix ha) hg
  rwa [stepWord_foldPrefix ha] at h

#print axioms pairMod33_lt
#print axioms pairMod33_append
#print axioms value_mod33_equals_foldedResidue33
#print axioms residue33_iff_dvd11_not_mod3
#print axioms G_iff_foldedResidue33
#print axioms V_foldPrefix
#print axioms ready_foldPrefix
#print axioms stepWord_foldPrefix
#print axioms value_stepWord
#print axioms G_seed
#print axioms G_second
#print axioms G_stepWord
#print axioms G_original_closed

end P196.OriginalArithmeticGuard
