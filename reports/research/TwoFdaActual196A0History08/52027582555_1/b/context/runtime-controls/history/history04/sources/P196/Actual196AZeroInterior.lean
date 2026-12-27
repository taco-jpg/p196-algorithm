import P196.Actual196AZeroNineRun
import P196.Actual196OverflowPredecessor

/-!
# The first interior carry island in the actual A0 branch

The already proved fourteen return is retained on its actual canonical
second predecessor. If that earlier value were fully even, it would be
an earlier palindrome. Therefore a first odd coefficient exists beyond
the returned prefix.

The complete short-block output restricts that coefficient to5 or9.
On the SAME actual third predecessor this is respectively coefficient2
or4, with low carry0 and reflected incoming carry1. A later, genuinely
interior column must turn the low carry on; its exact possibilities are
10,12,14,17. The actual second-predecessor digits at the first defect are
respectively(2,3) or(4,5), with every earlier reflected pair equal.

This is a full-width actual-history necessary condition, not another
independent finite ancestry model. It does not exclude either surviving
island or the decimal196 orbit. The old Port alphabet is attributed to
OverflowPalindromePredecessor; its public interface is a separate
byte-preserving addition. All new source remains strict pending.
-/

namespace Actual196AZeroInterior

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open OverflowPalindromeBlocks OverflowPalindromePredecessor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

/-- Both rows and every carry in this predicate belong to the actual
canonical witnesses supplied by the main theorem. -/
def CarryIsland (p q : Nat → Nat) (N k i j : Nat) : Prop :=
  k ≤ i ∧ i + 1 ≤ j ∧ j < N - 1 - i ∧
  ((p i = 5 ∧ q i = 2) ∨ (p i = 9 ∧ q i = 4)) ∧
  ((q j = 10 ∧ p j = 0) ∨ (q j = 12 ∧ p j = 5) ∨
    (q j = 14 ∧ p j = 9) ∨ (q j = 17 ∧ p j = 14)) ∧
  (∀ r, r < i → p r % 2 = 0) ∧
  (∀ n, n ≤ i → carry q n = 0 ∧ carry q (N - n) = 0) ∧
  carry q (i + 1) = 0 ∧ carry q (N - 1 - i) = 1 ∧
  carry q j = 0 ∧ carry q (j + 1) = 1

private theorem first_in_range (P : Nat → Prop) :
    ∀ N, (∃ i, i < N ∧ P i) →
      ∃ i, i < N ∧ P i ∧ ∀ j, j < i → ¬ P j := by
  classical
  intro N
  induction N with
  | zero =>
      rintro ⟨i,hi,_hP⟩
      omega
  | succ N ih =>
      intro h
      by_cases hearly : ∃ i, i < N ∧ P i
      · obtain ⟨i,hi,hP,hfirst⟩ := ih hearly
        exact ⟨i,by omega,hP,hfirst⟩
      · obtain ⟨i,hi,hP⟩ := h
        have hiN : i = N := by
          by_cases hi' : i < N
          · exact False.elim (hearly ⟨i,hi',hP⟩)
          · omega
        refine ⟨i,hi,hP,?_⟩
        intro j hj hPj
        exact hearly ⟨j,by omega,hPj⟩

/-- The earlier PaperEvenProfiles parity criterion is used directly.
There is no independent choice of either carry at a prefix position. -/
private theorem even_prefix_ports
    (q p : Nat → Nat) (N k : Nat)
    (ha : Admissible N q) (hk : k ≤ N) (hc : carry q N = 0)
    (hout : ∀ r, r < N → nextColumns q N r = p r)
    (heven : ∀ r, r < k → p r % 2 = 0) :
    ∀ n, n ≤ k → carry q n = 0 ∧ carry q (N - n) = 0 := by
  intro n
  induction n with
  | zero =>
      intro _
      exact ⟨rfl,by simpa only [Nat.sub_zero] using hc⟩
  | succ n ih =>
      intro hn
      obtain ⟨hl,hh⟩ := ih (by omega)
      have hnN : n < N := by omega
      have he : nextColumns q N n % 2 = 0 := by
        rw [hout n hnN]
        exact heven n (by omega)
      have heq := (PaperEvenProfiles.next_column_even_iff q N n hnN
        ha.2.2.1 ha.2.2.2.1 hc).mp he
      have hlo := column_equation q n
      have hhi := column_equation q (N - 1 - n)
      have hsym := ha.2.2.2.1 n hnN
      have hbound := carry_bounded q N ha.2.2.1 (N - 1 - n) (by omega)
      rw [show N - 1 - n + 1 = N - n by omega,hh] at hhi
      rw [hl] at hlo
      have hr : carry q (N - 1 - n) = 0 := by omega
      have hnzero : carry q (n + 1) = 0 := by omega
      refine ⟨hnzero,?_⟩
      simpa only [show N - (n + 1) = N - 1 - n by omega] using hr

private theorem nongrowth_island
    (p q : Nat → Nat) (N k : Nat)
    (hq : Admissible N q)
    (hc : carry q N = 0)
    (hout : ∀ r, r < N → nextColumns q N r = p r)
    (halphabet : ∀ r, r < N →
      p r = 0 ∨ p r = 5 ∨ p r = 9 ∨ p r = 14)
    (heven : ∀ r, r < k → p r % 2 = 0)
    (hnot : ¬ PaperEvenProfiles.AllEven p N) :
    ∃ i j, CarryIsland p q N k i j := by
  classical
  have hex : ∃ i, i < N ∧ p i % 2 = 1 := by
    apply Classical.byContradiction
    intro hn
    apply hnot
    intro i hi
    have hmod := Nat.mod_lt (p i) (by decide : 0 < 2)
    by_cases hone : p i % 2 = 1
    · exact False.elim (hn ⟨i,hi,hone⟩)
    · omega
  obtain ⟨i,hi,hodd,hminimal⟩ :=
    first_in_range (fun r => p r % 2 = 1) N hex
  have hbefore : ∀ r, r < i → p r % 2 = 0 := by
    intro r hr
    have hm := hminimal r hr
    have hb := Nat.mod_lt (p r) (by decide : 0 < 2)
    omega
  have hki : k ≤ i := by
    by_cases hk : i < k
    · have hz := heven i hk
      omega
    · omega
  have hports := even_prefix_ports q p N i hq (by omega) hc hout hbefore
  obtain ⟨hl,hh⟩ := hports i (Nat.le_refl i)
  have ht := folded_carry_transition q N i hi hq.2.2.2.1
  have he := next_column_no_overflow q N i hi hq.2.2.2.1 hc
  have hb := carry_bounded q N hq.2.2.1 (N - 1 - i) (by omega)
  have hv := halphabet i hi
  rw [hl,hh] at ht he
  rw [hout i hi] at he
  have hentry : carry q (i + 1) = 0 ∧
      carry q (N - 1 - i) = 1 ∧
      ((p i = 5 ∧ q i = 2) ∨ (p i = 9 ∧ q i = 4)) := by
    omega
  have hrise : ∃ n, n < (N - 1 - i) + 1 ∧ carry q n = 1 :=
    ⟨N - 1 - i,by omega,hentry.2.1⟩
  obtain ⟨b,hbfit,hb1,hbfirst⟩ :=
    first_in_range (fun n => carry q n = 1) ((N - 1 - i) + 1) hrise
  have hib : i + 1 < b := by
    by_cases hbi : b ≤ i
    · have hz := (hports b hbi).1
      omega
    · by_cases hbi1 : b = i + 1
      · rw [hbi1,hentry.1] at hb1
        omega
      · omega
  let j := b - 1
  have hjlow : i + 1 ≤ j := by dsimp only [j]; omega
  have hjhigh : j < N - 1 - i := by dsimp only [j]; omega
  have hjN : j < N := by omega
  have hjnext : j + 1 = b := by dsimp only [j]; omega
  have hjzero : carry q j = 0 := by
    have hn := hbfirst j (by dsimp only [j]; omega)
    have hbnd := carry_bounded q N hq.2.2.1 j (by omega)
    omega
  have hjone : carry q (j + 1) = 1 := by rw [hjnext]; exact hb1
  have hjt := folded_carry_transition q N j hjN hq.2.2.2.1
  have hje := next_column_no_overflow q N j hjN hq.2.2.2.1 hc
  have hjb := carry_bounded q N hq.2.2.1 (N - 1 - j) (by omega)
  have hjq := hq.2.2.1 j hjN
  have hjp := halphabet j hjN
  rw [hjzero,hjone] at hjt hje
  rw [hout j hjN] at hje
  have hpeak :
      (q j = 10 ∧ p j = 0) ∨ (q j = 12 ∧ p j = 5) ∨
      (q j = 14 ∧ p j = 9) ∨ (q j = 17 ∧ p j = 14) := by
    omega
  exact ⟨i,j,hki,hjlow,hjhigh,hentry.2.2,hpeak,hbefore,hports,
    hentry.1,hentry.2.1,hjzero,hjone⟩

private theorem word_congr_upto (q r : Nat → Nat) (L : Nat)
    (h : ∀ i, i < L → q i = r i) :
    ∀ n i, i + n ≤ L → word q i n = word r i n := by
  intro n
  induction n with
  | zero =>
      intro i _hi
      rfl
  | succ n ih =>
      intro i hi
      simp only [word]
      rw [h i (by omega),ih (i + 1) (by omega)]

private theorem returned_prefix_even (q : Nat → Nat) (m : Nat)
    (hp : wordPrefix q (m + 5) =
      Actual196AZeroNineRun.middleRow m 14 14) :
    ∀ i, i < m + 5 → q i % 2 = 0 := by
  have hlist : ∀ a ∈ Actual196AZeroNineRun.middleRow m 14 14,
      a % 2 = 0 := by
    intro a ha
    simp only [Actual196AZeroNineRun.middleRow,List.mem_cons,
      List.mem_append,List.mem_replicate,List.not_mem_nil,or_false] at ha
    omega
  have hlen : (Actual196AZeroNineRun.middleRow m 14 14).length = m + 5 := by
    simp only [Actual196AZeroNineRun.middleRow,List.length_cons,
      List.length_append,List.length_replicate,List.length_nil]
  intro i hi
  have hiw : i < (Actual196AZeroNineRun.middleRow m 14 14).length := by omega
  have hv : (Actual196AZeroNineRun.middleRow m 14 14)[i] % 2 = 0 :=
    hlist _ (List.getElem_mem hiw)
  have hread := ZeroGapBWhole.prefix_value q (m + 5)
    (Actual196AZeroNineRun.middleRow m 14 14) hp i hi
  rw [hread]
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hiw] using hv

/-- Every remaining first-hit A0 candidate contains a genuine interior
carry island in its SAME third predecessor. The second predecessor's
first unequal mirrored digits are(2,3) or(4,5); a later column of the
third predecessor is10,12,14 or17. The first witness precedes the centre;
the later witness lies before the reflected first witness.

All four earlier ordinary times and all computed next-row equalities
remain explicit. No independently chosen digit realization or spatial
substring is promoted to an orbit value. -/
theorem actual_A0_interior_carry_island
    (t L m : Nat) (d : Nat → Nat)
    (ht : 104 ≤ t) (hm : 1 ≤ m) (hwide : 2 * m + 9 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) (m + 5) = ZeroGapA.target m 0)
    (hc : carry (columnSum d L) L = 1)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    ∃ e f g h : Nat → Nat, ∃ i j : Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      Canonical (orbit 196 (t - 2)) f (L - 1) ∧
      Canonical (orbit 196 (t - 3)) g (L - 1) ∧
      Canonical (orbit 196 (t - 4)) h (L - 2) ∧
      carry (columnSum e L) L = 0 ∧
      carry (columnSum f (L - 1)) (L - 1) = 1 ∧
      carry (columnSum g (L - 1)) (L - 1) = 0 ∧
      carry (columnSum h (L - 2)) (L - 2) = 1 ∧
      wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 10 ∧
      wordPrefix (columnSum f (L - 1)) (m + 5) =
        Actual196AZeroNineRun.middleRow m 14 14 ∧
      ShortBlocks (word (columnSum e L) 0 L) ∧
      CarryIsland (columnSum f (L - 1)) (columnSum g (L - 1))
        (L - 1) (m + 5) i j ∧
      ((f i = 2 ∧ f (L - 1 - 1 - i) = 3) ∨
        (f i = 4 ∧ f (L - 1 - 1 - i) = 5)) ∧
      (∀ r, r < i → f r = f (L - 1 - 1 - r)) ∧
      (∀ r, r < L →
        nextColumns (columnSum e L) L r = columnSum d L r) ∧
      (∀ r, r < L →
        nextColumns (columnSum f (L - 1)) (L - 1) r = columnSum e L r) ∧
      (∀ r, r < L - 1 →
        nextColumns (columnSum g (L - 1)) (L - 1) r =
          columnSum f (L - 1) r) ∧
      (∀ r, r < L - 1 →
        nextColumns (columnSum h (L - 2)) (L - 2) r =
          columnSum g (L - 1) r) ∧
      2 * m + 14 ≤ L := by
  obtain ⟨e,f,he,hf,hce,hcf,hsource,hrow,hed,hfe⟩ :=
    Actual196AZeroNineRun.actual_A0_fourteen_return
      t L m d ht hm hwide hcan hp
  let N := L - 1
  let p := columnSum f N
  have hfA : Admissible N p := canonical_admissible _ _ _ hf
  have heW : nextWidth (columnSum e L) L = L := by
    simp only [nextWidth,hce,if_true]
  have heFinal : carry (nextColumns (columnSum e L) L)
      (nextWidth (columnSum e L) L) = 1 := by
    rw [heW]
    exact (carry_congr_upto _ _ L hed L (Nat.le_refl L)).trans hc
  have hePal : Palindrome (orbit 196 ((t - 1) + 2)) := by
    simpa only [show (t - 1) + 2 = t + 1 by omega] using hpal
  have heBlocks : Blocks (word (columnSum e L) 0 L) :=
    actual196_overflow_source_blocks (t - 1) L e he hePal heFinal
  have hNL : N + 1 = L := by dsimp only [N]; omega
  have hword : word (nextColumns p N) 0 (N + 1) =
      word (columnSum e L) 0 L := by
    rw [hNL]
    exact word_congr_upto (nextColumns p N) (columnSum e L) L hfe
      L 0 (by omega)
  have hblocks : Blocks (word (nextColumns p N) 0 (N + 1)) := by
    rw [hword]
    exact heBlocks
  have hshort := overflow_predecessor_short_blocks p N hfA hcf hblocks
  have hshortE : ShortBlocks (word (columnSum e L) 0 L) := by
    rw [hword] at hshort
    exact hshort
  have halphabet : ∀ r, r < N →
      p r = 0 ∨ p r = 5 ∨ p r = 9 ∨ p r = 14 := by
    intro r hr
    have hshort' : ShortBlocks (word (nextColumns p N) 0 (N + 1)) := by
      rw [hword]
      exact hshortE
    exact (overflow_short_blocks_source_ports p N hfA hcf hshort' r hr).1
  have hpEven : ∀ r, r < m + 5 → p r % 2 = 0 :=
    returned_prefix_even p m hrow
  have hpHead : p 0 = 14 := by
    simpa only [Actual196AZeroNineRun.middleRow] using
      ZeroGapBWhole.prefix_value p (m + 5)
        (Actual196AZeroNineRun.middleRow m 14 14) hrow 0 (by omega)
  have hpNot : ¬ PaperEvenProfiles.AllEven p N := by
    intro hall
    have hpalEarlier := ZeroGapAFirstHit.actual_even_high_head_palindrome
      (t - 2) N f (by omega) hf hall (by
        change 10 < p 0
        omega)
    exact hfirst (t - 2) (by omega) hpalEarlier
  obtain ⟨_ha,_hb,g,h,hg,hh,hcg,hch,_hg0,_hg1,_hgz,_hgports,
      _hh0,_hhn,_hhReturn,hgf,hhg⟩ :=
    Actual196AZeroNineRun.actual_return_fourteens
      (t - 2) N m 14 14 f (by omega) hm (by dsimp only [N]; omega)
      hf (Or.inr rfl) (Or.inr rfl) hrow
  rw [show (t - 2) - 1 = t - 3 by omega] at hg
  rw [show (t - 2) - 2 = t - 4 by omega] at hh
  rw [show N - 1 = L - 2 by dsimp only [N]; omega] at hh hch hhg
  let q := columnSum g N
  have hgA : Admissible N q := canonical_admissible _ _ _ hg
  obtain ⟨i,j,hIsland⟩ :=
    nongrowth_island p q N (m + 5) hgA hcg hgf halphabet hpEven hpNot
  have hsave := hIsland
  rcases hIsland with ⟨hki,hjlow,hjhigh,hentry,_hpeak,hbefore,hports,
    _hlow,hreverse,_hjzero,_hjone⟩
  have hiN : i < N := by omega
  have hmirrorN : N - 1 - i < N := by omega
  have hnext := canonical_next_no_overflow
    (orbit 196 (t - 3)) g N hg hcg
  change Canonical (orbit 196 ((t - 3) + 1)) (output q) N at hnext
  rw [show (t - 3) + 1 = t - 2 by omega] at hnext
  have hdigits := (SevenColumnKernel.PalindromeBridge.canonical_unique hf hnext).2
  have hdi := hdigits i hiN
  have hdm := hdigits (N - 1 - i) hmirrorN
  change f i = (q i + carry q i) % 10 at hdi
  change f (N - 1 - i) =
    (q (N - 1 - i) + carry q (N - 1 - i)) % 10 at hdm
  rw [(hports i (Nat.le_refl i)).1] at hdi
  rw [← hgA.2.2.2.1 i hiN,hreverse] at hdm
  have hdigitPair : (f i = 2 ∧ f (N - 1 - i) = 3) ∨
      (f i = 4 ∧ f (N - 1 - i) = 5) := by
    rcases hentry with htwo | hfour
    · exact Or.inl ⟨by omega,by omega⟩
    · exact Or.inr ⟨by omega,by omega⟩
  have hsame : ∀ r, r < i → f r = f (N - 1 - r) := by
    intro r hr
    have hrN : r < N := by omega
    have hevenOut : nextColumns q N r % 2 = 0 := by
      rw [hgf r hrN]
      exact hbefore r hr
    have hsameOut := (PaperEvenProfiles.next_column_even_iff q N r hrN
      hgA.2.2.1 hgA.2.2.2.1 hcg).mp hevenOut
    exact (hdigits r hrN).trans
      (hsameOut.trans (hdigits (N - 1 - r) (by omega)).symm)
  have hlarge : 2 * m + 14 ≤ L := by dsimp only [N] at hjhigh; omega
  exact ⟨e,f,g,h,i,j,he,hf,hg,hh,hce,hcf,hcg,hch,hsource,hrow,hshortE,
    hsave,hdigitPair,hsame,hed,hfe,hgf,hhg,hlarge⟩

#print axioms actual_A0_interior_carry_island

end Actual196AZeroInterior
