import P196.Actual196AZeroOnsetTenExclusion

/-!
# Mirrored-carry exclusion of the actual A0 onset twelve

At a coefficient-nine column, the exact reflected carry recurrence and
the short-block predecessor ports force the next low carry to equal the
current one. The actual holding run has carry1 there. An onset-twelve
coefficient would make the next source coefficient5 and its carry0.

The actual theorem keeps the same four canonical predecessors, first-hit
hypotheses, defect indices, prefix data, row links and width bound.
It replaces only the onset12-or14 conclusion by onset14.
Decimal196 remains unresolved. Strict compilation and replay are pending.
The private word_agrees helper is reused verbatim from OnsetTenExclusion.
-/

namespace Actual196AZeroOnsetTwelveExclusion

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open OverflowPalindromeBlocks OverflowPalindromePredecessor
open Actual196AZeroAlternatingRise Actual196AZeroOnsetTenExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- Exact reflection of the preceding coefficient-nine carry.
The source row and its carries are never independently reselected. -/
private theorem nine_carry_reflection
    (p : Nat → Nat) (N j : Nat)
    (hp : Admissible N p)
    (hports : ∀ a, a < N → carry p (a + 1) = carry p (N - a))
    (hj0 : 0 < j) (hj : j < N) (hprev : p (j - 1) = 9) :
    carry p (j + 1) = carry p j := by
  have hback := (folded_carry_transition p N (j - 1)
    (by omega) hp.2.2.2.1).2
  have hport := hports (j - 1) (by omega)
  rw [show j - 1 + 1 = j by omega,
    show N - (j - 1) = N - j + 1 by omega] at hport
  rw [hprev,show N - (j - 1) = N - j + 1 by omega,
    show N - 1 - (j - 1) = N - j by omega,
    ← hports j hj,← hport] at hback
  have hb := carry_bounded p N hp.2.2.1 (j + 1) (by omega)
  omega

/-- The existing actual holding interval cannot end at q_j=12.
Its preceding p coefficient9 and carry1 force the carry through p_j
to remain1, whereas p_j=5 would force0. -/
theorem nine_holding_onset_twelve_impossible
    (p q r : Nat → Nat) (N k i j : Nat)
    (hp : Admissible N p) (hq : Admissible N q)
    (hr : Admissible (N - 1) r)
    (hpc : carry p N = 1) (hqc : carry q N = 0)
    (hrc : carry r (N - 1) = 1)
    (hqp : ∀ a, a < N → nextColumns q N a = p a)
    (hrq : ∀ a, a < N → nextColumns r (N - 1) a = q a)
    (hshort : ShortBlocks (word (nextColumns p N) 0 (N + 1)))
    (hhead : p 0 = 14) (hi2 : 2 ≤ i)
    (hisland : NineHoldingIsland p q r N k i j) :
    q j ≠ 12 := by
  intro htwelve
  have hquiet := nine_holding_quiet_before_rise p q r N k i j
    hp hq hr hpc hqc hrc hqp hrq hshort hhead (by omega) hisland
  have hpp := overflow_short_blocks_source_ports p N hp hpc hshort
  have hports : ∀ a, a < N → carry p (a + 1) = carry p (N - a) :=
    fun a ha => (hpp a ha).2
  rcases hisland with ⟨hIsland,_hnine,_hfour,_hzero,_hrun,hpeak,_h14⟩
  rcases hIsland with ⟨_hki,hij,hjhigh,_hentry,_hpeak4,_hbefore,_hqpref,
    _hql,_hqh,_hjzero,_hjone⟩
  have hpj : p j = 5 := by omega
  have hsame := nine_carry_reflection p N j hp hports
    (by omega) (by omega) hquiet.1
  have hstep : carry p (j + 1) = (p j + carry p j) / 10 := rfl
  rw [hpj,hquiet.2.1] at hstep
  omega

#print axioms nine_holding_onset_twelve_impossible

-- Verbatim attributed helper from OnsetTenExclusion.
private theorem word_agrees (p q : Nat → Nat) (L : Nat)
    (h : ∀ i, i < L → p i = q i) :
    ∀ n i, i + n ≤ L → word p i n = word q i n := by
  intro n
  induction n with
  | zero =>
      intro i _hi
      rfl
  | succ n ih =>
      intro i hi
      simp only [word]
      rw [h i (by omega),ih (i + 1) (by omega)]

/-- The same actual196 witnesses now have onset14 and source coefficient9.
No new actual-orbit or first-hit assumption is introduced. -/
theorem actual_A0_onset_fourteen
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
      NineHoldingIsland (columnSum f (L - 1)) (columnSum g (L - 1))
        (columnSum h (L - 2)) (L - 1) (m + 5) i j ∧
      (columnSum g (L - 1) j = 14 ∧ columnSum f (L - 1) j = 9) ∧
      f i = 4 ∧ f (L - 1 - 1 - i) = 5 ∧
      (∀ a, a < i → f a = f (L - 1 - 1 - a)) ∧
      (∀ a, a < L →
        nextColumns (columnSum e L) L a = columnSum d L a) ∧
      (∀ a, a < L →
        nextColumns (columnSum f (L - 1)) (L - 1) a = columnSum e L a) ∧
      (∀ a, a < L - 1 →
        nextColumns (columnSum g (L - 1)) (L - 1) a =
          columnSum f (L - 1) a) ∧
      (∀ a, a < L - 1 →
        nextColumns (columnSum h (L - 2)) (L - 2) a =
          columnSum g (L - 1) a) ∧
      2 * m + 14 ≤ L := by
  obtain ⟨e,f,g,h,i,j,he,hf,hg,hh,hce,hcf,hcg,hch,hsource,hrow,
      hshortE,hIsland,hremaining,hfi,hfm,hsame,hed,hfe,hgf,hhg,hlarge⟩ :=
    actual_A0_onset_twelve_or_fourteen
      t L m d ht hm hwide hcan hp hc hfirst hpal
  let N := L - 1
  let p := columnSum f N
  let q := columnSum g N
  let r := columnSum h (N - 1)
  have hpA : Admissible N p := canonical_admissible _ _ _ hf
  have hqA : Admissible N q := canonical_admissible _ _ _ hg
  have hNM : N - 1 = L - 2 := by dsimp only [N]; omega
  have hh' : Canonical (orbit 196 (t - 4)) h (N - 1) := by
    rw [hNM]
    exact hh
  have hrA : Admissible (N - 1) r := canonical_admissible _ _ _ hh'
  have hrc : carry r (N - 1) = 1 := by
    change carry (columnSum h (N - 1)) (N - 1) = 1
    rw [hNM]
    exact hch
  have hrq : ∀ a, a < N → nextColumns r (N - 1) a = q a := by
    intro a ha
    change nextColumns (columnSum h (N - 1)) (N - 1) a = columnSum g N a
    rw [hNM]
    exact hhg a ha
  have hNL : N + 1 = L := by dsimp only [N]; omega
  have hword : word (nextColumns p N) 0 (N + 1) =
      word (columnSum e L) 0 L := by
    rw [hNL]
    exact word_agrees _ _ L hfe L 0 (by omega)
  have hshort : ShortBlocks (word (nextColumns p N) 0 (N + 1)) := by
    rw [hword]
    exact hshortE
  have hpHead : p 0 = 14 := by
    simpa only [Actual196AZeroNineRun.middleRow] using
      ZeroGapBWhole.prefix_value p (m + 5)
        (Actual196AZeroNineRun.middleRow m 14 14) hrow 0 (by omega)
  have hIsland' : NineHoldingIsland p q r N (m + 5) i j := by
    change NineHoldingIsland p q (columnSum h (N - 1)) N (m + 5) i j
    rw [hNM]
    exact hIsland
  have hi2 : 2 ≤ i := by
    have hki := hIsland'.1.1
    omega
  have hnotTwelve : q j ≠ 12 :=
    nine_holding_onset_twelve_impossible p q r N (m + 5) i j
      hpA hqA hrA hcf hcg hrc hgf hrq hshort hpHead hi2 hIsland'
  have hfourteen : columnSum g (L - 1) j = 14 ∧
      columnSum f (L - 1) j = 9 := by
    rcases hremaining with h12 | h14
    · exact False.elim (hnotTwelve h12.1)
    · exact h14
  exact ⟨e,f,g,h,i,j,he,hf,hg,hh,hce,hcf,hcg,hch,hsource,hrow,hshortE,
    hIsland,hfourteen,hfi,hfm,hsame,hed,hfe,hgf,hhg,hlarge⟩

#print axioms actual_A0_onset_fourteen

end Actual196AZeroOnsetTwelveExclusion
