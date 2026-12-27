import P196.Actual196OverflowBlocks

/-!
# An overflowing predecessor cannot enter a long Blocks component

The input is one genuine admissible mirrored coefficient word q. Its
computed next word has width L+1 because this very addition overflows.
If that complete next word belongs to Blocks, it uses only zero symbols
and [5,10,5] blocks: no long [5,15] ++ 9^m ++ [15,5] block is possible.

The proof couples the complete Blocks walk to the actual low and reverse
carries of q. Entering the hold state forces the physical port (9,0,1).
A 9 preserves that port; the closing 15 is impossible. This holds for
arbitrary widths, exponents and numbers of blocks, including internal
long blocks rather than only an outer-prefix restriction.

The actual196 endpoints retain the same canonical source and computed
output. They do not assert that the actual orbit avoids every Blocks
word, and do not convert a spatial walk into a temporal cap return.

SOURCE ONLY: independent review and strict verification pending.
-/

namespace OverflowPalindromePredecessor

open DecimalDigits FoldedDecimal OverflowPalindromeBlocks

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

/-- The proper sublanguage obtained by deleting every long block. -/
inductive ShortBlocks : List Nat → Prop where
  | nil : ShortBlocks []
  | zero {xs : List Nat} : ShortBlocks xs → ShortBlocks (0 :: xs)
  | short {xs : List Nat} :
      ShortBlocks xs → ShortBlocks (5 :: 10 :: 5 :: xs)

/-- At scan position i>0, v is q(i-1), a is carry q i, and b is
carry q (L-i+1). The unequal hold port retains both real directions. -/
private def Port (s : Phase) (v a b : Nat) : Prop :=
  match s with
  | Phase.quiet =>
      (v = 0 ∧ a = 0 ∧ b = 0) ∨ (v = 9 ∧ a = 1 ∧ b = 1)
  | Phase.rise | Phase.fall =>
      (v = 5 ∧ a = 0 ∧ b = 0) ∨ (v = 14 ∧ a = 1 ∧ b = 1)
  | Phase.hold => v = 9 ∧ a = 0 ∧ b = 1

private theorem scalar_zero (v a x y z : Nat)
    (hv : v ≤ 18) (ha : a ≤ 1) (hz : z ≤ 1)
    (hx : x = (v + a) / 10) (hy : y = (v + z) / 10)
    (he : v + y = 10 * x) : Port Phase.quiet v x y := by
  change (v = 0 ∧ x = 0 ∧ y = 0) ∨ (v = 9 ∧ x = 1 ∧ y = 1)
  have hx1 : x ≤ 1 := by
    rw [hx]
    have hlt : v + a < 2 * 10 := by omega
    exact Nat.le_of_lt_succ
      ((Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2 hlt)
  have hy1 : y ≤ 1 := by
    rw [hy]
    have hlt : v + z < 2 * 10 := by omega
    exact Nat.le_of_lt_succ
      ((Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2 hlt)
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;>
    rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl <;>
    omega

private theorem scalar_five (v a x y z : Nat)
    (hv : v ≤ 18) (ha : a ≤ 1) (hz : z ≤ 1)
    (hx : x = (v + a) / 10) (hy : y = (v + z) / 10)
    (he : v + y = 5 + 10 * x) : Port Phase.rise v x y := by
  change (v = 5 ∧ x = 0 ∧ y = 0) ∨ (v = 14 ∧ x = 1 ∧ y = 1)
  have hx1 : x ≤ 1 := by
    rw [hx]
    have hlt : v + a < 2 * 10 := by omega
    exact Nat.le_of_lt_succ
      ((Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2 hlt)
  have hy1 : y ≤ 1 := by
    rw [hy]
    have hlt : v + z < 2 * 10 := by omega
    exact Nat.le_of_lt_succ
      ((Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2 hlt)
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;>
    rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl <;>
    omega

private theorem scalar_ten (v a x y z : Nat)
    (hv : v ≤ 18) (ha : a ≤ 1) (hz : z ≤ 1)
    (hx : x = (v + a) / 10) (hy : y = (v + z) / 10)
    (he : v + y = 10 + 10 * x) : Port Phase.hold v x y := by
  change v = 9 ∧ x = 0 ∧ y = 1
  have hx1 : x ≤ 1 := by
    rw [hx]
    have hlt : v + a < 2 * 10 := by omega
    exact Nat.le_of_lt_succ
      ((Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2 hlt)
  have hy1 : y ≤ 1 := by
    rw [hy]
    have hlt : v + z < 2 * 10 := by omega
    exact Nat.le_of_lt_succ
      ((Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2 hlt)
  omega

private theorem scalar_sixteen_impossible (v x y z : Nat)
    (hv : v ≤ 18) (hz : z ≤ 1)
    (hx : x = v / 10) (hy : y = (v + z) / 10)
    (he : v + y = 16 + 10 * x) : False := by
  omega

/-- Every allowed local continuation keeps the physical port. Neither
an entered hold state nor a symbol15 can lead back out of hold. -/
private theorem port_step (s t : Phase) (w p a b v x y z : Nat)
    (hedge : Edge s w t) (hp : Port s p a b)
    (hv : v ≤ 18) (hz : z ≤ 1)
    (hx : x = (v + a) / 10) (hy : y = (v + z) / 10)
    (he : w + 10 * (x + b) = v + p + a + y) :
    Port t v x y ∧ (s = Phase.hold → t = Phase.hold) ∧
      (w = 15 → t = Phase.hold) := by
  have ha : a ≤ 1 := by
    cases s <;> simp only [Port] at hp <;> omega
  cases hedge with
  | quiet_zero =>
      have hbal : v + y = 10 * x := by
        simp only [Port] at hp
        omega
      refine ⟨scalar_zero v a x y z hv ha hz hx hy hbal, ?_, ?_⟩
      · intro h; cases h
      · intro h; omega
  | quiet_five =>
      have hbal : v + y = 5 + 10 * x := by
        simp only [Port] at hp
        omega
      refine ⟨scalar_five v a x y z hv ha hz hx hy hbal, ?_, ?_⟩
      · intro h; cases h
      · intro h; omega
  | rise_ten =>
      have hbal : v + y = 5 + 10 * x := by
        simp only [Port] at hp
        omega
      refine ⟨?_, ?_, ?_⟩
      · exact scalar_five v a x y z hv ha hz hx hy hbal
      · intro h; cases h
      · intro h; omega
  | rise_fifteen =>
      have hbal : v + y = 10 + 10 * x := by
        simp only [Port] at hp
        omega
      exact ⟨scalar_ten v a x y z hv ha hz hx hy hbal,
        fun _ => rfl, fun _ => rfl⟩
  | hold_nine =>
      have hbal : v + y = 10 + 10 * x := by
        simp only [Port] at hp
        omega
      exact ⟨scalar_ten v a x y z hv ha hz hx hy hbal,
        fun _ => rfl, fun _ => rfl⟩
  | hold_fifteen =>
      have ha0 : a = 0 := hp.2.1
      have hbal : v + y = 16 + 10 * x := by
        simp only [Port] at hp
        omega
      have hx0 : x = v / 10 := by simpa only [ha0, Nat.add_zero] using hx
      exact False.elim (scalar_sixteen_impossible v x y z hv hz hx0 hy hbal)
  | fall_five =>
      have hbal : v + y = 10 * x := by
        simp only [Port] at hp
        omega
      refine ⟨scalar_zero v a x y z hv ha hz hx hy hbal, ?_, ?_⟩
      · intro h; cases h
      · intro h; omega

/-- One genuine interior column supplies all scalar premises. In
particular y uses the reflected input carry, not a freely chosen bit. -/
private theorem physical_port_step (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hc : carry q L = 1)
    (hi0 : 0 < i) (hi : i < L) (s t : Phase)
    (hedge : Edge s (nextColumns q L i) t)
    (hp : Port s (q (i - 1)) (carry q i) (carry q (L - i + 1))) :
    Port t (q i) (carry q (i + 1)) (carry q (L - i)) ∧
      (s = Phase.hold → t = Phase.hold) ∧
      (nextColumns q L i = 15 → t = Phase.hold) := by
  have hpair := folded_carry_transition q L i hi ha.2.2.2.1
  have hz := carry_bounded q L ha.2.2.1 (L - 1 - i) (by omega)
  have hrow := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hc
  exact port_step s t (nextColumns q L i) (q (i - 1))
    (carry q i) (carry q (L - i + 1)) (q i)
    (carry q (i + 1)) (carry q (L - i)) (carry q (L - 1 - i))
    hedge hp (ha.2.2.1 i hi) hz hpair.1 hpair.2 hrow

private theorem singleton_closed (s : Phase) (a : Nat)
    (h : Walk s [a] Phase.quiet) :
    s ≠ Phase.hold ∧ 15 ∉ ([a] : List Nat) := by
  cases h with
  | cons he ht =>
      cases ht
      cases he <;> constructor <;> simp

/-- The induction stops at the appended output digit. No coefficient
q L, carry q (L+1), or arbitrary value beyond the source width is used. -/
private theorem closed_walk_no_fifteen (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hc : carry q L = 1) :
    ∀ n i s, 0 < i → i ≤ L → i + n = L + 1 →
      Port s (q (i - 1)) (carry q i) (carry q (L - i + 1)) →
      Walk s (word (nextColumns q L) i n) Phase.quiet →
      s ≠ Phase.hold ∧ 15 ∉ word (nextColumns q L) i n := by
  intro n
  induction n with
  | zero =>
      intro i s _hi0 hi hlen _hp _hw
      omega
  | succ n ih =>
      intro i s hi0 hi hlen hp hw
      by_cases hlast : i = L
      · subst i
        have hn : n = 0 := by omega
        subst n
        simpa only [word] using singleton_closed s (nextColumns q L L) hw
      · have hiL : i < L := by omega
        change Walk s (nextColumns q L i ::
          word (nextColumns q L) (i + 1) n) Phase.quiet at hw
        cases hw with
        | cons he ht =>
            rename_i t
            obtain ⟨hpnext, hhold, hfifteen⟩ :=
              physical_port_step q L i ha hc hi0 hiL _ _ he hp
            have hsub : L - (i + 1) + 1 = L - i := by omega
            have hpnext' : Port t (q ((i + 1) - 1)) (carry q (i + 1))
                (carry q (L - (i + 1) + 1)) := by
              simpa only [Nat.add_sub_cancel, hsub] using hpnext
            obtain ⟨hnotHold, hnotTail⟩ :=
              ih (i + 1) _ (by omega) (by omega) (by omega) hpnext' ht
            constructor
            · intro hs
              exact hnotHold (hhold hs)
            · intro hmem
              change 15 ∈ nextColumns q L i ::
                word (nextColumns q L) (i + 1) n at hmem
              rcases List.mem_cons.mp hmem with hhead | htail
              · exact hnotHold (hfifteen hhead.symm)
              · exact hnotTail htail

private theorem positive_blocks_head (a : Nat) (xs : List Nat)
    (hb : Blocks (a :: xs)) (ha : 0 < a) : a = 5 := by
  cases hb with
  | zero _ => omega
  | short _ => rfl
  | long _ _ => rfl

private theorem walk_after_five (xs : List Nat)
    (h : Walk Phase.quiet (5 :: xs) Phase.quiet) :
    Walk Phase.rise xs Phase.quiet := by
  cases h with
  | cons he ht =>
      cases he
      exact ht

private theorem initial_port (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hc : carry q L = 1)
    (hroot : nextColumns q L 0 = 5) :
    Port Phase.rise (q (1 - 1)) (carry q 1) (carry q (L - 1 + 1)) := by
  have hb := carry_bounded q L ha.2.2.1 1 (by have := ha.1; omega)
  have hrow := next_column_overflow_outer q L ha.1 hc
  have hcases : q 0 = 4 ∨ q 0 = 14 := by omega
  have hq : q 0 = 14 := by
    rcases hcases with hfour | hfourteen
    · have hzero := NormalizationBridge.outer_small_no_overflow q L ha (by omega)
      omega
    · exact hfourteen
  have hfirst : carry q 1 = 1 := by omega
  have hindex : L - 1 + 1 = L := by have := ha.1; omega
  change Port Phase.rise (q 0) (carry q 1) (carry q (L - 1 + 1))
  rw [hindex]
  exact Or.inr ⟨hq, hfirst, hc⟩

private theorem shortBlocks_no_fifteen (xs : List Nat) (hb : ShortBlocks xs) :
    15 ∉ xs := by
  induction hb with
  | nil => simp
  | zero _ ih =>
      intro h
      rcases List.mem_cons.mp h with h | h
      · omega
      · exact ih h
  | short _ ih =>
      intro h
      simp only [List.mem_cons] at h
      rcases h with h | h | h | h
      · omega
      · omega
      · omega
      · exact ih h

private theorem blocks_without_fifteen (xs : List Nat) (hb : Blocks xs) :
    15 ∉ xs → ShortBlocks xs := by
  induction hb with
  | nil =>
      intro _
      exact ShortBlocks.nil
  | zero _ ih =>
      intro hn
      apply ShortBlocks.zero
      apply ih
      intro hm
      exact hn (List.mem_cons_of_mem 0 hm)
  | short _ ih =>
      intro hn
      apply ShortBlocks.short
      apply ih
      intro hm
      exact hn (List.mem_cons_of_mem 5
        (List.mem_cons_of_mem 10 (List.mem_cons_of_mem 5 hm)))
  | long _ _ _ =>
      intro hn
      exact False.elim (hn (by simp))

/-- A uniform barrier at the previous actual overflow. Every long block,
wherever it would occur in the complete word, is excluded. The remaining
short-block sublanguage is not asserted to be empty or unreachable. -/
theorem overflow_predecessor_short_blocks (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hc : carry q L = 1)
    (hb : Blocks (word (nextColumns q L) 0 (L + 1))) :
    ShortBlocks (word (nextColumns q L) 0 (L + 1)) := by
  have hnext := NormalizationBridge.admissible_next q L ha
  have hroot : nextColumns q L 0 = 5 :=
    positive_blocks_head (nextColumns q L 0) (word (nextColumns q L) 1 L)
      hb hnext.2.1
  have hwalk := (blocks_iff_closed_walk _).mp hb
  change Walk Phase.quiet (nextColumns q L 0 ::
    word (nextColumns q L) 1 L) Phase.quiet at hwalk
  rw [hroot] at hwalk
  have htail := walk_after_five _ hwalk
  have hp := initial_port q L ha hc hroot
  have hinfo := closed_walk_no_fifteen q L ha hc L 1 Phase.rise
    (by omega) ha.1 (by omega) hp htail
  apply blocks_without_fifteen _ hb
  intro hmem
  change 15 ∈ nextColumns q L 0 :: word (nextColumns q L) 1 L at hmem
  rcases List.mem_cons.mp hmem with hhead | htail'
  · omega
  · exact hinfo.2 htail'

/-- If a genuine next-orbit Blocks word contains a long-block symbol15,
its immediately preceding addition must have no overflow. The same
computed output is retained as its canonical digit witness. -/
theorem actual196_long_block_entry_no_overflow
    (k L : Nat) (d : Nat → Nat)
    (hcan : Canonical (Lychrel196.orbit 196 k) d L)
    (hb : Blocks (word (nextColumns (columnSum d L) L) 0
      (nextWidth (columnSum d L) L)))
    (hlong : 15 ∈ word (nextColumns (columnSum d L) L) 0
      (nextWidth (columnSum d L) L)) :
    carry (columnSum d L) L = 0 ∧
      Canonical (Lychrel196.orbit 196 (k + 1))
        (output (columnSum d L)) L := by
  let q := columnSum d L
  have ha : Admissible L q :=
    NormalizationBridge.canonical_admissible (Lychrel196.orbit 196 k) d L hcan
  rcases actual_overflow_cases d L hcan.2.1 with hzero | hone
  · exact ⟨hzero,
      canonical_next_no_overflow (Lychrel196.orbit 196 k) d L hcan hzero⟩
  · change carry q L = 1 at hone
    have hwidth : nextWidth q L = L + 1 := by
      simp only [nextWidth, hone, Nat.one_ne_zero, if_false]
    have hb' : Blocks (word (nextColumns q L) 0 (L + 1)) := by
      change Blocks (word (nextColumns q L) 0 (nextWidth q L)) at hb
      simpa only [hwidth] using hb
    have hm : 15 ∈ word (nextColumns q L) 0 (L + 1) := by
      change 15 ∈ word (nextColumns q L) 0 (nextWidth q L) at hlong
      simpa only [hwidth] using hlong
    exact False.elim
      ((shortBlocks_no_fifteen _ (overflow_predecessor_short_blocks q L ha hone hb')) hm)

/-- Same ordinary orbit, three successive additions. If the first and
last additions overflow and the last result is a palindrome, the complete
intermediate word at k+1 has only zero and short blocks. The middle clock
and full grammar come from the existing physical frontier theorem. -/
theorem actual196_three_step_overflow_short_blocks
    (k L : Nat) (d : Nat → Nat)
    (hcan : Canonical (Lychrel196.orbit 196 k) d L)
    (hfirst : carry (columnSum d L) L = 1)
    (hpal : Lychrel196.Palindrome (Lychrel196.orbit 196 (k + 3)))
    (hfinal : carry
      (nextColumns (nextColumns (columnSum d L) L) (L + 1))
      (nextWidth (nextColumns (columnSum d L) L) (L + 1)) = 1) :
    ShortBlocks (word (nextColumns (columnSum d L) L) 0 (L + 1)) := by
  let q := columnSum d L
  change carry q L = 1 at hfirst
  have ha : Admissible L q :=
    NormalizationBridge.canonical_admissible (Lychrel196.orbit 196 k) d L hcan
  have he : Canonical (Lychrel196.orbit 196 (k + 1))
      (extended q L) (L + 1) :=
    canonical_next_overflow (Lychrel196.orbit 196 k) d L hcan hfirst
  have hword : columnSum (extended q L) (L + 1) = nextColumns q L := by
    funext i
    simp only [nextColumns, hfirst, Nat.one_ne_zero, if_false]
  have hpal' : Lychrel196.Palindrome
      (Lychrel196.orbit 196 ((k + 1) + 2)) := by
    simpa only [Nat.add_assoc] using hpal
  have hfinal' : carry
      (nextColumns (columnSum (extended q L) (L + 1)) (L + 1))
      (nextWidth (columnSum (extended q L) (L + 1)) (L + 1)) = 1 := by
    rw [hword]
    exact hfinal
  have hb := actual196_overflow_source_blocks (k + 1) (L + 1)
    (extended q L) he hpal' hfinal'
  rw [hword] at hb
  exact overflow_predecessor_short_blocks q L ha hfirst hb


/-- Public source-word information already implicit in the physical Port
invariant. The closed suffix excludes the nonreturning hold port. -/
private theorem return_port_info (s : Phase) (v a b : Nat)
    (hp : Port s v a b) (hs : s ≠ Phase.hold) :
    (v = 0 ∨ v = 5 ∨ v = 9 ∨ v = 14) ∧ a = b := by
  cases s with
  | quiet => simp only [Port] at hp; omega
  | rise => simp only [Port] at hp; omega
  | fall => simp only [Port] at hp; omega
  | hold => exact False.elim (hs rfl)

private theorem closed_walk_source_info (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hc : carry q L = 1) :
    ∀ n i s, 0 < i → i ≤ L → i + n = L + 1 →
      Port s (q (i - 1)) (carry q i) (carry q (L - i + 1)) →
      Walk s (word (nextColumns q L) i n) Phase.quiet →
      ∀ j, i ≤ j → j < L →
        (q j = 0 ∨ q j = 5 ∨ q j = 9 ∨ q j = 14) ∧
          carry q (j + 1) = carry q (L - j) := by
  intro n
  induction n with
  | zero =>
      intro i s _hi0 hi hlen _hp _hw j hj hjL
      omega
  | succ n ih =>
      intro i s hi0 hi hlen hp hw j hj hjL
      have hiL : i < L := by omega
      change Walk s (nextColumns q L i ::
        word (nextColumns q L) (i + 1) n) Phase.quiet at hw
      cases hw with
      | cons he ht =>
          rename_i t
          obtain ⟨hpnext,_hhold,_hfifteen⟩ :=
            physical_port_step q L i ha hc hi0 hiL _ _ he hp
          have hsub : L - (i + 1) + 1 = L - i := by omega
          have hpnext' : Port t (q ((i + 1) - 1)) (carry q (i + 1))
              (carry q (L - (i + 1) + 1)) := by
            simpa only [Nat.add_sub_cancel,hsub] using hpnext
          by_cases hji : j = i
          · subst j
            have hclosed := closed_walk_no_fifteen q L ha hc n (i + 1) _
              (by omega) (by omega) (by omega) hpnext' ht
            exact return_port_info _ _ _ _ hpnext hclosed.1
          · exact ih (i + 1) _ (by omega) (by omega) (by omega)
              hpnext' ht j (by omega) hjL

/-- Derived public interface to the earlier whole-word Port argument.
Every coefficient of the SAME overflowing source is 0,5,9 or14; its
shifted low/high carries agree. This is an interface extraction, not a
new avoidance theorem or a claim that ShortBlocks cannot occur. -/
theorem overflow_short_blocks_source_ports (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hc : carry q L = 1)
    (hb : ShortBlocks (word (nextColumns q L) 0 (L + 1))) :
    ∀ i, i < L →
      (q i = 0 ∨ q i = 5 ∨ q i = 9 ∨ q i = 14) ∧
        carry q (i + 1) = carry q (L - i) := by
  have hblocks : Blocks (word (nextColumns q L) 0 (L + 1)) := by
    have embed : ∀ xs : List Nat, ShortBlocks xs → Blocks xs := by
      intro xs hs
      induction hs with
      | nil => exact Blocks.nil
      | zero _ ih => exact Blocks.zero ih
      | short _ ih => exact Blocks.short ih
    exact embed _ hb
  have hnext := NormalizationBridge.admissible_next q L ha
  have hroot : nextColumns q L 0 = 5 :=
    positive_blocks_head (nextColumns q L 0) (word (nextColumns q L) 1 L)
      hblocks hnext.2.1
  have hwalk := (blocks_iff_closed_walk _).mp hblocks
  change Walk Phase.quiet (nextColumns q L 0 ::
    word (nextColumns q L) 1 L) Phase.quiet at hwalk
  rw [hroot] at hwalk
  have htail := walk_after_five _ hwalk
  have hp := initial_port q L ha hc hroot
  intro i hi
  by_cases hzero : i = 0
  · subst i
    have hinfo := return_port_info Phase.rise (q (1 - 1))
      (carry q 1) (carry q (L - 1 + 1)) hp (by intro h; cases h)
    have hindex : L - 1 + 1 = L := by have := ha.1; omega
    simpa only [Nat.reduceSub,Nat.zero_add,Nat.sub_zero,hindex] using hinfo
  · exact closed_walk_source_info q L ha hc L 1 Phase.rise
      (by omega) ha.1 (by omega) hp htail i (by omega) hi

#print axioms overflow_short_blocks_source_ports

#print axioms overflow_predecessor_short_blocks
#print axioms actual196_long_block_entry_no_overflow
#print axioms actual196_three_step_overflow_short_blocks

end OverflowPalindromePredecessor
