import P196.Foundations.LychrelDigitSums
import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal

namespace P196.Actual196NongrowthAdjacency.ElevenFourteenOneIncomingObstruction
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def NgCell (x lo hi y a b : Nat) : Prop :=
  x ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1 ∧
  a = (x + lo) / 10 ∧ hi = (x + b) / 10 ∧
  y + 10 * (a + hi) = 2 * x + lo + b

private theorem ng_cell
    (p : Nat → Nat) (L i lo hi y : Nat)
    (ha : Admissible L p) (hfit : i < L) (hng : carry p L = 0)
    (hl : carry p i = lo) (hh : carry p (L-i) = hi)
    (hy : nextColumns p L i = y) :
    NgCell (p i) lo hi y (carry p (i+1)) (carry p (L-(i+1))) := by
  have hind : L-1-i = L-(i+1) := by omega
  have ht := folded_carry_transition p L i hfit ha.2.2.2.1
  have he := next_column_no_overflow p L i hfit ha.2.2.2.1 hng
  refine ⟨ha.2.2.1 i hfit,
    carry_bounded p L ha.2.2.1 (i+1) (by omega),
    carry_bounded p L ha.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1)), ?_, ?_, ?_⟩
  · simpa only [hl] using ht.1
  · simpa only [hind, hh] using ht.2
  · simpa only [hind, hl, hh, hy] using he

private def GrowingHead (x a b y : Nat) : Prop :=
  x ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1 ∧
  y + 10*a = x+1 ∧ 1 = (x+b)/10

private theorem growing_head
    (p : Nat → Nat) (L y : Nat) (ha : Admissible L p)
    (hg : carry p L = 1) (hy : nextColumns p L 0 = y) :
    GrowingHead (p 0) (carry p 1) (carry p (L-1)) y := by
  have ht := (folded_carry_transition p L 0 ha.1 ha.2.2.2.1).2
  have he := next_column_overflow_outer p L ha.1 hg
  refine ⟨ha.2.2.1 0 ha.1,
    carry_bounded p L ha.2.2.1 1 ha.1,
    carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1), ?_, ?_⟩
  · simpa only [hy] using he
  · simpa only [Nat.sub_zero, hg] using ht

private theorem growing_emission
    (p : Nat → Nat) (L i : Nat) (ha : Admissible L p)
    (hi : 0 < i) (hfit : i < L) (hg : carry p L = 1) :
    nextColumns p L i =
      (p i + carry p i)%10 + (p (i-1) + carry p (L-i))%10 := by
  have hprev : i-1 < L := by omega
  have hdelay := folded_delay_update p L (i-1) hprev ha.2.2.2.1
  have hi1 : i-1+1 = i := by omega
  have hi2 : L-1-(i-1) = L-i := by omega
  rw [hi1, hi2] at hdelay
  have he := folded_emission_overflow p L i hfit hg
  rw [hdelay] at he
  exact he

private theorem same_canonical_columns
    (n : Nat) (d e : Nat → Nat) (L : Nat)
    (hd : Canonical n d L) (he : Canonical n e L) :
    ∀ i : Nat, i < L → columnSum d L i = columnSum e L i := by
  have heq := value_injective d e L hd.2.1 he.2.1
    (hd.2.2.2.trans he.2.2.2.symm)
  intro i hi
  have hm : L - 1 - i < L := by omega
  simp only [columnSum, reflected, heq i hi, heq (L - 1 - i) hm]

private theorem actual_predecessor
    (k W : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hc : Canonical (orbit 196 k) d W) (hW : 5 ≤ W) :
    ∃ a : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) a L ∧
      Admissible L (columnSum a L) ∧ 4 ≤ L ∧
      nextWidth (columnSum a L) L = W ∧
      ∀ i : Nat, i < W →
        nextColumns (columnSum a L) L i = columnSum d W i := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨a, L, hprev⟩ := canonical_exists (orbit 196 k)
      (DecimalDigits.orbit_positive 196 (by decide) k)
    have ha : Admissible L (columnSum a L) :=
      NormalizationBridge.canonical_admissible (orbit 196 k) a L hprev
    obtain ⟨f, hf, hcols⟩ :=
      representation_next (orbit 196 k) a (columnSum a L) L hprev (fun _ _ => rfl)
    have hcur : Canonical (step (orbit 196 k)) d W := hc
    have hwidth : W = nextWidth (columnSum a L) L :=
      (DecimalQuantitativeMass.decimalLength_of_canonical
        (step (orbit 196 k)) d W hcur).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical
        (step (orbit 196 k)) f (nextWidth (columnSum a L) L) hf)
    have hmax : nextWidth (columnSum a L) L ≤ L+1 := by
      unfold nextWidth
      split <;> omega
    have hL : 4 ≤ L := by omega
    subst W
    refine ⟨a, L, hprev, ha, hL, rfl, ?_⟩
    intro i hi
    have heq := same_canonical_columns (step (orbit 196 k)) d f
      (nextWidth (columnSum a L) L) hcur hf i hi
    exact (hcols i hi).symm.trans heq.symm

private theorem ng_0_0_2
    (x a b : Nat) (h : NgCell x 0 0 2 a b) :
    x = 1 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem growing_head_small
    (x a b y : Nat) (hy0 : 1 ≤ y) (hy9 : y ≤ 9)
    (h : GrowingHead x a b y) :
    x = y+9 ∧ a = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _he, _ht⟩
  omega

private theorem ng_eleven_head
    (x a b : Nat) (h : NgCell x 0 0 11 a b) :
    x = 5 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  omega

private theorem ng_fourteen_second
    (x a b : Nat) (h : NgCell x 0 1 14 a b) :
    x = 17 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  omega

private theorem ng_one_third
    (x a b : Nat) (h : NgCell x 1 0 1 a b) :
    x = 0 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  omega

private theorem ng_five_head
    (x a b : Nat) (h : NgCell x 0 0 5 a b) :
    x = 2 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  omega

private theorem ng_seventeen_second
    (x a b : Nat) (h : NgCell x 0 1 17 a b) :
    x = 18 ∧ a = 1 ∧ b = 1 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  omega

private theorem ng_zero_after_ones
    (x a b : Nat) (h : NgCell x 1 1 0 a b) :
    x = 9 ∧ a = 1 ∧ b = 1 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  omega

private theorem ng_eighteen_second
    (x a b : Nat) (h : NgCell x 0 0 18 a b) :
    x = 9 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  omega

private theorem ng_nine_third
    (x a b : Nat) (h : NgCell x 0 0 9 a b) :
    x = 4 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  omega

private theorem growing_small_second_bound
    (p : Nat → Nat) (L y : Nat) (ha : Admissible L p) (hL : 2 ≤ L)
    (hy0 : 1 ≤ y) (hy9 : y ≤ 9) (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = y) :
    nextColumns p L 1 ≤ y+9 := by
  obtain ⟨hp0,_hl1⟩ := growing_head_small _ _ _ _ hy0 hy9
    (growing_head p L y ha hg h0)
  have hh := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have he := growing_emission p L 1 ha (by omega) (by omega) hg
  simp only [Nat.sub_self,hp0] at he
  have hm := Nat.mod_lt (p 1 + carry p 1) (by decide : 0 < 10)
  omega

private theorem admissible_eleven_fourteen_one_predecessor
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 3 ≤ L)
    (h0 : nextColumns p L 0 = 11)
    (h1 : nextColumns p L 1 = 14)
    (h2 : nextColumns p L 2 = 1) :
    carry p L = 0 ∧ p 0 = 5 ∧ p 1 = 17 ∧ p 2 = 0 := by
  have hl0 : carry p 0 = 0 := rfl
  have hng : carry p L = 0 := by
    by_cases hn : carry p L = 0
    · exact hn
    · have hcb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
      have hg : carry p L = 1 := by omega
      have he := next_column_overflow_outer p L ha.1 hg
      rw [h0] at he
      have hl1 : carry p 1 = p 0 / 10 := by
        simpa only [Nat.zero_add,hl0,Nat.add_zero] using
          (folded_carry_transition p L 0 ha.1 ha.2.2.2.1).1
      omega
  have hh0 : carry p (L-0) = 0 := by
    simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_eleven_head _ _ _
    (ng_cell p L 0 0 0 11 ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1,hl2,hh2⟩ := ng_fourteen_second _ _ _
    (ng_cell p L 1 0 1 14 ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2,_hl3,_hh3⟩ := ng_one_third _ _ _
    (ng_cell p L 2 1 0 1 ha (by omega) hng hl2 hh2 h2)
  exact ⟨hng,hp0,hp1,hp2⟩

private theorem admissible_five_seventeen_zero_predecessor
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 3 ≤ L)
    (h0 : nextColumns p L 0 = 5)
    (h1 : nextColumns p L 1 = 17)
    (h2 : nextColumns p L 2 = 0) :
    carry p L = 0 ∧ p 0 = 2 ∧ p 1 = 18 ∧ p 2 = 9 := by
  have hl0 : carry p 0 = 0 := rfl
  have hng : carry p L = 0 := by
    by_cases hn : carry p L = 0
    · exact hn
    · have hcb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
      have hg : carry p L = 1 := by omega
      have hbound := growing_small_second_bound p L 5 ha (by omega)
        (by decide) (by decide) hg h0
      rw [h1] at hbound
      omega
  have hh0 : carry p (L-0) = 0 := by
    simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_five_head _ _ _
    (ng_cell p L 0 0 0 5 ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1,hl2,hh2⟩ := ng_seventeen_second _ _ _
    (ng_cell p L 1 0 1 17 ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2,_hl3,_hh3⟩ := ng_zero_after_ones _ _ _
    (ng_cell p L 2 1 1 0 ha (by omega) hng hl2 hh2 h2)
  exact ⟨hng,hp0,hp1,hp2⟩

private theorem admissible_two_eighteen_nine_predecessor
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 3 ≤ L)
    (h0 : nextColumns p L 0 = 2)
    (h1 : nextColumns p L 1 = 18)
    (h2 : nextColumns p L 2 = 9) :
    carry p L = 0 ∧ p 0 = 1 ∧ p 1 = 9 ∧ p 2 = 4 := by
  have hl0 : carry p 0 = 0 := rfl
  have hng : carry p L = 0 := by
    by_cases hn : carry p L = 0
    · exact hn
    · have hcb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
      have hg : carry p L = 1 := by omega
      have hbound := growing_small_second_bound p L 2 ha (by omega)
        (by decide) (by decide) hg h0
      rw [h1] at hbound
      omega
  have hh0 : carry p (L-0) = 0 := by
    simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_0_0_2 _ _ _
    (ng_cell p L 0 0 0 2 ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1,hl2,hh2⟩ := ng_eighteen_second _ _ _
    (ng_cell p L 1 0 0 18 ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2,_hl3,_hh3⟩ := ng_nine_third _ _ _
    (ng_cell p L 2 0 0 9 ha (by omega) hng hl2 hh2 h2)
  exact ⟨hng,hp0,hp1,hp2⟩

theorem actual196_eleven_fourteen_one_impossible
    (k W : Nat) (d : Nat → Nat)
    (hk : 3 ≤ k) (hc : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)
    (h0 : columnSum d W 0 = 11)
    (h1 : columnSum d W 1 = 14)
    (h2 : columnSum d W 2 = 1) : False := by
  have hW5 : 5 ≤ W := by
    by_cases hfour : W = 4
    · have hs := columnSum_symmetric d W 1 (by omega)
      have hi : W-1-1 = 2 := by omega
      rw [hi,h1,h2] at hs
      omega
    · omega
  obtain ⟨a,L,hac,haa,hL,haW,haCols⟩ :=
    actual_predecessor k W d (by omega) hc hW5
  obtain ⟨hang,ha0,ha1,ha2⟩ :=
    admissible_eleven_fourteen_one_predecessor (columnSum a L) L haa (by omega)
      ((haCols 0 (by omega)).trans h0)
      ((haCols 1 (by omega)).trans h1)
      ((haCols 2 (by omega)).trans h2)
  have hLW : L = W := by
    simpa only [nextWidth,if_pos hang] using haW
  have hL5 : 5 ≤ L := by omega
  obtain ⟨b,M,hbc,hba,hM,hbL,hbCols⟩ :=
    actual_predecessor (k-1) L a (by omega) hac hL5
  obtain ⟨hbng,hb0,hb1,hb2⟩ :=
    admissible_five_seventeen_zero_predecessor (columnSum b M) M hba (by omega)
      ((hbCols 0 (by omega)).trans ha0)
      ((hbCols 1 (by omega)).trans ha1)
      ((hbCols 2 (by omega)).trans ha2)
  have hML : M = L := by
    simpa only [nextWidth,if_pos hbng] using hbL
  have hM5 : 5 ≤ M := by omega
  obtain ⟨c,N,hcc,hca,hN,_hcM,hcCols⟩ :=
    actual_predecessor ((k-1)-1) M b (by omega) hbc hM5
  obtain ⟨_hcng,hc0,hc1,hc2⟩ :=
    admissible_two_eighteen_nine_predecessor (columnSum c N) N hca (by omega)
      ((hcCols 0 (by omega)).trans hb0)
      ((hcCols 1 (by omega)).trans hb1)
      ((hcCols 2 (by omega)).trans hb2)
  have htail := Actual196OuterOneGlobal.actual196_outer_one_tail
    (((k-1)-1)-1) c N hcc hc0
  have hbound := (htail.2.2.2 (by omega)).1
  omega

#print axioms P196.Actual196NongrowthAdjacency.ElevenFourteenOneIncomingObstruction.actual196_eleven_fourteen_one_impossible

end P196.Actual196NongrowthAdjacency.ElevenFourteenOneIncomingObstruction
