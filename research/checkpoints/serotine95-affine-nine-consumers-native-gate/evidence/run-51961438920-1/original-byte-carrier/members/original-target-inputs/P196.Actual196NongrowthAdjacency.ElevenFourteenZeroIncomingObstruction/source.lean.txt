import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.ElevenFourteenZeroIncomingObstruction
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

private theorem ng_zero_third_impossible
    (x a b : Nat) (h : NgCell x 1 0 0 a b) : False := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  omega

theorem admissible_eleven_fourteen_zero_impossible
    (p : Nat → Nat) (L : Nat)
    (ha : Admissible L p) (hL : 3 ≤ L)
    (h0 : nextColumns p L 0 = 11)
    (h1 : nextColumns p L 1 = 14)
    (h2 : nextColumns p L 2 = 0) : False := by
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
  obtain ⟨_hp0,hl1,hh1⟩ := ng_eleven_head _ _ _
    (ng_cell p L 0 0 0 11 ha (by omega) hng hl0 hh0 h0)
  obtain ⟨_hp1,hl2,hh2⟩ := ng_fourteen_second _ _ _
    (ng_cell p L 1 0 1 14 ha (by omega) hng hl1 hh1 h1)
  exact ng_zero_third_impossible _ _ _
    (ng_cell p L 2 1 0 0 ha (by omega) hng hl2 hh2 h2)

theorem actual196_eleven_fourteen_zero_impossible
    (k W : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hc : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)
    (h0 : columnSum d W 0 = 11)
    (h1 : columnSum d W 1 = 14)
    (h2 : columnSum d W 2 = 0) : False := by
  have hW5 : 5 ≤ W := by
    by_cases hfour : W = 4
    · have hs := columnSum_symmetric d W 1 (by omega)
      have hi : W-1-1 = 2 := by omega
      rw [hi,h1,h2] at hs
      omega
    · omega
  obtain ⟨a,L,_hprev,ha,hL,_hwidth,hcols⟩ :=
    actual_predecessor k W d hk hc hW5
  exact admissible_eleven_fourteen_zero_impossible (columnSum a L) L ha
    (by omega) ((hcols 0 (by omega)).trans h0)
    ((hcols 1 (by omega)).trans h1) ((hcols 2 (by omega)).trans h2)

theorem actual196_eleven_five_low_incoming_bit_constraint
    (k W z v h : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hc : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)
    (hz : z ≤ 1)
    (h0 : columnSum d W 0 = 11)
    (h1 : columnSum d W 1 = 5+9*z)
    (h2 : columnSum d W 2 = v+9*h) : z ≤ v+h := by
  by_cases hs : z ≤ v+h
  · exact hs
  · have hz1 : z = 1 := by omega
    have hv0 : v = 0 := by omega
    have hh0 : h = 0 := by omega
    have hout1 : columnSum d W 1 = 14 := by
      simpa only [hz1,Nat.reduceMul,Nat.reduceAdd] using h1
    have hout2 : columnSum d W 2 = 0 := by
      simpa only [hv0,hh0,Nat.reduceMul,Nat.reduceAdd] using h2
    exact False.elim (actual196_eleven_fourteen_zero_impossible k W d hk hc hW
      h0 hout1 hout2)

#print axioms P196.Actual196NongrowthAdjacency.ElevenFourteenZeroIncomingObstruction.admissible_eleven_fourteen_zero_impossible
#print axioms P196.Actual196NongrowthAdjacency.ElevenFourteenZeroIncomingObstruction.actual196_eleven_fourteen_zero_impossible
#print axioms P196.Actual196NongrowthAdjacency.ElevenFourteenZeroIncomingObstruction.actual196_eleven_five_low_incoming_bit_constraint

end P196.Actual196NongrowthAdjacency.ElevenFourteenZeroIncomingObstruction
