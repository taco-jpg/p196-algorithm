import P196.Foundations.LychrelDigitSums
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED. The actual Task50 return port [4,13,11,1]
has a SAME-width nongrowing predecessor [2,6,15,10].
A physical leading-pair obstruction excludes the growing alternative.
The actual obstruction includes width four; all joins and carries remain.
Twelve utility declarations are literal donor reuse without new credit.
No occurrence of a local profile or global P196 resolution is asserted.
-/

namespace P196.Actual196NongrowthAdjacency.FourThirteenElevenOneIncoming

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

private theorem growing_head_small
    (x a b y : Nat) (hy0 : 1 ≤ y) (hy9 : y ≤ 9)
    (h : GrowingHead x a b y) :
    x = y+9 ∧ a = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _he, _ht⟩
  omega

private theorem ng_zero_zero
    (x y a b : Nat) (hn : NgCell x 0 0 y a b) :
    x = y/2 ∧ a = 0 ∧ b = y%2 := by
  rcases hn with ⟨_hx,_ha,_hb,_hl,_hu,_he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem canonical_clock_width_upper
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) :
    2*W ≤ k+7 := by
  obtain ⟨e,L,he,_hl,hu⟩ := DecimalWidthGrowth.numeric196_width_bounds k
  have hwidth : W = L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) d W hcanon).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) e L he)
  omega

private theorem actual_positive_clock
    (k W : Nat) (d : Nat → Nat)
    (hc : Canonical (orbit 196 k) d W) (_hW : 5 ≤ W) : 0 < k := by
  have _hclock := canonical_clock_width_upper k W d hc
  omega

private theorem high_transition
    (p : Nat → Nat) (L i : Nat) (ha : Admissible L p) (hfit : i < L) :
    carry p (L-i) = (p i + carry p (L-(i+1)))/10 := by
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using (folded_carry_transition p L i hfit ha.2.2.2.1).2

private theorem actual_predecessor_four
    (k W : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hc : Canonical (orbit 196 k) d W) (hW : 4 ≤ W) :
    ∃ a : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) a L ∧
      Admissible L (columnSum a L) ∧ 3 ≤ L ∧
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
    have hL : 3 ≤ L := by omega
    subst W
    refine ⟨a, L, hprev, ha, hL, rfl, ?_⟩
    intro i hi
    have heq := same_canonical_columns (step (orbit 196 k)) d f
      (nextWidth (columnSum a L) L) hcur hf i hi
    exact (hcols i hi).symm.trans heq.symm

private theorem ng_zero_one_eighteen_impossible
    (x a b : Nat) (hn : NgCell x 0 1 18 a b) : False := by
  rcases hn with ⟨hx,ha,hb,hl,_hh,he⟩
  have haCases : a = 0 ∨ a = 1 := by omega
  rcases haCases with ha0 | ha1
  · rw [ha0] at hl he
    omega
  · rw [ha1] at he
    omega

/-- A physical next row cannot start with the leading pair [13,18]. -/
theorem admissible_thirteen_eighteen_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 2 ≤ L)
    (h0 : nextColumns p L 0 = 13) (h1 : nextColumns p L 1 = 18) :
    False := by
  by_cases hng : carry p L = 0
  · obtain ⟨_hp0,hl1,hh1⟩ := ng_zero_zero (p 0) 13 _ _
      (ng_cell p L 0 0 0 13 ha (by omega) hng rfl
        (by simpa only [Nat.sub_zero] using hng) h0)
    change carry p 1 = 0 at hl1
    change carry p (L-1) = 1 at hh1
    exact ng_zero_one_eighteen_impossible (p 1) _ _
      (ng_cell p L 1 0 1 18 ha (by omega) hng hl1 hh1 h1)
  · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    have hhead := growing_head p L 13 ha hg h0
    rcases hhead with ⟨hx0,hl1b,_hh1b,he0,_ht0⟩
    have hl1 : carry p 1 = 0 := by omega
    have hp0 : p 0 = 12 := by omega
    have hh1b := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
    have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
    simp only [Nat.reduceSub,hp0,hl1,Nat.add_zero,h1] at he1
    have hleft := Nat.mod_lt (p 1) (by decide : 0 < 10)
    have hright : (12+carry p (L-1))%10 ≤ 3 := by omega
    omega

/-- The physical leading-pair obstruction applies to actual rows even at width four. -/
theorem actual196_thirteen_eighteen_impossible
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)
    (h0 : columnSum d W 0 = 13) (h1 : columnSum d W 1 = 18) :
    False := by
  have hclock := canonical_clock_width_upper k W d hcanon
  have hk : 0 < k := by omega
  obtain ⟨p,L,_hcanP,ha,hL,_hnext,hjoin⟩ :=
    actual_predecessor_four k W d hk hcanon hW
  exact admissible_thirteen_eighteen_impossible (columnSum p L) L ha (by omega)
    ((hjoin 0 (by omega)).trans h0) ((hjoin 1 (by omega)).trans h1)

private theorem ng_zero_one_eleven_scalar
    (x a b : Nat) (hn : NgCell x 0 1 11 a b) :
    x = 15 ∧ a = 1 ∧ b = 1 := by
  rcases hn with ⟨hx,ha,hb,hl,_hh,he⟩
  have haCases : a = 0 ∨ a = 1 := by omega
  rcases haCases with ha0 | ha1
  · rw [ha0] at hl he
    omega
  · rw [ha1] at he
    exact ⟨by omega,ha1,by omega⟩

private theorem ng_one_one_one_scalar
    (x a b : Nat) (hn : NgCell x 1 1 1 a b) :
    x = 10 ∧ a = 1 ∧ b = 0 := by
  rcases hn with ⟨hx,ha,hb,hl,hh,he⟩
  have haCases : a = 0 ∨ a = 1 := by omega
  rcases haCases with ha0 | ha1
  · rw [ha0] at hl
    omega
  · rw [ha1] at he
    exact ⟨by omega,ha1,by omega⟩

private theorem growing_four_thirteen_prefix
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (_hL : 2 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 4) (h1 : nextColumns p L 1 = 13) :
    p 0 = 13 ∧ p 1 = 18 := by
  obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 4 (by decide) (by decide)
    (growing_head p L 4 ha hg h0)
  change p 0 = 13 at hp0
  let u := carry p (L-1)
  let v := carry p (L-2)
  have hub : u ≤ 1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hvb : v ≤ 1 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hx := ha.2.2.1 1 (by omega)
  have hback := high_transition p L 1 ha (by omega)
  change u = (p 1+v)/10 at hback
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1+carry p 1)%10+(p 0+u)%10 at he1
  rw [h1,hp0,hl1] at he1
  have hu1 : u = 1 := by
    by_cases hu0 : u = 0
    · rw [hu0] at he1
      have hmod := Nat.mod_lt (p 1+1) (by decide : 0 < 10)
      omega
    · omega
  rw [hu1] at he1 hback
  have hp1 : p 1 = 18 := by omega
  exact ⟨hp0,hp1⟩

private theorem nongrowing_four_thirteen_profile
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hng : carry p L = 0)
    (h0 : nextColumns p L 0 = 4) (h1 : nextColumns p L 1 = 13)
    (h2 : nextColumns p L 2 = 11) (h3 : nextColumns p L 3 = 1) :
    9 ≤ L ∧ [p 0,p 1,p 2,p 3] = [2,6,15,10] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,0,0,1,1] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] =
        [0,0,1,1,0] := by
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero (p 0) 4 _ _
    (ng_cell p L 0 0 0 4 ha (by omega) hng rfl
      (by simpa only [Nat.sub_zero] using hng) h0)
  change p 0 = 2 at hp0
  change carry p 1 = 0 at hl1
  change carry p (L-1) = 0 at hh1
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_zero (p 1) 13 _ _
    (ng_cell p L 1 0 0 13 ha (by omega) hng hl1 hh1 h1)
  change p 1 = 6 at hp1
  change carry p 2 = 0 at hl2
  change carry p (L-2) = 1 at hh2
  obtain ⟨hp2,hl3,hh3⟩ := ng_zero_one_eleven_scalar (p 2) _ _
    (ng_cell p L 2 0 1 11 ha (by omega) hng hl2 hh2 h2)
  change carry p 3 = 1 at hl3
  change carry p (L-3) = 1 at hh3
  obtain ⟨hp3,hl4,hh4⟩ := ng_one_one_one_scalar (p 3) _ _
    (ng_cell p L 3 1 1 1 ha (by omega) hng hl3 hh3 h3)
  change carry p 4 = 1 at hl4
  change carry p (L-4) = 0 at hh4
  have hnot4 : L ≠ 4 := by
    intro h4
    have hs := ha.2.2.2.1 0 (by omega)
    have hs03 : p 0 = p 3 := by
      simpa only [h4,Nat.reduceSub] using hs
    omega
  have hnot5 : L ≠ 5 := by
    intro h5
    have hs := ha.2.2.2.1 1 (by omega)
    have hs13 : p 1 = p 3 := by
      simpa only [h5,Nat.reduceSub] using hs
    omega
  have hnot6 : L ≠ 6 := by
    intro h6
    have hs := ha.2.2.2.1 2 (by omega)
    have hs23 : p 2 = p 3 := by
      simpa only [h6,Nat.reduceSub] using hs
    omega
  have hnot7 : L ≠ 7 := by
    intro h7
    have hc3 : carry p 3 = 0 := by
      simpa only [h7,Nat.reduceSub] using hh4
    omega
  have hnot8 : L ≠ 8 := by
    intro h8
    have hc4 : carry p 4 = 0 := by
      simpa only [h8,Nat.reduceSub] using hh4
    omega
  refine ⟨by omega,?_,?_,?_⟩
  · simp only [hp0,hp1,hp2,hp3]
  · change [0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,0,0,1,1]
    simp only [hl1,hl2,hl3,hl4]
  · simp only [hng,hh1,hh2,hh3,hh4]

/-- The actual Task50 return port has this SAME nongrowing predecessor, with every carry retained. -/
theorem actual196_four_thirteen_eleven_one_incoming
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 4) (h1 : columnSum d W 1 = 13)
    (h2 : columnSum d W 2 = 11) (h3 : columnSum d W 3 = 1) :
    9 ≤ W ∧ 0 < k ∧ (k-1) < k ∧
      ∃ p : Nat → Nat,
        Canonical (orbit 196 (k-1)) p W ∧
        Admissible W (columnSum p W) ∧
        carry (columnSum p W) W = 0 ∧
        nextWidth (columnSum p W) W = W ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum p W) W i = columnSum d W i) ∧
        [columnSum p W 0,columnSum p W 1,columnSum p W 2,columnSum p W 3] =
          [2,6,15,10] ∧
        [carry (columnSum p W) 0,carry (columnSum p W) 1,
         carry (columnSum p W) 2,carry (columnSum p W) 3,
         carry (columnSum p W) 4] = [0,0,0,1,1] ∧
        [carry (columnSum p W) W,carry (columnSum p W) (W-1),
         carry (columnSum p W) (W-2),carry (columnSum p W) (W-3),
         carry (columnSum p W) (W-4)] = [0,0,1,1,0] := by
  have hk := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hcanP,ha,hL,hnext,hjoin⟩ :=
    actual_predecessor k W d hk hcanon hW
  have ho0 := (hjoin 0 (by omega)).trans h0
  have ho1 := (hjoin 1 (by omega)).trans h1
  have ho2 := (hjoin 2 (by omega)).trans h2
  have ho3 := (hjoin 3 (by omega)).trans h3
  have hng : carry (columnSum p L) L = 0 := by
    by_cases hz : carry (columnSum p L) L = 0
    · exact hz
    · have hb := carry_bounded (columnSum p L) L ha.2.2.1 L (Nat.le_refl L)
      have hg : carry (columnSum p L) L = 1 := by omega
      obtain ⟨hp0,hp1⟩ := growing_four_thirteen_prefix
        (columnSum p L) L ha (by omega) hg ho0 ho1
      exact False.elim
        (actual196_thirteen_eighteen_impossible (k-1) L p hcanP hL hp0 hp1)
  have hLW : L = W := by
    simpa only [nextWidth,if_pos hng] using hnext
  subst L
  obtain ⟨hW9,hrow,hlo,hhi⟩ := nongrowing_four_thirteen_profile
    (columnSum p W) W ha (by omega) hng ho0 ho1 ho2 ho3
  exact ⟨hW9,hk,by omega,p,hcanP,ha,hng,hnext,hjoin,hrow,hlo,hhi⟩

#print axioms admissible_thirteen_eighteen_impossible
#print axioms actual196_thirteen_eighteen_impossible
#print axioms actual196_four_thirteen_eleven_one_incoming

end P196.Actual196NongrowthAdjacency.FourThirteenElevenOneIncoming
