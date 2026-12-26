import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.NineEighteenAffineIncomingProfile
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! Exact incoming cover for [9,18,2+f+9e]. The carry constraints force e=1
and a growing predecessor [18,18,2+f+9v]. Actual canonical history, complete
column joins, widths and all retained cuts are explicit. Native pending. -/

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


private theorem high_transition
    (p : Nat → Nat) (L i : Nat) (ha : Admissible L p) (hfit : i < L) :
    carry p (L-i) = (p i + carry p (L-(i+1)))/10 := by
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using (folded_carry_transition p L i hfit ha.2.2.2.1).2


private theorem ng_0_0_9
    (x a b : Nat) (h : NgCell x 0 0 9 a b) :
    x = 4 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega


private theorem growing_head_nine
    (x a b : Nat) (h : GrowingHead x a b 9) :
    x = 18 ∧ a = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _he, _ht⟩
  omega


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


private theorem ng_0_1_eighteen_impossible
    (x a b : Nat) (h : NgCell x 0 1 18 a b) : False := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega


private theorem growing_eighteen_second
    (x b c : Nat) (hx : x ≤ 18) (hb : b ≤ 1) (hc : c ≤ 1)
    (hback : b = (x+c)/10)
    (hout : (x+1)%10 + (18+b)%10 = 18) :
    x = 18 ∧ b = 1 := by
  have hcases : b = 0 ∨ b = 1 := by omega
  rcases hcases with rfl | rfl
  · omega
  · exact ⟨by omega, rfl⟩

private theorem growing_affine_third
    (x b c f e : Nat)
    (hx : x ≤ 18) (hb : b ≤ 1) (hc : c ≤ 1) (hf : f ≤ 1) (he : e ≤ 1)
    (hback : b = (x+c)/10)
    (hout : (x+1)%10 + (18+b)%10 = 2+f+9*e) :
    e = 1 ∧ x = 2+f+9*b ∧ (x+1)/10 = b := by
  have hcases : b = 0 ∨ b = 1 := by omega
  rcases hcases with rfl | rfl
  · have he1 : e = 1 := by omega
    exact ⟨he1, by omega, by omega⟩
  · have he1 : e = 1 := by omega
    exact ⟨he1, by omega, by omega⟩

theorem admissible_nine_eighteen_affine_incoming
    (p : Nat → Nat) (L f e : Nat)
    (ha : Admissible L p) (hL : 3 ≤ L) (hf : f ≤ 1) (he : e ≤ 1)
    (h0 : nextColumns p L 0 = 9) (h1 : nextColumns p L 1 = 18)
    (h2 : nextColumns p L 2 = 2+f+9*e) :
    e = 1 ∧ carry p L = 1 ∧
    ∃ v w : Nat, v ≤ 1 ∧ w ≤ 1 ∧
      [p 0,p 1,p 2] = [18,18,2+f+9*v] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3] = [0,1,1,v] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] = [1,1,v,w] := by
  have hl0 : carry p 0 = 0 := rfl
  have hg : carry p L = 1 := by
    have hbit := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    by_cases hng : carry p L = 0
    · obtain ⟨_hp0,hl1,hh1⟩ := ng_0_0_9 _ _ _
        (ng_cell p L 0 0 0 9 ha (by omega) hng hl0
          (by simpa only [Nat.sub_zero] using hng) h0)
      exact False.elim (ng_0_1_eighteen_impossible _ _ _
        (ng_cell p L 1 0 1 18 ha (by omega) hng hl1 hh1 h1))
    · omega
  obtain ⟨hp0,hl1⟩ := growing_head_nine
    (p 0) (carry p 1) (carry p (L-1)) (growing_head p L 9 ha hg h0)
  have hb := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hc := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hd := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1 + carry p 1)%10 + (p 0 + carry p (L-1))%10 at he1
  rw [h1,hp0,hl1] at he1
  obtain ⟨hp1,hh1⟩ := growing_eighteen_second
    (p 1) (carry p (L-1)) (carry p (L-2))
    (ha.2.2.1 1 (by omega)) hb hc
    (high_transition p L 1 ha (by omega)) he1.symm
  have hl2 : carry p 2 = 1 := by
    have ht := (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).1
    rw [hp1,hl1] at ht
    exact ht
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 =
    (p 2 + carry p 2)%10 + (p 1 + carry p (L-2))%10 at he2
  rw [h2,hp1,hl2] at he2
  obtain ⟨heOne,hp2,hdiv⟩ := growing_affine_third
    (p 2) (carry p (L-2)) (carry p (L-3)) f e
    (ha.2.2.1 2 (by omega)) hc hd hf he
    (high_transition p L 2 ha (by omega)) he2.symm
  have hl3 : carry p 3 = carry p (L-2) := by
    have ht := (folded_carry_transition p L 2 (by omega) ha.2.2.2.1).1
    rw [hl2] at ht
    exact ht.trans hdiv
  exact ⟨heOne,hg,carry p (L-2),carry p (L-3),hc,hd,
    by simp only [hp0,hp1,hp2],
    by simp only [hl0,hl1,hl2,hl3],
    by simp only [hg,hh1]⟩

theorem actual196_nine_eighteen_affine_incoming_profile
    (k W f e : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hcanon : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)
    (hf : f ≤ 1) (he : e ≤ 1)
    (h0 : columnSum d W 0 = 9) (h1 : columnSum d W 1 = 18)
    (h2 : columnSum d W 2 = 2+f+9*e) :
    e = 1 ∧
    ∃ a : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) a L ∧
      Admissible L (columnSum a L) ∧ 4 ≤ L ∧
      nextWidth (columnSum a L) L = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum a L) L i = columnSum d W i) ∧
      carry (columnSum a L) L = 1 ∧ L+1 = W ∧
      ∃ v w : Nat, v ≤ 1 ∧ w ≤ 1 ∧
        [(columnSum a L) 0,(columnSum a L) 1,(columnSum a L) 2] = [18,18,2+f+9*v] ∧
        [carry (columnSum a L) 0,carry (columnSum a L) 1,
         carry (columnSum a L) 2,carry (columnSum a L) 3] = [0,1,1,v] ∧
        [carry (columnSum a L) L,carry (columnSum a L) (L-1),
         carry (columnSum a L) (L-2),carry (columnSum a L) (L-3)] = [1,1,v,w] := by
  have hW5 : 5 ≤ W := by
    by_cases hfour : W = 4
    · have hs := columnSum_symmetric d W 1 (by omega)
      have hi : W-1-1 = 2 := by omega
      rw [hi,h1,h2] at hs
      omega
    · omega
  obtain ⟨a,L,hprev,ha,hL,hwidth,hcols⟩ :=
    actual_predecessor k W d hk hcanon hW5
  obtain ⟨heOne,hg,v,w,hv,hw,hp,hl,hh⟩ :=
    admissible_nine_eighteen_affine_incoming
      (columnSum a L) L f e ha (by omega) hf he
      ((hcols 0 (by omega)).trans h0)
      ((hcols 1 (by omega)).trans h1)
      ((hcols 2 (by omega)).trans h2)
  have hLG : L+1 = W := by
    simpa only [nextWidth,hg,Nat.one_ne_zero,if_false] using hwidth
  exact ⟨heOne,a,L,hprev,ha,hL,hwidth,hcols,hg,hLG,v,w,hv,hw,hp,hl,hh⟩

#print axioms P196.Actual196NongrowthAdjacency.NineEighteenAffineIncomingProfile.admissible_nine_eighteen_affine_incoming
#print axioms P196.Actual196NongrowthAdjacency.NineEighteenAffineIncomingProfile.actual196_nine_eighteen_affine_incoming_profile
end P196.Actual196NongrowthAdjacency.NineEighteenAffineIncomingProfile
