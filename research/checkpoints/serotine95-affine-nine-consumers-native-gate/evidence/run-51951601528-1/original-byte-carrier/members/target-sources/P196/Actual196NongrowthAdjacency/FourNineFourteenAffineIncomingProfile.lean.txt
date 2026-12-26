import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.FourNineFourteenAffineIncomingProfile
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! SAME-canonical incoming cover for [4,9+5b,10+2v+(1-b)fv].
All predecessor digits, widths and carry cuts remain attached to one actual
orbit196 predecessor. Source-only; native verification is pending. -/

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

private theorem ng_0_0_4 (x a b : Nat)
    (h : NgCell x 0 0 4 a b) :
    x = 2 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem growing_head_four (x a b : Nat) (h : GrowingHead x a b 4) :
    x = 13 ∧ a = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _he, _ht⟩
  omega

private theorem nongrowing_affine_second
    (x a z b : Nat) (hb : b ≤ 1)
    (h : NgCell x 0 0 (9+5*b) a z) :
    x = 4+3*b ∧ a = 0 ∧ z = 1-b := by
  rcases h with ⟨_hx,_ha,_hz,_hl,_hh,_he⟩
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases hbCases with rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Nat.zero_add, Nat.add_zero, Nat.zero_mul, Nat.one_mul,
      Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at * <;> omega

private theorem nongrowing_affine_third
    (x a z b f v : Nat) (hb : b ≤ 1) (hf : f ≤ 1) (hv : v ≤ 1)
    (h : NgCell x 0 (1-b) (10+2*v+(1-b)*f*v) a z) :
    x = 5+10*(1-b)+v ∧ a = 1-b ∧ z = (1-b)*f*v := by
  rcases h with ⟨_hx,_ha,_hz,_hl,_hh,_he⟩
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hfCases : f = 0 ∨ f = 1 := by omega
  have hvCases : v = 0 ∨ v = 1 := by omega
  rcases hbCases with rfl | rfl <;> rcases hfCases with rfl | rfl <;>
    rcases hvCases with rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Nat.zero_add, Nat.add_zero, Nat.zero_mul, Nat.one_mul,
      Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at * <;> omega

private theorem growing_affine_second
    (x b e h : Nat) (_hx : x ≤ 18)
    (hb : b ≤ 1) (he : e ≤ 1) (_hh : h ≤ 1)
    (_hback : e = (x+h)/10)
    (_hout : (x+1)%10 + (13+e)%10 = 9+5*b) :
    b = 0 ∧ x = 5+9*e ∧ (x+1)/10 = e := by
  have hbCases : b = 0 ∨ b = 1 := by omega
  have heCases : e = 0 ∨ e = 1 := by omega
  rcases hbCases with rfl | rfl <;> rcases heCases with rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Nat.zero_add, Nat.add_zero, Nat.zero_mul, Nat.one_mul,
      Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod] at * <;> omega

private theorem growing_affine_third
    (x e h r f v : Nat) (_hx : x ≤ 18)
    (he : e ≤ 1) (hh : h ≤ 1) (_hr : r ≤ 1)
    (hf : f ≤ 1) (hv : v ≤ 1)
    (_hback : h = (x+r)/10)
    (_hout : (x+e)%10 + (5+9*e+h)%10 = 10+2*v+f*v) :
    x = 5+2*v+f*v+9*h ∧ (x+e)/10 = h := by
  have heCases : e = 0 ∨ e = 1 := by omega
  have hhCases : h = 0 ∨ h = 1 := by omega
  have hfCases : f = 0 ∨ f = 1 := by omega
  have hvCases : v = 0 ∨ v = 1 := by omega
  rcases heCases with rfl | rfl <;> rcases hhCases with rfl | rfl <;>
    rcases hfCases with rfl | rfl <;> rcases hvCases with rfl | rfl <;>
    refine ⟨?_, ?_⟩ <;>
    simp only [Nat.zero_add, Nat.add_zero, Nat.zero_mul, Nat.one_mul,
      Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod] at * <;> omega

private theorem nongrowing_profile
    (p : Nat → Nat) (L b f v : Nat)
    (ha : Admissible L p) (hL : 3 ≤ L)
    (hb : b ≤ 1) (hf : f ≤ 1) (hv : v ≤ 1)
    (hng : carry p L = 0)
    (h0 : nextColumns p L 0 = 4)
    (h1 : nextColumns p L 1 = 9+5*b)
    (h2 : nextColumns p L 2 = 10+2*v+(1-b)*f*v) :
    [p 0,p 1,p 2] = [2,4+3*b,5+10*(1-b)+v] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3] = [0,0,0,1-b] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] =
        [0,0,1-b,(1-b)*f*v] := by
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_0_0_4 _ _ _
    (ng_cell p L 0 0 0 4 ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1,hl2,hh2⟩ := nongrowing_affine_second _ _ _ b hb
    (ng_cell p L 1 0 0 (9+5*b) ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2,hl3,hh3⟩ := nongrowing_affine_third _ _ _ b f v hb hf hv
    (ng_cell p L 2 0 (1-b) (10+2*v+(1-b)*f*v)
      ha (by omega) hng hl2 hh2 h2)
  exact ⟨by simp only [hp0,hp1,hp2],
    by simp only [hl0,hl1,hl2,hl3],
    by simp only [hng,hh1,hh2,hh3]⟩

private theorem growing_profile
    (p : Nat → Nat) (L b f v : Nat)
    (ha : Admissible L p) (hL : 3 ≤ L)
    (hb : b ≤ 1) (hf : f ≤ 1) (hv : v ≤ 1)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 4)
    (h1 : nextColumns p L 1 = 9+5*b)
    (h2 : nextColumns p L 2 = 10+2*v+(1-b)*f*v) :
    b = 0 ∧ ∃ e h r : Nat, e ≤ 1 ∧ h ≤ 1 ∧ r ≤ 1 ∧
      [p 0,p 1,p 2] = [13,5+9*e,5+2*v+f*v+9*h] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3] = [0,1,e,h] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] = [1,e,h,r] := by
  have hl0 : carry p 0 = 0 := rfl
  obtain ⟨hp0,hl1⟩ := growing_head_four _ _ _ (growing_head p L 4 ha hg h0)
  have heBound := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hhBound := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hrBound := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1+carry p 1)%10 + (p 0+carry p (L-1))%10 at he1
  rw [h1,hp0,hl1] at he1
  obtain ⟨hbzero,hp1,hdiv1⟩ := growing_affine_second
    (p 1) b (carry p (L-1)) (carry p (L-2))
    (ha.2.2.1 1 (by omega)) hb heBound hhBound
    (high_transition p L 1 ha (by omega)) he1.symm
  have hl2 : carry p 2 = carry p (L-1) := by
    have ht := (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).1
    rw [hl1] at ht
    exact ht.trans hdiv1
  have h2' : nextColumns p L 2 = 10+2*v+f*v := by
    simpa only [hbzero,Nat.sub_zero,Nat.one_mul] using h2
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 =
    (p 2+carry p 2)%10 + (p 1+carry p (L-2))%10 at he2
  rw [h2',hp1,hl2] at he2
  obtain ⟨hp2,hdiv2⟩ := growing_affine_third
    (p 2) (carry p (L-1)) (carry p (L-2)) (carry p (L-3)) f v
    (ha.2.2.1 2 (by omega)) heBound hhBound hrBound hf hv
    (high_transition p L 2 ha (by omega)) he2.symm
  have hl3 : carry p 3 = carry p (L-2) := by
    have ht := (folded_carry_transition p L 2 (by omega) ha.2.2.2.1).1
    rw [hl2] at ht
    exact ht.trans hdiv2
  exact ⟨hbzero,carry p (L-1),carry p (L-2),carry p (L-3),
    heBound,hhBound,hrBound,
    by simp only [hp0,hp1,hp2],
    by simp only [hl0,hl1,hl2,hl3],
    by simp only [hg]⟩

theorem actual196_four_nine_fourteen_affine_incoming_profile
    (k W b f v : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hcanon : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)
    (hb : b ≤ 1) (hf : f ≤ 1) (hv : v ≤ 1)
    (h0 : columnSum d W 0 = 4)
    (h1 : columnSum d W 1 = 9+5*b)
    (h2 : columnSum d W 2 = 10+2*v+(1-b)*f*v) :
    ∃ a : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) a L ∧
      Admissible L (columnSum a L) ∧ 4 ≤ L ∧
      nextWidth (columnSum a L) L = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum a L) L i = columnSum d W i) ∧
      ((carry (columnSum a L) L = 0 ∧ L = W ∧
        [(columnSum a L) 0,(columnSum a L) 1,(columnSum a L) 2] =
          [2,4+3*b,5+10*(1-b)+v] ∧
        [carry (columnSum a L) 0,carry (columnSum a L) 1,
          carry (columnSum a L) 2,carry (columnSum a L) 3] = [0,0,0,1-b] ∧
        [carry (columnSum a L) L,carry (columnSum a L) (L-1),
          carry (columnSum a L) (L-2),carry (columnSum a L) (L-3)] =
          [0,0,1-b,(1-b)*f*v]) ∨
       (carry (columnSum a L) L = 1 ∧ L+1 = W ∧ b = 0 ∧
        ∃ e h r : Nat, e ≤ 1 ∧ h ≤ 1 ∧ r ≤ 1 ∧
          [(columnSum a L) 0,(columnSum a L) 1,(columnSum a L) 2] =
            [13,5+9*e,5+2*v+f*v+9*h] ∧
          [carry (columnSum a L) 0,carry (columnSum a L) 1,
            carry (columnSum a L) 2,carry (columnSum a L) 3] = [0,1,e,h] ∧
          [carry (columnSum a L) L,carry (columnSum a L) (L-1),
            carry (columnSum a L) (L-2),carry (columnSum a L) (L-3)] = [1,e,h,r])) := by
  have hW5 : 5 ≤ W := by
    by_cases hfour : W = 4
    · have hs := columnSum_symmetric d W 1 (by omega)
      have hi : W-1-1 = 2 := by omega
      rw [hi,h1,h2] at hs
      have hbCases : b = 0 ∨ b = 1 := by omega
      rcases hbCases with rfl | rfl <;>
        simp only [Nat.zero_add, Nat.add_zero, Nat.zero_mul, Nat.one_mul,
          Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at hs <;> omega
    · omega
  obtain ⟨a,L,hprev,ha,hL,hwidth,hcols⟩ :=
    actual_predecessor k W d hk hcanon hW5
  have ht0 : nextColumns (columnSum a L) L 0 = 4 :=
    (hcols 0 (by omega)).trans h0
  have ht1 : nextColumns (columnSum a L) L 1 = 9+5*b :=
    (hcols 1 (by omega)).trans h1
  have ht2 : nextColumns (columnSum a L) L 2 = 10+2*v+(1-b)*f*v :=
    (hcols 2 (by omega)).trans h2
  refine ⟨a,L,hprev,ha,hL,hwidth,hcols,?_⟩
  by_cases hng : carry (columnSum a L) L = 0
  · have hLN : L = W := by
      simpa only [nextWidth,if_pos hng] using hwidth
    exact Or.inl ⟨hng,hLN,
      nongrowing_profile (columnSum a L) L b f v ha (by omega)
        hb hf hv hng ht0 ht1 ht2⟩
  · have hbound := carry_bounded (columnSum a L) L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry (columnSum a L) L = 1 := by omega
    have hLG : L+1 = W := by
      simpa only [nextWidth,hg,Nat.one_ne_zero,if_false] using hwidth
    exact Or.inr ⟨hg,hLG,
      growing_profile (columnSum a L) L b f v ha (by omega)
        hb hf hv hg ht0 ht1 ht2⟩

#print axioms P196.Actual196NongrowthAdjacency.FourNineFourteenAffineIncomingProfile.actual196_four_nine_fourteen_affine_incoming_profile

end P196.Actual196NongrowthAdjacency.FourNineFourteenAffineIncomingProfile
