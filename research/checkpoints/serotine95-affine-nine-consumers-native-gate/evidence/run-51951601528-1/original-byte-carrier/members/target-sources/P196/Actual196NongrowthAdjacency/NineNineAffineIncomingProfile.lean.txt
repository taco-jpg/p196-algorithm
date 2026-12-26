import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.NineNineAffineIncomingProfile
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! Full SAME-canonical incoming split for [9,9,1+4v+fv].
The nongrowing and growing alternatives retain all actual width, column,
and carry correlations. Native verification is pending. -/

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

private theorem ng_nine_second
    (x a b : Nat) (h : NgCell x 0 1 9 a b) :
    x = 9+5*a ∧ b = 1 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  omega

private theorem ng_nine_affine_third
    (x a z b f v : Nat) (hb : b ≤ 1) (hf : f ≤ 1) (hv : v ≤ 1)
    (h : NgCell x b 1 (1+4*v+f*v) a z) :
    x = 10+2*v+(1-b)*f*v ∧ a = 1 ∧ z+b+f*v = 1+2*b*f*v := by
  rcases h with ⟨_hx,_ha,_hz,_hl,_hh,_he⟩
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hfCases : f = 0 ∨ f = 1 := by omega
  have hvCases : v = 0 ∨ v = 1 := by omega
  rcases hbCases with rfl | rfl <;> rcases hfCases with rfl | rfl <;>
    rcases hvCases with rfl | rfl <;>
    simp only [Nat.zero_add,Nat.add_zero,Nat.reduceMul,
      Nat.reduceAdd,Nat.reduceSub] at * <;> omega

private theorem growing_nine_second
    (x b c : Nat) (hx : x ≤ 18) (hb : b ≤ 1) (hc : c ≤ 1)
    (hback : b = (x+c)/10)
    (hout : (x+1)%10 + (18+b)%10 = 9) :
    x = 9*b ∧ (x+1)/10 = b ∧ b ≤ c := by
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases hbCases with rfl | rfl <;> omega

private theorem growing_nine_affine_third
    (x b c d f v : Nat) (hx : x ≤ 18) (hb : b ≤ 1)
    (hc : c ≤ 1) (hd : d ≤ 1) (hf : f ≤ 1) (hv : v ≤ 1)
    (hbc : b ≤ c) (hback : c = (x+d)/10)
    (hout : (x+b)%10 + (9*b+c)%10 = 1+4*v+f*v) :
    x = 1+4*v+f*v+9*c ∧ (x+b)/10 = c := by
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  have hfCases : f = 0 ∨ f = 1 := by omega
  have hvCases : v = 0 ∨ v = 1 := by omega
  rcases hbCases with rfl | rfl <;> rcases hcCases with rfl | rfl <;>
    rcases hfCases with rfl | rfl <;> rcases hvCases with rfl | rfl <;>
    simp only [Nat.zero_add,Nat.add_zero,Nat.reduceMul,
      Nat.reduceAdd,Nat.reduceSub] at * <;> omega

private theorem nongrowing_profile
    (p : Nat → Nat) (L f v : Nat)
    (ha : Admissible L p) (hL : 3 ≤ L) (hf : f ≤ 1) (hv : v ≤ 1)
    (hng : carry p L = 0)
    (h0 : nextColumns p L 0 = 9) (h1 : nextColumns p L 1 = 9)
    (h2 : nextColumns p L 2 = 1+4*v+f*v) :
    ∃ b z : Nat, b ≤ 1 ∧ z ≤ 1 ∧ z+b+f*v = 1+2*b*f*v ∧
      [p 0,p 1,p 2] = [4,9+5*b,10+2*v+(1-b)*f*v] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3] = [0,0,b,1] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] = [0,1,1,z] := by
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_0_0_9 _ _ _
    (ng_cell p L 0 0 0 9 ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1,hh2⟩ := ng_nine_second _ _ _
    (ng_cell p L 1 0 1 9 ha (by omega) hng hl1 hh1 h1)
  have hb := carry_bounded p L ha.2.2.1 2 (by omega)
  have hz := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  obtain ⟨hp2,hl3,hrelation⟩ := ng_nine_affine_third _ _ _
    (carry p 2) f v hb hf hv
    (ng_cell p L 2 (carry p 2) 1 (1+4*v+f*v) ha (by omega) hng rfl hh2 h2)
  exact ⟨carry p 2,carry p (L-3),hb,hz,hrelation,
    by simp only [hp0,hp1,hp2],
    by simp only [hl0,hl1,hl3],
    by simp only [hng,hh1,hh2]⟩

private theorem growing_profile
    (p : Nat → Nat) (L f v : Nat)
    (ha : Admissible L p) (hL : 3 ≤ L) (hf : f ≤ 1) (hv : v ≤ 1)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 9) (h1 : nextColumns p L 1 = 9)
    (h2 : nextColumns p L 2 = 1+4*v+f*v) :
    ∃ b c d : Nat, b ≤ 1 ∧ c ≤ 1 ∧ d ≤ 1 ∧ b ≤ c ∧
      [p 0,p 1,p 2] = [18,9*b,1+4*v+f*v+9*c] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3] = [0,1,b,c] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] = [1,b,c,d] := by
  have hl0 : carry p 0 = 0 := rfl
  obtain ⟨hp0,hl1⟩ := growing_head_nine _ _ _ (growing_head p L 9 ha hg h0)
  have hb := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hc := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hd := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1+carry p 1)%10 + (p 0+carry p (L-1))%10 at he1
  rw [h1,hp0,hl1] at he1
  obtain ⟨hp1,hdiv1,hbc⟩ := growing_nine_second
    (p 1) (carry p (L-1)) (carry p (L-2))
    (ha.2.2.1 1 (by omega)) hb hc
    (high_transition p L 1 ha (by omega)) he1.symm
  have hl2 : carry p 2 = carry p (L-1) := by
    have ht := (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).1
    rw [hl1] at ht
    exact ht.trans hdiv1
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 =
    (p 2+carry p 2)%10 + (p 1+carry p (L-2))%10 at he2
  rw [h2,hp1,hl2] at he2
  obtain ⟨hp2,hdiv2⟩ := growing_nine_affine_third
    (p 2) (carry p (L-1)) (carry p (L-2)) (carry p (L-3)) f v
    (ha.2.2.1 2 (by omega)) hb hc hd hf hv hbc
    (high_transition p L 2 ha (by omega)) he2.symm
  have hl3 : carry p 3 = carry p (L-2) := by
    have ht := (folded_carry_transition p L 2 (by omega) ha.2.2.2.1).1
    rw [hl2] at ht
    exact ht.trans hdiv2
  exact ⟨carry p (L-1),carry p (L-2),carry p (L-3),hb,hc,hd,hbc,
    by simp only [hp0,hp1,hp2],
    by simp only [hl0,hl1,hl2,hl3],
    by simp only [hg]⟩

theorem actual196_nine_nine_affine_incoming_profile
    (k W f v : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hcanon : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)
    (hf : f ≤ 1) (hv : v ≤ 1)
    (h0 : columnSum d W 0 = 9) (h1 : columnSum d W 1 = 9)
    (h2 : columnSum d W 2 = 1+4*v+f*v) :
    ∃ a : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) a L ∧
      Admissible L (columnSum a L) ∧ 4 ≤ L ∧
      nextWidth (columnSum a L) L = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum a L) L i = columnSum d W i) ∧
      ((carry (columnSum a L) L = 0 ∧ L = W ∧
        ∃ b z : Nat, b ≤ 1 ∧ z ≤ 1 ∧ z+b+f*v = 1+2*b*f*v ∧
          [(columnSum a L) 0,(columnSum a L) 1,(columnSum a L) 2] =
            [4,9+5*b,10+2*v+(1-b)*f*v] ∧
          [carry (columnSum a L) 0,carry (columnSum a L) 1,
           carry (columnSum a L) 2,carry (columnSum a L) 3] = [0,0,b,1] ∧
          [carry (columnSum a L) L,carry (columnSum a L) (L-1),
           carry (columnSum a L) (L-2),carry (columnSum a L) (L-3)] = [0,1,1,z]) ∨
       (carry (columnSum a L) L = 1 ∧ L+1 = W ∧
        ∃ b c r : Nat, b ≤ 1 ∧ c ≤ 1 ∧ r ≤ 1 ∧ b ≤ c ∧
          [(columnSum a L) 0,(columnSum a L) 1,(columnSum a L) 2] =
            [18,9*b,1+4*v+f*v+9*c] ∧
          [carry (columnSum a L) 0,carry (columnSum a L) 1,
           carry (columnSum a L) 2,carry (columnSum a L) 3] = [0,1,b,c] ∧
          [carry (columnSum a L) L,carry (columnSum a L) (L-1),
           carry (columnSum a L) (L-2),carry (columnSum a L) (L-3)] = [1,b,c,r])) := by
  have hfv : f*v ≤ 1 := Nat.mul_le_mul hf hv
  have hW5 : 5 ≤ W := by
    by_cases hfour : W = 4
    · have hs := columnSum_symmetric d W 1 (by omega)
      have hi : W-1-1 = 2 := by omega
      rw [hi,h1,h2] at hs
      omega
    · omega
  obtain ⟨a,L,hprev,ha,hL,hwidth,hcols⟩ :=
    actual_predecessor k W d hk hcanon hW5
  have ht0 : nextColumns (columnSum a L) L 0 = 9 :=
    (hcols 0 (by omega)).trans h0
  have ht1 : nextColumns (columnSum a L) L 1 = 9 :=
    (hcols 1 (by omega)).trans h1
  have ht2 : nextColumns (columnSum a L) L 2 = 1+4*v+f*v :=
    (hcols 2 (by omega)).trans h2
  refine ⟨a,L,hprev,ha,hL,hwidth,hcols,?_⟩
  by_cases hng : carry (columnSum a L) L = 0
  · have hLN : L = W := by
      simpa only [nextWidth,if_pos hng] using hwidth
    exact Or.inl ⟨hng,hLN,
      nongrowing_profile (columnSum a L) L f v ha (by omega) hf hv hng ht0 ht1 ht2⟩
  · have hb := carry_bounded (columnSum a L) L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry (columnSum a L) L = 1 := by omega
    have hLG : L+1 = W := by
      simpa only [nextWidth,hg,Nat.one_ne_zero,if_false] using hwidth
    exact Or.inr ⟨hg,hLG,
      growing_profile (columnSum a L) L f v ha (by omega) hf hv hg ht0 ht1 ht2⟩

#print axioms P196.Actual196NongrowthAdjacency.NineNineAffineIncomingProfile.actual196_nine_nine_affine_incoming_profile

end P196.Actual196NongrowthAdjacency.NineNineAffineIncomingProfile
