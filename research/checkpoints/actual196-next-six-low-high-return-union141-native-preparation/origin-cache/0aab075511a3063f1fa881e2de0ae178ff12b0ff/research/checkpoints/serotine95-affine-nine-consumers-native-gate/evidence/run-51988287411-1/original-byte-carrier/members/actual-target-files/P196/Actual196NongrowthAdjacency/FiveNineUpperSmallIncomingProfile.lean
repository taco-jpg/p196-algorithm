import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.FiveNineUpperSmallIncomingProfile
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

private theorem high_transition
    (p : Nat → Nat) (L i : Nat) (ha : Admissible L p) (hfit : i < L) :
    carry p (L-i) = (p i + carry p (L-(i+1)))/10 := by
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using (folded_carry_transition p L i hfit ha.2.2.2.1).2

private theorem ng_five_head
    (x a b : Nat) (h : NgCell x 0 0 5 a b) :
    x = 2 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  omega

private theorem ng_0_1_9
    (x a b : Nat) (h : NgCell x 0 1 9 a b) :
    x = 9 + 5*a ∧ b = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem growing_head_small
    (x a b y : Nat) (hy0 : 1 ≤ y) (hy9 : y ≤ 9)
    (h : GrowingHead x a b y) :
    x = y+9 ∧ a = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _he, _ht⟩
  omega

private theorem growing_five_nine_second
    (x l h j : Nat)
    (_hx : x ≤ 18) (_hl : l ≤ 1) (hh : h ≤ 1) (_hj : j ≤ 1)
    (_hlo : l = (x+1)/10) (_hback : h = (x+j)/10)
    (_hout : (x+1)%10 + (14+h)%10 = 9) :
    x = 4+9*l ∧ h = l := by
  have hhcase : h = 0 ∨ h = 1 := by omega
  rcases hhcase with rfl | rfl
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceMod] at _hout
    refine ⟨?_,?_⟩ <;> omega

private theorem ng_five_nine_seven_third
    (x l h a : Nat) (ha : a ≤ 1) (hn : NgCell x a 1 7 l h) :
    x = 13 ∧ l = 1 ∧ h = 1-a := by
  rcases hn with ⟨_hx,_hl,_hh,_hlo,_hhi,_he⟩
  have hacase : a = 0 ∨ a = 1 := by omega
  rcases hacase with rfl | rfl
  all_goals
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_five_nine_eight_third
    (x l h a : Nat) (ha : a ≤ 1) (hn : NgCell x a 1 8 l h) :
    x = 14-a ∧ l = 1 ∧ h = a := by
  rcases hn with ⟨_hx,_hl,_hh,_hlo,_hhi,_he⟩
  have hacase : a = 0 ∨ a = 1 := by omega
  rcases hacase with rfl | rfl
  all_goals
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem growing_five_nine_upper_third
    (x l a h j z : Nat)
    (_hx : x ≤ 18) (_hl : l ≤ 1) (ha : a ≤ 1)
    (hh : h ≤ 1) (_hj : j ≤ 1) (_hz : z ≤ 1)
    (_hlo : l = (x+a)/10) (_hback : h = (x+j)/10)
    (_hout : (x+a)%10 + (4+9*a+h)%10 = 7+z) :
    x = 3+z+9*l ∧ h = l := by
  have hacase : a = 0 ∨ a = 1 := by omega
  have hhcase : h = 0 ∨ h = 1 := by omega
  rcases hacase with rfl | rfl <;> rcases hhcase with rfl | rfl
  all_goals
    simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at _hout
    refine ⟨?_,?_⟩ <;> omega

private theorem nongrowing_five_nine_seven_profile
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hng : carry p L = 0)
    (h0 : nextColumns p L 0 = 5)
    (h1 : nextColumns p L 1 = 9)
    (h2 : nextColumns p L 2 = 7) :
    ∃ a : Nat, a ≤ 1 ∧
      [p 0,p 1,p 2] = [2,9+5*a,13] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3] = [0,0,a,1] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] = [0,1,1,1-a] := by
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by
    simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_five_head _ _ _
    (ng_cell p L 0 0 0 5 ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1,hh2⟩ := ng_0_1_9 _ _ _
    (ng_cell p L 1 0 1 9 ha (by omega) hng hl1 hh1 h1)
  have ha2 := carry_bounded p L ha.2.2.1 2 (by omega)
  obtain ⟨hp2,hl3,hh3⟩ := ng_five_nine_seven_third _ _ _ (carry p 2) ha2
    (ng_cell p L 2 (carry p 2) 1 7 ha (by omega) hng rfl hh2 h2)
  refine ⟨carry p 2,ha2,?_,?_,?_⟩
  · simp only [hp0,hp1,hp2]
  · simp only [hl0,hl1,hl3]
  · simp only [hng,hh1,hh2,hh3]

private theorem nongrowing_five_nine_eight_profile
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hng : carry p L = 0)
    (h0 : nextColumns p L 0 = 5)
    (h1 : nextColumns p L 1 = 9)
    (h2 : nextColumns p L 2 = 8) :
    ∃ a : Nat, a ≤ 1 ∧
      [p 0,p 1,p 2] = [2,9+5*a,14-a] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3] = [0,0,a,1] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] = [0,1,1,a] := by
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by
    simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_five_head _ _ _
    (ng_cell p L 0 0 0 5 ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1,hh2⟩ := ng_0_1_9 _ _ _
    (ng_cell p L 1 0 1 9 ha (by omega) hng hl1 hh1 h1)
  have ha2 := carry_bounded p L ha.2.2.1 2 (by omega)
  obtain ⟨hp2,hl3,hh3⟩ := ng_five_nine_eight_third _ _ _ (carry p 2) ha2
    (ng_cell p L 2 (carry p 2) 1 8 ha (by omega) hng rfl hh2 h2)
  refine ⟨carry p 2,ha2,?_,?_,?_⟩
  · simp only [hp0,hp1,hp2]
  · simp only [hl0,hl1,hl3]
  · simp only [hng,hh1,hh2,hh3]

private theorem growing_five_nine_upper_profile
    (p : Nat → Nat) (L z : Nat) (hz : z ≤ 1) (ha : Admissible L p) (hL : 4 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 5)
    (h1 : nextColumns p L 1 = 9)
    (h2 : nextColumns p L 2 = 7+z) :
    ∃ a b h : Nat, a ≤ 1 ∧ b ≤ 1 ∧ h ≤ 1 ∧
      [p 0,p 1,p 2] = [14,4+9*a,3+z+9*b] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3] = [0,1,a,b] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] = [1,a,b,h] := by
  obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 5 (by decide) (by decide)
    (growing_head p L _ ha hg h0)
  change p 0 = 14 at hp0
  have ht1 : carry p 2 = (p 1+1)/10 := by
    simpa only [hl1] using
      (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).1
  have hb1 : carry p (L-1) = (p 1+carry p (L-2))/10 :=
    high_transition p L 1 ha (by omega)
  have he1 := growing_emission p L 1 ha (by omega) (by omega) hg
  change nextColumns p L 1 = (p 1+carry p 1)%10 +
    (p 0+carry p (L-1))%10 at he1
  rw [h1,hp0,hl1] at he1
  have hl2b := carry_bounded p L ha.2.2.1 2 (by omega)
  have hl3b := carry_bounded p L ha.2.2.1 3 (by omega)
  have hh1b := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hh2b := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hh3b := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  obtain ⟨hp1,hh1⟩ := growing_five_nine_second
    (p 1) (carry p 2) (carry p (L-1)) (carry p (L-2))
    (ha.2.2.1 1 (by omega)) hl2b hh1b hh2b ht1 hb1 he1.symm
  have ht2 : carry p 3 = (p 2+carry p 2)/10 :=
    (folded_carry_transition p L 2 (by omega) ha.2.2.2.1).1
  have hb2 : carry p (L-2) = (p 2+carry p (L-3))/10 :=
    high_transition p L 2 ha (by omega)
  have he2 := growing_emission p L 2 ha (by omega) (by omega) hg
  change nextColumns p L 2 = (p 2+carry p 2)%10 +
    (p 1+carry p (L-2))%10 at he2
  rw [h2,hp1] at he2
  obtain ⟨hp2,hh2eq⟩ := growing_five_nine_upper_third
    (p 2) (carry p 3) (carry p 2) (carry p (L-2)) (carry p (L-3)) z
    (ha.2.2.1 2 (by omega)) hl3b hl2b hh2b hh3b hz ht2 hb2 he2.symm
  have hl0 : carry p 0 = 0 := rfl
  refine ⟨carry p 2,carry p 3,carry p (L-3),hl2b,hl3b,hh3b,?_,?_,?_⟩
  · simp only [hp0,hp1,hp2]
  · simp only [hl0,hl1]
  · simp only [hg,hh1,hh2eq]

theorem actual196_five_nine_seven_incoming_profile
    (k W : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 5)
    (h1 : columnSum d W 1 = 9)
    (h2 : columnSum d W 2 = 7) :
    6 ≤ W ∧ ∃ r : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) r L ∧
      Admissible L (columnSum r L) ∧ 4 ≤ L ∧
      nextWidth (columnSum r L) L = W ∧
      (∀ i : Nat, i < W → nextColumns (columnSum r L) L i = columnSum d W i) ∧
      ((carry (columnSum r L) L = 0 ∧ L = W ∧ 6 ≤ L ∧
        ∃ a : Nat, a ≤ 1 ∧
          [columnSum r L 0,columnSum r L 1,columnSum r L 2] = [2,9+5*a,13] ∧
          [carry (columnSum r L) 0,carry (columnSum r L) 1,
           carry (columnSum r L) 2,carry (columnSum r L) 3] = [0,0,a,1] ∧
          [carry (columnSum r L) L,carry (columnSum r L) (L-1),
           carry (columnSum r L) (L-2),carry (columnSum r L) (L-3)] = [0,1,1,1-a]) ∨
       (carry (columnSum r L) L = 1 ∧ L+1 = W ∧ 5 ≤ L ∧
        ∃ a b h : Nat, a ≤ 1 ∧ b ≤ 1 ∧ h ≤ 1 ∧
          [columnSum r L 0,columnSum r L 1,columnSum r L 2] = [14,4+9*a,3+9*b] ∧
          [carry (columnSum r L) 0,carry (columnSum r L) 1,
           carry (columnSum r L) 2,carry (columnSum r L) 3] = [0,1,a,b] ∧
          [carry (columnSum r L) L,carry (columnSum r L) (L-1),
           carry (columnSum r L) (L-2),carry (columnSum r L) (L-3)] = [1,a,b,h] ∧
          (L = 5 → b = 1 ∧ h = a))) := by
  have hW6 : 6 ≤ W := by
    by_cases hfive : W = 5
    · have hodd := h2
      rw [hfive] at hodd
      change d 2 + d 2 = 7 at hodd
      omega
    · omega
  obtain ⟨r,L,hr,har,hL,hrwidth,hrcols⟩ :=
    actual_predecessor k W d hk hcanon hW
  have hrout0 := (hrcols 0 (by omega)).trans h0
  have hrout1 := (hrcols 1 (by omega)).trans h1
  have hrout2 := (hrcols 2 (by omega)).trans h2
  refine ⟨hW6,r,L,hr,har,hL,hrwidth,hrcols,?_⟩
  by_cases hng : carry (columnSum r L) L = 0
  · have hLW : L = W := by
      simpa only [nextWidth,if_pos hng] using hrwidth
    obtain ⟨a,ha,hp,hl,hh⟩ :=
      nongrowing_five_nine_seven_profile (columnSum r L) L har hL hng
        hrout0 hrout1 hrout2
    exact Or.inl ⟨hng,hLW,(by omega),a,ha,hp,hl,hh⟩
  · have hbit := carry_bounded (columnSum r L) L har.2.2.1 L (Nat.le_refl L)
    have hg : carry (columnSum r L) L = 1 := by omega
    have hLW : L+1 = W := by
      simpa only [nextWidth,if_neg hng] using hrwidth
    obtain ⟨a,b,h,ha,hb,hhb,hp,hl,hh⟩ :=
      growing_five_nine_upper_profile (columnSum r L) L 0 (by decide)
        har hL hg hrout0 hrout1 (by simpa only [Nat.add_zero] using hrout2)
    change [columnSum r L 0,columnSum r L 1,columnSum r L 2] = [14,4+9*a,3+9*b] at hp
    have hboundary : L = 5 → b = 1 ∧ h = a := by
      intro hfive
      have hp2 := (List.cons.inj (List.cons.inj (List.cons.inj hp).2).2).1
      have hl2 := (List.cons.inj (List.cons.inj (List.cons.inj hl).2).2).1
      have hh3 := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hh).2).2).2).1
      rw [hfive] at hp2 hl2 hh3
      change r 2 + r 2 = 3+9*b at hp2
      change carry (columnSum r 5) 2 = a at hl2
      change carry (columnSum r 5) 2 = h at hh3
      constructor <;> omega
    exact Or.inr ⟨hg,hLW,(by omega),a,b,h,ha,hb,hhb,hp,hl,hh,hboundary⟩

theorem actual196_five_nine_eight_incoming_profile
    (k W : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 5)
    (h1 : columnSum d W 1 = 9)
    (h2 : columnSum d W 2 = 8) :
    ∃ r : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) r L ∧
      Admissible L (columnSum r L) ∧ 4 ≤ L ∧
      nextWidth (columnSum r L) L = W ∧
      (∀ i : Nat, i < W → nextColumns (columnSum r L) L i = columnSum d W i) ∧
      ((carry (columnSum r L) L = 0 ∧ L = W ∧ 5 ≤ L ∧
        ∃ a : Nat, a ≤ 1 ∧
          [columnSum r L 0,columnSum r L 1,columnSum r L 2] = [2,9+5*a,14-a] ∧
          [carry (columnSum r L) 0,carry (columnSum r L) 1,
           carry (columnSum r L) 2,carry (columnSum r L) 3] = [0,0,a,1] ∧
          [carry (columnSum r L) L,carry (columnSum r L) (L-1),
           carry (columnSum r L) (L-2),carry (columnSum r L) (L-3)] = [0,1,1,a] ∧
          (L = 5 → a = 0)) ∨
       (carry (columnSum r L) L = 1 ∧ L+1 = W ∧
        ∃ a b h : Nat, a ≤ 1 ∧ b ≤ 1 ∧ h ≤ 1 ∧
          [columnSum r L 0,columnSum r L 1,columnSum r L 2] = [14,4+9*a,4+9*b] ∧
          [carry (columnSum r L) 0,carry (columnSum r L) 1,
           carry (columnSum r L) 2,carry (columnSum r L) 3] = [0,1,a,b] ∧
          [carry (columnSum r L) L,carry (columnSum r L) (L-1),
           carry (columnSum r L) (L-2),carry (columnSum r L) (L-3)] = [1,a,b,h] ∧
          (L = 4 → a = b ∧ h = 1) ∧
          (L = 5 → b = 0 ∧ h = a))) := by
  obtain ⟨r,L,hr,har,hL,hrwidth,hrcols⟩ :=
    actual_predecessor k W d hk hcanon hW
  have hrout0 := (hrcols 0 (by omega)).trans h0
  have hrout1 := (hrcols 1 (by omega)).trans h1
  have hrout2 := (hrcols 2 (by omega)).trans h2
  refine ⟨r,L,hr,har,hL,hrwidth,hrcols,?_⟩
  by_cases hng : carry (columnSum r L) L = 0
  · have hLW : L = W := by
      simpa only [nextWidth,if_pos hng] using hrwidth
    obtain ⟨a,ha,hp,hl,hh⟩ :=
      nongrowing_five_nine_eight_profile (columnSum r L) L har hL hng
        hrout0 hrout1 hrout2
    have hcenter : L = 5 → a = 0 := by
      intro hfive
      have hp2 := (List.cons.inj (List.cons.inj (List.cons.inj hp).2).2).1
      rw [hfive] at hp2
      change r 2 + r 2 = 14-a at hp2
      omega
    exact Or.inl ⟨hng,hLW,(by omega),a,ha,hp,hl,hh,hcenter⟩
  · have hbit := carry_bounded (columnSum r L) L har.2.2.1 L (Nat.le_refl L)
    have hg : carry (columnSum r L) L = 1 := by omega
    have hLW : L+1 = W := by
      simpa only [nextWidth,if_neg hng] using hrwidth
    obtain ⟨a,b,h,ha,hb,hhb,hp,hl,hh⟩ :=
      growing_five_nine_upper_profile (columnSum r L) L 1 (by decide)
        har hL hg hrout0 hrout1 hrout2
    change [columnSum r L 0,columnSum r L 1,columnSum r L 2] = [14,4+9*a,4+9*b] at hp
    have hfour : L = 4 → a = b ∧ h = 1 := by
      intro hL4
      have hl1 := (List.cons.inj (List.cons.inj hl).2).1
      have hl2 := (List.cons.inj (List.cons.inj (List.cons.inj hl).2).2).1
      have hh2 := (List.cons.inj (List.cons.inj (List.cons.inj hh).2).2).1
      have hh3 := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hh).2).2).2).1
      rw [hL4] at hl1 hl2 hh2 hh3
      change carry (columnSum r 4) 1 = 1 at hl1
      change carry (columnSum r 4) 2 = a at hl2
      change carry (columnSum r 4) 2 = b at hh2
      change carry (columnSum r 4) 1 = h at hh3
      constructor <;> omega
    have hfive : L = 5 → b = 0 ∧ h = a := by
      intro hL5
      have hp2 := (List.cons.inj (List.cons.inj (List.cons.inj hp).2).2).1
      have hl2 := (List.cons.inj (List.cons.inj (List.cons.inj hl).2).2).1
      have hh3 := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hh).2).2).2).1
      rw [hL5] at hp2 hl2 hh3
      change r 2 + r 2 = 4+9*b at hp2
      change carry (columnSum r 5) 2 = a at hl2
      change carry (columnSum r 5) 2 = h at hh3
      constructor <;> omega
    exact Or.inr ⟨hg,hLW,a,b,h,ha,hb,hhb,hp,hl,hh,hfour,hfive⟩

#print axioms P196.Actual196NongrowthAdjacency.FiveNineUpperSmallIncomingProfile.actual196_five_nine_seven_incoming_profile
#print axioms P196.Actual196NongrowthAdjacency.FiveNineUpperSmallIncomingProfile.actual196_five_nine_eight_incoming_profile

end P196.Actual196NongrowthAdjacency.FiveNineUpperSmallIncomingProfile
