import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal

/-!
SOURCE_ONLY_UNCOMPILED. An actual-history obstruction for the retained
four-column family [14,2+9*a,1+9*v,8+9*w]. The proof keeps each canonical
predecessor and complete join. The accepted outer-one tail bound is called
on the SAME final row. No occurrence or global orbit closure is asserted.
-/

namespace P196.Actual196NongrowthAdjacency.FourteenTwoElevenReturnObstruction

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

private theorem ng_fourteen_second
    (x a l h : Nat) (ha : a ≤ 1)
    (hn : NgCell x 0 0 (2+9*a) l h) :
    x = 1+4*a ∧ l = 0 ∧ h = a := by
  obtain ⟨hx,hl,hh⟩ := ng_zero_zero x (2+9*a) l h hn
  have ha01 : a = 0 ∨ a = 1 := by omega
  rcases ha01 with rfl | rfl <;> refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_fourteen_third
    (x a v l h : Nat) (ha : a ≤ 1) (hv : v ≤ 1)
    (hn : NgCell x 0 a (1+9*v) l h) :
    x = 10*a+5*v ∧ l = a ∧ h = 1-v := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hv01 : v = 0 ∨ v = 1 := by omega
  rcases hn with ⟨_hx,_hl,_hh,_hlq,_hhq,_he⟩
  have hl01 : l = 0 ∨ l = 1 := by omega
  rcases ha01 with rfl | rfl <;>
    rcases hv01 with rfl | rfl <;>
    rcases hl01 with rfl | rfl <;>
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_fourteen_fourth
    (x a v w l h : Nat) (ha : a ≤ 1) (hv : v ≤ 1) (hw : w ≤ 1)
    (hn : NgCell x a (1-v) (8+9*w) l h) :
    x = 4+10*(1-v)-a+(4+a)*w ∧ l = 1-v ∧ h+2*a*w = a+w := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hv01 : v = 0 ∨ v = 1 := by omega
  have hw01 : w = 0 ∨ w = 1 := by omega
  rcases hn with ⟨_hx,_hl,_hh,_hlq,_hhq,_he⟩
  have hl01 : l = 0 ∨ l = 1 := by omega
  rcases ha01 with rfl | rfl <;>
    rcases hv01 with rfl | rfl <;>
    rcases hw01 with rfl | rfl <;>
    rcases hl01 with rfl | rfl <;>
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_seven_second
    (x a l h : Nat) (ha : a ≤ 1)
    (hn : NgCell x 0 1 (1+4*a) l h) :
    x = 10+2*a ∧ l = 1 ∧ h = 1 := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  rcases hn with ⟨_hx,_hl,_hh,_hlq,_hhq,_he⟩
  have hl01 : l = 0 ∨ l = 1 := by omega
  rcases ha01 with rfl | rfl <;>
    rcases hl01 with rfl | rfl <;>
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_seven_third
    (x a v l h : Nat) (ha : a ≤ 1) (hv : v ≤ 1)
    (hn : NgCell x 1 1 (10*a+5*v) l h) :
    x = 9+5*a+3*v ∧ l = 1 ∧ h = 1-v := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hv01 : v = 0 ∨ v = 1 := by omega
  rcases hn with ⟨_hx,_hl,_hh,_hlq,_hhq,_he⟩
  have hl01 : l = 0 ∨ l = 1 := by omega
  rcases ha01 with rfl | rfl <;>
    rcases hv01 with rfl | rfl <;>
    rcases hl01 with rfl | rfl <;>
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_seven_fourth
    (x a v w l h : Nat) (ha : a ≤ 1) (hv : v ≤ 1) (hw : w ≤ 1)
    (hn : NgCell x 1 (1-v) (4+10*(1-v)-a+(4+a)*w) l h) :
    x = 1+15*(1-v)+2*w ∧ l = 1-v ∧ h+a*(1-w) = 1 := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hv01 : v = 0 ∨ v = 1 := by omega
  have hw01 : w = 0 ∨ w = 1 := by omega
  rcases hn with ⟨_hx,_hl,_hh,_hlq,_hhq,_he⟩
  have hl01 : l = 0 ∨ l = 1 := by omega
  rcases ha01 with rfl | rfl <;>
    rcases hv01 with rfl | rfl <;>
    rcases hw01 with rfl | rfl <;>
    rcases hl01 with rfl | rfl <;>
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_three_second
    (x a l h : Nat) (ha : a ≤ 1)
    (hn : NgCell x 0 1 (10+2*a) l h) :
    x = 15+a ∧ l = 1 ∧ h = 0 := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  rcases hn with ⟨_hx,_hl,_hh,_hlq,_hhq,_he⟩
  have hl01 : l = 0 ∨ l = 1 := by omega
  rcases ha01 with rfl | rfl <;>
    rcases hl01 with rfl | rfl <;>
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem growing_three_second
    (x a A B : Nat) (ha : a ≤ 1)
    (_hx : x ≤ 18) (hA : A ≤ 1) (hB : B ≤ 1)
    (_hq : A = (x+B)/10)
    (_he : 10+2*a = (x+1)%10+(12+A)%10) :
    x = 7+2*a+9*A ∧ (x+1)/10 = A ∧ a ≤ A := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hA01 : A = 0 ∨ A = 1 := by omega
  have hB01 : B = 0 ∨ B = 1 := by omega
  rcases ha01 with rfl | rfl <;>
    rcases hA01 with rfl | rfl <;>
    rcases hB01 with rfl | rfl <;>
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem growing_three_third
    (x a v A B C : Nat) (ha : a ≤ 1) (hv : v ≤ 1)
    (_hx : x ≤ 18) (hA : A ≤ 1) (hB : B ≤ 1) (hC : C ≤ 1)
    (_hlink : a ≤ A) (_hq : B = (x+C)/10)
    (_he : 9+5*a+3*v = (x+A)%10+(7+2*a+9*A+B)%10) :
    x = 2+3*a+3*v+9*B ∧ (x+A)/10 = B := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hv01 : v = 0 ∨ v = 1 := by omega
  have hA01 : A = 0 ∨ A = 1 := by omega
  have hB01 : B = 0 ∨ B = 1 := by omega
  have hC01 : C = 0 ∨ C = 1 := by omega
  rcases ha01 with rfl | rfl <;>
    rcases hv01 with rfl | rfl <;>
    rcases hA01 with rfl | rfl <;>
    rcases hB01 with rfl | rfl <;>
    rcases hC01 with rfl | rfl <;>
    constructor <;> omega

private theorem growing_three_fourth_impossible
    (y a v w B C : Nat) (ha : a ≤ 1) (hv : v ≤ 1) (hw : w ≤ 1)
    (hB : B ≤ 1) (hC : C ≤ 1)
    (_he : 1+15*(1-v)+2*w =
      (y+B)%10+(2+3*a+3*v+9*B+C)%10) : False := by
  have hmod := Nat.mod_lt (y+B) (by decide : 0 < 10)
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hv01 : v = 0 ∨ v = 1 := by omega
  have hB01 : B = 0 ∨ B = 1 := by omega
  have hC01 : C = 0 ∨ C = 1 := by omega
  rcases ha01 with rfl | rfl <;>
    rcases hv01 with rfl | rfl <;>
    rcases hB01 with rfl | rfl <;>
    rcases hC01 with rfl | rfl <;> omega

private theorem fourteen_forces_nongrowing
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p)
    (h0 : nextColumns p L 0 = 14) : carry p L = 0 := by
  by_cases hng : carry p L = 0
  · exact hng
  · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    have hhead := growing_head p L 14 ha hg h0
    rcases hhead with ⟨_hx,_hl,_hh,_he,_ht⟩
    have hlow : carry p 1 = p 0 / 10 := rfl
    omega

private theorem incoming_fourteen_family_profile
    (p : Nat → Nat) (L a v w : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (haBit : a ≤ 1) (hvBit : v ≤ 1) (hwBit : w ≤ 1)
    (h0 : nextColumns p L 0 = 14)
    (h1 : nextColumns p L 1 = 2+9*a)
    (h2 : nextColumns p L 2 = 1+9*v)
    (h3 : nextColumns p L 3 = 8+9*w) :
    ∃ e : Nat, e ≤ 1 ∧ e+2*a*w = a+w ∧ carry p L = 0 ∧
      p 0 = 7 ∧ p 1 = 1+4*a ∧ p 2 = 10*a+5*v ∧
      p 3 = 4+10*(1-v)-a+(4+a)*w ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] =
        [0,0,0,a,1-v] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] =
        [0,0,a,1-v,e] := by
  have hng := fourteen_forces_nongrowing p L ha h0
  have hh0 : carry p (L-0) = 0 := by
    simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 14 _ _
    (ng_cell p L 0 0 0 14 ha (by omega) hng rfl hh0 h0)
  have hp0' : p 0 = 7 := by simpa only [Nat.reduceDiv] using hp0
  have hh1' : carry p (L-1) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1
  obtain ⟨hp1,hl2,hh2⟩ := ng_fourteen_second _ a _ _ haBit
    (ng_cell p L 1 0 0 (2+9*a) ha (by omega) hng hl1 hh1' h1)
  obtain ⟨hp2,hl3,hh3⟩ := ng_fourteen_third _ a v _ _ haBit hvBit
    (ng_cell p L 2 0 a (1+9*v) ha (by omega) hng hl2 hh2 h2)
  obtain ⟨hp3,hl4,hh4⟩ := ng_fourteen_fourth _ a v w _ _ haBit hvBit hwBit
    (ng_cell p L 3 a (1-v) (8+9*w) ha (by omega) hng hl3 hh3 h3)
  refine ⟨carry p (L-4),carry_bounded p L ha.2.2.1 (L-4) (Nat.sub_le L 4),
    hh4,hng,hp0',hp1,hp2,hp3,?_,?_⟩
  · simp only [show carry p 0 = 0 from rfl,hl1,hl2,hl3,hl4,Nat.reduceAdd]
  · simp only [hng,hh1',hh2,hh3,Nat.reduceAdd]

private theorem seven_small_second_forces_nongrowing
    (p : Nat → Nat) (L a : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (haBit : a ≤ 1)
    (h0 : nextColumns p L 0 = 7) (h1 : nextColumns p L 1 = 1+4*a) :
    carry p L = 0 := by
  by_cases hng : carry p L = 0
  · exact hng
  · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 7
      (by decide) (by decide) (growing_head p L 7 ha hg h0)
    have hp0' : p 0 = 16 := by simpa only [Nat.reduceAdd] using hp0
    have hh1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
    have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
    change nextColumns p L 1 =
      (p 1+carry p 1)%10+(p 0+carry p (L-1))%10 at he1
    rw [h1,hp0',hl1] at he1
    have hright : 6 ≤ (16+carry p (L-1))%10 := by omega
    omega

private theorem incoming_seven_family_profile
    (p : Nat → Nat) (L a v w : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (haBit : a ≤ 1) (hvBit : v ≤ 1) (hwBit : w ≤ 1)
    (h0 : nextColumns p L 0 = 7)
    (h1 : nextColumns p L 1 = 1+4*a)
    (h2 : nextColumns p L 2 = 10*a+5*v)
    (h3 : nextColumns p L 3 = 4+10*(1-v)-a+(4+a)*w) :
    ∃ e : Nat, e ≤ 1 ∧ e+a*(1-w) = 1 ∧ carry p L = 0 ∧
      p 0 = 3 ∧ p 1 = 10+2*a ∧ p 2 = 9+5*a+3*v ∧
      p 3 = 1+15*(1-v)+2*w ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] =
        [0,0,1,1,1-v] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] =
        [0,1,1,1-v,e] := by
  have hng := seven_small_second_forces_nongrowing p L a ha hL haBit h0 h1
  have hh0 : carry p (L-0) = 0 := by
    simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 7 _ _
    (ng_cell p L 0 0 0 7 ha (by omega) hng rfl hh0 h0)
  have hp0' : p 0 = 3 := by simpa only [Nat.reduceDiv] using hp0
  have hh1' : carry p (L-1) = 1 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1
  obtain ⟨hp1,hl2,hh2⟩ := ng_seven_second _ a _ _ haBit
    (ng_cell p L 1 0 1 (1+4*a) ha (by omega) hng hl1 hh1' h1)
  obtain ⟨hp2,hl3,hh3⟩ := ng_seven_third _ a v _ _ haBit hvBit
    (ng_cell p L 2 1 1 (10*a+5*v) ha (by omega) hng hl2 hh2 h2)
  obtain ⟨hp3,hl4,hh4⟩ := ng_seven_fourth _ a v w _ _ haBit hvBit hwBit
    (ng_cell p L 3 1 (1-v) (4+10*(1-v)-a+(4+a)*w)
      ha (by omega) hng hl3 hh3 h3)
  refine ⟨carry p (L-4),carry_bounded p L ha.2.2.1 (L-4) (Nat.sub_le L 4),
    hh4,hng,hp0',hp1,hp2,hp3,?_,?_⟩
  · simp only [show carry p 0 = 0 from rfl,hl1,hl2,hl3,hl4,Nat.reduceAdd]
  · simp only [hng,hh1',hh2,hh3,Nat.reduceAdd]

private theorem three_family_forces_nongrowing
    (p : Nat → Nat) (L a v w : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (haBit : a ≤ 1) (hvBit : v ≤ 1) (hwBit : w ≤ 1)
    (h0 : nextColumns p L 0 = 3)
    (h1 : nextColumns p L 1 = 10+2*a)
    (h2 : nextColumns p L 2 = 9+5*a+3*v)
    (h3 : nextColumns p L 3 = 1+15*(1-v)+2*w) :
    carry p L = 0 := by
  by_cases hng : carry p L = 0
  · exact hng
  · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    obtain ⟨hp0,hl1⟩ := growing_head_small _ _ _ 3
      (by decide) (by decide) (growing_head p L 3 ha hg h0)
    have hp0' : p 0 = 12 := by simpa only [Nat.reduceAdd] using hp0
    let A := carry p (L-1)
    let B := carry p (L-2)
    let C := carry p (L-3)
    have hA : A ≤ 1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
    have hB : B ≤ 1 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
    have hC : C ≤ 1 := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
    have ht1 := high_transition p L 1 ha (by omega)
    change A = (p 1+B)/10 at ht1
    have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
    change nextColumns p L 1 =
      (p 1+carry p 1)%10+(p 0+carry p (L-1))%10 at he1
    rw [h1,hp0',hl1] at he1
    obtain ⟨hp1,hl2q,hlink⟩ := growing_three_second (p 1) a A B haBit
      (ha.2.2.1 1 (by omega)) hA hB ht1 he1
    have hl2 : carry p 2 = A := by
      change (p 1+carry p 1)/10 = A
      rw [hl1]
      exact hl2q
    have ht2 := high_transition p L 2 ha (by omega)
    change B = (p 2+C)/10 at ht2
    have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
    change nextColumns p L 2 =
      (p 2+carry p 2)%10+(p 1+carry p (L-2))%10 at he2
    rw [h2,hl2,hp1] at he2
    obtain ⟨hp2,hl3q⟩ := growing_three_third (p 2) a v A B C haBit hvBit
      (ha.2.2.1 2 (by omega)) hA hB hC hlink ht2 he2
    have hl3 : carry p 3 = B := by
      change (p 2+carry p 2)/10 = B
      rw [hl2]
      exact hl3q
    have he3 := growing_emission p L 3 ha (by decide) (by omega) hg
    change nextColumns p L 3 =
      (p 3+carry p 3)%10+(p 2+carry p (L-3))%10 at he3
    rw [h3,hl3,hp2] at he3
    exact False.elim
      (growing_three_fourth_impossible (p 3) a v w B C haBit hvBit hwBit hB hC he3)

private theorem actual_three_family_impossible
    (k W : Nat) (d : Nat → Nat) (a v w : Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (haBit : a ≤ 1) (hvBit : v ≤ 1) (hwBit : w ≤ 1)
    (h0 : columnSum d W 0 = 3)
    (h1 : columnSum d W 1 = 10+2*a)
    (h2 : columnSum d W 2 = 9+5*a+3*v)
    (h3 : columnSum d W 3 = 1+15*(1-v)+2*w) : False := by
  have hkpos : 0 < k := actual_positive_clock k W d hcanon hW
  have _hclock : k-1 < k := by omega
  obtain ⟨p,L,hp,hpa,hL,hpnext,hpjoin⟩ :=
    actual_predecessor k W d hkpos hcanon hW
  have hng := three_family_forces_nongrowing (columnSum p L) L a v w hpa hL
    haBit hvBit hwBit
    ((hpjoin 0 (by omega)).trans h0) ((hpjoin 1 (by omega)).trans h1)
    ((hpjoin 2 (by omega)).trans h2) ((hpjoin 3 (by omega)).trans h3)
  have hLW : L = W := by
    simpa only [nextWidth,if_pos hng] using hpnext
  subst L
  have hh0 : carry (columnSum p W) (W-0) = 0 := by
    simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 3 _ _
    (ng_cell (columnSum p W) W 0 0 0 3 hpa (by omega) hng rfl hh0
      ((hpjoin 0 (by omega)).trans h0))
  have hp0' : columnSum p W 0 = 1 := by
    simpa only [Nat.reduceDiv] using hp0
  have hh1' : carry (columnSum p W) (W-1) = 1 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1
  obtain ⟨hp1,_hl2,_hh2⟩ := ng_three_second _ a _ _ haBit
    (ng_cell (columnSum p W) W 1 0 1 (10+2*a) hpa (by omega) hng hl1 hh1'
      ((hpjoin 1 (by omega)).trans h1))
  have hbound :=
    (Actual196OuterOneGlobal.actual196_outer_one_tail (k-1) p W hp hp0').1
  rw [hp1] at hbound
  omega

/-- The full retained high growing family cannot occur on an actual196 row. -/
theorem actual196_fourteen_two_eleven_return_impossible
    (k W : Nat) (d : Nat → Nat) (a v w : Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (haBit : a ≤ 1) (hvBit : v ≤ 1) (hwBit : w ≤ 1)
    (h0 : columnSum d W 0 = 14)
    (h1 : columnSum d W 1 = 2+9*a)
    (h2 : columnSum d W 2 = 1+9*v)
    (h3 : columnSum d W 3 = 8+9*w) : False := by
  have hkpos : 0 < k := actual_positive_clock k W d hcanon hW
  have _hpclock : k-1 < k := by omega
  obtain ⟨p,L,hp,hpa,hL,hpnext,hpjoin⟩ :=
    actual_predecessor k W d hkpos hcanon hW
  obtain ⟨e,_heBit,_hePort,hpng,hp0,hp1,hp2,hp3,_hplow,_hphigh⟩ :=
    incoming_fourteen_family_profile (columnSum p L) L a v w hpa hL
      haBit hvBit hwBit
      ((hpjoin 0 (by omega)).trans h0) ((hpjoin 1 (by omega)).trans h1)
      ((hpjoin 2 (by omega)).trans h2) ((hpjoin 3 (by omega)).trans h3)
  have hLW : L = W := by
    simpa only [nextWidth,if_pos hpng] using hpnext
  subst L
  have hk1pos : 0 < k-1 := actual_positive_clock (k-1) W p hp hW
  have _hqclock : (k-1)-1 < k-1 := by omega
  obtain ⟨q,M,hq,hqa,hM,hqnext,hqjoin⟩ :=
    actual_predecessor (k-1) W p hk1pos hp hW
  obtain ⟨f,_hfBit,_hfPort,hqng,hq0,hq1,hq2,hq3,_hqlow,_hqhigh⟩ :=
    incoming_seven_family_profile (columnSum q M) M a v w hqa hM
      haBit hvBit hwBit
      ((hqjoin 0 (by omega)).trans hp0) ((hqjoin 1 (by omega)).trans hp1)
      ((hqjoin 2 (by omega)).trans hp2) ((hqjoin 3 (by omega)).trans hp3)
  have hMW : M = W := by
    simpa only [nextWidth,if_pos hqng] using hqnext
  subst M
  exact actual_three_family_impossible ((k-1)-1) W q a v w hq hW
    haBit hvBit hwBit hq0 hq1 hq2 hq3

#print axioms P196.Actual196NongrowthAdjacency.FourteenTwoElevenReturnObstruction.actual196_fourteen_two_eleven_return_impossible

end P196.Actual196NongrowthAdjacency.FourteenTwoElevenReturnObstruction
