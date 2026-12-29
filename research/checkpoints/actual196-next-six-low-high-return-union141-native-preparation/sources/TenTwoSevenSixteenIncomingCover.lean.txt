import P196.Foundations.LychrelDigitSums
import P196.Direct196Nongrowth.FiveSmallIncoming

/-!
SOURCE_ONLY_UNCOMPILED. Corrected complete incoming cover of actual [10,2,7+9b].
Nongrowth retains SAME [5,1,3+5b] <- NG [2,10,11+2b]. Growth retains BOTH
[9,12,4] and [9,12,13], written [9,12,4+9u]. The first reflected emission
uses carry(L-1)=1; u is carry(L-2) and is not forced to1. Growing width>=5;
width5 gives u0/v1/fourth7, width6 gives v=u/fourth8. The exact prior guarded
raw public type is retained as a corollary. Rejected a0e6/bbddd and its wrong
scalar abstraction remain historical, not proof authority. No occurrence or
P196 verdict is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.TenTwoSevenSixteenIncomingCover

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


private theorem ng_zero_zero_seven_sixteen
    (x b l h : Nat) (hb : b ≤ 1)
    (hn : NgCell x 0 0 (7+9*b) l h) :
    x = 3+5*b ∧ l = 0 ∧ h = 1-b := by
  rcases hn with ⟨_hx,_hl,_hh,_hlq,_hhq,_he⟩
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases hb01 with rfl | rfl <;> refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_zero_one_one
    (x l h : Nat) (hn : NgCell x 0 1 1 l h) :
    x = 10 ∧ l = 1 ∧ h = 1 := by
  rcases hn with ⟨_hx,_hl,_hh,_hlq,_hhq,_he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_one_one_three_eight
    (x b l h : Nat) (hb : b ≤ 1)
    (hn : NgCell x 1 1 (3+5*b) l h) :
    x = 11+2*b ∧ l = 1 ∧ h = b := by
  rcases hn with ⟨_hx,_hl,_hh,_hlq,_hhq,_he⟩
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases hb01 with rfl | rfl <;> refine ⟨?_,?_,?_⟩ <;> omega

private theorem growing_ten_two_third
    (x u v : Nat) (_hx : x ≤ 18) (hu : u ≤ 1) (hv : v ≤ 1)
    (_hq : u = (x+v)/10)
    (_he : 7 = (x+1)%10+(12+u)%10) :
    x = 4+9*u ∧ (x+1)/10 = u := by
  have hu01 : u = 0 ∨ u = 1 := by omega
  have hv01 : v = 0 ∨ v = 1 := by omega
  rcases hu01 with rfl | rfl <;>
    rcases hv01 with rfl | rfl <;> constructor <;> omega

private theorem five_one_forces_nongrowing
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p)
    (hL : 2 ≤ L)
    (h0 : nextColumns p L 0 = 5)
    (h1 : nextColumns p L 1 = 1) :
    carry p L = 0 := by
  have hcover := Direct196Nongrowth.FiveSmallIncoming.five_small_incoming_cover
    p L ha hL h0 (Or.inr (Or.inl h1))
  unfold Direct196Nongrowth.FiveSmallIncoming.FiveSmallIncomingCover at hcover
  rcases hcover with ⟨_hz,_hbit,_hhead,hmode⟩
  rcases hmode with hng | hg
  · exact hng.1
  · rcases hg with ⟨_hg,_hw,_hp,_hl,hcases⟩
    rcases hcases with ⟨_hp,_hl,_hh,he⟩ | ⟨_hp,_hl,_hh,he⟩ <;> omega

private theorem incoming_ten_two_seven_sixteen_nongrowing
    (p : Nat → Nat) (L b : Nat) (ha : Admissible L p)
    (hL : 3 ≤ L) (hb : b ≤ 1) (hng : carry p L = 0)
    (h0 : nextColumns p L 0 = 10)
    (h1 : nextColumns p L 1 = 2)
    (h2 : nextColumns p L 2 = 7+9*b) :
    [p 0,p 1,p 2] = [5,1,3+5*b] ∧
    [carry p 0,carry p 1,carry p 2,carry p 3] = [0,0,0,0] ∧
    [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] = [0,0,0,1-b] := by
  have hz : carry p 0 = 0 := rfl
  have c0 := ng_cell p L 0 0 0 10 ha (by omega) hng hz
    (by simpa only [Nat.sub_zero] using hng) h0
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero (p 0) 10 _ _ c0
  have hp0' : p 0 = 5 := by simpa only [Nat.reduceDiv] using hp0
  have hh1' : carry p (L-1) = 0 := by simpa only [Nat.reduceMod] using hh1
  have c1 := ng_cell p L 1 0 0 2 ha (by omega) hng hl1 hh1' h1
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_zero (p 1) 2 _ _ c1
  have hp1' : p 1 = 1 := by simpa only [Nat.reduceDiv] using hp1
  have hh2' : carry p (L-2) = 0 := by simpa only [Nat.reduceMod] using hh2
  have c2 := ng_cell p L 2 0 0 (7+9*b) ha (by omega) hng hl2 hh2' h2
  obtain ⟨hp2,hl3,hh3⟩ := ng_zero_zero_seven_sixteen
    (p 2) b (carry p 3) (carry p (L-3)) hb c2
  refine ⟨?_,?_,?_⟩
  · simp only [hp0',hp1',hp2]
  · simp only [hz,hl1,hl2,hl3]
  · simp only [hng,hh1',hh2',hh3]

private theorem incoming_five_one_three_eight_nongrowing
    (p : Nat → Nat) (L b : Nat) (ha : Admissible L p)
    (hL : 3 ≤ L) (hb : b ≤ 1) (hng : carry p L = 0)
    (h0 : nextColumns p L 0 = 5)
    (h1 : nextColumns p L 1 = 1)
    (h2 : nextColumns p L 2 = 3+5*b) :
    [p 0,p 1,p 2] = [2,10,11+2*b] ∧
    [carry p 0,carry p 1,carry p 2,carry p 3] = [0,0,1,1] ∧
    [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] = [0,1,1,b] := by
  have hz : carry p 0 = 0 := rfl
  have c0 := ng_cell p L 0 0 0 5 ha (by omega) hng hz
    (by simpa only [Nat.sub_zero] using hng) h0
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero (p 0) 5 _ _ c0
  have hp0' : p 0 = 2 := by simpa only [Nat.reduceDiv] using hp0
  have hh1' : carry p (L-1) = 1 := by simpa only [Nat.reduceMod] using hh1
  have c1 := ng_cell p L 1 0 1 1 ha (by omega) hng hl1 hh1' h1
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_one_one (p 1)
    (carry p 2) (carry p (L-2)) c1
  have c2 := ng_cell p L 2 1 1 (3+5*b) ha (by omega) hng hl2 hh2 h2
  obtain ⟨hp2,hl3,hh3⟩ := ng_one_one_three_eight
    (p 2) b (carry p 3) (carry p (L-3)) hb c2
  refine ⟨?_,?_,?_⟩
  · simp only [hp0',hp1,hp2]
  · simp only [hz,hl1,hl2,hl3]
  · simp only [hng,hh1',hh2,hh3]


private theorem incoming_ten_two_seven_sixteen_growing
    (p : Nat → Nat) (L b : Nat) (ha : Admissible L p)
    (hL : 4 ≤ L) (_hb : b ≤ 1) (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 10)
    (h1 : nextColumns p L 1 = 2)
    (h2 : nextColumns p L 2 = 7+9*b) :
    b = 0 ∧ 5 ≤ L ∧ ∃ u v : Nat,
      u ≤ 1 ∧ v ≤ 1 ∧ u = carry p (L-2) ∧ v = carry p (L-3) ∧
      3 ≤ nextColumns p L 3 ∧
      [p 0,p 1,p 2] = [9,12,4+9*u] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3] = [0,0,1,u] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] = [1,1,u,v] ∧
      (L = 5 → u = 0 ∧ v = 1 ∧ nextColumns p L 3 = 7) ∧
      (L = 6 → v = u ∧ nextColumns p L 3 = 8) := by
  have hhead := growing_head p L 10 ha hg h0
  rcases hhead with ⟨_hp0,_hl1,_hh1,_he0,_ht0⟩
  have hp0 : p 0 = 9 := by omega
  have hl1 : carry p 1 = 0 := by omega
  have hh1 : carry p (L-1) = 1 := by omega
  let u := carry p (L-2)
  let v := carry p (L-3)
  have hu : u ≤ 1 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hv : v ≤ 1 := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have hp1b := ha.2.2.1 1 (by omega)
  have ht1 : 1 = (p 1+u)/10 := by
    simpa only [u,hh1] using (high_transition p L 1 ha (by omega))
  have he1 : 2 = (p 1+0)%10+(9+1)%10 := by
    simpa only [Nat.reduceSub,h1,hp0,hl1,hh1] using
      (growing_emission p L 1 ha (by omega) (by omega) hg)
  have hp1 : p 1 = 12 := by omega
  have hl2 : carry p 2 = 1 := by
    change (p 1+carry p 1)/10 = 1
    rw [hp1,hl1]
  have he2 := growing_emission p L 2 ha (by omega) (by omega) hg
  rw [h2,hp1,hl2] at he2
  change 7+9*b = (p 2+1)%10+(12+u)%10 at he2
  have hmod := Nat.mod_lt (p 2+1) (by decide : 0 < 10)
  have hright : (12+u)%10 ≤ 3 := by omega
  have hb0 : b = 0 := by omega
  have ht2 : u = (p 2+v)/10 := by
    simpa only [u,v] using (high_transition p L 2 ha (by omega))
  have he2zero : 7 = (p 2+1)%10+(12+u)%10 := by
    simpa only [hb0,Nat.mul_zero,Nat.add_zero] using he2
  obtain ⟨hp2,hl3raw⟩ := growing_ten_two_third (p 2) u v
    (ha.2.2.1 2 (by omega)) hu hv ht2 he2zero
  have hl3 : carry p 3 = u := by
    change (p 2+carry p 2)/10 = u
    rw [hl2]
    exact hl3raw
  have he3 : nextColumns p L 3 = (p 3+u)%10+(4+9*u+v)%10 := by
    simpa only [Nat.reduceSub,hl3,hp2] using
      (growing_emission p L 3 ha (by omega) (by omega) hg)
  have hmin : 3 ≤ (4+9*u+v)%10 := by
    have hu01 : u = 0 ∨ u = 1 := by omega
    have hv01 : v = 0 ∨ v = 1 := by omega
    rcases hu01 with hu0 | hu1 <;>
      rcases hv01 with hv0 | hv1 <;> omega
  have hfourth : 3 ≤ nextColumns p L 3 := by omega
  have hL5 : 5 ≤ L := by
    by_cases hgood : 5 ≤ L
    · exact hgood
    · have h4 : L = 4 := by omega
      have hs := ha.2.2.2.1 1 (by omega)
      have h12 : p 1 = p 2 := by
        simpa only [h4,Nat.reduceSub] using hs
      rw [hp1,hp2] at h12
      omega
  have hcase5 : L = 5 → u = 0 ∧ v = 1 ∧ nextColumns p L 3 = 7 := by
    intro h5
    have hm := ha.2.2.2.2 2 (by omega) (by omega)
    rw [hp2] at hm
    have hu0 : u = 0 := by omega
    have hv1 : v = 1 := by
      simpa only [v,h5,Nat.reduceSub] using hl2
    have hs := ha.2.2.2.1 1 (by omega)
    have h13 : p 1 = p 3 := by
      simpa only [h5,Nat.reduceSub] using hs
    have hp3 : p 3 = 12 := h13.symm.trans hp1
    refine ⟨hu0,hv1,?_⟩
    simpa only [hp3,hu0,hv1,Nat.mul_zero,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod] using he3
  have hcase6 : L = 6 → v = u ∧ nextColumns p L 3 = 8 := by
    intro h6
    have hvu : v = u := by
      simpa only [v,h6,Nat.reduceSub] using hl3
    have hs := ha.2.2.2.1 2 (by omega)
    have h23 : p 2 = p 3 := by
      simpa only [h6,Nat.reduceSub] using hs
    have hp3 : p 3 = 4+9*u := h23.symm.trans hp2
    refine ⟨hvu,?_⟩
    have hu01 : u = 0 ∨ u = 1 := by omega
    rcases hu01 with hu0 | hu1
    · simpa only [hp3,hvu,hu0,Nat.mul_zero,Nat.add_zero,
        Nat.reduceAdd,Nat.reduceMod] using he3
    · simpa only [hp3,hvu,hu1,Nat.mul_one,
        Nat.reduceAdd,Nat.reduceMod] using he3
  refine ⟨hb0,hL5,u,v,hu,hv,rfl,rfl,hfourth,?_,?_,?_,hcase5,hcase6⟩
  · simp only [hp0,hp1,hp2]
  · change [0,carry p 1,carry p 2,carry p 3] = [0,0,1,u]
    rw [hl1,hl2,hl3]
  · change [carry p L,carry p (L-1),u,v] = [1,1,u,v]
    rw [hg,hh1]

/-- Both exact incoming modes, preserving the low-third growing alternative. -/
theorem actual196_ten_two_seven_sixteen_incoming_cover
    (k W : Nat) (d : Nat → Nat) (b : Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (hW : 5 ≤ W) (hb : b ≤ 1)
    (h0 : columnSum d W 0 = 10)
    (h1 : columnSum d W 1 = 2)
    (h2 : columnSum d W 2 = 7+9*b) :
    k-1 < k ∧ ∃ p : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) p L ∧
      Admissible L (columnSum p L) ∧ 4 ≤ L ∧
      nextWidth (columnSum p L) L = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum p L) L i = columnSum d W i) ∧
      ((carry (columnSum p L) L = 0 ∧ L = W ∧
        [columnSum p L 0,columnSum p L 1,columnSum p L 2] = [5,1,3+5*b] ∧
        [carry (columnSum p L) 0,carry (columnSum p L) 1,
         carry (columnSum p L) 2,carry (columnSum p L) 3] = [0,0,0,0] ∧
        [carry (columnSum p L) L,carry (columnSum p L) (L-1),
         carry (columnSum p L) (L-2),carry (columnSum p L) (L-3)] = [0,0,0,1-b] ∧
        (k-1)-1 < k-1 ∧ ∃ q : Nat → Nat,
          Canonical (orbit 196 ((k-1)-1)) q L ∧
          Admissible L (columnSum q L) ∧
          carry (columnSum q L) L = 0 ∧ nextWidth (columnSum q L) L = L ∧
          (∀ i : Nat, i < L →
            nextColumns (columnSum q L) L i = columnSum p L i) ∧
          [columnSum q L 0,columnSum q L 1,columnSum q L 2] = [2,10,11+2*b] ∧
          [carry (columnSum q L) 0,carry (columnSum q L) 1,
           carry (columnSum q L) 2,carry (columnSum q L) 3] = [0,0,1,1] ∧
          [carry (columnSum q L) L,carry (columnSum q L) (L-1),
           carry (columnSum q L) (L-2),carry (columnSum q L) (L-3)] = [0,1,1,b]) ∨
       (carry (columnSum p L) L = 1 ∧ b = 0 ∧ 5 ≤ L ∧ 4 ≤ k ∧
        L+1 = W ∧ L = W-1 ∧ L < W ∧ 3 ≤ columnSum d W 3 ∧
        ∃ u v : Nat,
          u ≤ 1 ∧ v ≤ 1 ∧
          u = carry (columnSum p L) (L-2) ∧ v = carry (columnSum p L) (L-3) ∧
          [columnSum p L 0,columnSum p L 1,columnSum p L 2] = [9,12,4+9*u] ∧
          [carry (columnSum p L) 0,carry (columnSum p L) 1,
           carry (columnSum p L) 2,carry (columnSum p L) 3] = [0,0,1,u] ∧
          [carry (columnSum p L) L,carry (columnSum p L) (L-1),
           carry (columnSum p L) (L-2),carry (columnSum p L) (L-3)] = [1,1,u,v] ∧
          (L = 5 → u = 0 ∧ v = 1 ∧ columnSum d W 3 = 7) ∧
          (L = 6 → v = u ∧ columnSum d W 3 = 8))) := by
  have hkpos := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hp,hpa,hL,hpnext,hpjoin⟩ :=
    actual_predecessor k W d hkpos hcanon hW
  have ep0 := (hpjoin 0 (by omega)).trans h0
  have ep1 := (hpjoin 1 (by omega)).trans h1
  have ep2 := (hpjoin 2 (by omega)).trans h2
  refine ⟨by omega,p,L,hp,hpa,hL,hpnext,hpjoin,?_⟩
  by_cases hpng : carry (columnSum p L) L = 0
  · have hLW : L = W := by
      simpa only [nextWidth,if_pos hpng] using hpnext
    have hL5 : 5 ≤ L := by omega
    obtain ⟨hpcols,hplow,hphigh⟩ := incoming_ten_two_seven_sixteen_nongrowing
      (columnSum p L) L b hpa (by omega) hb hpng ep0 ep1 ep2
    have hp01 := List.cons.inj hpcols
    have hp12 := List.cons.inj hp01.2
    have hp23 := List.cons.inj hp12.2
    have hprevpos := actual_positive_clock (k-1) L p hp hL5
    obtain ⟨q,M,hq,hqa,hM,hqnext,hqjoin⟩ :=
      actual_predecessor (k-1) L p hprevpos hp hL5
    have eq0 := (hqjoin 0 (by omega)).trans hp01.1
    have eq1 := (hqjoin 1 (by omega)).trans hp12.1
    have eq2 := (hqjoin 2 (by omega)).trans hp23.1
    have hqng := five_one_forces_nongrowing
      (columnSum q M) M hqa (by omega) eq0 eq1
    have hML : M = L := by
      simpa only [nextWidth,if_pos hqng] using hqnext
    subst M
    obtain ⟨hqcols,hqlow,hqhigh⟩ := incoming_five_one_three_eight_nongrowing
      (columnSum q L) L b hqa (by omega) hb hqng eq0 eq1 eq2
    exact Or.inl ⟨hpng,hLW,hpcols,hplow,hphigh,by omega,q,
      hq,hqa,hqng,hqnext,hqjoin,hqcols,hqlow,hqhigh⟩
  · have hbit := carry_bounded (columnSum p L) L hpa.2.2.1 L (Nat.le_refl L)
    have hpg : carry (columnSum p L) L = 1 := by omega
    obtain ⟨hb0,hL5,u,v,hu,hv,hue,hve,hfourth,hpcols,hplow,hphigh,hcase5,hcase6⟩ :=
      incoming_ten_two_seven_sixteen_growing (columnSum p L) L b hpa hL hb
        hpg ep0 ep1 ep2
    have hLW : L+1 = W := by
      simpa only [nextWidth,if_neg hpng] using hpnext
    have hclock := canonical_clock_width_upper (k-1) L p hp
    have hk4 : 4 ≤ k := by omega
    have hfourthCurrent : 3 ≤ columnSum d W 3 := by
      rw [← hpjoin 3 (by omega)]
      exact hfourth
    have hcaseCurrent5 : L = 5 → u = 0 ∧ v = 1 ∧ columnSum d W 3 = 7 := by
      intro h5
      obtain ⟨hu0,hv1,he⟩ := hcase5 h5
      refine ⟨hu0,hv1,?_⟩
      rw [← hpjoin 3 (by omega)]
      exact he
    have hcaseCurrent6 : L = 6 → v = u ∧ columnSum d W 3 = 8 := by
      intro h6
      obtain ⟨hvu,he⟩ := hcase6 h6
      refine ⟨hvu,?_⟩
      rw [← hpjoin 3 (by omega)]
      exact he
    exact Or.inr ⟨hpg,hb0,hL5,hk4,hLW,by omega,by omega,hfourthCurrent,
      u,v,hu,hv,hue,hve,hpcols,hplow,hphigh,hcaseCurrent5,hcaseCurrent6⟩

/-- The prior guarded conclusion, with its complete raw public type preserved. -/
theorem actual196_ten_two_seven_sixteen_nongrowing_chain
    (k W : Nat) (d : Nat → Nat) (b : Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (hW : 5 ≤ W) (hb : b ≤ 1)
    (h0 : columnSum d W 0 = 10)
    (h1 : columnSum d W 1 = 2)
    (h2 : columnSum d W 2 = 7+9*b)
    (hbranch : b = 1 ∨ columnSum d W 3 ≤ 2) :
    k-1 < k ∧ (k-1)-1 < k-1 ∧
    ∃ p q : Nat → Nat,
      Canonical (orbit 196 (k-1)) p W ∧
      Admissible W (columnSum p W) ∧
      carry (columnSum p W) W = 0 ∧
      nextWidth (columnSum p W) W = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum p W) W i = columnSum d W i) ∧
      [columnSum p W 0,columnSum p W 1,columnSum p W 2] = [5,1,3+5*b] ∧
      [carry (columnSum p W) 0,carry (columnSum p W) 1,
        carry (columnSum p W) 2,carry (columnSum p W) 3] = [0,0,0,0] ∧
      [carry (columnSum p W) W,carry (columnSum p W) (W-1),
        carry (columnSum p W) (W-2),carry (columnSum p W) (W-3)] = [0,0,0,1-b] ∧
      Canonical (orbit 196 ((k-1)-1)) q W ∧
      Admissible W (columnSum q W) ∧
      carry (columnSum q W) W = 0 ∧
      nextWidth (columnSum q W) W = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum q W) W i = columnSum p W i) ∧
      [columnSum q W 0,columnSum q W 1,columnSum q W 2] = [2,10,11+2*b] ∧
      [carry (columnSum q W) 0,carry (columnSum q W) 1,
        carry (columnSum q W) 2,carry (columnSum q W) 3] = [0,0,1,1] ∧
      [carry (columnSum q W) W,carry (columnSum q W) (W-1),
        carry (columnSum q W) (W-2),carry (columnSum q W) (W-3)] = [0,1,1,b] := by
  obtain ⟨hk,p,L,hp,hpa,_hL,hpnext,hpjoin,hmode⟩ :=
    actual196_ten_two_seven_sixteen_incoming_cover k W d b hcanon hW hb h0 h1 h2
  rcases hmode with hng | hg
  · rcases hng with ⟨hpng,hLW,hpcols,hplow,hphigh,hk1,q,
      hq,hqa,hqng,hqnext,hqjoin,hqcols,hqlow,hqhigh⟩
    subst L
    exact ⟨hk,hk1,p,q,hp,hpa,hpng,hpnext,hpjoin,hpcols,hplow,hphigh,
      hq,hqa,hqng,hqnext,hqjoin,hqcols,hqlow,hqhigh⟩
  · rcases hg with ⟨_hpg,hb0,_hL5,_hk4,_hLW,_hpred,_hlt,hfourth,_tail⟩
    rcases hbranch with hb1 | hsmall <;> omega

end P196.Actual196NongrowthAdjacency.TenTwoSevenSixteenIncomingCover

#print axioms P196.Actual196NongrowthAdjacency.TenTwoSevenSixteenIncomingCover.actual196_ten_two_seven_sixteen_incoming_cover
#print axioms P196.Actual196NongrowthAdjacency.TenTwoSevenSixteenIncomingCover.actual196_ten_two_seven_sixteen_nongrowing_chain
