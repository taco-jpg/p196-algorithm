import P196.Actual196NongrowthAdjacency.TwelveNineStrictReturn

/-! SOURCE_ONLY_UNCOMPILED. Uniform actual third-coordinate profiles for the SAME [11,3,5] ancestry lane. The now-checked uniform [3,2] obstruction is imported, not reproved. No closed return or P196 conclusion is claimed. -/

namespace P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000

private abbrev NgCell := thirteenReturnBase[NgCell]
private abbrev ng_cell := thirteenReturnBase[ng_cell]
private abbrev growing_head := thirteenReturnBase[growing_head]
private abbrev growing_emission := thirteenReturnBase[growing_emission]
private abbrev actual_predecessor := thirteenReturnBase[actual_predecessor]
private abbrev actual_positive_clock := thirteenReturnBase[actual_positive_clock]
private abbrev ng_zero_zero := thirteenReturnBase[ng_zero_zero]
private abbrev high_transition := thirteenReturnBase[high_transition]

private theorem high_head_nongrowing
    (p : Nat → Nat) (L y : Nat) (ha : Admissible L p)
    (hy : 10 < y) (he : nextColumns p L 0 = y) :
    carry p L = 0 := by
  by_cases hn : carry p L = 0
  · exact hn
  · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    have hl1 : carry p 1 = p 0/10 := by
      change (p 0+0)/10 = p 0/10
      rw [Nat.add_zero]
    rcases growing_head p L y ha hg he with ⟨_hx,_ha,_hb,_he,_ht⟩
    rw [hl1] at _he
    omega

private theorem ng_zero_one_zero
    (x a b : Nat) (h : NgCell x 0 1 0 a b) :
    x = 10 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hu,_he⟩
  exact ⟨by omega,by omega,by omega⟩

private theorem ng_zero_one_four
    (x a b : Nat) (h : NgCell x 0 1 4 a b) :
    x = 12 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hu,_he⟩
  exact ⟨by omega,by omega,by omega⟩

private theorem growing_six_five_second
    (x a b : Nat) (_hx : x ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1)
    (_ht : a = (x+b)/10)
    (_he : 5 = (x+1)%10+(15+a)%10) :
    x = 9 ∧ a = 0 ∧ b = 0 := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases ha01 with rfl | rfl <;>
    rcases hb01 with rfl | rfl <;>
      exact ⟨by omega,by omega,by omega⟩

private theorem growing_three_zero_second
    (x a : Nat) (ha : a ≤ 1)
    (_he : 0 = (x+1)%10+(12+a)%10) : False := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  rcases ha01 with rfl | rfl <;> omega

private theorem growing_six_zero_second
    (x a : Nat) (ha : a ≤ 1)
    (_he : 0 = (x+1)%10+(15+a)%10) : False := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  rcases ha01 with rfl | rfl <;> omega

private theorem ng_three_zero_third
    (x y a b : Nat) (_hsmall : 8 ≤ x)
    (h : NgCell x 1 0 y a b) :
    y = 9 ∨ y = 17 ∨ y = 18 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hu,_he⟩
  omega

private theorem ng_six_zero_third
    (x y a b : Nat) (hx : x = 9 ∨ x = 17 ∨ x = 18)
    (h : NgCell x 0 0 y a b) :
    x = 9 ∧ y = 18 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hu,_he⟩
  rcases hx with hx | hx | hx <;> exact ⟨by omega,by omega,by omega,by omega⟩

private theorem ng_twelve_ten_third
    (x y a b : Nat) (_hxlo : 9 ≤ x)
    (h : NgCell x 0 0 y a b) :
    x = 9 ∧ y = 18 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hu,_he⟩
  exact ⟨by omega,by omega,by omega,by omega⟩

private theorem ng_twelve_one_third
    (y a b : Nat) (h : NgCell 18 0 1 y a b) :
    y = 16 ∨ y = 17 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hu,_he⟩
  omega

private theorem growing_three_four_second
    (x a b : Nat) (_hx : x ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1)
    (_ht : a = (x+b)/10)
    (_he : 4 = (x+1)%10+(12+a)%10) :
    x = 1+9*a ∧ (x+1)/10 = a := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases ha01 with rfl | rfl <;>
    rcases hb01 with rfl | rfl <;> constructor <;> omega

private theorem growing_three_four_third
    (x y a b c : Nat) (ha : a ≤ 1) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (hzero : a = 0 → x = 16 ∨ x = 17)
    (hone : a = 1 → x = 18)
    (_ht : b = (x+c)/10)
    (_he : y = (x+a)%10+(1+9*a+b)%10) :
    b = 1 ∧ (x+a)/10 = 1 ∧
      ((y = 8 ∧ a = 0 ∧ x = 16) ∨
       (y = 9 ∧ a = 0 ∧ x = 17) ∨
       (y = 10 ∧ a = 1 ∧ x = 18)) := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  rcases ha01 with ha0 | ha1
  · obtain hx | hx := hzero ha0
    · have hb1 : b = 1 := by omega
      rw [ha0,hx,hb1] at _he
      exact ⟨hb1,by omega,Or.inl ⟨by omega,ha0,hx⟩⟩
    · have hb1 : b = 1 := by omega
      rw [ha0,hx,hb1] at _he
      exact ⟨hb1,by omega,Or.inr (Or.inl ⟨by omega,ha0,hx⟩)⟩
  · have hx := hone ha1
    have hb1 : b = 1 := by omega
    rw [ha1,hx,hb1] at _he
    exact ⟨hb1,by omega,Or.inr (Or.inr ⟨by omega,ha1,hx⟩)⟩

theorem actual196_six_five_third_ge_nine
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 6) (h1 : columnSum d W 1 = 5) :
    9 ≤ columnSum d W 2 := by
  have hk := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hp,hpa,hL,hpnext,hpjoin⟩ :=
    actual_predecessor k W d hk hcanon hW
  have ep0 := (hpjoin 0 (by omega)).trans h0
  have ep1 := (hpjoin 1 (by omega)).trans h1
  have ep2 := hpjoin 2 (by omega)
  by_cases hn : carry (columnSum p L) L = 0
  · have hLW : L = W := by simpa only [nextWidth,if_pos hn] using hpnext
    have hn0 := ng_cell (columnSum p L) L 0 0 0 6 hpa (by omega)
      hn rfl (by simpa only [Nat.sub_zero] using hn) ep0
    obtain ⟨hp0raw,hl1,hh1raw⟩ := ng_zero_zero (columnSum p L 0) 6 _ _ hn0
    have hp0 : columnSum p L 0 = 3 := by omega
    have hh1 : carry (columnSum p L) (L-1) = 0 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1raw
    have hn1 := ng_cell (columnSum p L) L 1 0 0 5 hpa (by omega)
      hn hl1 hh1 ep1
    obtain ⟨hp1raw,_hl2,_hh2⟩ := ng_zero_zero (columnSum p L 1) 5 _ _ hn1
    have hp1 : columnSum p L 1 = 2 := by omega
    exact False.elim (TwelveNineStrictReturn.actual196_three_two_impossible
      (k-1) L p hp (by omega) hp0 hp1)
  · have hb := carry_bounded (columnSum p L) L hpa.2.2.1 L (Nat.le_refl L)
    have hg : carry (columnSum p L) L = 1 := by omega
    rcases growing_head (columnSum p L) L 6 hpa hg ep0 with
      ⟨_hx,_hl,_hh,_he,_ht⟩
    have hp0 : columnSum p L 0 = 15 := by omega
    have hl1 : carry (columnSum p L) 1 = 1 := by omega
    obtain ⟨a,hae⟩ : ∃ a : Nat, a = carry (columnSum p L) (L-1) := ⟨_,rfl⟩
    obtain ⟨b,hbe⟩ : ∃ b : Nat, b = carry (columnSum p L) (L-2) := ⟨_,rfl⟩
    have hab : a ≤ 1 := hae.symm ▸
      carry_bounded (columnSum p L) L hpa.2.2.1 (L-1) (Nat.sub_le L 1)
    have hbb : b ≤ 1 := hbe.symm ▸
      carry_bounded (columnSum p L) L hpa.2.2.1 (L-2) (Nat.sub_le L 2)
    have ht1 : a = (columnSum p L 1+b)/10 := by
      simpa only [←hae,←hbe,Nat.reduceAdd] using
        (high_transition (columnSum p L) L 1 hpa (by omega))
    have he1 : 5 = (columnSum p L 1+1)%10+(15+a)%10 := by
      simpa only [Nat.reduceSub,ep1,hp0,hl1,←hae] using
        (growing_emission (columnSum p L) L 1 hpa (by decide) (by omega) hg)
    obtain ⟨hp1,_ha0,hb0⟩ := growing_six_five_second
      (columnSum p L 1) a b (hpa.2.2.1 1 (by omega)) hab hbb ht1 he1
    have hl2 : carry (columnSum p L) 2 = 1 := by
      change (columnSum p L 1+carry (columnSum p L) 1)/10 = 1
      rw [hp1,hl1]
    have he2 : columnSum d W 2 = (columnSum p L 2+1)%10+9 := by
      simpa only [Nat.reduceSub,ep2,hp1,hl2,←hbe,hb0,Nat.add_zero,Nat.reduceMod] using
        (growing_emission (columnSum p L) L 2 hpa (by decide) (by omega) hg)
    omega

theorem actual196_twelve_ten_third_eq_eighteen
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 12) (h1 : columnSum d W 1 = 10) :
    columnSum d W 2 = 18 := by
  have hk := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hp,hpa,hL,hpnext,hpjoin⟩ :=
    actual_predecessor k W d hk hcanon hW
  have ep0 := (hpjoin 0 (by omega)).trans h0
  have ep1 := (hpjoin 1 (by omega)).trans h1
  have ep2 := hpjoin 2 (by omega)
  have hn := high_head_nongrowing (columnSum p L) L 12 hpa (by decide) ep0
  have hLW : L = W := by simpa only [nextWidth,if_pos hn] using hpnext
  have hn0 := ng_cell (columnSum p L) L 0 0 0 12 hpa (by omega)
    hn rfl (by simpa only [Nat.sub_zero] using hn) ep0
  obtain ⟨hp0raw,hl1,hh1raw⟩ := ng_zero_zero (columnSum p L 0) 12 _ _ hn0
  have hp0 : columnSum p L 0 = 6 := by omega
  have hh1 : carry (columnSum p L) (L-1) = 0 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1raw
  have hn1 := ng_cell (columnSum p L) L 1 0 0 10 hpa (by omega)
    hn hl1 hh1 ep1
  obtain ⟨hp1raw,hl2,hh2raw⟩ := ng_zero_zero (columnSum p L 1) 10 _ _ hn1
  have hp1 : columnSum p L 1 = 5 := by omega
  have hh2 : carry (columnSum p L) (L-2) = 0 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using hh2raw
  have hbound := actual196_six_five_third_ge_nine (k-1) L p hp (by omega) hp0 hp1
  have hn2 := ng_cell (columnSum p L) L 2 0 0 (columnSum d W 2)
    hpa (by omega) hn hl2 hh2 ep2
  exact (ng_twelve_ten_third (columnSum p L 2) (columnSum d W 2) _ _ hbound hn2).2.1

theorem actual196_three_zero_third_profile
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 3) (h1 : columnSum d W 1 = 0) :
    columnSum d W 2 = 9 ∨ columnSum d W 2 = 17 ∨ columnSum d W 2 = 18 := by
  have hk := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hp,hpa,hL,hpnext,hpjoin⟩ :=
    actual_predecessor k W d hk hcanon hW
  have ep0 := (hpjoin 0 (by omega)).trans h0
  have ep1 := (hpjoin 1 (by omega)).trans h1
  have ep2 := hpjoin 2 (by omega)
  have hn : carry (columnSum p L) L = 0 := by
    by_cases hz : carry (columnSum p L) L = 0
    · exact hz
    · have hb := carry_bounded (columnSum p L) L hpa.2.2.1 L (Nat.le_refl L)
      have hg : carry (columnSum p L) L = 1 := by omega
      rcases growing_head (columnSum p L) L 3 hpa hg ep0 with
        ⟨_hx,_hl,_hh,_he,_ht⟩
      have hp0 : columnSum p L 0 = 12 := by omega
      have hl1 : carry (columnSum p L) 1 = 1 := by omega
      obtain ⟨a,hae⟩ : ∃ a : Nat, a = carry (columnSum p L) (L-1) := ⟨_,rfl⟩
      have hab : a ≤ 1 := hae.symm ▸
        carry_bounded (columnSum p L) L hpa.2.2.1 (L-1) (Nat.sub_le L 1)
      have he1 : 0 = (columnSum p L 1+1)%10+(12+a)%10 := by
        simpa only [Nat.reduceSub,ep1,hp0,hl1,←hae] using
          (growing_emission (columnSum p L) L 1 hpa (by decide) (by omega) hg)
      exact False.elim (growing_three_zero_second (columnSum p L 1) a hab he1)
  have hLW : L = W := by simpa only [nextWidth,if_pos hn] using hpnext
  have hn0 := ng_cell (columnSum p L) L 0 0 0 3 hpa (by omega)
    hn rfl (by simpa only [Nat.sub_zero] using hn) ep0
  obtain ⟨hp0raw,hl1,hh1raw⟩ := ng_zero_zero (columnSum p L 0) 3 _ _ hn0
  have hp0 : columnSum p L 0 = 1 := by omega
  have hh1 : carry (columnSum p L) (L-1) = 1 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1raw
  have hn1 := ng_cell (columnSum p L) L 1 0 1 0 hpa (by omega)
    hn hl1 hh1 ep1
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_one_zero (columnSum p L 1) _ _ hn1
  have ho := Actual196OuterOneGlobal.actual196_outer_one_tail (k-1) p L hp hp0
  have hpair := ho.2.2.2 (by omega)
  have hlow := hpair.1
  have hbound : 8 ≤ columnSum p L 2 := by omega
  have hn2 := ng_cell (columnSum p L) L 2 1 0 (columnSum d W 2)
    hpa (by omega) hn hl2 hh2 ep2
  exact ng_three_zero_third (columnSum p L 2) (columnSum d W 2) _ _ hbound hn2

theorem actual196_six_zero_third_eq_eighteen
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 6) (h1 : columnSum d W 1 = 0) :
    columnSum d W 2 = 18 := by
  have hk := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hp,hpa,hL,hpnext,hpjoin⟩ :=
    actual_predecessor k W d hk hcanon hW
  have ep0 := (hpjoin 0 (by omega)).trans h0
  have ep1 := (hpjoin 1 (by omega)).trans h1
  have ep2 := hpjoin 2 (by omega)
  have hn : carry (columnSum p L) L = 0 := by
    by_cases hz : carry (columnSum p L) L = 0
    · exact hz
    · have hb := carry_bounded (columnSum p L) L hpa.2.2.1 L (Nat.le_refl L)
      have hg : carry (columnSum p L) L = 1 := by omega
      rcases growing_head (columnSum p L) L 6 hpa hg ep0 with
        ⟨_hx,_hl,_hh,_he,_ht⟩
      have hp0 : columnSum p L 0 = 15 := by omega
      have hl1 : carry (columnSum p L) 1 = 1 := by omega
      obtain ⟨a,hae⟩ : ∃ a : Nat, a = carry (columnSum p L) (L-1) := ⟨_,rfl⟩
      have hab : a ≤ 1 := hae.symm ▸
        carry_bounded (columnSum p L) L hpa.2.2.1 (L-1) (Nat.sub_le L 1)
      have he1 : 0 = (columnSum p L 1+1)%10+(15+a)%10 := by
        simpa only [Nat.reduceSub,ep1,hp0,hl1,←hae] using
          (growing_emission (columnSum p L) L 1 hpa (by decide) (by omega) hg)
      exact False.elim (growing_six_zero_second (columnSum p L 1) a hab he1)
  have hLW : L = W := by simpa only [nextWidth,if_pos hn] using hpnext
  have hn0 := ng_cell (columnSum p L) L 0 0 0 6 hpa (by omega)
    hn rfl (by simpa only [Nat.sub_zero] using hn) ep0
  obtain ⟨hp0raw,hl1,hh1raw⟩ := ng_zero_zero (columnSum p L 0) 6 _ _ hn0
  have hp0 : columnSum p L 0 = 3 := by omega
  have hh1 : carry (columnSum p L) (L-1) = 0 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1raw
  have hn1 := ng_cell (columnSum p L) L 1 0 0 0 hpa (by omega)
    hn hl1 hh1 ep1
  obtain ⟨hp1raw,hl2,hh2raw⟩ := ng_zero_zero (columnSum p L 1) 0 _ _ hn1
  have hp1 : columnSum p L 1 = 0 := by omega
  have hh2 : carry (columnSum p L) (L-2) = 0 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using hh2raw
  have hprofile := actual196_three_zero_third_profile (k-1) L p hp (by omega) hp0 hp1
  have hn2 := ng_cell (columnSum p L) L 2 0 0 (columnSum d W 2)
    hpa (by omega) hn hl2 hh2 ep2
  exact (ng_six_zero_third (columnSum p L 2) (columnSum d W 2) _ _ hprofile hn2).2.1

theorem actual196_twelve_one_third_profile
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 12) (h1 : columnSum d W 1 = 1) :
    columnSum d W 2 = 16 ∨ columnSum d W 2 = 17 := by
  have hk := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hp,hpa,hL,hpnext,hpjoin⟩ :=
    actual_predecessor k W d hk hcanon hW
  have ep0 := (hpjoin 0 (by omega)).trans h0
  have ep1 := (hpjoin 1 (by omega)).trans h1
  have ep2 := hpjoin 2 (by omega)
  have hn := high_head_nongrowing (columnSum p L) L 12 hpa (by decide) ep0
  have hLW : L = W := by simpa only [nextWidth,if_pos hn] using hpnext
  have hn0 := ng_cell (columnSum p L) L 0 0 0 12 hpa (by omega)
    hn rfl (by simpa only [Nat.sub_zero] using hn) ep0
  obtain ⟨hp0raw,hl1,hh1raw⟩ := ng_zero_zero (columnSum p L 0) 12 _ _ hn0
  have hp0 : columnSum p L 0 = 6 := by omega
  have hh1 : carry (columnSum p L) (L-1) = 0 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1raw
  have hn1 := ng_cell (columnSum p L) L 1 0 0 1 hpa (by omega)
    hn hl1 hh1 ep1
  obtain ⟨hp1raw,hl2,hh2raw⟩ := ng_zero_zero (columnSum p L 1) 1 _ _ hn1
  have hp1 : columnSum p L 1 = 0 := by omega
  have hh2 : carry (columnSum p L) (L-2) = 1 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using hh2raw
  have hp2 := actual196_six_zero_third_eq_eighteen (k-1) L p hp (by omega) hp0 hp1
  have hn2 := ng_cell (columnSum p L) L 2 0 1 (columnSum d W 2)
    hpa (by omega) hn hl2 hh2 ep2
  rw [hp2] at hn2
  exact ng_twelve_one_third (columnSum d W 2) _ _ hn2

theorem actual196_three_four_growing_profile
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 6 ≤ W)
    (h0 : columnSum d W 0 = 3) (h1 : columnSum d W 1 = 4) :
    k-1 < k ∧ ∃ p : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) p L ∧ Admissible L (columnSum p L) ∧
      5 ≤ L ∧ carry (columnSum p L) L = 1 ∧
      L+1 = W ∧ L = W-1 ∧ L < W ∧ nextWidth (columnSum p L) L = W ∧
      (∀ i : Nat, i < W → nextColumns (columnSum p L) L i = columnSum d W i) ∧
      ∃ a c e : Nat, a ≤ 1 ∧ c ≤ 1 ∧ e ≤ 1 ∧
        a = carry (columnSum p L) (L-1) ∧
        c = carry (columnSum p L) (L-3) ∧
        e = carry (columnSum p L) (L-4) ∧
        [columnSum p L 0,columnSum p L 1] = [12,1+9*a] ∧
        [carry (columnSum p L) 0,carry (columnSum p L) 1,
         carry (columnSum p L) 2,carry (columnSum p L) 3,
         carry (columnSum p L) 4] = [0,1,a,1,(columnSum p L 3+1)/10] ∧
        [carry (columnSum p L) L,carry (columnSum p L) (L-1),
         carry (columnSum p L) (L-2),carry (columnSum p L) (L-3),
         carry (columnSum p L) (L-4)] = [1,a,1,c,e] ∧
        columnSum d W 2 = (columnSum p L 2+a)%10+(1+9*a+1)%10 ∧
        columnSum d W 3 = (columnSum p L 3+1)%10+(columnSum p L 2+c)%10 ∧
        c = (columnSum p L 3+e)/10 ∧
        ((columnSum d W 2 = 8 ∧ a = 0 ∧ columnSum p L 2 = 16) ∨
         (columnSum d W 2 = 9 ∧ a = 0 ∧ columnSum p L 2 = 17) ∨
         (columnSum d W 2 = 10 ∧ a = 1 ∧ columnSum p L 2 = 18)) := by
  have hW5 : 5 ≤ W := by omega
  have hk := actual_positive_clock k W d hcanon hW5
  obtain ⟨p,L,hp,hpa,hL,hpnext,hpjoin⟩ :=
    actual_predecessor k W d hk hcanon hW5
  have ep0 := (hpjoin 0 (by omega)).trans h0
  have ep1 := (hpjoin 1 (by omega)).trans h1
  have ep2 := hpjoin 2 (by omega)
  have hng : carry (columnSum p L) L ≠ 0 := by
    intro hn
    have hn0 := ng_cell (columnSum p L) L 0 0 0 3 hpa (by omega)
      hn rfl (by simpa only [Nat.sub_zero] using hn) ep0
    obtain ⟨hp0raw,hl1,hh1raw⟩ := ng_zero_zero (columnSum p L 0) 3 _ _ hn0
    have hp0 : columnSum p L 0 = 1 := by omega
    have hh1 : carry (columnSum p L) (L-1) = 1 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1raw
    have hn1 := ng_cell (columnSum p L) L 1 0 1 4 hpa (by omega)
      hn hl1 hh1 ep1
    obtain ⟨hp1,hl2,hh2⟩ := ng_zero_one_four (columnSum p L 1) _ _ hn1
    have hbound := (Actual196OuterOneGlobal.actual196_outer_one_tail (k-1) p L hp hp0).1
    omega
  have hb := carry_bounded (columnSum p L) L hpa.2.2.1 L (Nat.le_refl L)
  have hg : carry (columnSum p L) L = 1 := by omega
  have hLW : L+1 = W := by simpa only [nextWidth,if_neg hng] using hpnext
  have hL5 : 5 ≤ L := by omega
  rcases growing_head (columnSum p L) L 3 hpa hg ep0 with
    ⟨_hx,_hl,_hh,_he,_ht⟩
  have hp0 : columnSum p L 0 = 12 := by omega
  have hl1 : carry (columnSum p L) 1 = 1 := by omega
  obtain ⟨a,hae⟩ : ∃ a : Nat, a = carry (columnSum p L) (L-1) := ⟨_,rfl⟩
  obtain ⟨b,hbe⟩ : ∃ b : Nat, b = carry (columnSum p L) (L-2) := ⟨_,rfl⟩
  have hab : a ≤ 1 := hae.symm ▸
    carry_bounded (columnSum p L) L hpa.2.2.1 (L-1) (Nat.sub_le L 1)
  have hbb : b ≤ 1 := hbe.symm ▸
    carry_bounded (columnSum p L) L hpa.2.2.1 (L-2) (Nat.sub_le L 2)
  have ht1 : a = (columnSum p L 1+b)/10 := by
    simpa only [←hae,←hbe,Nat.reduceAdd] using
      (high_transition (columnSum p L) L 1 hpa (by omega))
  obtain ⟨c,hce⟩ : ∃ c : Nat, c = carry (columnSum p L) (L-3) := ⟨_,rfl⟩
  obtain ⟨e,hee⟩ : ∃ e : Nat, e = carry (columnSum p L) (L-4) := ⟨_,rfl⟩
  have hcb : c ≤ 1 := hce.symm ▸
    carry_bounded (columnSum p L) L hpa.2.2.1 (L-3) (Nat.sub_le L 3)
  have heb : e ≤ 1 := hee.symm ▸
    carry_bounded (columnSum p L) L hpa.2.2.1 (L-4) (Nat.sub_le L 4)
  have he1 : 4 = (columnSum p L 1+1)%10+(12+a)%10 := by
    simpa only [Nat.reduceSub,ep1,hp0,hl1,←hae] using
      (growing_emission (columnSum p L) L 1 hpa (by decide) (by omega) hg)
  obtain ⟨hp1,hl2raw⟩ := growing_three_four_second
    (columnSum p L 1) a b (hpa.2.2.1 1 (by omega)) hab hbb ht1 he1
  have hl2 : carry (columnSum p L) 2 = a := by
    change (columnSum p L 1+carry (columnSum p L) 1)/10 = a
    rw [hl1]
    exact hl2raw
  have hzero : a = 0 → columnSum p L 2 = 16 ∨ columnSum p L 2 = 17 := by
    intro ha0
    have hp1one : columnSum p L 1 = 1 := by omega
    exact actual196_twelve_one_third_profile (k-1) L p hp hL5 hp0 hp1one
  have hone : a = 1 → columnSum p L 2 = 18 := by
    intro ha1
    have hp1ten : columnSum p L 1 = 10 := by omega
    exact actual196_twelve_ten_third_eq_eighteen (k-1) L p hp hL5 hp0 hp1ten
  have ht2 : b = (columnSum p L 2+c)/10 := by
    simpa only [←hbe,←hce,Nat.reduceAdd] using
      (high_transition (columnSum p L) L 2 hpa (by omega))
  have he2 : columnSum d W 2 =
      (columnSum p L 2+a)%10+(1+9*a+b)%10 := by
    simpa only [Nat.reduceSub,ep2,hp1,hl2,←hbe] using
      (growing_emission (columnSum p L) L 2 hpa (by decide) (by omega) hg)
  obtain ⟨hb1,hl3raw,hcases⟩ := growing_three_four_third
    (columnSum p L 2) (columnSum d W 2) a b c hab hbb hcb hzero hone ht2 he2
  have hl3 : carry (columnSum p L) 3 = 1 := by
    change (columnSum p L 2+carry (columnSum p L) 2)/10 = 1
    rw [hl2]
    exact hl3raw
  have hl4 : carry (columnSum p L) 4 = (columnSum p L 3+1)/10 := by
    change (columnSum p L 3+carry (columnSum p L) 3)/10 = _
    rw [hl3]
  have he2' : columnSum d W 2 =
      (columnSum p L 2+a)%10+(1+9*a+1)%10 := by
    simpa only [hb1] using he2
  have ep3 := hpjoin 3 (by omega)
  have he3 : columnSum d W 3 =
      (columnSum p L 3+1)%10+(columnSum p L 2+c)%10 := by
    simpa only [Nat.reduceSub,ep3,hl3,←hce] using
      (growing_emission (columnSum p L) L 3 hpa (by decide) (by omega) hg)
  have ht3 : c = (columnSum p L 3+e)/10 := by
    simpa only [←hce,←hee,Nat.reduceAdd] using
      (high_transition (columnSum p L) L 3 hpa (by omega))
  refine ⟨by omega,p,L,hp,hpa,hL5,hg,hLW,by omega,by omega,hpnext,hpjoin,
    a,c,e,hab,hcb,heb,hae,hce,hee,?_,?_,?_,he2',he3,ht3,hcases⟩
  · simp only [hp0,hp1]
  · change [0,carry (columnSum p L) 1,carry (columnSum p L) 2,
      carry (columnSum p L) 3,carry (columnSum p L) 4] =
      [0,1,a,1,(columnSum p L 3+1)/10]
    rw [hl1,hl2,hl3,hl4]
  · rw [hg,←hae,←hbe,←hce,←hee,hb1]

#print axioms P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming.actual196_six_five_third_ge_nine
#print axioms P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming.actual196_twelve_ten_third_eq_eighteen
#print axioms P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming.actual196_three_zero_third_profile
#print axioms P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming.actual196_six_zero_third_eq_eighteen
#print axioms P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming.actual196_twelve_one_third_profile
#print axioms P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming.actual196_three_four_growing_profile

end P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming
