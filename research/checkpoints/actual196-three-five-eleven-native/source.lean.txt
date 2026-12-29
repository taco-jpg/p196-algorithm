import P196.Actual196NongrowthAdjacency.SixOneTwelveTwoProfiles

/-! SOURCE_ONLY_UNCOMPILED. Original actual [3,5] growing ancestry;
third11 selects the SAME actual [12,2,18] predecessor. -/
namespace P196.Actual196NongrowthAdjacency.ThreeFiveElevenIncoming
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
private abbrev high_head_nongrowing := sixOneM203[high_head_nongrowing]

private theorem ng_zero_one_five
    (x a b : Nat) (h : NgCell x 0 1 5 a b) :
    x = 12 ∧ a = 1 ∧ b = 1 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hu,_he⟩
  exact ⟨by omega,by omega,by omega⟩

private theorem growing_three_five_second
    (x a b : Nat) (_hx : x ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1)
    (_ht : a = (x+b)/10)
    (_he : 5 = (x+1)%10+(12+a)%10) :
    x = 2+9*a ∧ (x+1)/10 = a := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases ha01 with rfl | rfl <;>
    rcases hb01 with rfl | rfl <;> constructor <;> omega

private theorem growing_three_five_third
    (x y a b c : Nat) (_hx : x ≤ 18)
    (ha : a ≤ 1) (hb : b ≤ 1) (_hc : c ≤ 1)
    (hzero : a = 0 → x = 18)
    (hone : a = 1 → x ≤ 17)
    (_ht : b = (x+c)/10)
    (_he : y = (x+a)%10+(2+9*a+b)%10) :
    (a = 0 ∧ x = 18 ∧ b = 1 ∧ y = 11) ∨
      (a = 1 ∧ y ≤ 10) := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  rcases ha01 with ha0 | ha1
  · have hx := hzero ha0
    have hb1 : b = 1 := by omega
    rw [ha0,hx,hb1] at _he
    exact Or.inl ⟨ha0,hx,hb1,by omega⟩
  · have hupper := hone ha1
    have hb01 : b = 0 ∨ b = 1 := by omega
    rcases hb01 with hb0 | hb1
    · rw [ha1,hb0] at _he
      exact Or.inr ⟨ha1,by omega⟩
    · rw [ha1,hb1] at _he
      exact Or.inr ⟨ha1,by omega⟩

private theorem ng_zero_one_third_bound
    (x y a b : Nat) (h : NgCell x 0 1 y a b) : y ≤ 17 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hu,_he⟩
  omega

private theorem actual_twelve_eleven_third_le_seventeen
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 12) (h1 : columnSum d W 1 = 11) :
    columnSum d W 2 ≤ 17 := by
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
  have hh1 : carry (columnSum p L) (L-1) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1raw
  have hn1 := ng_cell (columnSum p L) L 1 0 0 11 hpa (by omega)
    hn hl1 hh1 ep1
  obtain ⟨hp1raw,hl2,hh2raw⟩ := ng_zero_zero (columnSum p L 1) 11 _ _ hn1
  have hp1 : columnSum p L 1 = 5 := by omega
  have hh2 : carry (columnSum p L) (L-2) = 1 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh2raw
  have hn2 := ng_cell (columnSum p L) L 2 0 1 (columnSum d W 2)
    hpa (by omega) hn hl2 hh2 ep2
  exact ng_zero_one_third_bound (columnSum p L 2) (columnSum d W 2) _ _ hn2

theorem actual196_three_five_growing_profile
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 6 ≤ W)
    (h0 : columnSum d W 0 = 3) (h1 : columnSum d W 1 = 5) :
    k-1 < k ∧ ∃ p : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) p L ∧ Admissible L (columnSum p L) ∧
      5 ≤ L ∧ carry (columnSum p L) L = 1 ∧ L+1 = W ∧ L = W-1 ∧ L < W ∧
      nextWidth (columnSum p L) L = W ∧
      (∀ i : Nat, i < W → nextColumns (columnSum p L) L i = columnSum d W i) ∧
      ∃ a b c : Nat, a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧
        a = carry (columnSum p L) (L-1) ∧
        b = carry (columnSum p L) (L-2) ∧
        c = carry (columnSum p L) (L-3) ∧
        [columnSum p L 0,columnSum p L 1] = [12,2+9*a] ∧
        [carry (columnSum p L) 0,carry (columnSum p L) 1,
         carry (columnSum p L) 2,carry (columnSum p L) 3] =
          [0,1,a,(columnSum p L 2+a)/10] ∧
        [carry (columnSum p L) L,carry (columnSum p L) (L-1),
         carry (columnSum p L) (L-2),carry (columnSum p L) (L-3)] = [1,a,b,c] ∧
        b = (columnSum p L 2+c)/10 ∧
        columnSum d W 2 = (columnSum p L 2+a)%10+(2+9*a+b)%10 ∧
        columnSum d W 3 =
          (columnSum p L 3+carry (columnSum p L) 3)%10+(columnSum p L 2+c)%10 ∧
        columnSum d W 2 ≤ 11 ∧
        ((a = 0 ∧ columnSum p L 2 = 18 ∧ b = 1 ∧ columnSum d W 2 = 11) ∨
         (a = 1 ∧ columnSum d W 2 ≤ 10)) := by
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
    have hn1 := ng_cell (columnSum p L) L 1 0 1 5 hpa (by omega)
      hn hl1 hh1 ep1
    obtain ⟨hp1,hl2,hh2⟩ := ng_zero_one_five (columnSum p L 1) _ _ hn1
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
  have hcb : c ≤ 1 := hce.symm ▸
    carry_bounded (columnSum p L) L hpa.2.2.1 (L-3) (Nat.sub_le L 3)
  have he1 : 5 = (columnSum p L 1+1)%10+(12+a)%10 := by
    simpa only [Nat.reduceSub,ep1,hp0,hl1,←hae] using
      (growing_emission (columnSum p L) L 1 hpa (by decide) (by omega) hg)
  obtain ⟨hp1,hl2raw⟩ := growing_three_five_second
    (columnSum p L 1) a b (hpa.2.2.1 1 (by omega)) hab hbb ht1 he1
  have hl2 : carry (columnSum p L) 2 = a := by
    change (columnSum p L 1+carry (columnSum p L) 1)/10 = a
    rw [hl1]
    exact hl2raw
  have hzero : a = 0 → columnSum p L 2 = 18 := by
    intro ha0
    have hp1two : columnSum p L 1 = 2 := by omega
    exact SixOneTwelveTwoProfiles.actual196_twelve_two_third_eq_eighteen
      (k-1) L p hp hL5 hp0 hp1two
  have hone : a = 1 → columnSum p L 2 ≤ 17 := by
    intro ha1
    have hp1eleven : columnSum p L 1 = 11 := by omega
    exact actual_twelve_eleven_third_le_seventeen (k-1) L p hp hL5 hp0 hp1eleven
  have ht2 : b = (columnSum p L 2+c)/10 := by
    simpa only [←hbe,←hce,Nat.reduceAdd] using
      (high_transition (columnSum p L) L 2 hpa (by omega))
  have he2 : columnSum d W 2 =
      (columnSum p L 2+a)%10+(2+9*a+b)%10 := by
    simpa only [Nat.reduceSub,ep2,hp1,hl2,←hbe] using
      (growing_emission (columnSum p L) L 2 hpa (by decide) (by omega) hg)
  have hcases := growing_three_five_third (columnSum p L 2) (columnSum d W 2)
    a b c (hpa.2.2.1 2 (by omega)) hab hbb hcb hzero hone ht2 he2
  have hbound : columnSum d W 2 ≤ 11 := by
    rcases hcases with hcase | hcase <;> omega
  have hl3 : carry (columnSum p L) 3 = (columnSum p L 2+a)/10 := by
    change (columnSum p L 2+carry (columnSum p L) 2)/10 = _
    rw [hl2]
  have ep3 := hpjoin 3 (by omega)
  have he3 : columnSum d W 3 =
      (columnSum p L 3+carry (columnSum p L) 3)%10+(columnSum p L 2+c)%10 := by
    simpa only [Nat.reduceSub,ep3,←hce] using
      (growing_emission (columnSum p L) L 3 hpa (by decide) (by omega) hg)
  refine ⟨by omega,p,L,hp,hpa,hL5,hg,hLW,by omega,by omega,hpnext,hpjoin,
    a,b,c,hab,hbb,hcb,hae,hbe,hce,?_,?_,?_,ht2,he2,he3,hbound,hcases⟩
  · simp only [hp0,hp1]
  · change [0,carry (columnSum p L) 1,carry (columnSum p L) 2,
      carry (columnSum p L) 3] = _
    rw [hl1,hl2,hl3]
  · rw [hg,←hae,←hbe,←hce]

theorem actual196_three_five_eleven_selected_predecessor
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 6 ≤ W)
    (h0 : columnSum d W 0 = 3) (h1 : columnSum d W 1 = 5)
    (h2 : columnSum d W 2 = 11) :
    k-1 < k ∧ ∃ p : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) p L ∧ Admissible L (columnSum p L) ∧
      5 ≤ L ∧ carry (columnSum p L) L = 1 ∧ L+1 = W ∧ L = W-1 ∧ L < W ∧
      nextWidth (columnSum p L) L = W ∧
      (∀ i : Nat, i < W → nextColumns (columnSum p L) L i = columnSum d W i) ∧
      [columnSum p L 0,columnSum p L 1,columnSum p L 2] = [12,2,18] ∧
      [carry (columnSum p L) 0,carry (columnSum p L) 1,
       carry (columnSum p L) 2,carry (columnSum p L) 3] = [0,1,0,1] ∧
      carry (columnSum p L) (L-1) = 0 ∧ carry (columnSum p L) (L-2) = 1 := by
  obtain ⟨hk,p,L,hp,hpa,hL,hg,hLW,hLW',hlt,hnw,hjoin,
      a,b,c,ha,hb,hc,hae,hbe,hce,hcols,hlow,hhigh,ht2,he2,he3,hbound,hcases⟩ :=
    actual196_three_five_growing_profile k W d hcanon hW h0 h1
  have ha0 : a = 0 := by
    rcases hcases with hcase | hcase <;> omega
  have hp2 : columnSum p L 2 = 18 := by
    rcases hcases with hcase | hcase <;> omega
  have hb1 : b = 1 := by
    rcases hcases with hcase | hcase <;> omega
  have hp0 : columnSum p L 0 = 12 := (List.cons.inj hcols).1
  have hp1 : columnSum p L 1 = 2 := by
    have eqs := List.cons.inj hcols
    have eqs' := List.cons.inj eqs.2
    simpa only [ha0,Nat.mul_zero,Nat.add_zero] using eqs'.1
  refine ⟨hk,p,L,hp,hpa,hL,hg,hLW,hLW',hlt,hnw,hjoin,?_,?_,?_,?_⟩
  · simp only [hp0,hp1,hp2]
  · simpa only [ha0,hp2,Nat.add_zero,Nat.reduceDiv] using hlow
  · exact hae.symm.trans ha0
  · exact hbe.symm.trans hb1

#print axioms actual196_three_five_growing_profile
#print axioms actual196_three_five_eleven_selected_predecessor
end P196.Actual196NongrowthAdjacency.ThreeFiveElevenIncoming
