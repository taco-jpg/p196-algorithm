import P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming

namespace P196.Actual196NongrowthAdjacency.TwoZeroThreeFourRefinements
open DecimalDigits FoldedDecimal Lychrel196
open ThreeFourUniformIncoming
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000

macro "m203TwoZeroBase[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

private abbrev NgCell := thirteenReturnBase[NgCell]
private abbrev ng_cell := thirteenReturnBase[ng_cell]
private abbrev growing_head := thirteenReturnBase[growing_head]
private abbrev growing_emission := thirteenReturnBase[growing_emission]
private abbrev actual_predecessor := thirteenReturnBase[actual_predecessor]
private abbrev actual_positive_clock := thirteenReturnBase[actual_positive_clock]
private abbrev ng_zero_zero := thirteenReturnBase[ng_zero_zero]
private abbrev ng_large_zero_zero := m203TwoZeroBase[ng_twelve_ten_third]
private abbrev ng_eighteen_zero_one := m203TwoZeroBase[ng_twelve_one_third]

private theorem growing_2_0_second
    (x a : Nat) (ha : a ≤ 1)
    (_he : 0 = (x+1)%10+(11+a)%10) : False := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  rcases ha01 with rfl | rfl <;> omega

private theorem growing_4_1_second
    (x a : Nat) (ha : a ≤ 1)
    (_he : 1 = (x+1)%10+(13+a)%10) : False := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  rcases ha01 with rfl | rfl <;> omega

theorem actual196_two_zero_third_eq_eighteen
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 2) (h1 : columnSum d W 1 = 0) :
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
      rcases growing_head (columnSum p L) L 2 hpa hg ep0 with
        ⟨_hx,_hl,_hh,_he,_ht⟩
      have hp0 : columnSum p L 0 = 11 := by omega
      have hl1 : carry (columnSum p L) 1 = 1 := by omega
      obtain ⟨a,hae⟩ : ∃ a : Nat, a = carry (columnSum p L) (L-1) := ⟨_,rfl⟩
      have hab : a ≤ 1 := hae.symm ▸
        carry_bounded (columnSum p L) L hpa.2.2.1 (L-1) (Nat.sub_le L 1)
      have he1 : 0 = (columnSum p L 1+1)%10+(11+a)%10 := by
        simpa only [Nat.reduceSub,ep1,hp0,hl1,←hae] using
          (growing_emission (columnSum p L) L 1 hpa (by decide) (by omega) hg)
      exact False.elim (growing_2_0_second (columnSum p L 1) a hab he1)
  have hLW : L = W := by simpa only [nextWidth,if_pos hn] using hpnext
  have hn0 := ng_cell (columnSum p L) L 0 0 0 2 hpa (by omega)
    hn rfl (by simpa only [Nat.sub_zero] using hn) ep0
  obtain ⟨hp0raw,hl1,hh1raw⟩ := ng_zero_zero (columnSum p L 0) 2 _ _ hn0
  have hp0 : columnSum p L 0 = 1 := by omega
  have hh1 : carry (columnSum p L) (L-1) = 0 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1raw
  have hn1 := ng_cell (columnSum p L) L 1 0 0 0 hpa (by omega)
    hn hl1 hh1 ep1
  obtain ⟨hp1raw,hl2,hh2raw⟩ := ng_zero_zero (columnSum p L 1) 0 _ _ hn1
  have hp1 : columnSum p L 1 = 0 := by omega
  have hh2 : carry (columnSum p L) (L-2) = 0 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using hh2raw
  have hbound := (Actual196OuterOneGlobal.actual196_outer_one_tail
    (k-1) p L hp hp0).2.2.1 hp1
  have hn2 := ng_cell (columnSum p L) L 2 0 0 (columnSum d W 2)
    hpa (by omega) hn hl2 hh2 ep2
  exact (ng_large_zero_zero (columnSum p L 2) (columnSum d W 2) _ _ hbound hn2).2.1

theorem actual196_four_one_third_profile
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 4) (h1 : columnSum d W 1 = 1) :
    columnSum d W 2 = 16 ∨ columnSum d W 2 = 17 := by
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
      rcases growing_head (columnSum p L) L 4 hpa hg ep0 with
        ⟨_hx,_hl,_hh,_he,_ht⟩
      have hp0 : columnSum p L 0 = 13 := by omega
      have hl1 : carry (columnSum p L) 1 = 1 := by omega
      obtain ⟨a,hae⟩ : ∃ a : Nat, a = carry (columnSum p L) (L-1) := ⟨_,rfl⟩
      have hab : a ≤ 1 := hae.symm ▸
        carry_bounded (columnSum p L) L hpa.2.2.1 (L-1) (Nat.sub_le L 1)
      have he1 : 1 = (columnSum p L 1+1)%10+(13+a)%10 := by
        simpa only [Nat.reduceSub,ep1,hp0,hl1,←hae] using
          (growing_emission (columnSum p L) L 1 hpa (by decide) (by omega) hg)
      exact False.elim (growing_4_1_second (columnSum p L 1) a hab he1)
  have hLW : L = W := by simpa only [nextWidth,if_pos hn] using hpnext
  have hn0 := ng_cell (columnSum p L) L 0 0 0 4 hpa (by omega)
    hn rfl (by simpa only [Nat.sub_zero] using hn) ep0
  obtain ⟨hp0raw,hl1,hh1raw⟩ := ng_zero_zero (columnSum p L 0) 4 _ _ hn0
  have hp0 : columnSum p L 0 = 2 := by omega
  have hh1 : carry (columnSum p L) (L-1) = 0 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1raw
  have hn1 := ng_cell (columnSum p L) L 1 0 0 1 hpa (by omega)
    hn hl1 hh1 ep1
  obtain ⟨hp1raw,hl2,hh2raw⟩ := ng_zero_zero (columnSum p L 1) 1 _ _ hn1
  have hp1 : columnSum p L 1 = 0 := by omega
  have hh2 : carry (columnSum p L) (L-2) = 1 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using hh2raw
  have hp2 := actual196_two_zero_third_eq_eighteen (k-1) L p hp (by omega) hp0 hp1
  have hn2 := ng_cell (columnSum p L) L 2 0 1 (columnSum d W 2)
    hpa (by omega) hn hl2 hh2 ep2
  rw [hp2] at hn2
  exact ng_eighteen_zero_one (columnSum d W 2) _ _ hn2

theorem actual196_three_four_six_impossible
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 6 ≤ W)
    (h0 : columnSum d W 0 = 3) (h1 : columnSum d W 1 = 4)
    (h2 : columnSum d W 2 = 6) : False := by
  rcases actual196_three_four_growing_profile k W d hcanon hW h0 h1 with
    ⟨hk,p,L,hp,hpa,hL,hg,hLW,hLsub,hLT,hnext,hjoin,
     a,c,e,ha,hc,he,hae,hce,hee,hprefix,hlow,hhigh,hthird,hfourth,htrans,hcases⟩
  rcases hcases with hcase | hcase | hcase <;> omega

theorem actual196_three_four_eight_unique_growing_source
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 6 ≤ W)
    (h0 : columnSum d W 0 = 3) (h1 : columnSum d W 1 = 4)
    (h2 : columnSum d W 2 = 8) :
    k-1 < k ∧ ∃ p : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) p L ∧ Admissible L (columnSum p L) ∧
      5 ≤ L ∧ carry (columnSum p L) L = 1 ∧
      L+1 = W ∧ L = W-1 ∧ L < W ∧ nextWidth (columnSum p L) L = W ∧
      (∀ i : Nat, i < W → nextColumns (columnSum p L) L i = columnSum d W i) ∧
      ∃ c e : Nat, c ≤ 1 ∧ e ≤ 1 ∧
        c = carry (columnSum p L) (L-3) ∧
        e = carry (columnSum p L) (L-4) ∧
        [columnSum p L 0,columnSum p L 1,columnSum p L 2] = [12,1,16] ∧
        [carry (columnSum p L) 0,carry (columnSum p L) 1,
         carry (columnSum p L) 2,carry (columnSum p L) 3,
         carry (columnSum p L) 4] = [0,1,0,1,(columnSum p L 3+1)/10] ∧
        [carry (columnSum p L) L,carry (columnSum p L) (L-1),
         carry (columnSum p L) (L-2),carry (columnSum p L) (L-3),
         carry (columnSum p L) (L-4)] = [1,0,1,c,e] ∧
        columnSum d W 2 = 8 ∧
        columnSum d W 3 = (columnSum p L 3+1)%10+(16+c)%10 ∧
        c = (columnSum p L 3+e)/10 := by
  rcases actual196_three_four_growing_profile k W d hcanon hW h0 h1 with
    ⟨hk,p,L,hp,hpa,hL,hg,hLW,hLsub,hLT,hnext,hjoin,
     a,c,e,ha,hc,he,hae,hce,hee,hprefix,hlow,hhigh,hthird,hfourth,htrans,hcases⟩
  have hsel : a = 0 ∧ columnSum p L 2 = 16 := by
    rcases hcases with hcase | hcase | hcase <;> omega
  have hp01 : columnSum p L 0 = 12 ∧ columnSum p L 1 = 1 := by
    simpa only [hsel.1,Nat.mul_zero,Nat.add_zero,List.cons.injEq,and_true]
      using hprefix
  refine ⟨hk,p,L,hp,hpa,hL,hg,hLW,hLsub,hLT,hnext,hjoin,
    c,e,hc,he,hce,hee,?_,?_,?_,h2,?_,htrans⟩
  · simp only [hp01.1,hp01.2,hsel.2]
  · simpa only [hsel.1] using hlow
  · simpa only [hsel.1] using hhigh
  · simpa only [hsel.2] using hfourth

#print axioms P196.Actual196NongrowthAdjacency.TwoZeroThreeFourRefinements.actual196_two_zero_third_eq_eighteen
#print axioms P196.Actual196NongrowthAdjacency.TwoZeroThreeFourRefinements.actual196_four_one_third_profile
#print axioms P196.Actual196NongrowthAdjacency.TwoZeroThreeFourRefinements.actual196_three_four_six_impossible
#print axioms P196.Actual196NongrowthAdjacency.TwoZeroThreeFourRefinements.actual196_three_four_eight_unique_growing_source

end P196.Actual196NongrowthAdjacency.TwoZeroThreeFourRefinements
