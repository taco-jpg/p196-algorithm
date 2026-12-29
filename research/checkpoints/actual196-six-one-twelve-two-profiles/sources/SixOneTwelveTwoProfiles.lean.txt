import P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming

/-! SOURCE_ONLY_UNCOMPILED.
Actual-prefix continuation from the accepted [3,0] profile. All predecessor
rows are canonical rows at the original earlier orbit clock. The five-value
[6,1] profile retains the free outgoing upper carry. No P196 conclusion. -/

namespace P196.Actual196NongrowthAdjacency.SixOneTwelveTwoProfiles
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000

macro "sixOneM203[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

private abbrev NgCell := thirteenReturnBase[NgCell]
private abbrev ng_cell := thirteenReturnBase[ng_cell]
private abbrev growing_head := thirteenReturnBase[growing_head]
private abbrev growing_emission := thirteenReturnBase[growing_emission]
private abbrev actual_predecessor := thirteenReturnBase[actual_predecessor]
private abbrev actual_positive_clock := thirteenReturnBase[actual_positive_clock]
private abbrev ng_zero_zero := thirteenReturnBase[ng_zero_zero]
private abbrev high_head_nongrowing := sixOneM203[high_head_nongrowing]
private abbrev ng_third_from_lower_nine := sixOneM203[ng_twelve_ten_third]

private theorem growing_six_one_second
    (x a : Nat) (_ha : a ≤ 1)
    (_he : 1 = (x+1)%10+(15+a)%10) : False := by
  omega

private theorem ng_six_one_third
    (x y a b : Nat) (hx : x = 9 ∨ x = 17 ∨ x = 18)
    (h : NgCell x 0 1 y a b) :
    y = 9 ∨ y = 14 ∨ y = 15 ∨ y = 16 ∨ y = 17 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hu,_he⟩
  rcases hx with hx | hx | hx <;> omega

theorem actual196_six_one_third_profile
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 6) (h1 : columnSum d W 1 = 1) :
    columnSum d W 2 = 9 ∨ columnSum d W 2 = 14 ∨
      columnSum d W 2 = 15 ∨ columnSum d W 2 = 16 ∨
      columnSum d W 2 = 17 := by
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
      have he1 : 1 = (columnSum p L 1+1)%10+(15+a)%10 := by
        simpa only [Nat.reduceSub,ep1,hp0,hl1,←hae] using
          (growing_emission (columnSum p L) L 1 hpa (by decide) (by omega) hg)
      exact False.elim (growing_six_one_second (columnSum p L 1) a hab he1)
  have hLW : L = W := by simpa only [nextWidth,if_pos hn] using hpnext
  have hn0 := ng_cell (columnSum p L) L 0 0 0 6 hpa (by omega)
    hn rfl (by simpa only [Nat.sub_zero] using hn) ep0
  obtain ⟨hp0raw,hl1,hh1raw⟩ := ng_zero_zero (columnSum p L 0) 6 _ _ hn0
  have hp0 : columnSum p L 0 = 3 := by omega
  have hh1 : carry (columnSum p L) (L-1) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1raw
  have hn1 := ng_cell (columnSum p L) L 1 0 0 1 hpa (by omega)
    hn hl1 hh1 ep1
  obtain ⟨hp1raw,hl2,hh2raw⟩ := ng_zero_zero (columnSum p L 1) 1 _ _ hn1
  have hp1 : columnSum p L 1 = 0 := by omega
  have hh2 : carry (columnSum p L) (L-2) = 1 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh2raw
  have hprofile := ThreeFourUniformIncoming.actual196_three_zero_third_profile
    (k-1) L p hp (by omega) hp0 hp1
  have hn2 := ng_cell (columnSum p L) L 2 0 1 (columnSum d W 2)
    hpa (by omega) hn hl2 hh2 ep2
  exact ng_six_one_third (columnSum p L 2) (columnSum d W 2) _ _ hprofile hn2

theorem actual196_twelve_two_third_eq_eighteen
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 12) (h1 : columnSum d W 1 = 2) :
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
  have hh1 : carry (columnSum p L) (L-1) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1raw
  have hn1 := ng_cell (columnSum p L) L 1 0 0 2 hpa (by omega)
    hn hl1 hh1 ep1
  obtain ⟨hp1raw,hl2,hh2raw⟩ := ng_zero_zero (columnSum p L 1) 2 _ _ hn1
  have hp1 : columnSum p L 1 = 1 := by omega
  have hh2 : carry (columnSum p L) (L-2) = 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh2raw
  have hprofile := actual196_six_one_third_profile (k-1) L p hp (by omega) hp0 hp1
  have hbound : 9 ≤ columnSum p L 2 := by omega
  have hn2 := ng_cell (columnSum p L) L 2 0 0 (columnSum d W 2)
    hpa (by omega) hn hl2 hh2 ep2
  exact (ng_third_from_lower_nine
    (columnSum p L 2) (columnSum d W 2) _ _ hbound hn2).2.1

#print axioms actual196_six_one_third_profile
#print axioms actual196_twelve_two_third_eq_eighteen
end P196.Actual196NongrowthAdjacency.SixOneTwelveTwoProfiles
