import P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming

/-! SOURCE_ONLY_UNCOMPILED. The arbitrary-fourth SAME actual [3,0,9]
predecessor shared by the [3,4,8] and [3,5,11] ancestry lanes.
The earlier fourth-restricted CP151/152 results are not generalized by assumption.
Existing accepted scalar and actual-orbit suppliers are imported unchanged. -/

namespace P196.Actual196NongrowthAdjacency.ThreeZeroNineOneTenNineIncoming
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000

macro "m203ThreeZeroBase[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

private abbrev NgCell := thirteenReturnBase[NgCell]
private abbrev ng_cell := thirteenReturnBase[ng_cell]
private abbrev growing_head := thirteenReturnBase[growing_head]
private abbrev growing_emission := thirteenReturnBase[growing_emission]
private abbrev actual_predecessor := thirteenReturnBase[actual_predecessor]
private abbrev actual_positive_clock := thirteenReturnBase[actual_positive_clock]
private abbrev ng_zero_zero := thirteenReturnBase[ng_zero_zero]
private abbrev ng_zero_one_zero := m203ThreeZeroBase[ng_zero_one_zero]
private abbrev growing_three_zero_second := m203ThreeZeroBase[growing_three_zero_second]

private theorem ng_three_zero_nine
    (x a b : Nat) (_hsmall : 8 ≤ x) (h : NgCell x 1 0 9 a b) :
    x = 9 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hu,_he⟩
  exact ⟨by omega,by omega,by omega⟩

private theorem ng_upper_zero_fourth
    (x lo y a b : Nat) (h : NgCell x lo 0 y a b) :
    x+b < 10 ∧ a = (x+lo)/10 ∧
      y = (x+lo)%10+(x+b)%10 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hu,_he⟩
  exact ⟨by omega,_hl,by omega⟩

theorem actual196_three_zero_nine_selected_predecessor
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 3) (h1 : columnSum d W 1 = 0)
    (h2 : columnSum d W 2 = 9) :
    k-1 < k ∧ ∃ p : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) p L ∧ Admissible L (columnSum p L) ∧
      5 ≤ L ∧ L = W ∧ carry (columnSum p L) L = 0 ∧
      nextWidth (columnSum p L) L = W ∧
      (∀ i : Nat, i < W → nextColumns (columnSum p L) L i = columnSum d W i) ∧
      ∃ e : Nat, e ≤ 1 ∧ e = carry (columnSum p L) (L-4) ∧
        [columnSum p L 0,columnSum p L 1,columnSum p L 2] = [1,10,9] ∧
        [carry (columnSum p L) 0,carry (columnSum p L) 1,
         carry (columnSum p L) 2,carry (columnSum p L) 3,
         carry (columnSum p L) 4] = [0,0,1,1,(columnSum p L 3+1)/10] ∧
        [carry (columnSum p L) L,carry (columnSum p L) (L-1),
         carry (columnSum p L) (L-2),carry (columnSum p L) (L-3),
         carry (columnSum p L) (L-4)] = [0,1,0,0,e] ∧
        columnSum p L 3+e < 10 ∧
        columnSum d W 3 = (columnSum p L 3+1)%10+(columnSum p L 3+e)%10 := by
  have hk := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hp,hpa,hL,hpnext,hpjoin⟩ :=
    actual_predecessor k W d hk hcanon hW
  have ep0 := (hpjoin 0 (by omega)).trans h0
  have ep1 := (hpjoin 1 (by omega)).trans h1
  have ep2 := (hpjoin 2 (by omega)).trans h2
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
  have hh1 : carry (columnSum p L) (L-1) = 1 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hh1raw
  have hn1 := ng_cell (columnSum p L) L 1 0 1 0 hpa (by omega)
    hn hl1 hh1 ep1
  obtain ⟨hp1,hl2,hh2raw⟩ := ng_zero_one_zero (columnSum p L 1) _ _ hn1
  have hh2 : carry (columnSum p L) (L-2) = 0 := by
    simpa only [Nat.reduceAdd] using hh2raw
  have ho := Actual196OuterOneGlobal.actual196_outer_one_tail (k-1) p L hp hp0
  have hpair := ho.2.2.2 (by omega)
  have hlow := hpair.1
  have hbound : 8 ≤ columnSum p L 2 := by omega
  have hn2raw := ng_cell (columnSum p L) L 2 1 0 9
    hpa (by omega) hn hl2 hh2 ep2
  have hn2 : NgCell (columnSum p L 2) 1 0 9
      (carry (columnSum p L) 3) (carry (columnSum p L) (L-3)) := by
    simpa only [Nat.reduceAdd] using hn2raw
  obtain ⟨hp2,hl3,hh3⟩ := ng_three_zero_nine (columnSum p L 2) _ _ hbound hn2
  obtain ⟨e,hee⟩ : ∃ e : Nat, e = carry (columnSum p L) (L-4) := ⟨_,rfl⟩
  have heb : e ≤ 1 := hee.symm ▸
    carry_bounded (columnSum p L) L hpa.2.2.1 (L-4) (Nat.sub_le L 4)
  have hn3raw := ng_cell (columnSum p L) L 3 1 0 (columnSum d W 3)
    hpa (by omega) hn hl3 hh3 (hpjoin 3 (by omega))
  have hn3 : NgCell (columnSum p L 3) 1 0 (columnSum d W 3)
      (carry (columnSum p L) 4) e := by
    simpa only [Nat.reduceAdd,←hee] using hn3raw
  obtain ⟨hfourthBound,hl4,hfourth⟩ :=
    ng_upper_zero_fourth (columnSum p L 3) 1 (columnSum d W 3) _ e hn3
  refine ⟨by omega,p,L,hp,hpa,by omega,hLW,hn,hpnext,hpjoin,
    e,heb,hee,?_,?_,?_,hfourthBound,hfourth⟩
  · simp only [hp0,hp1,hp2]
  · have hl0 : carry (columnSum p L) 0 = 0 := rfl
    simp only [hl0,hl1,hl2,hl3,hl4]
  · simp only [hn,hh1,hh2,hh3,←hee]

#print axioms P196.Actual196NongrowthAdjacency.ThreeZeroNineOneTenNineIncoming.actual196_three_zero_nine_selected_predecessor

end P196.Actual196NongrowthAdjacency.ThreeZeroNineOneTenNineIncoming
