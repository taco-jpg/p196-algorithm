import P196.Actual196NongrowthAdjacency.ThirteenSixFifteenLowSecond
import Lean

/-! SOURCE_ONLY_UNCOMPILED.
On the supplied canonical actual196 row, the outer pair [2,13] bounds
its third coefficient by eleven. The outer pair [5,7] then bounds its
third coefficient by twelve. Both predecessor modes are covered.
The latter bound removes the [5,7,15] arm in the p0/a0 residual analysis.
It does not close the full return family or decide the 196 conjecture.
Accepted physical-cell and scalar suppliers are imported, not reproved. -/

namespace P196.Actual196NongrowthAdjacency.TwoThirteenFiveSevenThirdBounds
open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000

macro "thirteen57Base[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.ThirteenSixFifteenLowSecond
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

private abbrev NgCell := thirteen57Base[NgCell]
private abbrev ng_cell := thirteen57Base[ng_cell]
private abbrev growing_head := thirteen57Base[growing_head]
private abbrev growing_emission := thirteen57Base[growing_emission]
private abbrev actual_predecessor := thirteen57Base[actual_predecessor]
private abbrev actual_positive_clock := thirteen57Base[actual_positive_clock]
private abbrev ng_zero_zero := thirteen57Base[ng_zero_zero]
private abbrev high_transition := thirteen57Base[high_transition]
private abbrev ng_zero_one_third_bound := thirteen57Base[ng_zero_one_third_bound]
private abbrev ng_one_one_third_bound := thirteen57Base[ng_one_one_third_bound]

private theorem ng_zero_one_seven
    (x a b : Nat) (h : NgCell x 0 1 7 a b) :
    x = 13 ∧ a = 1 ∧ b = 1 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hu,_he⟩
  exact ⟨by omega,by omega,by omega⟩

private theorem growing_two_second_thirteen_impossible
    (x a : Nat) (ha : a ≤ 1)
    (_he : 13 = (x+1)%10+(11+a)%10) : False := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  rcases ha01 with rfl | rfl <;> omega

private theorem growing_five_seven_second
    (x a b : Nat) (_hx : x ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1)
    (_ht : a = (x+b)/10)
    (_he : 7 = (x+1)%10+(14+a)%10) :
    x = 2+9*a ∧ (x+1)/10 = a := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases ha01 with rfl | rfl <;>
    rcases hb01 with rfl | rfl <;> constructor <;> omega

private theorem growing_five_seven_third_bound
    (x a b y : Nat) (ha : a ≤ 1) (hb : b ≤ 1)
    (_he : y = (x+a)%10+(2+9*a+b)%10) :
    y ≤ 12 := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases ha01 with rfl | rfl <;>
    rcases hb01 with rfl | rfl <;> omega

theorem actual196_two_thirteen_third_le_eleven
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 2) (h1 : columnSum d W 1 = 13) :
    columnSum d W 2 ≤ 11 := by
  have hkpos := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hp,hpa,hL,hpnext,hpjoin⟩ :=
    actual_predecessor k W d hkpos hcanon hW
  have ep0 := (hpjoin 0 (by omega)).trans h0
  have ep1 := (hpjoin 1 (by omega)).trans h1
  have ep2 := hpjoin 2 (by omega)
  by_cases hpng : carry (columnSum p L) L = 0
  · have hn0 := ng_cell (columnSum p L) L 0 0 0 2 hpa (by omega)
      hpng rfl (by simpa only [Nat.sub_zero] using hpng) ep0
    obtain ⟨hp0raw,hl1,hh1raw⟩ := ng_zero_zero
      (columnSum p L 0) 2
      (carry (columnSum p L) 1) (carry (columnSum p L) (L-1)) hn0
    have hp0 : columnSum p L 0 = 1 := by omega
    have hh1 : carry (columnSum p L) (L-1) = 0 := by omega
    have hn1 := ng_cell (columnSum p L) L 1 0 0 13 hpa (by omega)
      hpng hl1 hh1 ep1
    obtain ⟨hp1raw,hl2,hh2raw⟩ := ng_zero_zero
      (columnSum p L 1) 13
      (carry (columnSum p L) 2) (carry (columnSum p L) (L-2)) hn1
    have hp1 : columnSum p L 1 = 6 := by omega
    have hh2 : carry (columnSum p L) (L-2) = 1 := by omega
    have htail := Actual196OuterOneGlobal.actual196_outer_one_tail
      (k-1) p L hp hp0
    have hpositive : 0 < columnSum p L 1 := by omega
    have htailbound := (htail.2.2.2 hpositive).2
    have hbound : columnSum p L 2 ≤ 15 := by omega
    have hn2 := ng_cell (columnSum p L) L 2 0 1 (columnSum d W 2)
      hpa (by omega) hpng hl2 hh2 ep2
    exact ng_zero_one_third_bound (columnSum p L 2) (columnSum d W 2)
      (carry (columnSum p L) 3) (carry (columnSum p L) (L-3)) hbound hn2
  · exfalso
    have hb := carry_bounded (columnSum p L) L hpa.2.2.1 L (Nat.le_refl L)
    have hpg : carry (columnSum p L) L = 1 := by omega
    obtain ⟨_hx,_hl,_hh,_he,_ht⟩ := growing_head (columnSum p L) L 2 hpa hpg ep0
    have hp0 : columnSum p L 0 = 11 := by omega
    have hl1 : carry (columnSum p L) 1 = 1 := by omega
    let a := carry (columnSum p L) (L-1)
    have hab : a ≤ 1 := carry_bounded (columnSum p L) L hpa.2.2.1
      (L-1) (Nat.sub_le L 1)
    have he1 : 13 = (columnSum p L 1+1)%10+(11+a)%10 := by
      simpa only [ep1,hp0,hl1,a,Nat.reduceSub] using
        (growing_emission (columnSum p L) L 1 hpa (by decide) (by omega) hpg)
    exact growing_two_second_thirteen_impossible (columnSum p L 1) a hab he1

theorem actual196_five_seven_third_le_twelve
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 5) (h1 : columnSum d W 1 = 7) :
    columnSum d W 2 ≤ 12 := by
  have hkpos := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hp,hpa,hL,hpnext,hpjoin⟩ :=
    actual_predecessor k W d hkpos hcanon hW
  have ep0 := (hpjoin 0 (by omega)).trans h0
  have ep1 := (hpjoin 1 (by omega)).trans h1
  have ep2 := hpjoin 2 (by omega)
  by_cases hpng : carry (columnSum p L) L = 0
  · have hLW : L = W := by simpa only [nextWidth,if_pos hpng] using hpnext
    have hL5 : 5 ≤ L := by omega
    have hn0 := ng_cell (columnSum p L) L 0 0 0 5 hpa (by omega)
      hpng rfl (by simpa only [Nat.sub_zero] using hpng) ep0
    obtain ⟨hp0raw,hl1,hh1raw⟩ := ng_zero_zero
      (columnSum p L 0) 5
      (carry (columnSum p L) 1) (carry (columnSum p L) (L-1)) hn0
    have hp0 : columnSum p L 0 = 2 := by omega
    have hh1 : carry (columnSum p L) (L-1) = 1 := by omega
    have hn1 := ng_cell (columnSum p L) L 1 0 1 7 hpa (by omega)
      hpng hl1 hh1 ep1
    obtain ⟨hp1,hl2,hh2⟩ := ng_zero_one_seven
      (columnSum p L 1)
      (carry (columnSum p L) 2) (carry (columnSum p L) (L-2)) hn1
    have hbound := actual196_two_thirteen_third_le_eleven
      (k-1) L p hp hL5 hp0 hp1
    have hn2 := ng_cell (columnSum p L) L 2 1 1 (columnSum d W 2)
      hpa (by omega) hpng hl2 hh2 ep2
    have hfour := ng_one_one_third_bound (columnSum p L 2) (columnSum d W 2)
      (carry (columnSum p L) 3) (carry (columnSum p L) (L-3)) hbound hn2
    exact Nat.le_trans hfour (by decide)
  · have hb := carry_bounded (columnSum p L) L hpa.2.2.1 L (Nat.le_refl L)
    have hpg : carry (columnSum p L) L = 1 := by omega
    obtain ⟨_hx,_hl,_hh,_he,_ht⟩ := growing_head (columnSum p L) L 5 hpa hpg ep0
    have hp0 : columnSum p L 0 = 14 := by omega
    have hl1 : carry (columnSum p L) 1 = 1 := by omega
    let a := carry (columnSum p L) (L-1)
    let b := carry (columnSum p L) (L-2)
    have hab : a ≤ 1 := carry_bounded (columnSum p L) L hpa.2.2.1
      (L-1) (Nat.sub_le L 1)
    have hbb : b ≤ 1 := carry_bounded (columnSum p L) L hpa.2.2.1
      (L-2) (Nat.sub_le L 2)
    have ht1 : a = (columnSum p L 1+b)/10 := by
      simpa only [a,b,Nat.reduceAdd] using
        (high_transition (columnSum p L) L 1 hpa (by omega))
    have he1 : 7 = (columnSum p L 1+1)%10+(14+a)%10 := by
      simpa only [ep1,hp0,hl1,a,Nat.reduceSub] using
        (growing_emission (columnSum p L) L 1 hpa (by decide) (by omega) hpg)
    obtain ⟨hp1,hl2raw⟩ := growing_five_seven_second
      (columnSum p L 1) a b (hpa.2.2.1 1 (by omega)) hab hbb ht1 he1
    have hl2 : carry (columnSum p L) 2 = a := by
      change (columnSum p L 1+carry (columnSum p L) 1)/10 = a
      rw [hl1]
      exact hl2raw
    have he2 : columnSum d W 2 = (columnSum p L 2+a)%10+(2+9*a+b)%10 := by
      simpa only [ep2,hp1,hl2,b,Nat.reduceSub] using
        (growing_emission (columnSum p L) L 2 hpa (by decide) (by omega) hpg)
    exact growing_five_seven_third_bound
      (columnSum p L 2) a b (columnSum d W 2) hab hbb he2

#print axioms P196.Actual196NongrowthAdjacency.TwoThirteenFiveSevenThirdBounds.actual196_two_thirteen_third_le_eleven
#print axioms P196.Actual196NongrowthAdjacency.TwoThirteenFiveSevenThirdBounds.actual196_five_seven_third_le_twelve

end P196.Actual196NongrowthAdjacency.TwoThirteenFiveSevenThirdBounds
